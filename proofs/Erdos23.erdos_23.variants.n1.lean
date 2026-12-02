import FormalConjectures.ErdosProblems.«23»

-- Builds on @prajwalhendre's neighbor-coloring argument and the finite cover in PR #169202.
open SimpleGraph Finset

lemma OMA.cover : ∀ v a b : Fin 5, v ≠ a → v ≠ b → a ≠ b →
    ∃ u w : Fin 5, ∀ i, i = v ∨ i = a ∨ i = b ∨ i = u ∨ i = w := by decide +kernel

theorem OMA.solution : type_of% @Erdos23.erdos_23.variants.n1 := by
  classical
  intro G hg
  obtain ⟨c, e, hc⟩ : ∃ (c : Fin 5 → Prop) (e : Sym2 (Fin 5)), ∀ x y,
      G.Adj x y → (c x ↔ c y) → s(x,y) = e := by
    by_cases H : ∃ v a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b
    · obtain ⟨v, a, b, ha, hb, hab⟩ := H
      obtain ⟨u, w, hu⟩ := cover v a b ha.ne hb.ne hab
      refine ⟨G.Adj v, s(u,w), fun x y h p => ?_⟩
      have : ¬ G.Adj v x := fun j => hg _ (is3Clique_triple_iff.mpr ⟨j, p.mp j, h⟩)
      grind [Sym2.eq_iff, h.ne, h.symm, hu x, hu y]
    · refine ⟨fun x => ∃ y, G.Adj x y ∧ x < y, s(0,0), fun _ _ h _ => ?_⟩
      grind [h.ne, h.symm]
  let H := G ⊓ (⊤ : SimpleGraph Prop).comap c
  refine ⟨H, inf_le_left, by simpa using (Coloring.mk (G := H) c fun h => h.2).colorable, ?_⟩
  refine (card_le_card (t := {e}) ?_).trans (by simp)
  rintro ⟨x,y⟩ h
  simp [H] at h
  simpa using hc x y h.1 (by grind)
