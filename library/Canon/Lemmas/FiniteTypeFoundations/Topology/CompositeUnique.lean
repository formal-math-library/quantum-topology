/-
Composites are unique up to equivalence.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Composite

/-!
# Uniqueness of composites

Two composites of homeomorphic factors are glued from the same data, so they are homeomorphic by a
map which carries one parametrisation to the other, and such a map is an equivalence.

## Main results

* `FiniteTypeFoundations.Cobordism.IsComposite.exists_homeomorph`.
* `FiniteTypeFoundations.Cobordism.IsComposite.equivalent`.
-/

open Set Topology TopManifold

noncomputable section

namespace FiniteTypeFoundations.Cobordism

variable {g h f : ℕ} {M M' : Cobordism g h} {N N' : Cobordism h f} {P P' : Cobordism g f}

/-- The side of a composite over the upper factor and over the lower one. -/
theorem IsComposite.side_eq {i : C(M.carrier, P.carrier)} {j : C(N.carrier, P.carrier)}
    (hu : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 - 1 → P.side p = i (M.side q))
    (hd : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 + 1 → P.side p = j (N.side q)) (p : sideFaces) :
    (0 ≤ (p : Space) 2 → P.side p = i (M.side (sideAt p (2 * (p : Space) 2 - 1)))) ∧
      ((p : Space) 2 ≤ 0 → P.side p = j (N.side (sideAt p (2 * (p : Space) 2 + 1)))) := by
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨a0, a1, a2⟩ := coe_sideAt p (c := 2 * (p : Space) 2 - 1)
      ⟨by linarith, by linarith [(abs_le.1 p.2.2).2]⟩
    exact hu p _ a0 a1 a2
  · obtain ⟨a0, a1, a2⟩ := coe_sideAt p (c := 2 * (p : Space) 2 + 1)
      ⟨by linarith [(abs_le.1 p.2.2).1], by linarith⟩
    exact hd p _ a0 a1 a2

/-- **Composites of homeomorphic factors are homeomorphic**, compatibly with the
parametrisations. -/
theorem IsComposite.exists_homeomorph (hP : IsComposite M N P) (hP' : IsComposite M' N' P')
    (a : M.carrier ≃ₜ M'.carrier) (ha : ∀ p, a (M.param p) = M'.param p)
    (b : N.carrier ≃ₜ N'.carrier) (hb : ∀ p, b (N.param p) = N'.param p) :
    ∃ F : P.carrier ≃ₜ P'.carrier, ∀ p, F (P.param p) = P'.param p := by
  obtain ⟨i, j, hi, hj, hc, hm, ht, hbo, hu, hd⟩ := hP
  obtain ⟨i', j', hi', hj', hc', hm', ht', hbo', hu', hd'⟩ := hP'
  have h := isSeamGluing_of_isComposite hi hj hc hm
  have h0 := isSeamGluing_of_isComposite hi' hj' hc' hm'
  have h' : IsSeamGluing M.bottom N.top (i'.comp ⟨a, a.continuous⟩) (j'.comp ⟨b, b.continuous⟩) :=
    { left := M.isSeamSide_bottom
      right := N.isSeamSide_top
      t2Space := h0.t2Space
      injective_left := hi'.injective.comp a.injective
      injective_right := hj'.injective.comp b.injective
      range_union := by
        simp only [ContinuousMap.coe_comp, ContinuousMap.coe_mk]
        rw [a.surjective.range_comp, b.surjective.range_comp]
        exact hc'
      glue := fun x => (congrArg i' (ha _)).trans ((h0.glue x).trans (congrArg j' (hb _)).symm)
      meet := fun u v e => by
        obtain ⟨x, eu, ev⟩ := h0.meet (a u) (b v) e
        exact ⟨x, a.injective (eu.trans (ha _).symm), b.injective (ev.trans (hb _).symm)⟩ }
  obtain ⟨F, hFA, hFB⟩ := h.exists_homeomorph h'
  refine ⟨F, fun p => ?_⟩
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
  · exact (congrArg F (ht x)).trans
      ((hFA _).trans ((congrArg i' (ha _)).trans (ht' x).symm))
  · show F (P.side y) = P'.side y
    rcases le_total 0 ((y : Space) 2) with hy | hy
    · rw [(side_eq hu hd y).1 hy, (side_eq hu' hd' y).1 hy]
      exact (hFA _).trans (congrArg i' (ha _))
    · rw [(side_eq hu hd y).2 hy, (side_eq hu' hd' y).2 hy]
      exact (hFB _).trans (congrArg j' (hb _))
  · exact (congrArg F (hbo x)).trans
      ((hFB _).trans ((congrArg j' (hb _)).trans (hbo' x).symm))

/-- **Composites of equivalent factors are equivalent.** -/
theorem IsComposite.equivalent (hP : IsComposite M N P) (hP' : IsComposite M' N' P')
    (hM : M.Equivalent M') (hN : N.Equivalent N') : P.Equivalent P' := by
  obtain ⟨a, ha, -⟩ := hM
  obtain ⟨b, hb, -⟩ := hN
  obtain ⟨F, hF⟩ := hP.exists_homeomorph hP' a ha b hb
  exact equivalent_of_homeomorph F hF

end FiniteTypeFoundations.Cobordism

end
