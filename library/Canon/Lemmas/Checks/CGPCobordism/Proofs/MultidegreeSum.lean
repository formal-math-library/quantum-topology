/-
The graded spaces of decorated surfaces are the direct sums of their parts of the multidegrees.
-/
import Canon.Bridge.Proofs.CGP.State.Assembly
import Canon.Bridge.Proofs.CGP.State.Translation

/-!
# The multidegrees refine the degree

The space `𝕍(S)` of a decorated surface with `n` components is graded by the integers.  The parts
`𝕍_k(S)` of the multidegrees refine this to a grading by `ℤⁿ`: every space `𝕍^m(S)` is the direct
sum of the parts with `|k| = m`.  The independence of these parts holds for the eigenspaces of
commuting maps, but that they span needs the structure of the theory.

## Main results

* `Checks.MultidegreeSum.isInternal_gradedMultidegreePart`: the decomposition of `𝕍^m(S)`.
-/

open scoped DirectSum
open CGP

namespace Checks.MultidegreeSum

variable {r : ℕ} [NeZero r]

/-- **The `ℤⁿ`-grading.**  For every decorated surface `S` the part of degree `m` of `𝕍(S)` is the
direct sum of its parts of the multidegrees `k` with `|k| = m`. -/
theorem isInternal_gradedMultidegreePart (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) (S : DecoratedSurface r)
    (m : ℤ) : DirectSum.IsInternal fun k : {k : Fin S.numComponentsB → ℤ // ∑ i, k i = m} =>
      gradedMultidegreePart S k.1 m k.2 := by
  have : r.AtLeastTwo := ⟨hr⟩
  have hF : IsMonoidalTranslation (toOtherTranslation r) := isMonoidalTranslation_toOther h4
  obtain ⟨P, hP⟩ := Canon.exists_isStatePairing_of_not_dvd (r := r) h4
  obtain ⟨_, _, _, _, _, hmon⟩ := hP.exists_isMonoidalFunctor_of_not_dvd h4
  have hJ := exists_linearEquiv_sphereAdaptor h4 hP
  let E := hF.totalEquiv hP h4 hJ S
  have hE (k : Fin S.numComponentsB → ℤ) (m : ℤ) (hm : ∑ i, k i = m) :
      (gradedMultidegreePart S k m hm).map (E.toLinearMap ∘ₗ
        DirectSum.lof ℂ ℤ (fun m : ℤ => StateSpace r (S.sum (sphere r (-m)))) m) =
      Canon.gradedMultidegreePart P S.toOther fun i => -k i :=
    hF.map_gradedMultidegreePart_totalEquiv hP h4 hJ
      (isDiffeomorphic_state_toOther_degreeShift hF) k m hm
  have hI := hmon.isInternal S.toOther
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ (eq_top_iff.2 fun x _ => ?_)
  · have h1 : iSupIndep fun k : {k : Fin S.numComponentsB → ℤ // ∑ i, k i = m} =>
        (gradedMultidegreePart S k.1 m k.2).map (E.toLinearMap ∘ₗ
          DirectSum.lof ℂ ℤ (fun m : ℤ => StateSpace r (S.sum (sphere r (-m)))) m) := by
      simp only [hE]
      exact hI.submodule_iSupIndep.comp (f := fun k :
        {k : Fin S.numComponentsB → ℤ // ∑ i, k i = m} => fun i => -k.1 i)
        fun k l h => Subtype.ext (funext fun i => neg_injective (congrFun h i))
    refine fun k => Submodule.disjoint_def.2 fun x hx hx' => ?_
    have h2 := Submodule.disjoint_def.1 (h1 k) _ (Submodule.mem_map_of_mem hx) (by
      simpa only [Submodule.map_iSup] using Submodule.mem_map_of_mem (f := E.toLinearMap ∘ₗ
        DirectSum.lof ℂ ℤ (fun m : ℤ => StateSpace r (S.sum (sphere r (-m)))) m) hx')
    exact DirectSum.of_injective
      (β := fun m : ℤ => StateSpace r (S.sum (sphere r (-m)))) m
      ((E.map_eq_zero_iff.1 h2).trans (map_zero _).symm)
  · let q := DirectSum.component ℂ ℤ (fun m : ℤ => StateSpace r (S.sum (sphere r (-m)))) m ∘ₗ
      E.symm.toLinearMap
    have hq : q (E (DirectSum.lof ℂ ℤ (fun m : ℤ => StateSpace r (S.sum (sphere r (-m)))) m x)) =
        x := by
      simp [q, DirectSum.component.lof_self]
    have hx := Submodule.mem_map_of_mem (f := q) (hI.submodule_iSup_eq_top.symm ▸ Submodule.mem_top
      (x := E (DirectSum.lof ℂ ℤ (fun m : ℤ => StateSpace r (S.sum (sphere r (-m)))) m x)))
    rw [hq, Submodule.map_iSup] at hx
    refine SetLike.le_def.1 (iSup_le fun k => ?_) hx
    obtain ⟨l, rfl⟩ : ∃ l : Fin S.numComponentsB → ℤ, (fun i => -l i) = k :=
      ⟨fun i => -k i, funext fun i => neg_neg (k i)⟩
    by_cases hm : ∑ i, l i = m
    · refine le_trans ?_ (le_iSup (fun k : {k : Fin S.numComponentsB → ℤ // ∑ i, k i = m} =>
        gradedMultidegreePart S k.1 m k.2) ⟨l, hm⟩)
      rw [← hE l m hm, ← Submodule.map_comp]
      rintro - ⟨y, hy, rfl⟩
      simpa [q, DirectSum.component.lof_self] using hy
    · rw [← hE l _ rfl, ← Submodule.map_comp]
      rintro - ⟨y, -, rfl⟩
      have h0 : (q ∘ₗ E.toLinearMap ∘ₗ DirectSum.lof ℂ ℤ (fun m : ℤ =>
          StateSpace r (S.sum (sphere r (-m)))) (∑ i, l i)) y = 0 := by
        simp only [q, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        rw [DirectSum.component.of, dif_neg hm]
      exact h0 ▸ Submodule.zero_mem _

end Checks.MultidegreeSum
