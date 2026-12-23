/-
Fredholm operators into the ranges of a continuous family of idempotents.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmCompression
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Targets that move with the operators

Idempotents `P` and `Q` that are close are conjugate by the invertible element
`Q P + (1 - Q) (1 - P)`.  So for a continuous family of idempotents, Fredholm operators into their
ranges that depend continuously on the parameter as operators into the ambient space have an
index that is constant along a preconnected space of parameters.

## Main results

* `FloerAnalysis.exists_range_equiv`: close idempotents have isomorphic ranges.
* `FloerAnalysis.index_eq_of_movingRange`: the constancy of the index.
-/

open ContinuousLinearMap (IsFredholm)
open Filter Topology

noncomputable section

namespace FloerAnalysis

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
/-- If `Q P + (1 - Q) (1 - P)` is invertible it carries the range of `P` onto that of `Q`. -/
theorem exists_range_equiv {P Q : Y →L[𝕜] Y} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hU : IsUnit (Q * P + (1 - Q) * (1 - P))) :
    ∃ e : P.range ≃L[𝕜] Q.range, ∀ x : P.range, ((e x : Q.range) : Y) = Q x := by
  obtain ⟨w, hw⟩ := hU
  set W : Y →L[𝕜] Y := (w⁻¹ : (Y →L[𝕜] Y)ˣ).val
  have hwW : ∀ y, (Q * P + (1 - Q) * (1 - P)) (W y) = y := fun y => by
    rw [← hw]; exact DFunLike.congr_fun w.mul_inv y
  have hWw : ∀ y, W ((Q * P + (1 - Q) * (1 - P)) y) = y := fun y => by
    rw [← hw]; exact DFunLike.congr_fun w.inv_mul y
  have hon : ∀ x : P.range, (Q * P + (1 - Q) * (1 - P)) x = Q x := fun x => by
    simp [apply_eq_of_mem_range hP x]
  have hcomm : ∀ y, (Q * P + (1 - Q) * (1 - P)) (P y) = Q ((Q * P + (1 - Q) * (1 - P)) y) :=
    fun y => by
    have hp : P (P y) = P y := DFunLike.congr_fun hP y
    have hq : ∀ z, Q (Q z) = Q z := fun z => DFunLike.congr_fun hQ z
    simp only [add_apply, mul_apply_eq_comp, sub_apply, one_apply_eq_self, map_sub,
      map_add, hp, hq, sub_self, map_zero, add_zero]
  have hback : ∀ z : Q.range, W z ∈ P.range := fun z => by
    refine ⟨W z, ?_⟩
    apply (Function.LeftInverse.injective hWw)
    show (Q * P + (1 - Q) * (1 - P)) (P (W z)) = (Q * P + (1 - Q) * (1 - P)) (W z)
    rw [hcomm, hwW, apply_eq_of_mem_range hQ z]
  exact ⟨ContinuousLinearEquiv.equivOfInverse (Q.rangeRestrict ∘L P.range.subtypeL)
    ((W ∘L Q.range.subtypeL).codRestrict P.range hback)
    (fun x => Subtype.ext (show W (Q x) = x by rw [← hon x, hWw]))
    (fun z => Subtype.ext (show Q (W z) = z by
      have h := hwW z
      rw [show W z = ((⟨W z, hback z⟩ : P.range) : Y) from rfl, hon] at h
      exact h)), fun x => rfl⟩

/-- **Moving targets.**  Fredholm operators into the ranges of a continuous family of idempotents
that are continuous as operators into the ambient space have a constant index on a preconnected
space of parameters. -/
theorem index_eq_of_movingRange {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {Q : T → Y →L[𝕜] Y} (hQ : ∀ t, IsIdempotentElem (Q t)) (hQc : Continuous Q)
    {D : ∀ t, X →L[𝕜] (Q t).range} (hD : Continuous fun t => (Q t).range.subtypeL ∘L D t)
    (hF : ∀ t, IsFredholm (D t)) (t₀ t : T) :
    (D t).toLinearMap.index = (D t₀).toLinearMap.index := by
  refine ((IsLocallyConstant.iff_eventually_eq
    (fun t => (D t).toLinearMap.index)).2 fun a => ?_).apply_eq_of_isPreconnected
      isPreconnected_univ (Set.mem_univ t) (Set.mem_univ t₀)
  have := completeSpace_range (hQ a)
  have hU : ∀ᶠ b in 𝓝 a, IsUnit (Q a * Q b + (1 - Q a) * (1 - Q b)) := by
    refine Tendsto.eventually (f := fun b => Q a * Q b + (1 - Q a) * (1 - Q b))
      ((continuous_const.mul hQc).add
        (continuous_const.mul (continuous_const.sub hQc))).continuousAt
      (Units.isOpen.mem_nhds ?_)
    show IsUnit (Q a * Q a + (1 - Q a) * (1 - Q a))
    rw [(hQ a).eq, (hQ a).one_sub.eq, add_sub_cancel]
    exact isUnit_one
  have hG : Continuous fun b => (Q a).rangeRestrict ∘L ((Q b).range.subtypeL ∘L D b) :=
    continuous_const.clm_comp hD
  have hGa : (Q a).rangeRestrict ∘L ((Q a).range.subtypeL ∘L D a) = D a :=
    ContinuousLinearMap.ext fun x => Subtype.ext (apply_eq_of_mem_range (hQ a) (D a x))
  filter_upwards [hU, (hG.tendsto a).eventually
    (eventually_isFredholm_index_eq (hGa.symm ▸ hF a))] with b hb hGb
  have := completeSpace_range (hQ b)
  obtain ⟨e, he⟩ := exists_range_equiv (hQ b) (hQ a) hb
  have heq : (Q a).rangeRestrict ∘L ((Q b).range.subtypeL ∘L D b) =
      (e : (Q b).range →L[𝕜] (Q a).range) ∘L D b :=
    ContinuousLinearMap.ext fun x => Subtype.ext (he (D b x)).symm
  have h1 := (isFredholm_equiv_comp (hF b) (ContinuousLinearEquiv.refl 𝕜 X) e).2
  have h2 := hGb.2
  rw [hGa, heq] at h2
  rw [← h2, ← h1]
  rfl

end FloerAnalysis
