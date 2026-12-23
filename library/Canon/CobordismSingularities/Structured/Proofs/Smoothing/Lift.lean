import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Lifts along an orthogonal projection

For a scalar product, a subspace is the kernel of one projection with orthogonal values, its
normal projection.  When an orthogonal projection carries one subspace onto another, the vectors
of the second have in the first one lift normal to the vectors killed there, given by a formula in
the two normal projections, smooth in them.

## Main definitions

* `CobordismSingularities.StrataSmoothing.IsNormalProj β T A`
* `CobordismSingularities.StrataSmoothing.lift P A A'`

## Main results

* `IsLift.lift_mem`, `IsLift.apply_lift`, `IsLift.lift_normal`, `IsLift.lift_commute`
-/

open Set
open scoped ContDiff

namespace CobordismSingularities.StrataSmoothing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {β : E →L[ℝ] E →L[ℝ] ℝ}
  {T T' : Submodule ℝ E} {A A' P L : E →L[ℝ] E}

/-- The map is the projection along `T` with values normal to `T` for the form `β`. -/
structure IsNormalProj (β : E →L[ℝ] E →L[ℝ] ℝ) (T : Submodule ℝ E) (A : E →L[ℝ] E) : Prop where
  sub_mem : ∀ v, v - A v ∈ T
  normal : ∀ t ∈ T, ∀ v, β t (A v) = 0

/-- A scalar product: positive and symmetric. -/
structure IsScalarProduct (β : E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  pos : ∀ v, v ≠ 0 → 0 < β v v
  symm : ∀ u v, β u v = β v u

/-- Only zero has square zero. -/
theorem IsScalarProduct.eq_zero (hβ : IsScalarProduct β) {v : E} (h : β v v = 0) : v = 0 :=
  by_contra fun hv ↦ (hβ.pos v hv).ne' h

namespace IsNormalProj

/-- The projection kills the subspace. -/
theorem apply_mem (hA : IsNormalProj β T A) (hβ : IsScalarProduct β) {t : E} (ht : t ∈ T) :
    A t = 0 := by
  refine hβ.eq_zero (hA.normal _ ?_ t)
  simpa using T.sub_mem ht (hA.sub_mem t)

/-- The projection fixes the normal vectors. -/
theorem apply_of_normal (hA : IsNormalProj β T A) (hβ : IsScalarProduct β) {v : E}
    (hv : ∀ t ∈ T, β t v = 0) : A v = v := by
  have h : β (v - A v) (v - A v) = 0 := by
    rw [map_sub (β (v - A v)), hv _ (hA.sub_mem v), hA.normal _ (hA.sub_mem v), sub_zero]
  exact (sub_eq_zero.1 (hβ.eq_zero h)).symm

/-- The projection is idempotent. -/
theorem apply_apply (hA : IsNormalProj β T A) (hβ : IsScalarProduct β) (v : E) :
    A (A v) = A v :=
  hA.apply_of_normal hβ fun t ht ↦ hA.normal t ht v

/-- The kernel of the projection is the subspace. -/
theorem ker_eq (hA : IsNormalProj β T A) (hβ : IsScalarProduct β) :
    LinearMap.ker A.toLinearMap = T := by
  refine le_antisymm (fun v hv ↦ ?_) fun v hv ↦ hA.apply_mem hβ hv
  have := hA.sub_mem v
  rwa [show A v = 0 from hv, sub_zero] at this

/-- A map keeping the form which carries one subspace onto another carries the projection to the
other. -/
theorem commute (hA : IsNormalProj β T A) (hA' : IsNormalProj β T' A') (hβ : IsScalarProduct β)
    (hL : ∀ u v, β (L u) (L v) = β u v) (hmaps : ∀ t ∈ T, L t ∈ T')
    (honto : ∀ w ∈ T', ∃ t ∈ T, L t = w) (v : E) : A' (L v) = L (A v) := by
  have h1 : L v = L (v - A v) + L (A v) := by rw [map_sub, sub_add_cancel]
  rw [h1, map_add, hA'.apply_mem hβ (hmaps _ (hA.sub_mem v)), zero_add]
  refine hA'.apply_of_normal hβ fun w hw ↦ ?_
  obtain ⟨t, ht, rfl⟩ := honto w hw
  rw [hL]
  exact hA.normal t ht v

/-- A subspace has one normal projection. -/
theorem eq (hA : IsNormalProj β T A) (hA' : IsNormalProj β T A') (hβ : IsScalarProduct β) :
    A' = A :=
  ContinuousLinearMap.ext fun v ↦ hA.commute hA' hβ (L := ContinuousLinearMap.id ℝ E)
    (fun _ _ ↦ rfl) (fun _ h ↦ h) (fun w hw ↦ ⟨w, hw, rfl⟩) v

end IsNormalProj

/-- The operator inverted in the formula of the lift: the transfer on the image and the normal
projection beside it. -/
def liftMid (P A A' : E →L[ℝ] E) : E →L[ℝ] E :=
  P.comp ((1 - A).comp P) + A'

/-- The lift along `P` of the component in the kernel of `A'` to the kernel of `A`. -/
noncomputable def lift (P A A' : E →L[ℝ] E) : E →L[ℝ] E :=
  ((1 - A).comp P).comp ((liftMid P A A').inverse.comp (1 - A'))

/-- The orthogonal projection `P` carries `T` onto `T'`, whose normal projections are `A` and
`A'`. -/
structure IsLift (β : E →L[ℝ] E →L[ℝ] ℝ) (P : E →L[ℝ] E) (T T' : Submodule ℝ E)
    (A A' : E →L[ℝ] E) : Prop where
  form : IsScalarProduct β
  proj_idem : ∀ v, P (P v) = P v
  proj_symm : ∀ u v, β (P u) v = β u (P v)
  map_eq : T.map P.toLinearMap = T'
  normalProj : IsNormalProj β T A
  normalProj' : IsNormalProj β T' A'

namespace IsLift

variable (h : IsLift β P T T' A A')
include h

/-- The image of a vector of the first subspace is in the second. -/
theorem apply_mem {t : E} (ht : t ∈ T) : P t ∈ T' :=
  h.map_eq ▸ Submodule.mem_map_of_mem ht

/-- The transfer has values in the second subspace. -/
theorem transfer_mem (v : E) : P ((1 - A) v) ∈ T' :=
  h.apply_mem (h.normalProj.sub_mem v)

variable [FiniteDimensional ℝ E]

/-- The operator of the formula is invertible. -/
theorem isInvertible_liftMid : (liftMid P A A').IsInvertible := by
  have hinj : Function.Injective (liftMid P A A').toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    have hx' : P ((1 - A) (P x)) + A' x = 0 := hx
    have h1 : A' x = 0 := by
      have := congrArg A' hx'
      rwa [map_add, map_zero, h.normalProj'.apply_mem h.form (h.transfer_mem _), zero_add,
        h.normalProj'.apply_apply h.form] at this
    rw [h1, add_zero] at hx'
    have hxT : x ∈ T' := h.normalProj'.ker_eq h.form ▸ h1
    obtain ⟨t, ht, rfl⟩ := h.map_eq ▸ hxT
    have hPx : P (P t) = P t := h.proj_idem t
    have h2 : (1 - A) (P t) = 0 := by
      refine h.form.eq_zero ?_
      have h3 : β (P t) (P ((1 - A) (P t))) = 0 := by
        have h6 : P ((1 - A) (P (P t))) = 0 := hx'
        rw [hPx] at h6
        rw [h6, map_zero]
      rw [← h.proj_symm, hPx] at h3
      have h4 : β (A (P t)) ((1 - A) (P t)) = 0 := by
        rw [h.form.symm]
        exact h.normalProj.normal _ (h.normalProj.sub_mem _) _
      have : β ((1 - A) (P t)) ((1 - A) (P t)) =
          β (P t) ((1 - A) (P t)) - β (A (P t)) ((1 - A) (P t)) := by
        rw [← sub_apply, ← map_sub]; rfl
      rw [this, h3, h4, sub_zero]
    have h5 : P t = A (P t) := sub_eq_zero.1 h2
    refine h.form.eq_zero ?_
    show β (P t) (P t) = 0
    rw [h.proj_symm, hPx, h5]
    exact h.normalProj.normal _ ht _
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun v ↦ rfl⟩

omit [FiniteDimensional ℝ E] in
/-- The lift lies in the first subspace. -/
theorem lift_mem (x : E) : lift P A A' x ∈ T :=
  h.normalProj.sub_mem _

/-- The image of the lift is the component in the second subspace. -/
theorem apply_lift (x : E) : P (lift P A A' x) = x - A' x := by
  set y := (liftMid P A A').inverse ((1 - A') x)
  have hy : P ((1 - A) (P y)) + A' y = x - A' x :=
    h.isInvertible_liftMid.self_apply_inverse _
  have h1 : A' y = 0 := by
    have := congrArg A' hy
    rwa [map_add, h.normalProj'.apply_mem h.form (h.transfer_mem _), zero_add,
      h.normalProj'.apply_apply h.form, map_sub, h.normalProj'.apply_apply h.form,
      sub_self] at this
  rwa [h1, add_zero] at hy

omit [FiniteDimensional ℝ E] in
/-- The lift is normal to the vectors of the first subspace which `P` kills. -/
theorem lift_normal {t : E} (ht : t ∈ T) (hPt : P t = 0) (x : E) :
    β t (lift P A A' x) = 0 := by
  set y := (liftMid P A A').inverse ((1 - A') x)
  show β t (P y - A (P y)) = 0
  rw [map_sub, h.normalProj.normal t ht, sub_zero, ← h.proj_symm, hPt, map_zero, zero_apply]

omit h in
/-- A map which commutes with `P` and carries the normal projections to others carries the lift
to the other. -/
theorem lift_commute {T₂ T₂' : Submodule ℝ E} {A₂ A₂' : E →L[ℝ] E}
    (h : IsLift β P T T' A A') (h₂ : IsLift β P T₂ T₂' A₂ A₂') (hP : ∀ v, P (L v) = L (P v))
    (hA : ∀ v, A₂ (L v) = L (A v)) (hA' : ∀ v, A₂' (L v) = L (A' v)) (x : E) :
    lift P A₂ A₂' (L x) = L (lift P A A' x) := by
  have hmid : ∀ v, liftMid P A₂ A₂' (L v) = L (liftMid P A A' v) := fun v ↦ by
    show P ((1 - A₂) (P (L v))) + A₂' (L v) = L (P ((1 - A) (P v)) + A' v)
    rw [map_add L, hA', hP]
    congr 1
    show P (L (P v) - A₂ (L (P v))) = L (P (P v - A (P v)))
    rw [hA, ← map_sub L, hP]
  obtain ⟨M₂, hM₂⟩ := h₂.isInvertible_liftMid
  set y := (liftMid P A A').inverse ((1 - A') x)
  have hy : liftMid P A A' y = (1 - A') x := h.isInvertible_liftMid.self_apply_inverse _
  have hy₂ : (liftMid P A₂ A₂').inverse ((1 - A₂') (L x)) = L y := by
    have h1 : (1 - A₂') (L x) = liftMid P A₂ A₂' (L y) := by
      rw [hmid, hy]
      show L x - A₂' (L x) = L (x - A' x)
      rw [hA', map_sub]
    rw [h1, ← hM₂, ContinuousLinearMap.inverse_equiv]
    exact M₂.symm_apply_apply _
  show (1 - A₂) (P ((liftMid P A₂ A₂').inverse ((1 - A₂') (L x)))) = L ((1 - A) (P y))
  rw [hy₂, hP]
  show L (P y) - A₂ (L (P y)) = L (P y - A (P y))
  rw [hA, map_sub]

end IsLift

/-- Where the formula of the lift makes sense. -/
def liftDomain (P : E →L[ℝ] E) : Set ((E →L[ℝ] E) × (E →L[ℝ] E)) :=
  {x | (liftMid P x.1 x.2).IsInvertible}

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The operator of the formula is smooth in the two projections. -/
theorem contDiff_liftMid (P : E →L[ℝ] E) :
    ContDiff ℝ ∞ fun x : (E →L[ℝ] E) × (E →L[ℝ] E) ↦ liftMid P x.1 x.2 :=
  (contDiff_const.clm_comp ((contDiff_const.sub contDiff_fst).clm_comp contDiff_const)).add
    contDiff_snd

/-- The formula makes sense on an open set. -/
theorem isOpen_liftDomain (P : E →L[ℝ] E) : IsOpen (liftDomain P) :=
  ContinuousLinearEquiv.isOpen.preimage (contDiff_liftMid P).continuous

/-- The lift is smooth in the two projections. -/
theorem contDiffOn_lift (P : E →L[ℝ] E) :
    ContDiffOn ℝ ∞ (fun x : (E →L[ℝ] E) × (E →L[ℝ] E) ↦ lift P x.1 x.2) (liftDomain P) := by
  intro x hx
  refine (((contDiffAt_const.sub contDiffAt_fst).clm_comp contDiffAt_const).clm_comp
    (ContDiffAt.clm_comp ?_ (contDiffAt_const.sub contDiffAt_snd))).contDiffWithinAt
  exact ContDiffAt.comp (g := ContinuousLinearMap.inverse) x
    (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse hx)
    (contDiff_liftMid P).contDiffAt

end CobordismSingularities.StrataSmoothing
