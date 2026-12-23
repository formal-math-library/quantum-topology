import Canon.HigherFusion.Ribbon.Proofs.BeadUpward
import Canon.Lemmas.TangleGeneral.PlanePush

/-!
# Flattening upright planes

Shrinking the first two coordinates of the vectors of space moves the normal line of an upright
plane to the vertical one.  The plane stays upright on the way and ends at the base plane, so
upright paths of planes flatten to constant ones.

## Main definitions

* `HigherFusion.Bead.flatScale r`: the shrinking at time `r`.
* `HigherFusion.Bead.flattenLabel r z hz`: the flattened label.

## Main results

* `HigherFusion.Bead.flattenLabel_zero`, `HigherFusion.Bead.flattenLabel_one`: the two ends.
* `HigherFusion.Bead.continuous_flattenLabel`: flattening is continuous.
-/

open HigherBord HigherTangle Set TangleGeneral.Continuous
open TangleGeneral (pushPlane)
open TangleGeneral.Labels (PathSpace)
open scoped unitInterval RealInnerProductSpace

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion.Bead

/-- A pushed plane is normal to the images of the normal vectors. -/
theorem pushPlane_apply_map {L : TimeSpace →L[ℝ] TimeSpace} (P : Plane 2 1)
    (hL : ∀ v, P.1 v = 0 → L v = 0 → v = 0) {v : TimeSpace} (hv : P.1 v = 0) :
    (pushPlane L P hL).1 (L v) = 0 := by
  have h := DFunLike.congr_fun (TangleGeneral.one_sub_pushProj_mul P.2.1 hL) v
  simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, hv, sub_zero] at h
  exact sub_eq_self.1 h

/-- Planes normal to the same vector are equal. -/
theorem plane_eq_of_apply_eq_zero {P Q : Plane 2 1} {v : TimeSpace} (hv : v ≠ 0) (hP : P.1 v = 0)
    (hQ : Q.1 v = 0) : P = Q := by
  refine Subtype.ext (ContinuousLinearMap.ext fun w ↦ ?_)
  obtain ⟨a, ha⟩ := exists_smul_eq_of_plane_apply_eq_zero P hP hv (plane_apply_sub P w)
  obtain ⟨b, hb⟩ := exists_smul_eq_of_plane_apply_eq_zero Q hQ hv (plane_apply_sub Q w)
  have h : ∀ R : Plane 2 1, R.1 v = 0 → ⟪w - R.1 w, v⟫ = ⟪w, v⟫ := fun R hR ↦ by
    rw [inner_sub_left, inner_plane_apply, hR, inner_zero_right, sub_zero]
  have hab : a • v = b • v := by
    have h₁ := h P hP
    have h₂ := h Q hQ
    rw [← ha, real_inner_smul_left] at h₁
    rw [← hb, real_inner_smul_left] at h₂
    rw [mul_right_cancel₀ (inner_self_ne_zero.2 hv) (h₁.trans h₂.symm)]
  rw [hab, hb] at ha
  exact (sub_right_injective ha).symm

/-- The shrinking of the first two coordinates at time `r`. -/
def flatScale (r : ℝ) : TimeSpace →L[ℝ] TimeSpace :=
  (1 - r) • ContinuousLinearMap.id ℝ TimeSpace +
    r • (innerSL ℝ verticalVector).smulRight verticalVector

/-- Its values. -/
theorem flatScale_apply (r : ℝ) (v : TimeSpace) :
    flatScale r v = (1 - r) • v + r • (⟪verticalVector, v⟫ • verticalVector) :=
  rfl

/-- It depends continuously on the time. -/
theorem continuous_flatScale : Continuous flatScale := by
  unfold flatScale
  fun_prop

/-- It keeps the last coordinate. -/
theorem inner_flatScale (r : ℝ) (v : TimeSpace) :
    ⟪verticalVector, flatScale r v⟫ = ⟪verticalVector, v⟫ := by
  have h : ⟪verticalVector, verticalVector⟫ = (1 : ℝ) := by
    simp [verticalVector]
  rw [flatScale_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, h]
  ring

/-- It fixes the vertical vector. -/
theorem flatScale_verticalVector (r : ℝ) : flatScale r verticalVector = verticalVector := by
  have h : ⟪verticalVector, verticalVector⟫ = (1 : ℝ) := by
    simp [verticalVector]
  rw [flatScale_apply, h, one_smul, ← add_smul, sub_add_cancel, one_smul]

/-- A normal vector of a plane without the vertical vector is not horizontal. -/
theorem eq_zero_of_inner_eq_zero {P : Plane 2 1} (hP : P.1 verticalVector ≠ verticalVector)
    {v : TimeSpace} (hv : P.1 v = 0) (h : ⟪verticalVector, v⟫ = 0) : v = 0 := by
  obtain ⟨a, rfl⟩ := exists_smul_eq_of_plane_apply_eq_zero P (plane_apply_sub P verticalVector)
    (sub_ne_zero.2 hP.symm) hv
  rw [real_inner_smul_right, mul_eq_zero] at h
  rcases h with h | h
  · rw [h, zero_smul]
  · have h' : ⟪verticalVector - P.1 verticalVector, verticalVector - P.1 verticalVector⟫ = 0 := by
      rw [inner_sub_left, inner_plane_apply, plane_apply_sub, inner_zero_right, sub_zero, h]
    exact absurd (inner_self_eq_zero.1 h') (sub_ne_zero.2 hP.symm)

/-- It is injective on the normal vectors of a plane without the vertical vector. -/
theorem flatScale_injective {P : Plane 2 1} (hP : P.1 verticalVector ≠ verticalVector) (r : ℝ)
    (v : TimeSpace) (hv : P.1 v = 0) (h : flatScale r v = 0) : v = 0 :=
  eq_zero_of_inner_eq_zero hP hv (by rw [← inner_flatScale r, h, inner_zero_right])

variable {S : Type} [TopologicalSpace S]

/-- A label with an upright path, flattened. -/
def flattenLabel (r : ℝ) (z : PathSpace (beadPlane S)) (hz : IsUpright z) :
    PathSpace (beadPlane S) :=
  ⟨(z.1.1, ⟨fun τ ↦ pushPlane (flatScale r) (z.1.2 τ) fun v ↦ flatScale_injective (hz τ) r v,
    TangleGeneral.continuous_pushPlane continuous_const z.1.2.continuous
      fun τ v ↦ flatScale_injective (hz τ) r v⟩), by
    change pushPlane (flatScale r) (z.1.2 1) (fun v ↦ flatScale_injective (hz 1) r v) =
      basePoint 0 2 1
    have h₁ : z.1.2 1 = basePoint 0 2 1 := z.2
    have hv : (z.1.2 1).1 verticalVector = 0 := by
      rw [h₁]
      exact basePoint_apply_verticalVector
    have hp := pushPlane_apply_map (z.1.2 1) (fun v ↦ flatScale_injective (hz 1) r v) hv
    rw [flatScale_verticalVector] at hp
    exact plane_eq_of_apply_eq_zero verticalVector_ne_zero hp basePoint_apply_verticalVector⟩

/-- Flattening keeps uprightness. -/
theorem isUpright_flattenLabel (r : ℝ) (z : PathSpace (beadPlane S)) (hz : IsUpright z) :
    IsUpright (flattenLabel r z hz) := fun τ h ↦ by
  have hn := pushPlane_apply_map (z.1.2 τ) (fun v ↦ flatScale_injective (hz τ) r v)
    (plane_apply_sub (z.1.2 τ) verticalVector)
  set u := verticalVector - (z.1.2 τ).1 verticalVector
  have h0 : ⟪verticalVector, flatScale r u⟫ = 0 := by
    rw [← show (pushPlane (flatScale r) (z.1.2 τ)
        fun v ↦ flatScale_injective (hz τ) r v).1 verticalVector = verticalVector from h,
      inner_plane_apply, hn, inner_zero_right]
  rw [inner_flatScale] at h0
  exact sub_ne_zero.2 (hz τ).symm (eq_zero_of_inner_eq_zero (hz τ) (plane_apply_sub _ _) h0)

/-- At the start flattening changes nothing. -/
theorem flattenLabel_zero (z : PathSpace (beadPlane S)) (hz : IsUpright z) :
    flattenLabel 0 z hz = z :=
  Subtype.ext <| Prod.ext rfl <| ContinuousMap.ext fun τ ↦
    TangleGeneral.pushPlane_of_fixed _ (fun v ↦ flatScale_injective (hz τ) 0 v) fun v _ ↦ by
      simp [flatScale_apply]

/-- At the end the path is constant. -/
theorem flattenLabel_one (z : PathSpace (beadPlane S)) (hz : IsUpright z) :
    (flattenLabel 1 z hz).1.2 = ContinuousMap.const I (basePoint 0 2 1) :=
  ContinuousMap.ext fun τ ↦ by
    have hn := pushPlane_apply_map (z.1.2 τ) (fun v ↦ flatScale_injective (hz τ) 1 v)
      (plane_apply_sub (z.1.2 τ) verticalVector)
    set u := verticalVector - (z.1.2 τ).1 verticalVector
    rw [show flatScale 1 u = ⟪verticalVector, u⟫ • verticalVector by simp [flatScale_apply],
      map_smul, smul_eq_zero] at hn
    refine plane_eq_of_apply_eq_zero verticalVector_ne_zero (hn.resolve_left fun h ↦ ?_)
      basePoint_apply_verticalVector
    exact sub_ne_zero.2 (hz τ).symm (eq_zero_of_inner_eq_zero (hz τ) (plane_apply_sub _ _) h)

/-- A label with constant path stays. -/
theorem flattenLabel_of_const (r : ℝ) (z : PathSpace (beadPlane S)) (hz : IsUpright z)
    (hc : z.1.2 = ContinuousMap.const I (basePoint 0 2 1)) : flattenLabel r z hz = z :=
  Subtype.ext <| Prod.ext rfl <| ContinuousMap.ext fun τ ↦ by
    have hv : (z.1.2 τ).1 verticalVector = 0 := by
      rw [hc]
      exact basePoint_apply_verticalVector
    have hp := pushPlane_apply_map (z.1.2 τ) (fun v ↦ flatScale_injective (hz τ) r v) hv
    rw [flatScale_verticalVector] at hp
    exact plane_eq_of_apply_eq_zero verticalVector_ne_zero hp hv

/-- Flattening is continuous. -/
theorem continuous_flattenLabel {Q : Type*} [TopologicalSpace Q] {r : Q → ℝ}
    {z : Q → PathSpace (beadPlane S)} (hr : Continuous r) (hz : Continuous z)
    (hu : ∀ q, IsUpright (z q)) : Continuous fun q ↦ flattenLabel (r q) (z q) (hu q) := by
  refine ((continuous_fst.comp (continuous_subtype_val.comp hz)).prodMk ?_).subtype_mk _
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact TangleGeneral.continuous_pushPlane (L := fun p : Q × I ↦ flatScale (r p.1))
    (P := fun p : Q × I ↦ (z p.1).1.2 p.2) (continuous_flatScale.comp (hr.comp continuous_fst))
    (continuous_eval.comp (((continuous_snd.comp (continuous_subtype_val.comp hz)).comp
      continuous_fst).prodMk continuous_snd))
    fun p v ↦ flatScale_injective (hu p.1 p.2) (r p.1) v

end HigherFusion.Bead

end
