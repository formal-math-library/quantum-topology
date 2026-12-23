/-
Discs shrunk away from the boundary along their normal thickenings.
-/
import Canon.Lemmas.DiscEmbedding.NormalThickening
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Shrinking a thickened disc into the interior

The plane is carried diffeomorphically into a disc slightly smaller than the unit disc, the unit
circle going to the circle of radius `1 - δ / 2` without turning.  A normal thickening composed
with this map is a thickened disc in the interior, regular on the whole plane times the fibre.

## Main definitions

* `DiscEmbedding.toPlane`: the plane of a complex number.
* `DiscEmbedding.shrinkDisc δ`: the map of the plane.
* `DiscEmbedding.shrunkDisc F δ`: the thickened disc in the interior.

## Main results

* `DiscEmbedding.bijective_mfderiv_shrunkDisc`: the shrunk disc is regular.
* `DiscEmbedding.isNormalThickening_comp_fibre`: a squeeze of the fibres of a normal thickening
  is one.
-/

open Set Metric Function OpenPartialHomeomorph
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- The plane. -/
private abbrev P₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- The closed disc. -/
private abbrev D₂ : Set P₂ := closedBall 0 1


/-- The complex line as the plane of the model discs. -/
def toPlane : ℂ ≃ₗᵢ[ℝ] P₂ := Complex.orthonormalBasisOneI.repr

/-- A map with a differentiable left inverse has bijective differential. -/
theorem bijective_fderiv_of_leftInverse {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {g g' : Z → Z} {x : Z} (hg : DifferentiableAt ℝ g x)
    (hg' : DifferentiableAt ℝ g' (g x)) (h : LeftInverse g' g) : Bijective (fderiv ℝ g x) := by
  have hc : (fderiv ℝ g' (g x)).comp (fderiv ℝ g x) = ContinuousLinearMap.id ℝ Z := by
    refine (hg'.hasFDerivAt.comp x hg.hasFDerivAt).unique ?_
    rw [show g' ∘ g = id from funext h]
    exact hasFDerivAt_id x
  have hinj : Injective (fderiv ℝ g x) := fun a b hab => by
    have ha := congrArg (fun T => T a) hc
    have hb := congrArg (fun T => T b) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, ← hb, hab]
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ g x : Z →ₗ[ℝ] Z))).1 hinj⟩

/-- The plane squeezed into the disc of radius `a`, after a scaling by `c`. -/
theorem bijective_fderiv_smul_univUnitBall {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (v : P₂) :
    Bijective (fderiv ℝ (fun v : P₂ => a • univUnitBall (c • v)) v) := by
  refine bijective_fderiv_of_leftInverse (g' := fun w => c⁻¹ • univUnitBall.symm (a⁻¹ • w))
    (((((contDiff_univUnitBall (n := 1)).comp ((contDiff_id (E := P₂)).const_smul c))).const_smul a
      |>.differentiable one_ne_zero v)) ?_ fun w => ?_
  · refine DifferentiableAt.const_smul ?_ c⁻¹
    refine DifferentiableAt.comp (f := fun w : P₂ => a⁻¹ • w) (g := univUnitBall.symm) _ ?_
      (differentiableAt_id.const_smul a⁻¹)
    simp only [inv_smul_smul₀ ha]
    exact ((contDiffOn_univUnitBall_symm (n := 1)).contDiffAt
      (isOpen_ball.mem_nhds (univUnitBall.map_source (mem_univ _)))).differentiableAt one_ne_zero
  · simp only [inv_smul_smul₀ ha]
    rw [univUnitBall.left_inv (mem_univ _), inv_smul_smul₀ hc]

/-- The factor before the squeeze. -/
def rimFactor (δ : ℝ) : ℝ :=
  ((1 - δ / 2) / (1 - δ / 4)) / √(1 - ((1 - δ / 2) / (1 - δ / 4)) ^ 2)

variable {δ : ℝ}

/-- The ratio of the two radii is less than one. -/
theorem ratio_mem_Ioo (hδ : 0 < δ) (hδ1 : δ < 1) : (1 - δ / 2) / (1 - δ / 4) ∈ Ioo (0 : ℝ) 1 := by
  have h : 0 < 1 - δ / 4 := by linarith
  exact ⟨div_pos (by linarith) h, by rw [div_lt_one h]; linarith⟩

/-- The factor is positive. -/
theorem rimFactor_pos (hδ : 0 < δ) (hδ1 : δ < 1) : 0 < rimFactor δ := by
  obtain ⟨h0, h1⟩ := ratio_mem_Ioo hδ hδ1
  exact div_pos h0 (Real.sqrt_pos.2 (by nlinarith))

/-- The plane goes into the disc of radius `1 - δ / 4`, the unit circle to radius `1 - δ / 2`. -/
def shrinkDisc (δ : ℝ) (z : ℂ) : P₂ :=
  (1 - δ / 4) • univUnitBall (rimFactor δ • toPlane z)

/-- The shrinking moves points along their rays. -/
theorem shrinkDisc_eq (δ : ℝ) (z : ℂ) : shrinkDisc δ z =
    ((1 - δ / 4) * (√(1 + (rimFactor δ * ‖z‖) ^ 2))⁻¹ * rimFactor δ) • toPlane z := by
  rw [shrinkDisc, univUnitBall_apply, norm_smul, Real.norm_eq_abs, LinearIsometryEquiv.norm_map,
    mul_pow, sq_abs, ← mul_pow, smul_smul, smul_smul]

/-- The shrunk unit circle is the circle of radius `1 - δ / 2`, with the same angles. -/
theorem shrinkDisc_of_norm_eq_one (hδ : 0 < δ) (hδ1 : δ < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    shrinkDisc δ z = (1 - δ / 2) • toPlane z := by
  obtain ⟨hk0, hk1⟩ := ratio_mem_Ioo hδ hδ1
  rw [shrinkDisc_eq, hz, mul_one]
  congr 1
  set k := (1 - δ / 2) / (1 - δ / 4) with hk
  have hq : 0 < 1 - k ^ 2 := by nlinarith
  have h1 : √(1 + rimFactor δ ^ 2) = (√(1 - k ^ 2))⁻¹ := by
    rw [rimFactor, ← hk, div_pow, Real.sq_sqrt hq.le, ← Real.sqrt_inv]
    congr 1
    field_simp
    ring
  rw [h1, inv_inv, rimFactor, ← hk, mul_assoc, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.2 hq), hk,
    mul_div_cancel₀ _ (by linarith : (1 - δ / 4 : ℝ) ≠ 0)]

/-- The shrunk plane stays inside the radius `1 - δ / 4`. -/
theorem norm_shrinkDisc_lt (hδ1 : δ < 1) (z : ℂ) : ‖shrinkDisc δ z‖ < 1 - δ / 4 := by
  have h : 0 < 1 - δ / 4 := by linarith
  rw [shrinkDisc, norm_smul, Real.norm_of_nonneg h.le]
  exact mul_lt_of_lt_one_right h
    (mem_ball_zero_iff.1 (univUnitBall.map_source (mem_univ _)))

/-- The shrinking is one to one. -/
theorem injective_shrinkDisc (hδ : 0 < δ) (hδ1 : δ < 1) : Injective (shrinkDisc δ) := fun z w h =>
  toPlane.injective (smul_right_injective P₂ (rimFactor_pos hδ hδ1).ne'
    (univUnitBall.injOn (mem_univ _) (mem_univ _)
      (smul_right_injective P₂ (show (1 - δ / 4 : ℝ) ≠ 0 by linarith) h)))

/-- Radii below one go below `1 - δ / 2`. -/
theorem norm_shrinkDisc_lt_of_norm_lt (hδ : 0 < δ) (hδ1 : δ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖shrinkDisc δ z‖ < 1 - δ / 2 := by
  have hc := rimFactor_pos hδ hδ1
  have key : ∀ w : ℂ, ‖shrinkDisc δ w‖ =
      (1 - δ / 4) * (rimFactor δ * ‖w‖ / √(1 + (rimFactor δ * ‖w‖) ^ 2)) := fun w => by
    rw [shrinkDisc_eq, norm_smul, LinearIsometryEquiv.norm_map,
      Real.norm_of_nonneg (by have : 0 < 1 - δ / 4 := by linarith
                              positivity)]
    ring
  have h1 : ‖shrinkDisc δ (1 : ℂ)‖ = 1 - δ / 2 := by
    rw [shrinkDisc_of_norm_eq_one hδ hδ1 (by simp), norm_smul, LinearIsometryEquiv.norm_map,
      Real.norm_of_nonneg (by linarith)]
    simp
  rw [← h1, key, key, norm_one, mul_one]
  refine mul_lt_mul_of_pos_left ?_ (by linarith)
  set c := rimFactor δ
  have ht0 : 0 ≤ c * ‖z‖ := by positivity
  have ht : c * ‖z‖ < c := mul_lt_of_lt_one_right hc hz
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + c ^ 2 by positivity),
    Real.sq_sqrt (show 0 ≤ 1 + (c * ‖z‖) ^ 2 by positivity),
    Real.sqrt_nonneg (1 + c ^ 2), Real.sqrt_nonneg (1 + (c * ‖z‖) ^ 2),
    mul_pos (sub_pos.2 ht) (show 0 < c + c * ‖z‖ by linarith),
    mul_nonneg ht0 (Real.sqrt_nonneg (1 + c ^ 2)),
    mul_nonneg hc.le (Real.sqrt_nonneg (1 + (c * ‖z‖) ^ 2))]

/-- The shrinking of the base with the fibre kept. -/
def shrinkMap (δ : ℝ) (p : ℂ × ℂ) : P₂ × P₂ := (shrinkDisc δ p.1, toPlane p.2)

/-- The shrinking is smooth. -/
theorem contDiff_shrinkMap (δ : ℝ) : ContDiff ℝ ∞ (shrinkMap δ) :=
  ((contDiff_univUnitBall.comp ((toPlane.toContinuousLinearEquiv.contDiff.comp
    contDiff_fst).const_smul _)).const_smul _).prodMk
      (toPlane.toContinuousLinearEquiv.contDiff.comp contDiff_snd)

/-- The differential of the shrinking is bijective. -/
theorem bijective_fderiv_shrinkMap (hδ : 0 < δ) (hδ1 : δ < 1) (p : ℂ × ℂ) :
    Bijective (fderiv ℝ (shrinkMap δ) p) := by
  set g : P₂ → P₂ := fun v => (1 - δ / 4) • univUnitBall (rimFactor δ • v) with hg
  have hgd : DifferentiableAt ℝ g (toPlane p.1) :=
    (((contDiff_univUnitBall (n := 1)).comp ((contDiff_id (E := P₂)).const_smul _)).const_smul
      _).differentiable one_ne_zero _
  have h := ((hgd.hasFDerivAt.comp p.1 toPlane.toContinuousLinearEquiv.hasFDerivAt).prodMap
    (p := p) toPlane.toContinuousLinearEquiv.hasFDerivAt)
  rw [show fderiv ℝ (shrinkMap δ) p = _ from h.fderiv]
  exact Bijective.prodMap ((bijective_fderiv_smul_univUnitBall (by linarith)
    (rimFactor_pos hδ hδ1).ne' _).comp toPlane.bijective) toPlane.bijective

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {f : P₂ → M} {F : P₂ × P₂ → M}

/-- A thickened disc in the interior: the thickening after the shrinking of the base. -/
def shrunkDisc (F : P₂ × P₂ → M) (δ : ℝ) : ℂ × ℂ → M := F ∘ shrinkMap δ

/-- The shrunk points are inside the unit disc. -/
theorem norm_shrinkMap_lt (hδ : 0 < δ) (hδ1 : δ < 1) (p : ℂ × ℂ) : ‖(shrinkMap δ p).1‖ < 1 :=
  (norm_shrinkDisc_lt hδ1 p.1).trans (by linarith)

/-- The shrunk disc lies in the interior. -/
theorem shrunkDisc_mem_interior (hF : Manifold.IsNormalThickening f F) (hδ : 0 < δ) (hδ1 : δ < 1)
    (p : ℂ × ℂ) : shrunkDisc F δ p ∈ (𝓡∂ 4).interior M := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff]
  intro h
  have h' := (hF.mem_boundary_iff _ (mem_closedBall_zero_iff.2 (norm_shrinkMap_lt hδ hδ1 p).le)
    (shrinkMap δ p).2).1 h
  exact (norm_shrinkMap_lt hδ hδ1 p).ne (mem_sphere_zero_iff_norm.1 h')

/-- The shrunk disc is smooth. -/
theorem contMDiff_shrunkDisc (hF : Manifold.IsNormalThickening f F) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (shrunkDisc F δ) := by
  have hG : ContMDiffOn 𝓘(ℝ, P₂ × P₂) (𝓡∂ 4) ∞ F (D₂ ×ˢ univ) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hF.contMDiffOn
  exact hG.comp_contMDiff (contDiff_shrinkMap δ).contMDiff fun p =>
    ⟨mem_closedBall_zero_iff.2 (norm_shrinkMap_lt hδ hδ1 p).le, mem_univ _⟩

/-- The shrunk disc is regular. -/
theorem bijective_mfderiv_shrunkDisc (hF : Manifold.IsNormalThickening f F) (hδ : 0 < δ)
    (hδ1 : δ < 1) (p : ℂ × ℂ) :
    Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (shrunkDisc F δ) p) := by
  have hG : ContMDiffOn 𝓘(ℝ, P₂ × P₂) (𝓡∂ 4) ∞ F (D₂ ×ˢ univ) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hF.contMDiffOn
  have hmem : MapsTo (shrinkMap δ) univ (D₂ ×ˢ univ) := fun q _ =>
    ⟨mem_closedBall_zero_iff.2 (norm_shrinkMap_lt hδ hδ1 q).le, mem_univ _⟩
  rw [← mfderivWithin_univ]
  refine bijective_mfderivWithin_comp hG hmem (mem_univ p) uniqueDiffWithinAt_univ
    ((contDiff_shrinkMap δ).differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt
    (bijective_fderiv_shrinkMap hδ hδ1 p) ?_
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hF.bijective_mfderivWithin _ (mem_closedBall_zero_iff.2 (norm_shrinkMap_lt hδ hδ1 p).le) _

/-- Squeezing the fibres of a normal thickening by a local diffeomorphism of the plane fixing `0`
gives a normal thickening. -/
theorem isNormalThickening_comp_fibre (hF : Manifold.IsNormalThickening f F) {β : P₂ → P₂}
    (hβ : ContDiff ℝ ∞ β) (hb : ∀ v, Bijective (fderiv ℝ β v)) (h0 : β 0 = 0) :
    Manifold.IsNormalThickening f (F ∘ Prod.map id β) := by
  have hG : ContMDiffOn 𝓘(ℝ, P₂ × P₂) (𝓡∂ 4) ∞ F (D₂ ×ˢ univ) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hF.contMDiffOn
  have hm : MapsTo (Prod.map id β) (D₂ ×ˢ (univ : Set P₂)) (D₂ ×ˢ univ) :=
    fun p hp => ⟨hp.1, mem_univ _⟩
  refine ⟨?_, fun x hx v => ?_, fun x hx => ?_, fun x hx v => hF.mem_boundary_iff x hx (β v)⟩
  · have h := hG.comp (contDiff_id.prodMap hβ).contMDiff.contMDiffOn hm
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  · have hd : HasFDerivAt (Prod.map id β)
        ((ContinuousLinearMap.id ℝ P₂).prodMap (fderiv ℝ β v)) (x, v) :=
      (hasFDerivAt_id x).prodMap (p := (x, v)) (hβ.differentiable (by simp) v).hasFDerivAt
    have h := bijective_mfderivWithin_comp hG hm (q := (x, v)) ⟨hx, mem_univ _⟩
      (uniqueDiffOn_disc_prod _ ⟨hx, mem_univ _⟩) hd.hasFDerivWithinAt
      (bijective_id.prodMap (hb v)) (by
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        exact hF.bijective_mfderivWithin x hx (β v))
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  · show F (x, β 0) = f x
    rw [h0]
    exact hF.apply_zero x hx

end DiscEmbedding
