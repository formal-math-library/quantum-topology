/-
The two solid tori on the sides of the torus about the zero-framed unknot.
-/
import Canon.Lemmas.Knot.SphereTubeWinding
import Canon.FloerAnalysis.TurnedUnknot.Diagrams

/-!
# The solid tori about the zero-framed unknot

The torus on which the diagrams of the two ends of the cobordism lie cuts the sphere into the solid
tori `2 ‖z‖ ≤ ‖w‖` and `‖w‖ ≤ 2 ‖z‖`.  The knot `w = 0` and its tube are in the second one, in which
the third circle bounds a disc that meets the knot once.

## Main results

* `FloerAnalysis.TurnedUnknot.image_outEnd_upper`: the first one is common to both ends.
* `FloerAnalysis.TurnedUnknot.closedTube_subset`: the tube is in the second one only.
* `FloerAnalysis.TurnedUnknot.exists_disc`: the disc.
-/

open scoped Manifold ContDiff Real
open Metric Module Set
open HeegaardFloer FloerAnalysis.UnknotTrace Manifold3.SphereCircle
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.CliffordMoves
open FloerAnalysis.StabilisationExample (torusEmbed coe_torusEmbed)
open Knot.SphereTube (zCoord wCoord)

noncomputable section

namespace FloerAnalysis.TurnedUnknot

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold Manifold.fact_finrank_euclideanSpace_succ

/-- The squares of the norms of the coordinates of an image. -/
theorem sq_norm_sphereLinear_narrow (x : S3) : ∃ c : ℝ, 0 < c ∧
    ‖zCoord (Manifold.sphereLinear narrow x).1‖ ^ 2 =
      c * ((x.1 0 ^ 2 + x.1 1 ^ 2) / 4) ∧
    ‖wCoord (Manifold.sphereLinear narrow x).1‖ ^ 2 = c * (x.1 2 ^ 2 + x.1 3 ^ 2) := by
  have hne := norm_pos_iff.2 (Manifold.linear_coe_sphere_ne_zero narrow x)
  refine ⟨(‖narrow x.1‖⁻¹) ^ 2, by positivity, ?_, ?_⟩
  · rw [Manifold.coe_sphereLinear, zCoord_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      zCoord, Complex.sq_norm, Complex.normSq_mk, show narrow x.1 0 = x.1 0 / 2 from rfl,
      show narrow x.1 1 = x.1 1 / 2 from rfl]
    ring
  · rw [Manifold.coe_sphereLinear, wCoord_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      wCoord, Complex.sq_norm, Complex.normSq_mk, show narrow x.1 2 = -(x.1 2) from rfl,
      show narrow x.1 3 = x.1 3 from rfl]
    ring

/-- The first solid torus. -/
theorem image_lowerTorus : Manifold.sphereLinear narrow '' lowerTorus =
    {x : S3 | 2 * ‖zCoord x.1‖ ≤ ‖wCoord x.1‖} := by
  have key : ∀ x : S3, 2 * ‖zCoord (Manifold.sphereLinear narrow x).1‖ ≤
      ‖wCoord (Manifold.sphereLinear narrow x).1‖ ↔ x ∈ lowerTorus := fun x => by
    obtain ⟨c, hc, hz, hw⟩ := sq_norm_sphereLinear_narrow x
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, hz, hw,
      show (2 : ℝ) ^ 2 * (c * ((x.1 0 ^ 2 + x.1 1 ^ 2) / 4)) = c * (x.1 0 ^ 2 + x.1 1 ^ 2) by ring,
      mul_le_mul_iff_right₀ hc]
    rfl
  exact Subset.antisymm (image_subset_iff.2 fun x hx => (key x).2 hx) fun x hx =>
    ⟨(Manifold.sphereLinear narrow).symm x, (key _).1 (by
      rwa [(Manifold.sphereLinear narrow).apply_symm_apply]),
      (Manifold.sphereLinear narrow).apply_symm_apply x⟩

/-- The second solid torus. -/
theorem image_upperTorus : Manifold.sphereLinear narrow '' upperTorus =
    {x : S3 | ‖wCoord x.1‖ ≤ 2 * ‖zCoord x.1‖} := by
  have key : ∀ x : S3, ‖wCoord (Manifold.sphereLinear narrow x).1‖ ≤
      2 * ‖zCoord (Manifold.sphereLinear narrow x).1‖ ↔ x ∈ upperTorus := fun x => by
    obtain ⟨c, hc, hz, hw⟩ := sq_norm_sphereLinear_narrow x
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, hz, hw,
      show (2 : ℝ) ^ 2 * (c * ((x.1 0 ^ 2 + x.1 1 ^ 2) / 4)) = c * (x.1 0 ^ 2 + x.1 1 ^ 2) by ring,
      mul_le_mul_iff_right₀ hc]
    rfl
  exact Subset.antisymm (image_subset_iff.2 fun x hx => (key x).2 hx) fun x hx =>
    ⟨(Manifold.sphereLinear narrow).symm x, (key _).1 (by
      rwa [(Manifold.sphereLinear narrow).apply_symm_apply]),
      (Manifold.sphereLinear narrow).apply_symm_apply x⟩

/-- The point of the cobordism at the outgoing end. -/
abbrev outEnd (y : N3) : Trace := traceBordism.outEnd y

/-- The torus is the same in both ends. -/
theorem outEnd_sideInclusion (p : AngleTorus) :
    outEnd (sideInclusion p) = cyl (sphereInclusion p, 1) := by
  refine (outEnd_eq_cyl ?_ ?_).trans (by rw [surgeryMap_sideInclusion])
  · rw [sideInclusion_apply]
    exact ofCoords_notMem_belt _
  · rw [sideInclusion_apply, topVec_ofCoords, zCoord_pair, norm_div, Circle.norm_coe]
    norm_num

/-- Off the belt the two inequalities agree. -/
theorem surgeryMap_mem_iff {y : N3} :
    2 * ‖zCoord (surgeryMap y).1‖ ≤ ‖wCoord (surgeryMap y).1‖ ↔ ‖zCoord (topVec y)‖ ≤ 1 / 2 := by
  have hp : 0 < ‖topVec y‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (topVec_ne_zero y))
  rw [coe_surgeryMap, zCoord_smul, wCoord_smul, norm_smul, norm_smul, wCoord_topVec,
    Circle.norm_coe, Real.norm_of_nonneg hp.le, mul_left_comm, mul_le_mul_iff_right₀ hp]
  constructor <;> intro h <;> linarith

/-- The first solid torus is the same in both ends. -/
theorem image_outEnd_upper : outEnd '' (ofModel '' upper) =
    (fun x : S3 => cyl (x, 1)) '' (Manifold.sphereLinear narrow '' lowerTorus) := by
  rw [image_ofModel_upper, image_lowerTorus]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, ⟨hy, h⟩, rfl⟩
    exact ⟨surgeryMap y, surgeryMap_mem_iff.2 h, (outEnd_eq_cyl hy (h.trans (by norm_num))).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hw : wCoord x.1 ≠ 0 := fun h => by
      have hs := norm_sq_eq x.1
      have hx' : 2 * ‖zCoord x.1‖ ≤ ‖wCoord x.1‖ := hx
      rw [h, norm_zero] at hx' hs
      rw [norm_eq_of_mem_sphere, show ‖zCoord x.1‖ = 0 by
        linarith [norm_nonneg (zCoord x.1)]] at hs
      norm_num at hs
    obtain ⟨y, hy, rfl⟩ := image_surgeryMap.superset hw
    have h := surgeryMap_mem_iff.1 hx
    exact ⟨y, ⟨hy, h⟩, outEnd_eq_cyl hy (h.trans (by norm_num))⟩

/-- The tube of the knot is in the second solid torus off the first. -/
theorem closedTube_subset : (Knot.SphereTube.tube 0).closedTube ⊆
    Manifold.sphereLinear narrow '' upperTorus \ Manifold.sphereLinear narrow '' lowerTorus := by
  rw [image_lowerTorus, image_upperTorus]
  intro x hx
  obtain ⟨i, ⟨s, ζ⟩, ⟨-, hζ⟩, rfl⟩ := mem_iUnion.1 hx
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have hk : 0 < (√(1 + ‖ζ‖ ^ 2))⁻¹ := by positivity
  have h1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.1 hζ
  have hz : ‖zCoord (Knot.SphereTube.tube 0 0 (s, ζ)).1‖ = (√(1 + ‖ζ‖ ^ 2))⁻¹ := by
    rw [coe_tube_zero, zCoord_smul, zCoord_pair, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg hk.le]
  have hw : ‖wCoord (Knot.SphereTube.tube 0 0 (s, ζ)).1‖ = (√(1 + ‖ζ‖ ^ 2))⁻¹ * ‖ζ‖ := by
    rw [coe_tube_zero, wCoord_smul, wCoord_pair, norm_smul, Real.norm_of_nonneg hk.le]
  constructor
  · show ‖_‖ ≤ 2 * ‖_‖
    rw [hz, hw]
    nlinarith
  · intro (h : 2 * ‖_‖ ≤ ‖_‖)
    rw [hz, hw] at h
    nlinarith

/-- The disc `ζ ↦ (-√(1 - 4 |ζ|² / 5), -2 conj ζ / √5)`. -/
def disc (ζ : closedBall (0 : ℂ) 1) : EuclideanSpace ℝ (Fin 4) :=
  pair (-√(1 - 4 / 5 * ‖(ζ : ℂ)‖ ^ 2) : ℝ) (-(2 / √5 : ℝ) * (starRingEnd ℂ) (ζ : ℂ))

/-- The number under the root is positive on the disc. -/
theorem disc_root_pos (ζ : closedBall (0 : ℂ) 1) : 0 < 1 - 4 / 5 * ‖(ζ : ℂ)‖ ^ 2 := by
  have h1 : ‖(ζ : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 ζ.2
  nlinarith [norm_nonneg (ζ : ℂ)]

/-- The first coordinate of a point of the disc. -/
theorem norm_zCoord_disc (ζ : closedBall (0 : ℂ) 1) :
    ‖zCoord (disc ζ)‖ ^ 2 = 1 - 4 / 5 * ‖(ζ : ℂ)‖ ^ 2 := by
  rw [disc, zCoord_pair, Complex.norm_real, norm_neg, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (disc_root_pos ζ).le]

/-- The second coordinate of a point of the disc. -/
theorem norm_wCoord_disc (ζ : closedBall (0 : ℂ) 1) :
    ‖wCoord (disc ζ)‖ ^ 2 = 4 / 5 * ‖(ζ : ℂ)‖ ^ 2 := by
  rw [disc, wCoord_pair, norm_mul, norm_neg, Complex.norm_real, RCLike.norm_conj, mul_pow,
    Real.norm_of_nonneg (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The disc lies in the sphere. -/
theorem disc_mem (ζ : closedBall (0 : ℂ) 1) :
    disc ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h := norm_sq_eq (disc ζ)
  rw [norm_zCoord_disc, norm_wCoord_disc] at h
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (disc ζ)]

/-- The third circle bounds a disc in the second solid torus that meets the knot in one point. -/
theorem exists_disc : ∃ F : closedBall (0 : ℂ) 1 → S3, Topology.IsEmbedding F ∧
    range F ⊆ Manifold.sphereLinear narrow '' upperTorus ∧
    (∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
      F z = sphereInclusion (upperCircle 0 u)) ∧
    (range F ∩ range (Knot.SphereTube.greatCircle 0)).ncard = 1 := by
  have h5 : 0 < √(5 : ℝ) := by positivity
  refine ⟨fun ζ => ⟨disc ζ, disc_mem ζ⟩, ?_, ?_, fun z u hz => Subtype.ext ?_, ?_⟩
  · refine (Continuous.isClosedEmbedding ?_ fun ζ ζ' h => Subtype.ext ?_).isEmbedding
    · refine Continuous.subtype_mk (contDiff_pair.continuous.comp (Continuous.prodMk ?_ ?_)) _
      · exact Complex.continuous_ofReal.comp (by fun_prop)
      · exact continuous_const.mul (Complex.continuous_conj.comp continuous_subtype_val)
    · have h' := congrArg (fun x : S3 => wCoord x.1) h
      simp only [disc, wCoord_pair] at h'
      exact (starRingEnd ℂ).injective (mul_left_cancel₀ (neg_ne_zero.2
        (Complex.ofReal_ne_zero.2 (by positivity))) h')
  · rw [image_upperTorus]
    rintro _ ⟨ζ, rfl⟩
    have h1 : ‖(ζ : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 ζ.2
    show ‖wCoord (disc ζ)‖ ≤ 2 * ‖zCoord (disc ζ)‖
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, norm_wCoord_disc, norm_zCoord_disc]
    nlinarith [norm_nonneg (ζ : ℂ)]
  · have hv : ‖disc z‖ = 1 := mem_sphere_zero_iff_norm.1 (disc_mem z)
    have hr : √(1 - 4 / 5 * ‖(z : ℂ)‖ ^ 2) = (√5)⁻¹ := by
      rw [hz, Circle.norm_coe, ← Real.sqrt_inv]
      norm_num
    have h2 : 0 < √(2 : ℝ) := by positivity
    have hc : narrow (torusEmbed (upperCircle 0 u)) = (√5 / (2 * √2)) • disc z := by
      rw [narrow_apply, show upperCircle 0 u = AngleTorus.mk (Circle.exp π) u from rfl,
        coe_torusEmbed, disc, hr, hz]
      ext i
      fin_cases i <;> simp [pair, Circle.coe_exp] <;> field_simp
      rw [Real.sq_sqrt (by norm_num)]
    show disc z = (sphereInclusion (upperCircle 0 u) : S3).1
    rw [sphereInclusion, Function.comp_apply, Manifold.coe_sphereLinear, hc, norm_smul, hv, mul_one,
      Real.norm_of_nonneg (by positivity), smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  · rw [ncard_eq_one]
    refine ⟨⟨disc ⟨0, by simp⟩, disc_mem _⟩, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨⟨ζ, rfl⟩, h⟩
      rw [Knot.SphereTube.range_greatCircle] at h
      have h0 : wCoord (disc ζ) = 0 := Complex.ext h.1 h.2
      have h1 := norm_wCoord_disc ζ
      rw [h0, norm_zero] at h1
      have h2 : ζ = ⟨0, by simp⟩ :=
        Subtype.ext (norm_eq_zero.1 (by nlinarith [norm_nonneg (ζ : ℂ)]))
      rw [h2]
      rfl
    · rintro _ rfl
      refine ⟨mem_range_self _, ?_⟩
      rw [Knot.SphereTube.range_greatCircle]
      constructor <;> simp [disc, pair]

end FloerAnalysis.TurnedUnknot

end
