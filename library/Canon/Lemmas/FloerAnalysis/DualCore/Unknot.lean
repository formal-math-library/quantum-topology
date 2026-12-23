/-
The unknot as a dual core in the diagram of the sphere.
-/
import Canon.FloerAnalysis.TurnedUnknot.Bodies
import Canon.Lemmas.Manifold3.HeegaardEmbedding

/-!
# The unknot as a dual core

The second solid torus of the sphere, `‖w‖ ≤ 2 ‖z‖`, is parametrised by a circle and a disc, with
the great circle `w = 0` as its core.  The disc at an angle is bounded by the third circle of the
zero-framed unknot; the annulus between the great circle and the first circle meets it in a radius.

## Main definition

* `FloerAnalysis.DualCore.solid`: the parametrised solid torus.

## Main result

* `FloerAnalysis.DualCore.exists_unknot`: the disc and the annulus.
-/

open scoped Manifold ContDiff Real
open Metric Module Set
open HeegaardFloer FloerAnalysis.UnknotTrace Manifold3.SphereCircle
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.CliffordMoves
open FloerAnalysis.StabilisationExample (torusEmbed coe_torusEmbed)
open FloerAnalysis.TurnedUnknot
open Knot.SphereTube (zCoord wCoord)

noncomputable section

namespace FloerAnalysis.DualCore

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold Manifold.fact_finrank_euclideanSpace_succ

/-- The point of the sphere over `x` and `ζ` in the solid torus about the great circle. -/
def solidVec (x : Circle) (ζ : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  pair (√(1 - 4 / 5 * ‖ζ‖ ^ 2) * (x : ℂ)) (-(2 / √5 : ℝ) * (starRingEnd ℂ) ζ)

/-- The norms of the coordinates. -/
theorem sq_norm_solidVec (x : Circle) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ‖zCoord (solidVec x ζ)‖ ^ 2 = 1 - 4 / 5 * ‖ζ‖ ^ 2 ∧
      ‖wCoord (solidVec x ζ)‖ ^ 2 = 4 / 5 * ‖ζ‖ ^ 2 := by
  have h : 0 ≤ 1 - 4 / 5 * ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  constructor
  · rw [solidVec, zCoord_pair, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h]
  · rw [solidVec, wCoord_pair, norm_mul, norm_neg, Complex.norm_real, RCLike.norm_conj, mul_pow,
      Real.norm_of_nonneg (by positivity), div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

/-- The solid torus about the great circle, with the coordinates of the torus on its boundary. -/
def solid (p : Circle × closedBall (0 : ℂ) 1) : S3 := ⟨solidVec p.1 p.2, by
  obtain ⟨hz, hw⟩ := sq_norm_solidVec p.1 (mem_closedBall_zero_iff.1 p.2.2)
  have h := norm_sq_eq (solidVec p.1 p.2)
  rw [hz, hw] at h
  rw [mem_sphere_zero_iff_norm]
  nlinarith [norm_nonneg (solidVec p.1 p.2)]⟩

/-- The solid torus is embedded. -/
theorem isEmbedding_solid : Topology.IsEmbedding solid := by
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · refine Continuous.subtype_mk (contDiff_pair.continuous.comp (Continuous.prodMk ?_ ?_)) _
    · exact (Complex.continuous_ofReal.comp (by fun_prop)).mul (by fun_prop)
    · exact continuous_const.mul (Complex.continuous_conj.comp (by fun_prop))
  · rintro ⟨x, ζ⟩ ⟨x', ζ'⟩ h
    have h5 : (-(2 / √5 : ℝ) : ℂ) ≠ 0 :=
      neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (by positivity))
    have hw := congrArg (fun x : S3 => wCoord x.1) h
    simp only [solid, solidVec, wCoord_pair] at hw
    obtain rfl : ζ = ζ' := Subtype.ext ((starRingEnd ℂ).injective (mul_left_cancel₀ h5 hw))
    have hz := congrArg (fun x : S3 => zCoord x.1) h
    simp only [solid, solidVec, zCoord_pair] at hz
    have h1 : 0 < 1 - 4 / 5 * ‖(ζ : ℂ)‖ ^ 2 := by
      nlinarith [norm_nonneg (ζ : ℂ), mem_closedBall_zero_iff.1 ζ.2]
    rw [Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h1).ne') hz)]

/-- The solid torus lies in the upper body of the diagram of the sphere. -/
theorem range_solid_subset : range solid ⊆ Manifold.sphereLinear narrow '' upperTorus := by
  rw [image_upperTorus]
  rintro _ ⟨⟨x, ζ⟩, rfl⟩
  have h1 := mem_closedBall_zero_iff.1 ζ.2
  obtain ⟨hz, hw⟩ := sq_norm_solidVec x h1
  show ‖wCoord (solidVec x ζ)‖ ≤ 2 * ‖zCoord (solidVec x ζ)‖
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, hz, hw]
  nlinarith [norm_nonneg (ζ : ℂ)]

/-- The boundary of the solid torus. -/
theorem solid_coe (x : Circle) {ζ : closedBall (0 : ℂ) 1} {u : Circle} (h : (ζ : ℂ) = u) :
    solid (x, ζ) = sphereInclusion (AngleTorus.mk x u) := by
  have h5 : 0 < √(5 : ℝ) := by positivity
  have h2 : 0 < √(2 : ℝ) := by positivity
  have hv : ‖solidVec x ζ‖ = 1 := mem_sphere_zero_iff_norm.1 (solid (x, ζ)).2
  have hr : √(1 - 4 / 5 * ‖(ζ : ℂ)‖ ^ 2) = (√5)⁻¹ := by
    rw [h, Circle.norm_coe, ← Real.sqrt_inv]
    norm_num
  have hc : narrow (torusEmbed (AngleTorus.mk x u)) = (√5 / (2 * √2)) • solidVec x ζ := by
    rw [narrow_apply, coe_torusEmbed, solidVec, hr, h]
    ext i
    fin_cases i <;> simp [pair] <;> field_simp
    all_goals rw [Real.sq_sqrt (by norm_num)]
  refine Subtype.ext ?_
  show solidVec x ζ = (sphereInclusion (AngleTorus.mk x u) : S3).1
  rw [sphereInclusion, Function.comp_apply, Manifold.coe_sphereLinear, hc, norm_smul, hv, mul_one,
    Real.norm_of_nonneg (by positivity), smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- The core of the solid torus is the great circle. -/
theorem range_solid_zero : (range fun x => solid (x, ⟨0, by simp⟩)) =
    range (Knot.SphereTube.greatCircle 0) := by
  rw [Knot.SphereTube.range_greatCircle]
  refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun y hy => ?_
  · constructor <;> simp [solid, solidVec, pair]
  · have hw : wCoord y.1 = 0 := Complex.ext hy.1 hy.2
    have h := norm_sq_eq y.1
    rw [hw, norm_zero, norm_eq_of_mem_sphere] at h
    refine ⟨⟨zCoord y.1, mem_sphere_zero_iff_norm.2 (by nlinarith [norm_nonneg (zCoord y.1)])⟩,
      Subtype.ext ?_⟩
    ext i
    fin_cases i <;> simp [solid, solidVec, pair, zCoord, hy.1, hy.2]

/-- **The great circle is the dual core** in the diagram of the sphere: the disc of the upper circle
and the annulus to the lower circle. -/
theorem exists_unknot :
    ∃ (F : Fin (1 + 1 - 1) → closedBall (0 : ℂ) 1 → S3) (A : unitInterval × Circle → S3),
      (∀ i, Topology.IsEmbedding (F i) ∧ range (F i) ⊆ Manifold.sphereLinear narrow '' upperTorus ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
          F i z = (sphereInclusion ∘ upperCircle i) u) ∧
      Topology.IsEmbedding A ∧ range A ⊆ Manifold.sphereLinear narrow '' upperTorus ∧
      (range fun u => A (0, u)) = range (Knot.SphereTube.greatCircle 0) ∧
      (range fun u => A (1, u)) ⊆ frontier (Manifold.sphereLinear narrow '' upperTorus) ∧
      ∃ i₀ v, (∀ i, i ≠ i₀ → Disjoint (range (F i)) (range A)) ∧
        range (F i₀) ∩ range A = (range fun r => A (r, v)) ∧
        ∃ c, Manifold3.IsCrossingChart (frontier (Manifold.sphereLinear narrow '' upperTorus))
          (range (sphereInclusion ∘ upperCircle i₀)) (range fun u => A (1, u)) (A (1, v)) c := by
  let y : C(Circle, Circle) := ⟨fun x => Circle.exp (fingerHeight 1 x), by
    unfold fingerHeight
    fun_prop⟩
  let q : unitInterval × Circle → Circle × closedBall (0 : ℂ) 1 := fun p =>
    (p.2, ⟨(p.1 : ℝ) * (y p.2 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg p.1.2.1]
      exact p.1.2.2⟩)
  have hq : Topology.IsEmbedding q := by
    refine (Continuous.isClosedEmbedding (by fun_prop) ?_).isEmbedding
    rintro ⟨r, x⟩ ⟨s, x'⟩ h
    obtain rfl : x = x' := congrArg Prod.fst h
    have h' := congrArg (fun p : Circle × closedBall (0 : ℂ) 1 => (p.2 : ℂ)) h
    exact Prod.ext (Subtype.ext (Complex.ofReal_injective
      (mul_right_cancel₀ (Circle.coe_ne_zero _) h'))) rfl
  have hA1 : (fun x => solid (q (1, x))) = sphereInclusion ∘ finger' 0 :=
    funext fun x => solid_coe x (u := y x) (by simp)
  have hd := isDiagram_sphere.exchange
  have hfr : frontier (Manifold.sphereLinear narrow '' upperTorus) =
      Manifold.sphereLinear narrow '' upperTorus ∩ Manifold.sphereLinear narrow '' lowerTorus := by
    have h := hd.isPointed.isHeegaardSplitting
    have hi := Manifold3.IsHeegaardSplitting.interior_range_of_isEmbedding
      h.isEmbedding_sndEmbedding h.range_union_range h.sndEmbedding_mem_range_iff
    rw [h.range_fstEmbedding, h.range_sndEmbedding] at hi
    rw [h.isClosed_fst.frontier_eq, hi, sdiff_compl]
  refine ⟨fun _ ζ => solid (Circle.exp π, ζ), fun p => solid (q p), fun i => ⟨?_, ?_, ?_⟩,
    isEmbedding_solid.comp hq, ?_, ?_, ?_, 0, Circle.exp π,
    fun i hi => absurd (Subsingleton.elim (α := Fin 1) i 0) hi, ?_, ?_⟩
  · exact isEmbedding_solid.comp (isEmbedding_prodMkRight _)
  · exact (range_comp_subset_range _ solid).trans range_solid_subset
  · exact fun z u h => solid_coe _ h
  · exact (range_comp_subset_range _ solid).trans range_solid_subset
  · rw [← range_solid_zero]
    exact congrArg range (funext fun x => by simp [q])
  · rw [hA1, hfr]
    exact hd.isPointed.upper_subset 0
  · refine Subset.antisymm ?_ (range_subset_iff.2 fun r => ⟨⟨_, rfl⟩, _, rfl⟩)
    rintro _ ⟨⟨ζ, rfl⟩, ⟨r, x⟩, h⟩
    obtain rfl : x = Circle.exp π := congrArg Prod.fst (isEmbedding_solid.injective h)
    exact ⟨r, h⟩
  · have hc : ∀ γ : Fin (1 + 1 - 1) → Circle → S3, Manifold3.circleSet γ = range (γ 0) := fun γ =>
      iUnion_eq_const fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]
    have hp : solid (q (1, Circle.exp π)) = (sphereInclusion ∘ upperCircle 0) (y (Circle.exp π)) :=
      solid_coe _ (by simp)
    have h := hd.isPointed.transverse (solid (q (1, Circle.exp π)))
    rw [hc, hc, ← hfr, ← hA1] at h
    exact h ⟨⟨_, hp.symm⟩, _, rfl⟩

end FloerAnalysis.DualCore

end
