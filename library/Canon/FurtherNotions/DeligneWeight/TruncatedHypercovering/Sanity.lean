/-
Tests for the weight filtration of a truncated hypercovering.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Deligne.Sanity
import Canon.Lemmas.DeligneWeight.PullBack
import Canon.Models.FurtherNotions.DoubleCoverHypercovering
import Canon.FurtherNotions.DeligneWeight.TruncatedHypercovering

/-!
# Tests for the weight filtration of a truncated hypercovering

* The weight filtration of a variety is the intersection of those of all its hypercoverings.
* No class of `H^i` has weight above `2 i`.
* The punctured line has the projective line as a hypercovering, and another one by its double
  cover.  On both, `H¹`, which is not zero, has weight two.
* A class of weight at most `k` on a hypercovering has weight at most `k` on every hypercovering
  that maps to it.
* On a projective variety every hypercovering gives the weight filtration of the variety.  So on all
  of them the projective line has a class of degree and weight two, and the class of the loop of the
  triangle of lines has weight zero.
-/

namespace ComparisonTheorems.DeligneWeight.TruncatedHypercoveringSanity

open AlgebraicTopology Module Module.Grassmannian FurtherNotions FurtherNotions.DeligneWeightSanity
open Topology
open ComplexVariety (Points finitePoint inclusion)

attribute [local instance] Grassmannian.classicalTopology

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {i k : ℕ}

/-- The weight filtration of a variety is the intersection of those of all hypercoverings. -/
theorem weightFiltration_eq_iInf : Grassmannian.weightFiltration M X i k =
    ⨅ H : CompactifiedHypercovering X (i + 1), H.weightFiltration k :=
  rfl

/-- A class of weight at most `k` is one on every hypercovering. -/
theorem weightFiltration_le (H : CompactifiedHypercovering X (i + 1)) :
    Grassmannian.weightFiltration M X i k ≤ H.weightFiltration k :=
  fun _ hc => (Submodule.mem_iInf _).1 hc H

/-- No class of `H^i` has weight above `2 i`. -/
theorem weightFiltration_of_two_mul_le (H : CompactifiedHypercovering X (i + 1)) (h : 2 * i ≤ k) :
    H.weightFiltration k = ⊤ :=
  top_unique ((DeligneWeightSanity.weightFiltration_of_two_mul_le X h).ge.trans
    (weightFiltration_le H))

/-- Every hypercovering of a projective variety gives its weight filtration. -/
theorem weightFiltration_ofPair {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {a b : ℕ} {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {hZ : IsZariskiClosedPair Z}
    (H : CompactifiedHypercovering (ComplexVariety.ofPair hZ) (i + 1)) :
    H.weightFiltration k = Grassmannian.weightFiltration Z hZ i k := by
  refine le_antisymm (fun c hc => ?_) (weightFiltration_le H)
  obtain ⟨a, h, ha⟩ : c ∈ H.weightLE k := hc
  exact (DeligneWeightSanity.mem_weightFiltration_ofPair_iff_pullback_mem H ha).2 h

/-- On every hypercovering of the projective line the classes of `H²`, which is not zero, have
weight two. -/
theorem weightFiltration_projectiveLine (H : CompactifiedHypercovering
    (ComplexVariety.ofPair CompactifiedHypercovering.projectiveLine.isZariskiClosed) 3) :
    H.weightFiltration 1 = ⊥ ∧ H.weightFiltration 2 ≠ ⊥ := by
  rw [weightFiltration_ofPair, weightFiltration_ofPair]
  exact DeligneWeightSanity.weightFiltration_projectiveLine

/-- On every hypercovering of the triangle the class of its loop, which is not zero, has weight
zero. -/
theorem loopClass_mem
    (H : CompactifiedHypercovering (ComplexVariety.ofPair isZariskiClosedPair_triangle) 2) :
    WeightFiltrationSanity.loopClass ∈ H.weightFiltration 0 :=
  weightFiltration_le H DeligneWeightSanity.loopClass_mem

/-- A class of weight at most `k` on a hypercovering has weight at most `k` on every hypercovering
that maps to it. -/
theorem weightFiltration_le_of_hom {E H : CompactifiedHypercovering X (i + 1)}
    (f : FurtherNotions.DeligneWeight.HypercoveringHom E H) :
    H.weightFiltration k ≤ E.weightFiltration k :=
  f.weightLE_le k

/-! ## The punctured line -/

/-- A class of `H^i` of weight less than `2 i` is zero near every point of the level `0`. -/
theorem exists_map_eq_zero (H : CompactifiedHypercovering X (i + 1))
    {c : singularCohomologyB ℚ M ℚ i} (hc : c ∈ H.weightFiltration k) (hk : k < 2 * i)
    (x : (H.levels.obj 0).points) : ∃ N ∈ 𝓝 x, singularCohomologyB.map ℚ ℚ i
      (⟨fun y => y.1.1.2, by fun_prop⟩ : C({y : H.openPart 0 // y.1.1 ∈ N}, M)) c = 0 := by
  obtain ⟨a, ha, rfl⟩ := hc
  obtain ⟨w, ⟨N, hN, hw⟩, _, ⟨v, rfl⟩, hv⟩ := Submodule.mem_sup.1 ha
  refine ⟨N 0 x, hN 0 x, singularCohomologyB.mk_eq_zero_iff.2 ?_⟩
  cases i with
  | zero => omega
  | succ i =>
    let f : C({y : H.openPart 0 // y.1.1 ∈ N 0 x}, H.openPart 0) := ⟨_, continuous_subtype_val⟩
    have h1 : w 0 0 (i + 1) (fun _ => x) + H.coboundary v 0 0 (i + 1) (fun _ => x) =
        singularCochainMap ℚ ℚ (i + 1) H.openPartMap a.1 :=
      (congrFun (congrFun (congrFun (congrFun hv 0) 0) (i + 1)) _).trans (H.pullback_same _ _)
    refine mem_singularCoboundaries_succ_iff.2
      ⟨singularCochainMap ℚ ℚ i f (v 0 0 i fun _ => x), funext fun σ => ?_⟩
    have h2 : w 0 0 (i + 1) (fun _ => x) (singularSimplexMap (i + 1) f σ) = 0 :=
      (mem_truncatedCochains_of_gt_iff (by simp; omega)).1 (hw 0 0 (i + 1) fun _ => x) _
        fun t _ => (SingularSimplex.toMap σ t).2
    have h3 := congrFun h1 (singularSimplexMap (i + 1) f σ)
    rw [H.coboundary_zero_zero, Pi.add_apply, h2, zero_add] at h3
    exact (congrFun (singularCochainMap_singularCoboundary ℚ ℚ i f
      (v 0 0 i fun _ => x)) σ).symm.trans h3

/-- The projective line is a hypercovering of the punctured line.  On it `H¹`, which is not zero,
has weight two. -/
theorem weightFiltration_puncturedLine :
    (CompactifiedHypercovering.puncturedLine 2).weightFiltration (i := 1) 1 = ⊥ ∧
      (CompactifiedHypercovering.puncturedLine 2).weightFiltration (i := 1) 2 = ⊤ ∧
        ∃ c : singularCohomologyB ℚ {z : ℂ // z ≠ 0} ℚ 1, c ≠ 0 := by
  refine ⟨eq_bot_iff.2 fun c hc => ?_, weightFiltration_of_two_mul_le _ le_rfl, exists_ne_zero⟩
  -- a small circle around the puncture lies in a neighbourhood of the end `0`
  obtain ⟨N, hN, hc⟩ := exists_map_eq_zero _ hc one_lt_two (finitePoint 0)
  have := ComplexVariety.continuous_finitePoint.continuousAt.preimage_mem_nhds hN
  obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 this
  have hmem (w : Circle) : finitePoint (smallCircle hε w) ∈ N :=
    h (mem_closedBall_zero_iff.2 (by simp [smallCircle, abs_of_pos hε, Circle.norm_coe]))
  let s : C(Circle, {y : (CompactifiedHypercovering.puncturedLine 2).openPart 0 // y.1.1 ∈ N}) :=
    ⟨fun w => ⟨⟨(inclusion (smallCircle hε w), smallCircle hε w),
      ComplexVariety.collapse_inclusion _⟩, hmem w⟩, Continuous.subtype_mk (Continuous.subtype_mk
        ((ComplexVariety.isOpenEmbedding_inclusion.continuous.prodMk continuous_id).comp
          (smallCircle hε).continuous) _) _⟩
  refine (Submodule.mem_bot ℚ).2 (map_smallCircle_injective hε ?_)
  rw [map_zero, ← map_zero (singularCohomologyB.map ℚ ℚ 1 s), ← hc, ← LinearMap.comp_apply,
    ← singularCohomologyB.map_comp]
  rfl

/-- **The double cover `z ↦ z²`** gives another hypercovering of the punctured line, with the same
weights. -/
theorem exists_weightFiltration_doubleCover :
    ∃ (H : CompactifiedHypercovering ComplexVariety.puncturedLine 2)
      (f : (H.levels.obj 0).points → Points 2), Function.Bijective f ∧
        (∀ x (w : {z : ℂ // z ≠ 0}), H.toBase 0 x = w ↔ ∃ z, z ^ 2 = w.1 ∧ f x = finitePoint z) ∧
          H.weightFiltration (i := 1) 1 = ⊥ ∧ H.weightFiltration (i := 1) 2 = ⊤ := by
  obtain ⟨S, f, hf, hbij, hH⟩ := exists_doubleCover
  let H := S.truncate 2
  refine ⟨H, f, hbij, hH, eq_bot_iff.2 fun c hc => ?_, weightFiltration_of_two_mul_le _ le_rfl⟩
  have := t2Space_pairs (Points 2)
  have := (H.levels.obj 0).isZariskiClosed.compactSpace
  let e : (H.levels.obj 0).points ≃ₜ Points 2 :=
    (FurtherTheory.continuous_of_isRegularPairMap hf).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective f hbij)
  obtain ⟨N, hN, hc⟩ := exists_map_eq_zero _ hc one_lt_two (e.symm (finitePoint 0))
  have := (e.symm.continuous.comp ComplexVariety.continuous_finitePoint).continuousAt
    |>.preimage_mem_nhds hN
  obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 this
  have hmem (w : Circle) : e.symm (finitePoint (smallCircle hε w)) ∈ N :=
    h (mem_closedBall_zero_iff.2 (by simp [smallCircle, abs_of_pos hε, Circle.norm_coe]))
  -- a small circle that goes round twice
  let q : C(Circle, {z : ℂ // z ≠ 0}) := (smallCircle (pow_pos hε 2)).comp (Circle.zpowMap 2)
  have hq (w : Circle) : (smallCircle hε w : ℂ) ^ 2 = q w := by
    simp [q, smallCircle, Circle.zpowMap, mul_pow]
  let s : C(Circle, {y : H.openPart 0 // y.1.1 ∈ N}) :=
    ⟨fun w => ⟨⟨(e.symm (finitePoint (smallCircle hε w)), q w),
      (hH _ _).2 ⟨_, hq w, e.apply_symm_apply _⟩⟩, hmem w⟩, Continuous.subtype_mk
        (Continuous.subtype_mk (((e.symm.continuous.comp
          ComplexVariety.continuous_finitePoint).comp
            (continuous_subtype_val.comp (smallCircle hε).continuous)).prodMk q.continuous) _) _⟩
  have h1 : singularCohomologyB.map ℚ ℚ 1 q c = 0 := by
    rw [← map_zero (singularCohomologyB.map ℚ ℚ 1 s), ← hc, ← LinearMap.comp_apply,
      ← singularCohomologyB.map_comp]
    rfl
  have h2 := singularCohomologyOneCircle_map_zpow ℚ ℚ 2
    (singularCohomologyB.map ℚ ℚ 1 (smallCircle (pow_pos hε 2)) c)
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h1, map_zero] at h2
  refine (Submodule.mem_bot ℚ).2 (map_smallCircle_injective (pow_pos hε 2) ?_)
  rw [map_zero]
  exact (LinearEquiv.map_eq_zero_iff _).1 ((smul_eq_zero.1 h2.symm).resolve_left two_ne_zero)

end ComparisonTheorems.DeligneWeight.TruncatedHypercoveringSanity
