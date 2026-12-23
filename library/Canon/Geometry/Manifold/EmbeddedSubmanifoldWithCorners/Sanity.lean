import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Canon.Lemmas.ComplementaryLemmas.SquareInterval
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tests for `Manifold.IsEmbeddedSubmanifold`

A manifold with corners is a submanifold of itself, a submanifold of a submanifold is one, the
model space (a half-space or a quadrant) is a submanifold of its vector space, and a closed
interval is a submanifold with boundary of the line. Some maps fail one requirement each: the cube
map of the line, the square map of the interval `[0, 1]` and the complex square map of a quadrant
have a vanishing differential at `0`, the last two only at the end point and at the corner, the
graph of `t ↦ t * |t|` is not smooth, and the injective map `n ↦ 1 / n` from the discrete manifold
`ℕ` is not a homeomorphism onto its image.

Mathlib's smooth embeddings, which are linear inclusions in suitable charts, are submanifolds;
without boundary and in finite dimension they are exactly the submanifolds.
-/

namespace Manifold.IsEmbeddedSubmanifold.Sanity

open scoped Manifold ContDiff
open Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]
  [IsManifold J ∞ Y]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} {Z : Type*} [TopologicalSpace Z] [ChartedSpace H'' Z]
  [IsManifold K ∞ Z]

/-- A manifold with corners is a submanifold of itself. -/
theorem id : IsEmbeddedSubmanifold I I (_root_.id : X → X) :=
  { isEmbedding := Topology.IsEmbedding.id
    contMDiff := contMDiff_id
    injective_mfderiv := fun x => by
      rw [mfderiv_id]
      exact Function.injective_id }

/-- A submanifold of a submanifold is a submanifold. -/
theorem comp {i : Y → X} {j : Z → Y} (hi : IsEmbeddedSubmanifold J I i)
    (hj : IsEmbeddedSubmanifold K J j) : IsEmbeddedSubmanifold K I (i ∘ j) :=
  { isEmbedding := hi.isEmbedding.comp hj.isEmbedding
    contMDiff := hi.contMDiff.comp hj.contMDiff
    injective_mfderiv := fun z => by
      rw [mfderiv_comp z ((hi.contMDiff (j z)).mdifferentiableAt (by simp))
        ((hj.contMDiff z).mdifferentiableAt (by simp))]
      exact (hi.injective_mfderiv (j z)).comp (hj.injective_mfderiv z) }

/-- The model with corners itself: the model space `H`, for instance a Euclidean quadrant, is
a submanifold of the vector space `E`. -/
theorem model : IsEmbeddedSubmanifold I 𝓘(ℝ, E) (I : H → E) :=
  { isEmbedding := I.isClosedEmbedding.isEmbedding
    contMDiff := I.contMDiff
    injective_mfderiv := fun x => by
      rw [I.hasMFDerivAt.mfderiv]
      exact Function.injective_id }

end General

section Examples

/-- The quadrant of the points of Euclidean space with nonnegative coordinates, a manifold with
corners, is a submanifold of Euclidean space under its inclusion. -/
theorem euclideanQuadrant (n : ℕ) :
    IsEmbeddedSubmanifold (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (modelWithCornersEuclideanQuadrant n) ∧
      ∀ x : EuclideanQuadrant n, modelWithCornersEuclideanQuadrant n x = x.val :=
  ⟨model, fun _ => rfl⟩


/-- A closed interval is a submanifold, with boundary, of the real line. -/
theorem subtypeVal_Icc {x y : ℝ} [Fact (x < y)] :
    IsEmbeddedSubmanifold (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc x y → ℝ) :=
  { isEmbedding := Topology.IsEmbedding.subtypeVal
    contMDiff := contMDiff_subtypeVal_Icc
    injective_mfderiv := fun z => by
      let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
        mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc x y → ℝ) z
      obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 1), L u = 1 :=
        ⟨(1 : TangentSpace (𝓡∂ 1) z), mfderiv_subtypeVal_Icc_one z⟩
      have hs : Function.Surjective L := fun r => ⟨r • u, by rw [map_smul, hu, smul_eq_mul,
        mul_one]⟩
      have hL : Function.Injective L :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [finrank_euclideanSpace, Fintype.card_fin, Module.finrank_self])
          (f := L.toLinearMap)).2 hs
      exact hL }

/-- The cube map of the real line is a homeomorphism and is smooth, but its differential at `0`
vanishes: the line with this map is not a submanifold of the line. -/
theorem not_pow_three :
    ¬ IsEmbeddedSubmanifold 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t ^ 3) := by
  intro h
  have h0 := h.injective_mfderiv 0
  rw [mfderiv_eq_fderiv] at h0
  have hd : fderiv ℝ (fun t : ℝ => t ^ 3) 0 = 0 := by
    ext
    simp
  rw [hd] at h0
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (h0 (show (0 : ℝ →L[ℝ] ℝ) 1 = (0 : ℝ →L[ℝ] ℝ) 0 by simp))

/-- The square map of the complex plane, restricted to the closed quadrant of the numbers with
nonnegative real and imaginary part, is smooth and a homeomorphism onto its image, and its
differential is injective except at the corner: it is not a submanifold. -/
theorem not_sq_euclideanQuadrant :
    ¬ IsEmbeddedSubmanifold (modelWithCornersEuclideanQuadrant 2) 𝓘(ℝ, ℝ × ℝ)
      (fun z : EuclideanQuadrant 2 => (z.val 0 ^ 2 - z.val 1 ^ 2, 2 * z.val 0 * z.val 1)) := by
  intro h
  have hp (i : Fin 2) := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    (x := 0)
  have h0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) =>
      (v 0 ^ 2 - v 1 ^ 2, 2 * v 0 * v 1)) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) 0 :=
    ((((hp 0).pow 2).sub ((hp 1).pow 2)).prodMk (((hp 0).const_mul 2).mul (hp 1))).congr_fderiv
      (by ext <;> simp)
  have hg := (h0.hasMFDerivAt.comp (0 : EuclideanQuadrant 2)
    (modelWithCornersEuclideanQuadrant 2).hasMFDerivAt).mfderiv
  have h1 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = 0 := (hg ▸ h.injective_mfderiv 0) rfl
  exact one_ne_zero ((PiLp.single_eq_zero_iff 2 (0 : Fin 2)).1 h1)

/-- Nor is the square map of the interval `[0, 1]` a submanifold of the line: its differential
vanishes at the boundary point `0`. -/
theorem not_sq_Icc :
    ¬ IsEmbeddedSubmanifold (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ) ^ 2) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 1))
  exact hv ((ComplementaryLemmas.mfderiv_sq_Icc_zero ▸ h.injective_mfderiv 0) rfl)

end Examples

section Kink

/-- The function `s ↦ s * |s|` is differentiable, with derivative `2 * |t|` at `t`. -/
theorem hasDerivAt_mul_abs (t : ℝ) : HasDerivAt (fun s : ℝ => s * |s|) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h1 : (fun s : ℝ => s * |s|) =ᶠ[nhds t] fun s => s * -s := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [abs_of_neg hs]
    have h2 : HasDerivAt (fun s : ℝ => s * -s) (2 * |t|) t :=
      ((hasDerivAt_id' t).mul (hasDerivAt_neg' t)).congr_deriv (by rw [abs_of_neg ht]; ring)
    exact h2.congr_of_eventuallyEq h1
  · rw [hasDerivAt_iff_tendsto_slope]
    have h1 : Filter.Tendsto (fun s : ℝ => |s|) (nhdsWithin 0 {0}ᶜ) (nhds (2 * |(0 : ℝ)|)) := by
      have h2 := continuous_abs.tendsto (0 : ℝ)
      rw [abs_zero] at h2
      rw [abs_zero, mul_zero]
      exact h2.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    rw [slope_def_field]
    field_simp
    simp
  · have h1 : (fun s : ℝ => s * |s|) =ᶠ[nhds t] fun s => s * s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [abs_of_pos hs]
    have h2 : HasDerivAt (fun s : ℝ => s * s) (2 * |t|) t :=
      ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).congr_deriv (by rw [abs_of_pos ht]; ring)
    exact h2.congr_of_eventuallyEq h1

/-- The function `s ↦ s * |s|` is not twice continuously differentiable: its derivative
`2 * |t|` is not differentiable at `0`. -/
theorem not_contDiff_two_mul_abs : ¬ ContDiff ℝ 2 (fun s : ℝ => s * |s|) := by
  intro h
  have h2 : ContDiff ℝ (1 + 1) (fun s : ℝ => s * |s|) := by
    rwa [one_add_one_eq_two]
  rw [contDiff_succ_iff_deriv] at h2
  obtain ⟨-, -, hd⟩ := h2
  have hderiv : deriv (fun s : ℝ => s * |s|) = fun t => 2 * |t| :=
    funext fun t => (hasDerivAt_mul_abs t).deriv
  rw [hderiv] at hd
  have h3 : DifferentiableAt ℝ (fun t : ℝ => 2 * |t|) 0 :=
    (hd.differentiable one_ne_zero).differentiableAt
  have h4 : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
    have h5 := h3.const_mul (1 / 2 : ℝ)
    have h6 : (fun t : ℝ => 1 / 2 * (2 * |t|)) = fun t => |t| := by
      funext t
      ring
    rwa [h6] at h5
  exact not_differentiableAt_abs_zero h4

/-- The graph of `t ↦ t * |t|` is the image of a topological embedding of the line in the plane
whose differential is injective at every point, but which is not smooth: it is not a submanifold
of the plane. -/
theorem not_graph_mul_abs :
    ¬ IsEmbeddedSubmanifold 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => (t, t * |t|)) := by
  intro h
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => (t, t * |t|)) := contMDiff_iff_contDiff.1 h.contMDiff
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => t * |t|) := contDiff_snd.comp h1
  exact not_contDiff_two_mul_abs (h2.of_le (WithTop.coe_le_coe.2 le_top))

end Kink

section Discrete

attribute [local instance] ChartedSpace.ofDiscreteTopology IsManifold.of_discreteTopology

/-- The map `n ↦ 1 / n` from the natural numbers, a discrete manifold of dimension `0`, to the
line (with `0 ↦ 0`) is injective and smooth with injective differential, but it is not a
homeomorphism onto its image, in which `0` is not isolated: it is not a submanifold. -/
theorem not_natCast_inv :
    ¬ IsEmbeddedSubmanifold 𝓘(ℝ, Fin 0 → ℝ) 𝓘(ℝ, ℝ) (fun n : ℕ => (n : ℝ)⁻¹) := by
  intro h
  obtain ⟨U, hU, hpre⟩ := h.isEmbedding.isInducing.isOpen_iff.1 (isOpen_discrete ({0} : Set ℕ))
  have h0 : (0 : ℝ) ∈ U := by
    have h1 : (0 : ℕ) ∈ (fun n : ℕ => (n : ℝ)⁻¹) ⁻¹' U := by
      rw [hpre]
      rfl
    simpa using h1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 h0
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have h2 : n + 1 ∈ (fun n : ℕ => (n : ℝ)⁻¹) ⁻¹' U := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simpa [one_div] using hn
  rw [hpre] at h2
  exact Nat.succ_ne_zero n h2

end Discrete

section SmoothEmbedding

/-! ### Mathlib's smooth embeddings -/

/-- Link with Mathlib: a smooth embedding, a topological embedding that is a linear inclusion in
suitable charts, makes its source a submanifold, with corners or not. -/
theorem of_isSmoothEmbedding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y] {i : Y → X}
    (hi : IsSmoothEmbedding J I ∞ i) : IsEmbeddedSubmanifold J I i :=
  ⟨hi.isEmbedding, hi.contMDiff, fun y =>
    (hi.isImmersion.isImmersionAt y).mfderiv_injective (by simp)⟩

/-- Link with Mathlib: between manifolds of finite dimension without boundary the submanifolds are
exactly the smooth embeddings. -/
theorem iff_isSmoothEmbedding {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [TopologicalSpace Y] [ChartedSpace E' Y] [IsManifold 𝓘(ℝ, E') ∞ Y] (i : Y → X) :
    IsEmbeddedSubmanifold 𝓘(ℝ, E') 𝓘(ℝ, E) i ↔ IsSmoothEmbedding 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ i :=
  ⟨fun h => ⟨isImmersion_of_injective_mfderiv (by simp) h.contMDiff h.injective_mfderiv,
    h.isEmbedding⟩, of_isSmoothEmbedding⟩

end SmoothEmbedding

end Manifold.IsEmbeddedSubmanifold.Sanity
