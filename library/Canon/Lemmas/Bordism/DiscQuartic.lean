/-
A function on the standard disc with one critical point, which is degenerate.
-/
import Canon.Lemmas.Bordism.DiscHeight
import Canon.Lemmas.Analysis.SecondDerivative

/-!
# A degenerate critical point on the disc

On a bordism `W` from the empty manifold to the circle with the standard disc model `ι`, the
function `x ↦ (1 + ‖ι x‖⁴) / 2` is smooth, takes the value `1` exactly on the boundary circle
and never the value `0`, and its only critical point is the centre, an interior point.  It has
every property of the radial height function `x ↦ (1 + ‖ι x‖²) / 2` but one: its Hessian at the
centre vanishes, so that the critical point is degenerate.

## Main results

* `SecondDerivative.fderiv_half_norm_pow_four`,
  `SecondDerivative.fderiv_fderiv_half_norm_pow_four_zero`: the first derivative of
  `z ↦ (c + ‖z‖⁴) / 2`, and its second derivative at the origin, which is zero.
* `BordismB.isCriticalPoint_half_norm_pow_four_iff`: the only critical point is the centre.
* `BordismB.chartHessian_half_norm_pow_four`: the Hessian at the centre is zero.
* `BordismB.not_isNondegenerateCriticalPoint_half_norm_pow_four`: no point of the disc is a
  non-degenerate critical point.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace SecondDerivative

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The function `z ↦ (c + ‖z‖⁴) / 2` on a real inner product space is smooth. -/
theorem contDiff_half_norm_pow_four (c : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : G => (c + ‖z‖ ^ 4) / 2) := by
  have h : (fun z : G => (c + ‖z‖ ^ 4) / 2) = fun z : G => (c + (‖z‖ ^ 2) ^ 2) / 2 := by
    funext z
    ring
  rw [h]
  exact (contDiff_const.add ((contDiff_norm_sq ℝ).pow 2)).div_const 2

/-- The derivative of `z ↦ (c + ‖z‖⁴) / 2` at `z` is `2 ‖z‖²` times the inner product with
`z`. -/
theorem hasFDerivAt_half_norm_pow_four (c : ℝ) (z : G) :
    HasFDerivAt (fun z : G => (c + ‖z‖ ^ 4) / 2) ((2 * ‖z‖ ^ 2) • innerSL ℝ z) z := by
  have h1 : HasFDerivAt (fun z : G => ‖z‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h2 := h1.pow 2
  have h3 := (h2.const_add c).const_mul (2 : ℝ)⁻¹
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
  · show (c + ‖y‖ ^ 4) / 2 = 2⁻¹ * (c + (‖y‖ ^ 2) ^ 2)
    ring
  · ext w
    simp
    ring

/-- The derivative of `z ↦ (c + ‖z‖⁴) / 2`. -/
theorem fderiv_half_norm_pow_four (c : ℝ) :
    fderiv ℝ (fun z : G => (c + ‖z‖ ^ 4) / 2) = fun z => (2 * ‖z‖ ^ 2) • innerSL ℝ z :=
  funext fun z => (hasFDerivAt_half_norm_pow_four c z).fderiv

/-- The derivative of `z ↦ (c + ‖z‖⁴) / 2` vanishes only at the origin. -/
theorem fderiv_half_norm_pow_four_eq_zero_iff (c : ℝ) (z : G) :
    fderiv ℝ (fun z : G => (c + ‖z‖ ^ 4) / 2) z = 0 ↔ z = 0 := by
  rw [fderiv_half_norm_pow_four]
  constructor
  · intro h0
    have h1 : 2 * ‖z‖ ^ 2 * ‖z‖ ^ 2 = 0 := by
      simpa [real_inner_self_eq_norm_sq] using DFunLike.congr_fun h0 z
    have h2 : ‖z‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖z‖ ^ 2)]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  · intro h0
    rw [h0]
    simp

/-- The second derivative of `z ↦ (c + ‖z‖⁴) / 2` at the origin is zero. -/
theorem fderiv_fderiv_half_norm_pow_four_zero (c : ℝ) :
    fderiv ℝ (fderiv ℝ (fun z : G => (c + ‖z‖ ^ 4) / 2)) 0 = 0 := by
  rw [fderiv_half_norm_pow_four]
  have h1 : HasFDerivAt (fun z : G => 2 * ‖z‖ ^ 2) ((2 : ℝ) • (2 • innerSL ℝ (0 : G))) 0 :=
    ((hasStrictFDerivAt_norm_sq (0 : G)).hasFDerivAt).const_mul 2
  have h2 : HasFDerivAt (fun z : G => innerSL ℝ z) (innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ) 0 :=
    (innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).hasFDerivAt
  have h3 := h1.smul h2
  have h5 : (fun z : G => (2 * ‖z‖ ^ 2) • innerSL ℝ z) =
      ((fun z : G => 2 * ‖z‖ ^ 2) • fun z : G => innerSL ℝ z) := rfl
  rw [h5, h3.fderiv]
  simp

end SecondDerivative

namespace BordismB

variable {W : BordismB (ClosedOrientedManifold.empty 1) circle} {ι : W.carrier → ℂ}

/-- The function `x ↦ (1 + ‖ι x‖⁴) / 2` of the standard disc is smooth. -/
theorem contMDiff_half_norm_pow_four (h : IsStandardDisc W ι) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => (1 + ‖ι x‖ ^ 4) / 2) :=
  (SecondDerivative.contDiff_half_norm_pow_four 1).contMDiff.comp h.1.2.1

/-- The only critical point of `x ↦ (1 + ‖ι x‖⁴) / 2` on the standard disc is the centre. -/
theorem isCriticalPoint_half_norm_pow_four_iff (h : IsStandardDisc W ι) (x : W.carrier) :
    Manifold.IsCriticalPoint (𝓡∂ 2) (fun x => (1 + ‖ι x‖ ^ 4) / 2) x ↔ ι x = 0 := by
  have hι : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ι x := h.1.2.1.mdifferentiableAt (by simp)
  have key := Manifold.isCriticalPoint_comp_iff (I := 𝓡∂ 2)
    (g := fun z : ℂ => (1 + ‖z‖ ^ 4) / 2) hι (h.1.preserves x).bijective_mfderiv.2
    (((SecondDerivative.contDiff_half_norm_pow_four (n := 1) 1).differentiable (by simp)) _)
  rw [show (fun x => (1 + ‖ι x‖ ^ 4) / 2) = (fun z : ℂ => (1 + ‖z‖ ^ 4) / 2) ∘ ι from rfl, key,
    SecondDerivative.fderiv_half_norm_pow_four_eq_zero_iff]

/-- The function `x ↦ (1 + ‖ι x‖⁴) / 2` of the standard disc never vanishes: its zero set is
the incoming end, which is empty. -/
theorem half_norm_pow_four_preimage_zero (ι : W.carrier → ℂ) :
    (fun x => (1 + ‖ι x‖ ^ 4) / 2) ⁻¹' {0} = W.inCollar '' {p | p.1.1 0 = 0} := by
  have h1 : (fun x => (1 + ‖ι x‖ ^ 4) / 2) ⁻¹' {0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => by
      have hx' : (1 + ‖ι x‖ ^ 4) / 2 = 0 := hx
      nlinarith [sq_nonneg (‖ι x‖ ^ 2)]
  rw [h1, Set.eq_empty_of_isEmpty {p : EuclideanHalfSpace 1 ×
    (ClosedOrientedManifold.empty 1).carrier | p.1.1 0 = 0}, Set.image_empty]

/-- The function `x ↦ (1 + ‖ι x‖⁴) / 2` of the standard disc takes the value `1` exactly on
the outgoing end, the boundary circle. -/
theorem half_norm_pow_four_preimage_one (h : IsStandardDisc W ι) :
    (fun x => (1 + ‖ι x‖ ^ 4) / 2) ⁻¹' {1} = W.outCollar '' {p | p.1.1 0 = 0} := by
  ext x
  rw [← norm_eq_one_iff_of_isStandardDisc h x]
  change (1 + ‖ι x‖ ^ 4) / 2 = 1 ↔ ‖ι x‖ = 1
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg (ι x)) (show (4 : ℕ) ≠ 0 by norm_num)]
  constructor <;> intro hx <;> linarith

/-- The function `x ↦ (1 + ‖ι x‖⁴) / 2` of the standard disc takes its values in `[0, 1]`. -/
theorem half_norm_pow_four_mem_Icc (h : IsStandardDisc W ι) (x : W.carrier) :
    (1 + ‖ι x‖ ^ 4) / 2 ∈ Icc (0 : ℝ) 1 := by
  have h1 := norm_le_one_of_isStandardDisc h x
  have h0 := norm_nonneg (ι x)
  have h4 : ‖ι x‖ ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  have h4' : 0 ≤ ‖ι x‖ ^ 4 := pow_nonneg h0 4
  constructor <;> linarith

/-- **A degenerate critical point.**  The Hessian of `x ↦ (1 + ‖ι x‖⁴) / 2` at the centre of
the standard disc is zero. -/
theorem chartHessian_half_norm_pow_four (h : IsStandardDisc W ι) {x : W.carrier}
    (h0 : ι x = 0) :
    Manifold.chartHessianB (𝓡∂ 2) (fun x => (1 + ‖ι x‖ ^ 4) / 2) x = 0 := by
  ext u v
  have key := Manifold.chartHessian_of_eventuallyEq_comp (I := 𝓡∂ 2)
    (f := fun x => (1 + ‖ι x‖ ^ 4) / 2) (g := fun z : ℂ => (1 + ‖z‖ ^ 4) / 2) (x := x)
    (isInteriorPoint_of_isStandardDisc h (by simp [h0]))
    (h.1.2.1.contMDiffAt.of_le ENat.LEInfty.out)
    (SecondDerivative.contDiff_half_norm_pow_four 1).contDiffAt
    ((SecondDerivative.fderiv_half_norm_pow_four_eq_zero_iff 1 (ι x)).2 h0)
    Filter.EventuallyEq.rfl u v
  rw [key, h0, SecondDerivative.fderiv_fderiv_half_norm_pow_four_zero]
  rfl

/-- **The critical point of `x ↦ (1 + ‖ι x‖⁴) / 2` is degenerate**: no point of the standard
disc is a non-degenerate critical point of this function, although the centre is a critical
point. -/
theorem not_isNondegenerateCriticalPoint_half_norm_pow_four (h : IsStandardDisc W ι)
    (x : W.carrier) :
    ¬ Manifold.IsNondegenerateCriticalPointB (𝓡∂ 2) (fun x => (1 + ‖ι x‖ ^ 4) / 2) x := by
  intro hnd'
  have hx : (𝓡∂ 2).IsInteriorPoint x := hnd'.1
  obtain ⟨hc, hnd⟩ := (Manifold.isNondegenerateCriticalPoint_iff_of_isInteriorPoint hx).1 hnd'
  have h0 : ι x = 0 := (isCriticalPoint_half_norm_pow_four_iff h x).1 hc
  have hu : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by
    intro hz
    have h1 := congrFun (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w.ofLp) hz) 0
    simp at h1
  obtain ⟨v, hv⟩ := hnd _ hu
  rw [chartHessian_half_norm_pow_four h h0] at hv
  exact hv rfl

end BordismB
