import Canon.Lemmas.Bordism.GradientLike
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.Manifold.Morse

/-!
# The index at the centre of a Morse chart

In a Morse chart around a critical point `p` a function on a surface reads
`f p + ε₁ x² + ε₂ y²` with signs `ε₁, ε₂ = ± 1`.  The index of the function at `p`, the number of
negative eigenvalues of its Hessian, is then the number of negative signs: `0` at a minimum, `1`
at a saddle, `2` at a maximum.

## Main results

* `Manifold.morseIndex_of_eventuallyEq_re_sq_add_im_sq`: the index of a function which near an
  interior point is `c + a (Re ι)² + b (Im ι)²`, for a map `ι` into the complex plane with
  bijective differential, is the number of negative coefficients among `a` and `b`.
* `BordismB.IsMorseChart.morseIndex_eq`: the index at the centre of a Morse chart with signs `ε₁`
  and `ε₂` is the number of negative signs.
-/

open scoped Manifold ContDiff
open Set Filter Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The index of a quadratic form in a planar chart.**  If near an interior point `x` the
function `f` is `c + a (Re ι)² + b (Im ι)²`, for a map `ι` into the complex plane that vanishes
at `x` and has bijective differential there, then the index of `f` at `x` is the number of
negative coefficients among `a` and `b`. -/
theorem morseIndex_of_eventuallyEq_re_sq_add_im_sq {f : M → ℝ} {ι : M → ℂ} {x : M} {c a b : ℝ}
    (hx : I.IsInteriorPoint x) (hι : ContMDiffAt I 𝓘(ℝ, ℂ) 2 ι x)
    (hbij : Function.Bijective (mfderiv I 𝓘(ℝ, ℂ) ι x)) (h0 : ι x = 0)
    (hf : ∀ᶠ y in 𝓝 x, f y = c + a * (ι y).re ^ 2 + b * (ι y).im ^ 2) :
    morseIndexB I f x = (if a < 0 then 1 else 0) + (if b < 0 then 1 else 0) := by
  set B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := a • Complex.reCLM.smulRight Complex.reCLM +
    b • Complex.imCLM.smulRight Complex.imCLM with hB
  have hBapp : ∀ u v : ℂ, B u v = a * (u.re * v.re) + b * (u.im * v.im) := by
    intro u v
    simp [hB]
  have hfd : fderiv ℝ (fun z : ℂ => c + B z z) = fun z => (B + B.flip) z := by
    funext z
    rw [fderiv_const_add]
    exact (SecondDerivative.hasFDerivAt_bilin_self B z).fderiv
  have hfd2 : fderiv ℝ (fderiv ℝ (fun z : ℂ => c + B z z)) (ι x) = B + B.flip := by
    rw [hfd]
    exact (B + B.flip).fderiv
  have hgs : ContDiffAt ℝ 2 (fun z : ℂ => c + B z z) (ι x) :=
    (contDiff_const.add (B.isBoundedBilinearMap.contDiff.comp
      (contDiff_id.prodMk contDiff_id))).contDiffAt
  have hg0 : fderiv ℝ (fun z : ℂ => c + B z z) (ι x) = 0 := by
    rw [hfd, h0]
    exact map_zero _
  have hfg : f =ᶠ[𝓝 x] (fun z : ℂ => c + B z z) ∘ ι := by
    filter_upwards [hf] with y hy
    rw [hy, Function.comp_apply, hBapp]
    ring
  rw [morseIndex_of_eventuallyEq_comp hx hι hbij hgs hg0 hfg, hfd2]
  have hQ : QuadraticMap.Equivalent
      (LinearMap.BilinMap.toQuadraticMap (B + B.flip).toLinearMap₁₂)
      (QuadraticMap.weightedSumSquares ℝ ![2 * a, 2 * b]) := by
    refine ⟨⟨Complex.basisOneI.equivFun, fun z => ?_⟩⟩
    simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, hBapp]
    ring
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hQ]
  have h2a : 2 * a < 0 ↔ a < 0 := by constructor <;> intro h <;> linarith
  have h2b : 2 * b < 0 ↔ b < 0 := by constructor <;> intro h <;> linarith
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · have hset : {i : Fin 2 | ![2 * a, 2 * b] i < 0} = univ := by
      ext i
      fin_cases i <;> simp [ha, hb, h2a, h2b]
    rw [hset]
    simp [ha, hb]
  · have hset : {i : Fin 2 | ![2 * a, 2 * b] i < 0} = {0} := by
      ext i
      fin_cases i <;> simp [ha, hb, h2a, h2b]
    rw [hset]
    simp [ha, hb]
  · have hset : {i : Fin 2 | ![2 * a, 2 * b] i < 0} = {1} := by
      ext i
      fin_cases i <;> simp [ha, hb, h2a, h2b]
    rw [hset]
    simp [ha, hb]
  · have hset : {i : Fin 2 | ![2 * a, 2 * b] i < 0} = ∅ := by
      ext i
      fin_cases i <;> simp [ha, hb, h2a, h2b]
    rw [hset]
    simp [ha, hb]

end Manifold

namespace BordismB

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N}

/-- **The signs of a Morse chart give the index.**  At the centre of a Morse chart, in which the
function is `f p + ε₁ x² + ε₂ y²`, the index of the function is the number of negative signs. -/
theorem IsMorseChart.morseIndex_eq {f : W.carrier → ℝ}
    {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} {χ : OpenPartialHomeomorph W.carrier ℂ}
    {p : W.carrier} {r ε₁ ε₂ : ℝ} (h : IsMorseChart W f X χ p r ε₁ ε₂) :
    Manifold.morseIndexB (𝓡∂ 2) f p = (if ε₁ < 0 then 1 else 0) + (if ε₂ < 0 then 1 else 0) := by
  refine Manifold.morseIndex_of_eventuallyEq_re_sq_add_im_sq (c := f p)
    (((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p).resolve_right
      (h.not_mem_boundary p h.mem_source))
    ((h.contMDiffOn.contMDiffAt (χ.open_source.mem_nhds h.mem_source)).of_le (by decide))
    (h.preservesAt p h.mem_source).bijective_mfderiv h.apply_eq ?_
  filter_upwards [χ.open_source.mem_nhds h.mem_source] with y hy
  have h1 := h.apply_symm (χ y) (χ.map_source hy)
  rwa [χ.left_inv hy] at h1

end BordismB
