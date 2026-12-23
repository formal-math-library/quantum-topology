/-
The height of curves in the cotangent bundle of three-space.
-/
import Canon.Lemmas.BareCurves.HolomorphicFunctions
import Canon.Lemmas.BareCurves.Path.Slope

/-!
# The height of curves over a plane

Where the almost complex structure of the cotangent bundle of three-space has a slope, the form
`dy₂ ∧ dx₂` is not negative on curves.

## Main results

* `BareCurves.fderiv_partialDeriv_eq_zero`: functions that are constant along the boundary.
* `BareCurves.snd_eq_of_slopeStructure`: with `x₂ = 0` along the boundary the height `y₂` is
  constant on components.
-/

open KnotContact Manifold Set SkeinCount
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff

namespace BareCurves

/-- The derivative of a function of a map along the boundary is zero if the function is constant
there. -/
theorem fderiv_partialDeriv_eq_zero {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : S → V}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f) {A : V → W} {z : W}
    (h : ∀ p ∈ (𝓡∂ 2).boundary S, A (f p) = z) {p : S} (hp : p ∈ (𝓡∂ 2).boundary S)
    (hA : DifferentiableAt ℝ A (f p)) : fderiv ℝ A (f p) (partialDeriv f 1 p) = 0 :=
  have hd := hf.mdifferentiableAt (x := p) (by simp)
  (partialDeriv_comp_fderiv hA hd 1).symm.trans (partialDeriv_one_eq_zero hp
    (hA.mdifferentiableAt.comp p hd)
      (eventually_mem_nhdsWithin.mono fun q hq => (h q hq).trans (h p hp).symm))

/-- **The height is constant** on the components of a curve with `x₂ = 0` along its boundary. -/
theorem snd_eq_of_slopeStructure {L : Set Phase} {J : EndoField Phase Phase} {u : BareMap L}
    (hu : u.IsHolomorphic fun _ => J) (hL : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, (u.toFun p).1 2 = 0)
    (hJ : ∀ p, ∃ f > (0 : ℝ), J (u.toFun p) = slopeStructure f) {p q : u.carrier}
    (h : q ∈ connectedComponent p) : (u.toFun q).2 2 = (u.toFun p).2 2 := by
  let a : Phase →L[ℝ] ℝ := (EuclideanSpace.proj 2).comp (.fst ℝ Space Space)
  let b : Phase →L[ℝ] ℝ := (EuclideanSpace.proj 2).comp (.snd ℝ Space Space)
  let B : Phase →L[ℝ] Phase →L[ℝ] ℝ := b.smulRight a
  let v (q) (j) : Phase := partialDeriv u.toFun j q
  have hd {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : Phase →L[ℝ] V) (q) (j) :
      partialDeriv (fun q => A (u.toFun q)) j q = A (v q j) := by
    rw [partialDeriv_comp_fderiv A.differentiableAt (hu.1.mdifferentiableAt (by simp)), A.fderiv]
  have hv (q) : ∃ f > (0 : ℝ), a (v q 0) = f⁻¹ * b (v q 1) ∧ b (v q 0) = -(f * a (v q 1)) := by
    obtain ⟨f, hf, h⟩ := hJ q
    have h1 : v q 0 = slopeStructure f (v q 1) :=
      (hu.2 q).trans (congrArg (fun A : Phase →L[ℝ] Phase => A _) h)
    exact ⟨f, hf, by rw [h1]; rfl, by rw [h1]; rfl⟩
  have h0 (q) : b (v q 1) * a (v q 0) = b (v q 0) * a (v q 1) := by
    have h1 := wedge_eq_zero_of_nonneg hu.1 (B.contDiff.contMDiff.comp hu.1) (fun q hq => by
      have h1 := fderiv_partialDeriv_eq_zero hu.1 (A := a) hL hq a.differentiableAt
      rw [a.fderiv] at h1
      exact (congrArg (b (u.toFun q) * ·) h1).trans (mul_zero _)) (fun q => by
      obtain ⟨f, hf, h2, h3⟩ := hv q
      change 0 ≤ partialDeriv (fun q => B (u.toFun q)) 1 q (v q 0) -
        partialDeriv (fun q => B (u.toFun q)) 0 q (v q 1)
      rw [hd, hd]
      change 0 ≤ b (v q 1) * a (v q 0) - b (v q 0) * a (v q 1)
      rw [h2, h3]
      have := mul_nonneg (inv_nonneg.2 hf.le) (sq_nonneg (b (v q 1)))
      have := mul_nonneg hf.le (sq_nonneg (a (v q 1)))
      linarith) q
    change partialDeriv (fun q => B (u.toFun q)) 1 q (v q 0) =
      partialDeriv (fun q => B (u.toFun q)) 0 q (v q 1) at h1
    rwa [hd, hd] at h1
  have h1 (q) (j) : b (v q j) = 0 := by
    obtain ⟨f, hf, h2, h3⟩ := hv q
    have h4 := h0 q
    rw [h2, h3] at h4
    have h5 : b (v q 1) ^ 2 + (f * a (v q 1)) ^ 2 = 0 := by
      field_simp at h4
      linear_combination h4
    obtain ⟨h6, h7⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h5
    fin_cases j
    exacts [h3.trans (neg_eq_zero.2 (eq_zero_of_pow_eq_zero h7)), eq_zero_of_pow_eq_zero h6]
  have h2 (q) (j) : partialDeriv (fun q => (b (u.toFun q) : ℂ)) j q = 0 :=
    (hd (Complex.ofRealCLM.comp b) q j).trans (congrArg Complex.ofReal (h1 q j))
  exact Complex.ofReal_injective (eq_of_mem_of_forall (f := fun q => (b (u.toFun q) : ℂ))
    ((Complex.ofRealCLM.comp b).contDiff.contMDiff.comp hu.1)
    (fun q _ => by rw [h2, h2, mul_zero]) isOpen_univ (fun q _ => h2 q 1) (mem_univ _) q h)

end BareCurves
