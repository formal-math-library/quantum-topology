/-
Turning points of curves in the plane.
-/
import Canon.Bordism.Higher.Submanifold
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Turning points of curves in the plane

A curve in the plane turns at a point when near this point it is the graph of a smooth function
with vanishing derivative there.  The height is not regular on the curve at such a point.  The
highest and the lowest point of an ellipse are examples.
-/

namespace ComparisonTheorems.AnnularIsotopy.Examples

open Set HigherBord
open scoped ContDiff Topology

/-- The height is not regular at a point where the set contains the graph of a function with
vanishing derivative. -/
theorem not_isSubmersiveOnAt_of_graph {M : Set ℂ} {q : ℂ} {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f q.re) (h0 : deriv f q.re = 0) (hq : f q.re = q.im)
    (hM : ∀ᶠ x in 𝓝 q.re, (⟨x, f x⟩ : ℂ) ∈ M) : ¬ IsSubmersiveOnAt 1 M Complex.imLm ⊤ q := by
  rintro ⟨-, c, F, hc, ⟨hF, hsurj, U, hU, hqU, hMU⟩, -, hT⟩
  obtain rfl : c = 1 := by
    rw [Complex.finrank_real_complex] at hc
    omega
  have hγ : HasDerivAt (fun x : ℝ => (⟨x, f x⟩ : ℂ)) 1 q.re := by
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + (f x : ℂ) * Complex.I)
        (1 + ((0 : ℝ) : ℂ) * Complex.I) q.re :=
      Complex.ofRealCLM.hasDerivAt.add
        ((h0 ▸ hf.hasDerivAt).ofReal_comp.mul_const Complex.I)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv
      (by simp)
    apply Complex.ext <;> simp
  have hq' : (⟨q.re, f q.re⟩ : ℂ) = q := by rw [hq]
  have hcomp : HasDerivAt (fun x : ℝ => F ⟨x, f x⟩) (fderiv ℝ F q 1) q.re := by
    have h1 : HasFDerivAt F (fderiv ℝ F q) (⟨q.re, f q.re⟩ : ℂ) := by
      rw [hq']
      exact (hF.differentiable (by simp) q).hasFDerivAt
    exact h1.comp_hasDerivAt q.re hγ
  have hzero : (fun x : ℝ => F ⟨x, f x⟩) =ᶠ[𝓝 q.re] fun _ => 0 := by
    have h1 : ∀ᶠ x in 𝓝 q.re, (⟨x, f x⟩ : ℂ) ∈ U :=
      hγ.continuousAt.eventually (hU.mem_nhds (show (⟨q.re, f q.re⟩ : ℂ) ∈ U from hq'.symm ▸ hqU))
    filter_upwards [hM, h1] with x hx hxU
    exact (hMU ▸ (⟨hx, hxU⟩ : _ ∈ M ∩ U) : _ ∈ F ⁻¹' {0} ∩ U).1
  have h1 : fderiv ℝ F q 1 = 0 :=
    hcomp.unique ((hasDerivAt_const q.re (0 : Fin 1 → ℝ)).congr_of_eventuallyEq hzero)
  obtain ⟨e, he, hei⟩ := hT 1 trivial
  obtain ⟨v, hv⟩ := hsurj 1
  have hv' : v = (v.re - v.im * e.re) • (1 : ℂ) + v.im • e := by
    have hei' : e.im = 1 := hei
    apply Complex.ext <;> simp [hei']
  rw [hv', map_add, map_smul, map_smul, h1, he] at hv
  simpa using congrFun hv 0

/-- Near a point a set is the graph of one function only. -/
theorem eventuallyEq_of_graph {T : Set ℂ} {q : ℂ} {f f' : ℝ → ℝ} (hf : ContinuousAt f q.re)
    (hq : q ∈ T) (h : ∀ᶠ z in 𝓝 q, z ∈ T ↔ z.im = f z.re)
    (h' : ∀ᶠ z in 𝓝 q, z ∈ T ↔ z.im = f' z.re) : f =ᶠ[𝓝 q.re] f' := by
  have hfq : f q.re = q.im := (h.self_of_nhds.1 hq).symm
  have hγ : ContinuousAt (fun x : ℝ => (x : ℂ) + (f x : ℂ) * Complex.I) q.re := by fun_prop
  have hγq : (q.re : ℂ) + (f q.re : ℂ) * Complex.I = q := by rw [hfq, Complex.re_add_im]
  filter_upwards [hγ.eventually (hγq.symm ▸ h), hγ.eventually (hγq.symm ▸ h')] with x h1 h2
  simpa using h2.1 (h1.2 (by simp))

/-- A set that is the graph of a smooth function near a point with vanishing derivative contains
the graph and is not regular for the height there. -/
theorem not_isSubmersiveOnAt_of_eventually {T M : Set ℂ} {q : ℂ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : deriv f q.re = 0) (hq : q ∈ T) (h : ∀ᶠ z in 𝓝 q, z ∈ T ↔ z.im = f z.re) (hTM : T ⊆ M) :
    ¬ IsSubmersiveOnAt 1 M Complex.imLm ⊤ q := by
  have hfq : f q.re = q.im := (h.self_of_nhds.1 hq).symm
  refine not_isSubmersiveOnAt_of_graph (hf.differentiable (by simp) _) h0 hfq ?_
  have hγ : Continuous fun x : ℝ => (⟨x, f x⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk hf.continuous)
  have h' : ∀ᶠ z in 𝓝 (⟨q.re, f q.re⟩ : ℂ), z ∈ T ↔ z.im = f z.re := by rwa [hfq]
  filter_upwards [hγ.continuousAt.eventually h'] with x hx
  exact hTM (hx.2 rfl)

/-- A member of the first of two lists with related entries is related to something. -/
theorem exists_of_forall₂ {α β : Type*} {R : α → β → Prop} {u : List α} {l : List β}
    (h : List.Forall₂ R u l) {q : α} (hq : q ∈ u) : ∃ g, R q g := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
  exact ⟨_, h.get hi (h.length_eq ▸ hi)⟩

end ComparisonTheorems.AnnularIsotopy.Examples
