/-
Concentric circles in the plane as curve diagrams.
-/
import Canon.Skein.Diagram.Curve
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Concentric circles in the plane

The circles about `0` of given radii form a curve diagram on the plane without marked points
(`BraceletNested.loopsDiagram`). Two cases serve as examples for the moves on diagrams and for their
complexity: two nested circles, of radii `1 / 2` and `2` (`BraceletNested.nestedCircles`), and the
outer one alone (`BraceletNested.outerCircle`).
-/

open Set Topology CurveDiagram
open scoped Real Manifold ContDiff

noncomputable section

namespace BraceletNested

/-- The plane `ℂ` is `2`-dimensional over `ℝ`, so it carries curve diagrams. -/
instance factFinrankComplex : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩

/-- The loop `s ↦ r exp(2πis)`, the circle of radius `r` about `0`. -/
def loopFun (r s : ℝ) : ℂ := (r : ℂ) * Complex.exp (2 * π * Complex.I * (s : ℂ))

/-- `loopFun r` is `1`-periodic. -/
theorem loopFun_add_one (r s : ℝ) : loopFun r (s + 1) = loopFun r s := by
  unfold loopFun
  rw [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

/-- `loopFun r` runs on the circle of radius `r`. -/
theorem norm_loopFun {r : ℝ} (hr : 0 ≤ r) (s : ℝ) : ‖loopFun r s‖ = r := by
  rw [loopFun, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hr]
  simp

/-- `loopFun r` is injective on `[0, 1)` for `r ≠ 0`. -/
theorem loopFun_injOn {r : ℝ} (hr : r ≠ 0) : InjOn (loopFun r) (Ico 0 1) := by
  intro s hs t ht h
  have h' : Complex.exp (2 * π * Complex.I * (s : ℂ)) =
      Complex.exp (2 * π * Complex.I * (t : ℂ)) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr) h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'
  have hst : (s : ℂ) = t + n := by
    have h2 : 2 * π * Complex.I * (s : ℂ) = 2 * π * Complex.I * ((t : ℂ) + n) := by
      rw [hn]; ring
    exact mul_left_cancel₀ Complex.two_pi_I_ne_zero h2
  have hst' : s = t + n := by exact_mod_cast hst
  have h1 : (n : ℝ) < 1 := by linarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) < n := by linarith [hs.1, ht.2]
  have hn0 : n = 0 := by
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  rw [hst', hn0]
  simp

/-- `loopFun r` is smooth. -/
theorem contDiff_loopFun (r : ℝ) : ContDiff ℝ ∞ (loopFun r) :=
  contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

/-- `loopFun r` is an immersion for `r ≠ 0`. -/
theorem fderiv_loopFun_ne_zero {r : ℝ} (hr : r ≠ 0) (s : ℝ) : fderiv ℝ (loopFun r) s ≠ 0 := by
  have he : HasDerivAt (fun y : ℝ ↦ Complex.exp (2 * π * Complex.I * (y : ℂ)))
      (Complex.exp (2 * π * Complex.I * (s : ℂ)) * (2 * π * Complex.I)) s := by
    have h := (((hasDerivAt_id' (x := (s : ℂ))).const_mul
      (2 * π * Complex.I)).cexp).comp_ofReal
    rw [mul_one] at h
    exact h
  have hne : Complex.exp (2 * π * Complex.I * (s : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  intro h
  have h1 : deriv (loopFun r) s =
      (r : ℂ) * (Complex.exp (2 * π * Complex.I * (s : ℂ)) * (2 * π * Complex.I)) :=
    (he.const_mul (r : ℂ)).deriv
  have h0 : ((0 : ℝ →L[ℝ] ℂ) 1 : ℂ) = 0 := rfl
  rw [← fderiv_apply_one_eq_deriv, h, h0] at h1
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr)
    (mul_ne_zero hne Complex.two_pi_I_ne_zero) h1.symm

/-- Every point of the circle of radius `r > 0` is on `loopFun r`. -/
theorem exists_loopFun_eq {r : ℝ} {z : ℂ} (hz : ‖z‖ = r) : ∃ s, loopFun r s = z := by
  refine ⟨z.arg / (2 * π), ?_⟩
  have he : 2 * π * Complex.I * ((z.arg / (2 * π) : ℝ) : ℂ) = z.arg * Complex.I := by
    push_cast
    field_simp
  have hn := Complex.norm_mul_exp_arg_mul_I z
  rw [hz] at hn
  rw [loopFun, he, hn]

/-- The components of `loopsDiagram r`: no arcs, the loops `loopFun (r j)`. -/
def loopsPath {n : ℕ} (r : Fin n → ℝ) : Fin 0 ⊕ Fin n → ℝ → ℂ :=
  Sum.elim Fin.elim0 fun j ↦ loopFun (r j)

/-- Distinct interior points of `loopsPath r` have distinct images, for distinct positive radii. -/
theorem loopsPath_inj {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j) (hinj : Function.Injective r)
    (a b : (Fin 0 ⊕ Fin n) × ℝ) (ha : a.2 ∈ openDom a.1) (hb : b.2 ∈ openDom b.1)
    (h : loopsPath r a.1 a.2 = loopsPath r b.1 b.2) : a = b := by
  obtain ⟨i | j, s⟩ := a
  · exact i.elim0
  obtain ⟨i | j', t⟩ := b
  · exact i.elim0
  have hs : s ∈ Ico (0 : ℝ) 1 := ha
  have ht : t ∈ Ico (0 : ℝ) 1 := hb
  have h' : loopFun (r j) s = loopFun (r j') t := h
  have hjj : j = j' := by
    apply hinj
    have := congrArg norm h'
    rwa [norm_loopFun (hr j).le, norm_loopFun (hr j').le] at this
  subst hjj
  rw [loopFun_injOn (hr j).ne' hs ht h']

/-- Concentric circles about `0` of distinct positive radii `r j`, as a diagram on `(ℂ, ∅)`. -/
def loopsDiagram {n : ℕ} (r : Fin n → ℝ) (hr : ∀ j, 0 < r j) (hinj : Function.Injective r) :
    CurveDiagram 𝓘(ℝ, ℂ) ℂ (∅ : Finset ℂ) where
  nA := 0
  nL := n
  path := loopsPath r
  contMDiffOn := by
    rintro (i | j)
    · exact i.elim0
    · exact (contMDiff_iff_contDiff.2 (contDiff_loopFun (r j))).contMDiffOn
  mfderivWithin_ne_zero := by
    rintro (i | j) s -
    · exact i.elim0
    · show mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (loopFun (r j)) univ s ≠ 0
      rw [mfderivWithin_univ, mfderiv_eq_fderiv]
      exact fderiv_loopFun_ne_zero (hr j).ne' s
  periodic j s := loopFun_add_one (r j) s
  end_mem i := i.elim0
  notMem := by
    rintro (i | j) s - (h | h)
    · exact i.elim0
    · exact i.elim0
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
      exact h.elim
    · simp at h
  simple a b _ ha hb _ hab _ := Or.inl (loopsPath_inj hr hinj a b ha hb hab)
  transverse a b ha hb hne h := absurd (loopsPath_inj hr hinj a b ha hb h) hne
  doublePoints_finite := finite_empty.subset fun _ ⟨a, b, hne, ha, hb, hax, hbx⟩ ↦
    hne (loopsPath_inj hr hinj a b ha hb (hax.trans hbx.symm))

/-- The image of `loopsDiagram r` is the union of the circles of radii `r j`. -/
theorem mem_support_loopsDiagram {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j)
    (hinj : Function.Injective r) (x : ℂ) :
    x ∈ (loopsDiagram r hr hinj).support ↔ ∃ j, ‖x‖ = r j := by
  simp only [support, mem_iUnion, mem_image]
  constructor
  · rintro ⟨i | j, s, -, rfl⟩
    · exact i.elim0
    · exact ⟨j, norm_loopFun (hr j).le s⟩
  · rintro ⟨j, hj⟩
    obtain ⟨s, hs⟩ := exists_loopFun_eq hj
    exact ⟨.inr j, s, mem_univ _, hs⟩

/-- `loopsDiagram r` has no crossings. -/
theorem cross_loopsDiagram {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j, 0 < r j)
    (hinj : Function.Injective r) : (loopsDiagram r hr hinj).cross = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨a, b, hne, ha, hb, hax, hbx⟩ ↦ ?_
  exact hne (loopsPath_inj hr hinj a b ha hb (hax.trans hbx.symm))

/-- The radii `1/2` and `2`. -/
def nestedRadii : Fin 2 → ℝ := ![2⁻¹, 2]

/-- The radii of `nestedCircles` are positive. -/
theorem nestedRadii_pos : ∀ j, 0 < nestedRadii j := by
  intro j
  fin_cases j <;> norm_num [nestedRadii]

/-- The radii of `nestedCircles` are distinct. -/
theorem nestedRadii_injective : Function.Injective nestedRadii := by
  intro a b h
  fin_cases a <;> fin_cases b
  all_goals first | rfl | (exfalso; norm_num [nestedRadii] at h)

/-- The circles of radii `1/2` and `2` about `0` on `(ℂ, ∅)`. -/
def nestedCircles : CurveDiagram 𝓘(ℝ, ℂ) ℂ (∅ : Finset ℂ) :=
  loopsDiagram nestedRadii nestedRadii_pos nestedRadii_injective

/-- The radius `2`. -/
def outerRadii : Fin 1 → ℝ := ![2]

/-- The radius of `outerCircle` is positive. -/
theorem outerRadii_pos : ∀ j, 0 < outerRadii j := fun _ ↦ by norm_num [outerRadii]

/-- The radii of `outerCircle` are distinct (there is one). -/
theorem outerRadii_injective : Function.Injective outerRadii := fun a b _ ↦ Subsingleton.elim a b

/-- The circle of radius `2` about `0` on `(ℂ, ∅)`. -/
def outerCircle : CurveDiagram 𝓘(ℝ, ℂ) ℂ (∅ : Finset ℂ) :=
  loopsDiagram outerRadii outerRadii_pos outerRadii_injective

/-- The image of `nestedCircles`. -/
theorem mem_support_nestedCircles (x : ℂ) :
    x ∈ nestedCircles.support ↔ ‖x‖ = 2⁻¹ ∨ ‖x‖ = 2 := by
  rw [nestedCircles, mem_support_loopsDiagram, Fin.exists_fin_two]
  simp [nestedRadii]

/-- The image of `outerCircle`. -/
theorem mem_support_outerCircle (x : ℂ) : x ∈ outerCircle.support ↔ ‖x‖ = 2 := by
  rw [outerCircle, mem_support_loopsDiagram, Fin.exists_fin_one]
  simp [outerRadii]

/-- `nestedCircles` has no crossings. -/
theorem cross_nestedCircles : nestedCircles.cross = ∅ := cross_loopsDiagram _ _

/-- `outerCircle` has no crossings. -/
theorem cross_outerCircle : outerCircle.cross = ∅ := cross_loopsDiagram _ _

end BraceletNested

end
