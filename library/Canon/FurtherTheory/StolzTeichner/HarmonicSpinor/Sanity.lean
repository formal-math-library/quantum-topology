import Canon.FurtherTheory.StolzTeichner.HarmonicSpinor
import Canon.Lemmas.FurtherTheory.StolzTeichner.HarmonicClosed
import Canon.Lemmas.FurtherTheory.StolzTeichner.HarmonicTorus
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Prod

/-!
# Tests of harmonic spinors

On the plane the function `F(z) θ` is harmonic if and only if the Dirac operator of the Clifford
algebra `ℂℓ(ℝ²)` makes it zero, which means that `F` is antiholomorphic.  On other surfaces harmonic
spinors are sections of a bundle that the charts turn with the weight `1/2`.  On closed surfaces
they are parallel, and the torus has a line of them if its spin structure is periodic and otherwise
none except zero.
-/

noncomputable section

namespace FurtherTheory.HarmonicSpinorTest

open CliffordAlgebra Complex CSManifold Filter Set TopologicalSpace Topology
open scoped ComplexConjugate ContDiff

/-- The quadratic form `-x² - y²`, whose Clifford algebra is `ℂℓ(ℝ²)`. -/
def form : QuadraticForm ℂ (ℂ × ℂ) := -QuadraticMap.sq.prod QuadraticMap.sq

/-- `N` is a module over the Clifford algebra `ℂℓ(ℝ²)`. -/
theorem exists_forall_ι_eq : ∃ γ : CliffordAlgebra form →ₐ[ℂ] Module.End ℂ (ℂ × ℂ),
    ∀ x y, γ (ι form (x, y)) = x • cliffordMul 1 + y • cliffordMul I := by
  let f : ℂ × ℂ →ₗ[ℂ] Module.End ℂ (ℂ × ℂ) :=
    (LinearMap.toSpanSingleton ℂ _ (cliffordMul 1)).coprod
      (LinearMap.toSpanSingleton ℂ _ (cliffordMul I))
  refine ⟨lift form ⟨f, fun v => LinearMap.ext fun n => ?_⟩, fun x y => by simp [f]⟩
  rw [Module.algebraMap_end_apply]
  refine Prod.ext ?_ ?_
  · simp [f, form, cliffordMul_apply]
    linear_combination (v.2 * v.2 * n.1) * I_mul_I
  · simp [f, form, cliffordMul_apply]
    linear_combination (v.2 * v.2 * n.2) * I_mul_I

/-- On the plane the spinor `F(z) θ` is harmonic if and only if the Dirac operator
`e₁ ∂/∂x + e₂ ∂/∂y` sends `F m` to zero, where `m = 1 - i e₁ e₂`.  This element generates the module
`ℂℓ(ℝ²) ⊗ Δ^∨`, since `e₁ e₂` acts on it as `i`, like on `Δ^∨`. -/
theorem planeSpinor_mem_iff_dirac {O : Opens ℂ} {F : ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F O) :
    planeSpinor hF ∈ harmonicSpinors plane (planeOpens O) ↔ ∀ z ∈ O,
      (fderiv ℝ F z 1 • ι form (1, 0) + fderiv ℝ F z I • ι form (0, 1)) *
        (1 - I • (ι form (1, 0) * ι form (0, 1))) = 0 := by
  refine (planeSpinor_mem_harmonicSpinors_iff hF).trans (forall₂_congr fun z hz => ?_)
  have hd : HasFDerivAt F (fderiv ℝ F z) z :=
    ((hF.contDiffAt (O.2.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  refine Iff.trans ⟨fun h => h.differentiableAt (O.2.mem_nhds hz), fun h =>
    h.differentiableWithinAt⟩ ((dirac_eq_zero_iff hd).symm.trans (dirac_eq_zero_iff_apply.trans
      ⟨fun h => ?_, fun h => ?_⟩))
  · have h₁ : ι form (1, 0) * ι form (1, 0) = -1 := by
      rw [ι_sq_scalar, show form (1, 0) = -1 by simp [form], map_neg, map_one]
    have h₂ : ι form (0, 1) * ι form (0, 1) = -1 := by
      rw [ι_sq_scalar, show form (0, 1) = -1 by simp [form], map_neg, map_one]
    have h₃ : ι form (0, 1) * ι form (1, 0) = -(ι form (1, 0) * ι form (0, 1)) := by
      rw [eq_neg_iff_add_eq_zero, ι_mul_ι_add_swap,
        show QuadraticMap.polar form (0, 1) (1, 0) = 0 by simp [form, QuadraticMap.polar], map_zero]
    rw [mul_sub, mul_one, mul_smul_comm, add_mul, smul_mul_assoc, smul_mul_assoc, ← mul_assoc, h₁,
      neg_one_mul, ← mul_assoc, h₃, neg_mul, mul_assoc, h₂, mul_neg_one, neg_neg, sub_eq_zero.1 h]
    match_scalars
    · ring
    · linear_combination fderiv ℝ F z I * I_mul_I
  · obtain ⟨γ, hγ⟩ := exists_forall_ι_eq
    have h' := congrArg Prod.snd (LinearMap.congr_fun (congrArg γ h) (1, 0))
    simp [hγ, cliffordMul_apply] at h'
    linear_combination h' / 2

/-- On the plane the spinor `F(z) θ` is harmonic if and only if `F` is antiholomorphic. -/
theorem planeSpinor_mem_iff {O : Opens ℂ} {F : ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F O) :
    planeSpinor hF ∈ harmonicSpinors plane (planeOpens O) ↔
      DifferentiableOn ℂ (fun w => conj (F w)) O :=
  planeSpinor_mem_harmonicSpinors_iff hF

/-- Harmonic spinors are sections of a bundle with fibre `Δ^∨`, on which rotations act with the
weight `1/2`: where two charts of a surface over the point meet, a number `v` of absolute value one
turns their coefficients by `v` and the coordinate `z` by `v²`. -/
theorem exists_turn {S : CSManifold.{0}} (h₀ : S.evenDim = 0) (h₁ : S.oddDim = 0)
    (Y : EuclideanFamily S) {c c' : PlaneChart Y.total} (hc : c ∈ Y.atlas) (hc' : c' ∈ Y.atlas)
    {x : Y.total.space} (hx : x ∈ c.domain) (hx' : x ∈ c'.domain) :
    ∃ (b : ℂ) (v : Circle), ∀ᶠ y in 𝓝 x,
      (∀ w, Y.total.HasValue c.coords.z y w → Y.total.HasValue c'.coords.z y (b + v ^ 2 * w)) ∧
        ∀ {U : Opens Y.total.space}, ∀ a ∈ harmonicSpinors Y U, ∀ w,
          HasCoefficient a c.coords.θ y w → HasCoefficient a c'.coords.θ y (v * w) := by
  obtain ⟨b, v, h⟩ := (Y.isometricAt c hc c' hc' x hx hx').exists_turn_coefficient h₀ h₁
  exact ⟨b, v, h.mono fun _ h => ⟨h.1, fun a _ => h.2 a⟩⟩

/-- The torus has a line of harmonic spinors if its spin structure is periodic, and otherwise none
except zero. -/
theorem rank_torus {τ : EuclideanSpace ℝ (Fin 0) → ℂ}
    (hτ : ContDiffOn ℝ ∞ τ (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))
    (h0 : ∀ x : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), 0 < (τ x).im) (s : ℤˣ × ℤˣ) :
    Module.rank ℂ (harmonicSpinors (SuperTorus.family (q := 0) hτ h0 s) ⊤) =
      if s = 1 then 1 else 0 := by
  split_ifs with hs
  · subst hs
    obtain ⟨e, he, h⟩ := SuperTorus.exists_span_eq (hτ := hτ) (h0 := h0)
    rw [h, Module.rank_eq_one_iff_finrank_eq_one]
    refine finrank_span_singleton ?_
    rintro rfl
    have h₁ := congrArg lineCoeff (congrFun (congrArg Subtype.val ((map_zero _).symm.trans he))
      ⟨_, SuperTorus.pairPoint ⟨0, trivial⟩ 0, trivial, rfl⟩)
    have h₂ := lineCoeff_smul 1
    rw [one_smul] at h₂
    exact zero_ne_one (((map_zero lineCoeff).symm.trans h₁).trans h₂)
  · rw [SuperTorus.harmonicSpinors_eq_bot hs]
    exact rank_bot ℂ _

section Surface

variable {S : CSManifold.{0}} (h₀ : S.evenDim = 0) (h₁ : S.oddDim = 0) (Y : EuclideanFamily S)

include h₀ h₁

/-- A closed surface has a space of harmonic spinors of finite dimension. -/
theorem finiteDimensional [CompactSpace Y.total.space] :
    FiniteDimensional ℂ (harmonicSpinors Y ⊤) :=
  finiteDimensional_harmonicSpinors h₀ h₁

/-- Harmonic spinors on a closed surface are parallel: in a chart they are, near each point, a
constant times `θ`. -/
theorem exists_coefficient [CompactSpace Y.total.space] {a : Y.total.functions ⊤}
    (ha : a ∈ harmonicSpinors Y ⊤) {c : PlaneChart Y.total} (hc : c ∈ Y.atlas) {x : Y.total.space}
    (hx : x ∈ c.domain) : ∃ w, ∀ᶠ y in 𝓝 x, HasCoefficient a c.coords.θ y w :=
  eventually_hasCoefficient h₀ h₁ ha isCompact_univ (fun _ h => (h trivial).elim) hc hx

/-- Isometries pull harmonic spinors back to harmonic spinors. -/
theorem pullback_mem {S' : CSManifold.{0}} {f : Hom S S'} {Y' : EuclideanFamily S'}
    (φ : EuclideanFamily.Isometry f Y Y') {U : Opens Y'.total.space} {a : Y'.total.functions U}
    (ha : a ∈ harmonicSpinors Y' U) :
    φ.map.pullback U a ∈ harmonicSpinors Y (Opens.comap φ.map.toContinuousMap U) :=
  φ.pullback_mem h₀ h₁ ha

end Surface

variable {S : CSManifold} {Y : EuclideanFamily S} {U : Opens Y.total.space}

theorem parity_eq_neg {a : Y.total.functions U} (ha : a ∈ harmonicSpinors Y U) :
    (Y.total.functions U).parity a = -a :=
  ha.1

/-- Harmonic spinors are a sheaf: to be a harmonic spinor is a local property. -/
theorem mem_iff_local {a : Y.total.functions U} : a ∈ harmonicSpinors Y U ↔ ∀ x ∈ U,
      ∃ (V : Opens Y.total.space) (h : V ≤ U), x ∈ V ∧ Y.total.restrict h a ∈ harmonicSpinors Y V :=
  mem_harmonicSpinors_iff_local

end FurtherTheory.HarmonicSpinorTest

end
