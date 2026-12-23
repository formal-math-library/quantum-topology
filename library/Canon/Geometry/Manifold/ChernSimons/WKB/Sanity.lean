/-
Tests for semi-classical wave functions and for Lagrangian immersions.
-/
import Canon.Geometry.Manifold.ChernSimons.WKB
import Canon.Lemmas.ComplementaryLemmas.WKB.Cotangent
import Canon.Lemmas.ComplementaryLemmas.WKB.HalfDensity
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic

noncomputable section

namespace ChernSimons.WKBSanity

open Set MulOpposite ContinuousLinearMap Filter Bundle Asymptotics
open scoped Manifold ContDiff Real Topology
open Symplectic PrincipalBundle ChernSimons

/-- The line `p = 1` in `T*ℝ`, `t ↦ (t, 1)`. -/
def lineP1 : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ) := fun t ↦ (fun _ ↦ t, fun _ ↦ 1)

theorem hasDerivAt_lineP1 (t : ℝ) : HasDerivAt lineP1 ((fun _ ↦ 1), 0) t :=
  (hasDerivAt_pi.2 fun _ ↦ hasDerivAt_id' (x := t)).prodMk (hasDerivAt_const t _)

/-- `dt` on `ℝ`. -/
theorem dFun_id_apply (t : ℝ) (v : Fin 1 → ℝ) : dFun 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t) t v = v 0 := by
  show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t) t (v 0) = v 0
  rw [mfderiv_eq_fderiv, fderiv_fun_id]; rfl

/-- Along `p = 1`, `θ|_L = p dq = dt`. -/
theorem pullback_lineP1 :
    pullbackOneForm 𝓘(ℝ, ℝ) (liouvilleForm 1) lineP1 = dFun 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t) := by
  funext t; refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) lineP1 t =
      (1 : ℝ →L[ℝ] ℝ).smulRight ((fun _ ↦ (1 : ℝ)), (0 : Fin 1 → ℝ)) := by
    rw [mfderiv_eq_fderiv]; exact (hasDerivAt_lineP1 t).hasFDerivAt.fderiv
  rw [dFun_id_apply]
  simp [pullbackOneForm, liouvilleForm, h1, lineP1]

/-- The zero section `q ↦ (q, 0)` of `T*ℝⁿ` has `θ|_L = 0`, so its Liouville class is 0. -/
theorem pullback_zeroSection (n : ℕ) :
    pullbackOneForm 𝓘(ℝ, Fin n → ℝ) (liouvilleForm n) (fun q ↦ (q, (0 : Fin n → ℝ))) = 0 := by
  funext q; ext v; simp [pullbackOneForm, liouvilleForm]

/-- The Liouville class of the zero section of `T*ℝⁿ` is zero. -/
theorem liouvilleClass_zeroSection (n : ℕ) :
    liouvilleClass 𝓘(ℝ, Fin n → ℝ) (liouvilleForm n) (fun q ↦ (q, (0 : Fin n → ℝ))) = 0 := by
  rw [liouvilleClass, pullback_zeroSection, Submodule.Quotient.mk_zero]

/-- On the zero section of `T*ℝⁿ` the action integrals are exactly the constants. -/
theorem isActionIntegral_zeroSection_iff (n : ℕ) (S : (Fin n → ℝ) → ℝ) :
    IsActionIntegral 𝓘(ℝ, Fin n → ℝ) (liouvilleForm n) (fun q ↦ (q, (0 : Fin n → ℝ))) S ↔
      ∃ c, S = fun _ ↦ c := by
  rw [IsActionIntegral, pullback_zeroSection]
  constructor
  · rintro ⟨hS, hd⟩
    have hz : ∀ x, fderiv ℝ S x = 0 := fun x ↦ by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have h := congrArg (fun a : (Fin n → ℝ) [⋀^Fin 1]→L[ℝ] ℝ ↦ a ![v]) (congrFun hd x)
      simpa [dFun, mfderiv_eq_fderiv] using h
    exact ⟨S 0, funext fun x ↦
      is_const_of_fderiv_eq_zero (mdifferentiable_iff_differentiable.1 hS) hz x 0⟩
  · rintro ⟨c, rfl⟩
    exact ⟨mdifferentiable_const, funext fun x ↦ by
      refine ContinuousAlternatingMap.ext fun v ↦ ?_
      simp only [dFun, mfderiv_const]; rfl⟩

/-- Along `p = 1` the action integral is `S(t) = t` (`dS = p dq`); with the opposite sign it
fails. -/
theorem isActionIntegral_lineP1 :
    IsActionIntegral 𝓘(ℝ, ℝ) (liouvilleForm 1) lineP1 (fun t ↦ t) :=
  ⟨mdifferentiable_id, pullback_lineP1.symm⟩

/-- A 2-form `alternatizeUncurryFin f` evaluates as `f a ![b] - f b ![a]`. -/
theorem alternatizeUncurryFin_two {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V →L[ℝ] V [⋀^Fin 1]→L[ℝ] W) (a b : V) :
    ContinuousAlternatingMap.alternatizeUncurryFin f ![a, b] = f a ![b] - f b ![a] := by
  have h0 : Fin.removeNth 0 ![a, b] = ![b] := by funext j; fin_cases j; rfl
  have h1 : Fin.removeNth 1 ![a, b] = ![a] := by funext j; fin_cases j; rfl
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, h0, h1]
  simp [sub_eq_add_neg]

/-- `θ` as a continuous linear function of the point `(u, v)`. -/
def canonicalOneFormCLM (k : ℤ) (s : ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := canonicalOneForm k s
      map_add' := fun x y ↦ by
        ext v; simp [canonicalOneForm, thetaK, thetaSigma]; ring
      map_smul' := fun c x ↦ by
        ext v; simp [canonicalOneForm, thetaK, thetaSigma]; ring }

/-- (3.26)–(3.28) against (3.7): `dθ = ω = (k/π) ω_k + i(σ/π) ω_σ`, i.e. `dθ_k = ω_k` and
`dθ_σ = ω_σ`. -/
theorem extDeriv_canonicalOneForm (k : ℤ) (s : ℂ) (w : ℂ × ℂ) :
    extDeriv (canonicalOneForm k s) w = omega k s := by
  have e : canonicalOneForm k s = ⇑(canonicalOneFormCLM k s) := rfl
  rw [extDeriv, e, ContinuousLinearMap.fderiv]
  ext v
  have hv : v = ![v 0, v 1] := by funext j; fin_cases j <;> rfl
  rw [hv, alternatizeUncurryFin_two]
  simp [canonicalOneFormCLM, canonicalOneForm, thetaK, thetaSigma, omega, omegaK, omegaSigma,
    alternatizeUncurryFin_two]
  ring

/-- The form `θ` on `ℂ²` is smooth. -/
theorem contDiff_canonicalOneForm (k : ℤ) (s : ℂ) : ContDiff ℝ ∞ (canonicalOneForm k s) :=
  (canonicalOneFormCLM k s).contDiff

/-- At a nonzero level `k` the form `ω` is nondegenerate. -/
theorem eq_zero_of_omega_eq_zero {k : ℤ} (hk : k ≠ 0) (s : ℂ) (v : ℂ × ℂ)
    (hv : ∀ w, omega k s ![v, w] = 0) : v = 0 := by
  have key (x y : ℝ) (h₁ : (k / π : ℂ) * x + Complex.I * sigma s / π * y = 0)
      (h₂ : -((k / π : ℂ) * y) + Complex.I * sigma s / π * x = 0) : x = 0 ∧ y = 0 := by
    have h3 : (k / π : ℂ) * ((x ^ 2 + y ^ 2 : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination (x : ℂ) * h₁ - (y : ℂ) * h₂
    have h4 : x ^ 2 + y ^ 2 = 0 := by
      simpa [hk, Real.pi_ne_zero, -Complex.ofReal_add, -Complex.ofReal_pow] using mul_eq_zero.1 h3
    constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
  obtain ⟨h5, h6⟩ := key v.1.re v.1.im
    (by simpa [omega, omegaK, omegaSigma, alternatizeUncurryFin_two] using hv (0, -1))
    (by simpa [omega, omegaK, omegaSigma, alternatizeUncurryFin_two] using hv (0, -Complex.I))
  obtain ⟨h7, h8⟩ := key v.2.re v.2.im
    (by simpa [omega, omegaK, omegaSigma, alternatizeUncurryFin_two] using hv (1, 0))
    (by simpa [omega, omegaK, omegaSigma, alternatizeUncurryFin_two] using hv (Complex.I, 0))
  exact Prod.ext (Complex.ext h5 h6) (Complex.ext h7 h8)

/-- The `u`-line `u ↦ (u, 0)` in `ℂ²`. -/
def uLine : ℂ → ℂ × ℂ := ContinuousLinearMap.inl ℝ ℂ ℂ

theorem mfderiv_uLine (u : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) uLine u = ContinuousLinearMap.inl ℝ ℂ ℂ := by
  rw [mfderiv_eq_fderiv]; exact (ContinuousLinearMap.inl ℝ ℂ ℂ).fderiv

/-- `θ` vanishes along the `u`-line. -/
theorem pullback_uLine (k : ℤ) (s : ℂ) :
    pullbackOneForm 𝓘(ℝ, ℂ) (canonicalOneForm k s) uLine = 0 := by
  funext u; ext v
  simp [pullbackOneForm, canonicalOneForm, thetaK, thetaSigma, uLine]

/-- At a nonzero level the `u`-line `v = 0` is an exact Lagrangian immersion into `(ℂ², ω, θ)`. -/
theorem isExactLagrangianImmersion_uLine {k : ℤ} (hk : k ≠ 0) (s : ℂ) :
    IsExactLagrangianImmersion 𝓘(ℝ, ℂ) (fun _ ↦ omega k s) (canonicalOneForm k s) uLine := by
  refine ⟨.of_const (eq_zero_of_omega_eq_zero hk s) ?_ (fun u ↦ ?_) ?_ fun u v w ↦ ?_,
    fun _ ↦ (contDiff_canonicalOneForm k s).contDiffAt,
    fun _ ↦ .of_forall (extDeriv_canonicalOneForm k s), ?_⟩
  · exact contMDiff_iff_contDiff.2 (ContinuousLinearMap.inl ℝ ℂ ℂ).contDiff
  · rw [mfderiv_uLine]; exact fun a b h ↦ congrArg Prod.fst h
  · rw [Module.finrank_prod, two_mul]
  · rw [mfderiv_uLine]
    show omega k s ![((v : ℂ), (0 : ℂ)), ((w : ℂ), (0 : ℂ))] = 0
    simp [omega, omegaK, omegaSigma, alternatizeUncurryFin_two]
  · rw [liouvilleClass, pullback_uLine, Submodule.Quotient.mk_zero]

/-- Non-instance: a constant map is not a Lagrangian immersion (its differential is zero). -/
theorem not_isExactLagrangianImmersion_const (k : ℤ) (s : ℂ) :
    ¬IsExactLagrangianImmersion 𝓘(ℝ, ℂ) (fun _ ↦ omega k s) (canonicalOneForm k s)
      (fun _ : ℂ ↦ (0 : ℂ × ℂ)) := by
  intro hL
  have h0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun _ : ℂ ↦ (0 : ℂ × ℂ)) 0 (0 : ℂ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun _ : ℂ ↦ (0 : ℂ × ℂ)) 0 (1 : ℂ) := by
    simp only [mfderiv_const]; rfl
  exact (zero_ne_one : (0 : ℂ) ≠ 1) (hL.injective_mfderiv 0 h0)

/-- `u ↦ (u, 0)`, `E → E × F`, is an immersion in Mathlib's sense (`Manifold.IsImmersion`). -/
theorem isImmersion_inl {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, E × F) ∞ (ContinuousLinearMap.inl ℝ E F) := by
  refine Manifold.IsImmersionOfComplement.isImmersion (F := F) fun x ↦ ?_
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    (ContinuousLinearMap.inl ℝ E F).continuous.continuousAt (ContinuousLinearEquiv.refl ℝ _)
    (chartAt E x) (chartAt (E × F) _) (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _) ?_
  intro y _
  simp [chartAt_self_eq]

/-- The `u`-line is a Mathlib immersion. -/
theorem isImmersion_uLine : Manifold.IsImmersion 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ uLine :=
  isImmersion_inl

/-- `θ = p dq` on `T*ℝⁿ` as a continuous linear function of the point `(q, p)`. -/
def liouvilleFormCLM (n : ℕ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := liouvilleForm n
      map_add' := fun x y ↦ by
        ext v; simp [liouvilleForm, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext v; simp [liouvilleForm, Finset.mul_sum, mul_assoc] }

/-- The form `dp ∧ dq` on `T*ℝⁿ`. -/
def liouvilleTwoForm (n : ℕ) : ((Fin n → ℝ) × (Fin n → ℝ)) [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (liouvilleFormCLM n)

theorem extDeriv_liouvilleForm (n : ℕ) :
    extDeriv (liouvilleForm n) = fun _ ↦ liouvilleTwoForm n := by
  have e : liouvilleForm n = ⇑(liouvilleFormCLM n) := rfl
  funext q
  rw [extDeriv, e, ContinuousLinearMap.fderiv, liouvilleTwoForm]

theorem liouvilleTwoForm_apply (n : ℕ) (v w : (Fin n → ℝ) × (Fin n → ℝ)) :
    liouvilleTwoForm n ![v, w] = ∑ i, v.2 i * w.1 i - ∑ i, w.2 i * v.1 i := by
  rw [liouvilleTwoForm, alternatizeUncurryFin_two]
  simp [liouvilleFormCLM, liouvilleForm]

theorem eq_zero_of_liouvilleTwoForm (n : ℕ) (v : (Fin n → ℝ) × (Fin n → ℝ))
    (hv : ∀ w, liouvilleTwoForm n ![v, w] = 0) : v = 0 := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simpa [Pi.single_apply] using (liouvilleTwoForm_apply n v (0, Pi.single i 1)).symm.trans (hv _)
  · simpa [Pi.single_apply] using (liouvilleTwoForm_apply n v (Pi.single i 1, 0)).symm.trans (hv _)

/-- The zero section `q ↦ (q, 0)` of `T*ℝⁿ` is an exact Lagrangian immersion for
`(dθ, θ)`, `θ = p dq`. -/
theorem isExactLagrangianImmersion_zeroSection (n : ℕ) :
    IsExactLagrangianImmersion 𝓘(ℝ, Fin n → ℝ) (extDeriv (liouvilleForm n)) (liouvilleForm n)
      (fun q ↦ (q, (0 : Fin n → ℝ))) := by
  have hd : ∀ q, mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ))
      (fun q ↦ (q, (0 : Fin n → ℝ))) q = ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin n → ℝ) :=
    fun q ↦ by
      rw [mfderiv_eq_fderiv]
      exact (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin n → ℝ)).hasFDerivAt.fderiv
  rw [extDeriv_liouvilleForm]
  refine ⟨.of_const (eq_zero_of_liouvilleTwoForm n) ?_ (fun q ↦ ?_) ?_ fun q v w ↦ ?_,
    fun _ ↦ (liouvilleFormCLM n).contDiff.contDiffAt,
    fun _ ↦ .of_forall fun z ↦ congrFun (extDeriv_liouvilleForm n) z, liouvilleClass_zeroSection n⟩
  · exact contMDiff_iff_contDiff.2 (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin n → ℝ)).contDiff
  · rw [hd]; exact fun a b h ↦ congrArg Prod.fst h
  · rw [Module.finrank_prod, two_mul]
  · rw [hd]
    exact (liouvilleTwoForm_apply n (v, 0) (w, 0)).trans (by simp)

/-- The zero section of `T*ℝⁿ` is a Mathlib immersion. -/
theorem isImmersion_zeroSection (n : ℕ) :
    Manifold.IsImmersion 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) ∞
      (fun q : Fin n → ℝ ↦ (q, (0 : Fin n → ℝ))) :=
  isImmersion_inl (E := Fin n → ℝ) (F := Fin n → ℝ)

/-- The rotation `J(q₀, q₁) = (q₁, -q₀)` of `ℝ²`: antisymmetric and nonzero. -/
def rotJ : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi ![proj 1, -proj 0]

/-- The graph `q ↦ (q, J q)` of `J` in `T*ℝ²`. -/
def graphJ : (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).prod rotJ

theorem mfderiv_graphJ (q : Fin 2 → ℝ) :
    mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) graphJ q =
      (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).prod rotJ := by
  rw [mfderiv_eq_fderiv]; exact ((ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).prod rotJ).fderiv

/-- Non-instance failing only isotropy: the graph of `J` in `T*ℝ²` is a smooth half-dimensional
immersion, but `dθ(e₀ + J e₀, e₁ + J e₁) = -2 ≠ 0`, so it is not Lagrangian for `dθ`. -/
theorem not_isLagrangianImmersion_graphJ :
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∞ graphJ ∧
      (∀ q, Function.Injective
        (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) graphJ q)) ∧
      2 * Module.finrank ℝ (Fin 2 → ℝ) = Module.finrank ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ∧
      ¬IsLagrangianImmersion 𝓘(ℝ, Fin 2 → ℝ) (extDeriv (liouvilleForm 2)) graphJ := by
  refine ⟨contMDiff_iff_contDiff.2 ((ContinuousLinearMap.id ℝ _).prod rotJ).contDiff,
    fun q ↦ ?_, by rw [Module.finrank_prod, two_mul], fun hL ↦ ?_⟩
  · rw [mfderiv_graphJ]; exact fun a b h ↦ congrArg Prod.fst h
  · have h := hL.isotropic 0 (Pi.single 0 1) (Pi.single 1 1)
    rw [mfderiv_graphJ] at h
    replace h : extDeriv (liouvilleForm 2) (graphJ 0) ![(Pi.single 0 1, rotJ (Pi.single 0 1)),
        (Pi.single 1 1, rotJ (Pi.single 1 1))] = 0 := h
    have e : liouvilleForm 2 = ⇑(liouvilleFormCLM 2) := rfl
    rw [extDeriv, e, ContinuousLinearMap.fderiv, alternatizeUncurryFin_two] at h
    simp [liouvilleFormCLM, liouvilleForm, rotJ, Fin.sum_univ_two] at h
    norm_num at h

/-- Along `p = 1` the form `θ|_L = dt` is nonzero but exact, so the Liouville class is zero. -/
theorem liouvilleClass_lineP1 :
    pullbackOneForm 𝓘(ℝ, ℝ) (liouvilleForm 1) lineP1 ≠ 0 ∧
      liouvilleClass 𝓘(ℝ, ℝ) (liouvilleForm 1) lineP1 = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have := congrArg (fun α : ℝ → (ℝ [⋀^Fin 1]→L[ℝ] ℝ) ↦ α 0 ![1]) h
    simp only [pullback_lineP1, dFun_id_apply] at this
    simp at this
  · rw [liouvilleClass, Submodule.Quotient.mk_eq_zero, pullback_lineP1]
    exact Submodule.subset_span ⟨fun t ↦ t, mdifferentiable_id, rfl⟩

/-- The step curve `t ↦ (t, 1_{t>0})` in `T*ℝ`. -/
def stepCurve : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  fun t ↦ (fun _ ↦ t, fun _ ↦ if 0 < t then 1 else 0)

/-- Non-instance: along the step curve `θ` pulls back to `1_{t>0} dt`, which has no primitive
(derivatives have the intermediate value property), so the Liouville class is nonzero. -/
theorem liouvilleClass_stepCurve_ne_zero :
    liouvilleClass 𝓘(ℝ, ℝ) (liouvilleForm 1) stepCurve ≠ 0 := by
  rw [liouvilleClass, Ne, Submodule.Quotient.mk_eq_zero]
  intro h
  have key : ∀ α ∈ exactOneForms (N := ℝ) (F := ℝ) 𝓘(ℝ, ℝ),
      ∃ S : ℝ → ℝ, Differentiable ℝ S ∧ ∀ t, α t ![1] = deriv S t := by
    intro α hα
    induction hα using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨S, hS, rfl⟩ := hx
      refine ⟨S, mdifferentiable_iff_differentiable.1 hS, fun t ↦ ?_⟩
      show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) S t (1 : ℝ) = deriv S t
      rw [mfderiv_eq_fderiv]; rfl
    | zero => exact ⟨fun _ ↦ 0, differentiable_const _, fun t ↦ by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨S, hS, hSx⟩ := hx
      obtain ⟨T, hT, hTy⟩ := hy
      exact ⟨fun y ↦ S y + T y, hS.add hT, fun t ↦ by
        rw [deriv_fun_add (hS t) (hT t)]; simp [hSx, hTy]⟩
    | smul c x _ hx =>
      obtain ⟨S, hS, hSx⟩ := hx
      exact ⟨fun y ↦ c * S y, hS.const_mul c, fun t ↦ by
        rw [deriv_const_mul c (hS t)]; simp [hSx]⟩
  obtain ⟨S, hS, hSd⟩ := key _ h
  have hval : ∀ t, pullbackOneForm 𝓘(ℝ, ℝ) (liouvilleForm 1) stepCurve t ![1] =
      if 0 < t then 1 else 0 := by
    intro t
    by_cases ht : 0 < t
    · have he : stepCurve =ᶠ[𝓝 t] lineP1 := by
        filter_upwards [lt_mem_nhds ht] with y hy
        simp [stepCurve, lineP1, hy]
      have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) stepCurve t =
          (1 : ℝ →L[ℝ] ℝ).smulRight ((fun _ ↦ (1 : ℝ)), (0 : Fin 1 → ℝ)) := by
        rw [mfderiv_eq_fderiv, he.fderiv_eq]; exact (hasDerivAt_lineP1 t).hasFDerivAt.fderiv
      simp [pullbackOneForm, liouvilleForm, hd, stepCurve, ht]
    · simp [pullbackOneForm, liouvilleForm, stepCurve, ht]
  have h0 : deriv S (-1) = 0 := by rw [← hSd, hval]; norm_num
  have h1 : deriv S 1 = 1 := by rw [← hSd, hval]; norm_num
  obtain ⟨t, -, ht⟩ := (Set.ordConnected_univ.image_deriv fun x _ ↦ hS x).out
    ⟨-1, trivial, h0⟩ ⟨1, trivial, h1⟩ (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
  rw [← hSd, hval] at ht
  split_ifs at ht <;> norm_num at ht

/-- Degenerate: an exact Lagrangian with vanishing `θ|_L` (the `u`-line) satisfies the
Bohr–Sommerfeld condition at every `ħ`. -/
theorem isBohrSommerfeld_uLine (k : ℤ) (s : ℂ) (ħ : ℝ) :
    IsBohrSommerfeld 𝓘(ℝ, ℂ) (canonicalOneForm k s) uLine ħ :=
  fun _ _ _ ↦ ⟨0, by simp [loopPeriod, pullback_uLine]⟩

/-- The unit circle `t ↦ (cos 2πt, sin 2πt)` in `T*ℝ`, a loop of period 1. -/
def circleLoop (t : ℝ) : (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  (fun _ ↦ Real.cos (2 * π * t), fun _ ↦ Real.sin (2 * π * t))

theorem hasDerivAt_circleLoop (t : ℝ) : HasDerivAt circleLoop
    ((fun _ ↦ -Real.sin (2 * π * t) * (2 * π * 1)), (fun _ ↦ Real.cos (2 * π * t) * (2 * π * 1)))
      t :=
  (hasDerivAt_pi.2 fun _ ↦ ((hasDerivAt_id' (x := t)).const_mul (2 * π)).cos).prodMk
    (hasDerivAt_pi.2 fun _ ↦ ((hasDerivAt_id' (x := t)).const_mul (2 * π)).sin)

/-- Test (harmonic oscillator): `∮ p dq = −π` around the unit circle of `T*ℝ` (counterclockwise,
minus the enclosed area). -/
theorem loopPeriod_circleLoop :
    loopPeriod 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) (liouvilleForm 1) id circleLoop = -π := by
  have hd : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) circleLoop t (1 : ℝ) =
      ((fun _ ↦ -Real.sin (2 * π * t) * (2 * π * 1)),
        (fun _ ↦ Real.cos (2 * π * t) * (2 * π * 1))) := fun t ↦ by
    rw [mfderiv_eq_fderiv]; exact (hasDerivAt_circleLoop t).deriv
  unfold loopPeriod
  rw [intervalIntegral.integral_congr (g := fun t ↦ -(2 * π) * Real.sin (2 * π * t) ^ 2)
    fun t _ ↦ by
      dsimp only
      rw [pullbackOneForm, hd t, mfderiv_id]
      change liouvilleForm 1 (circleLoop t) ![((fun _ ↦ -Real.sin (2 * π * t) * (2 * π * 1)),
        (fun _ ↦ Real.cos (2 * π * t) * (2 * π * 1)))] = _
      simp [liouvilleForm, circleLoop]
      ring]
  have hsub : ∫ t in (0 : ℝ)..1, Real.sin (2 * π * t) ^ 2 =
      (2 * π)⁻¹ • ∫ x in 2 * π * 0..2 * π * 1, Real.sin x ^ 2 :=
    intervalIntegral.integral_comp_mul_left (fun x ↦ Real.sin x ^ 2)
      (show (2 * π : ℝ) ≠ 0 by positivity)
  rw [intervalIntegral.integral_const_mul, hsub, integral_sin_sq, smul_eq_mul, neg_mul,
    mul_inv_cancel_left₀ (show (2 * π : ℝ) ≠ 0 by positivity)]
  simp only [mul_zero, mul_one, Real.sin_zero, Real.cos_zero, Real.sin_two_pi, Real.cos_two_pi]
  ring

/-- Non-instance: at `ħ = 1` the unit circle gives `(1/2πħ)∮p dq = −1/2 ∉ ℤ`, so `T*ℝ` is not
Bohr–Sommerfeld at `ħ = 1`; the rule `∮ = 2πħ(n + 1/2)` needs the Maslov term. -/
theorem not_isBohrSommerfeld_one :
    ¬IsBohrSommerfeld 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) (liouvilleForm 1) id 1 := by
  intro h
  have hper : Function.Periodic circleLoop 1 := fun t ↦ by
    simp [circleLoop, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∞ circleLoop :=
    contMDiff_iff_contDiff.2 <|
      (contDiff_pi.2 fun _ ↦ Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).prodMk
        (contDiff_pi.2 fun _ ↦ Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  obtain ⟨m, hm⟩ := h circleLoop hper hsm
  rw [loopPeriod_circleLoop] at hm
  change -π = 2 * π * 1 * (m : ℝ) at hm
  have h1 : ((2 * m + 1 : ℤ) : ℝ) * π = 0 := by push_cast; linear_combination -hm
  have h2 : (2 * m + 1 : ℤ) = 0 := by
    exact_mod_cast (mul_eq_zero.1 h1).resolve_right Real.pi_ne_zero
  omega

/-- The `u`-line of `(ℂ², ω, θ)` is a Lagrangian immersion along which `θ` vanishes, so
every `ħ` is admissible for it. -/
theorem isAdmissible_uLine {k : ℤ} (hk : k ≠ 0) (s : ℂ) (ħ : ℝ) :
    IsAdmissible 𝓘(ℝ, ℂ) (fun _ ↦ omega k s) (canonicalOneForm k s) uLine ħ :=
  ⟨(isExactLagrangianImmersion_uLine hk s).1, isBohrSommerfeld_uLine k s ħ⟩

/-- The `u`-line of `(ℂ², ω, θ)` is quantizable (at `ħ = 1`). -/
theorem isQuantizable_uLine {k : ℤ} (hk : k ≠ 0) (s : ℂ) :
    IsQuantizable 𝓘(ℝ, ℂ) (fun _ ↦ omega k s) (canonicalOneForm k s) uLine :=
  ⟨(isExactLagrangianImmersion_uLine hk s).1, 1, one_ne_zero, isBohrSommerfeld_uLine k s 1⟩

/-- The constant map `ℂ → ℂ²` satisfies the bare period condition at `ħ = 1`: its differential
is zero, so every period vanishes. -/
theorem isBohrSommerfeld_const :
    IsBohrSommerfeld 𝓘(ℝ, ℂ) (canonicalOneForm 1 1) (fun _ : ℂ ↦ (0 : ℂ × ℂ)) 1 :=
  fun _ _ _ ↦ ⟨0, by
    have h0 : ∀ (x : ℂ) (v : Fin 1 → ℂ), pullbackOneForm 𝓘(ℝ, ℂ) (canonicalOneForm 1 1)
        (fun _ : ℂ ↦ (0 : ℂ × ℂ)) x v = 0 := fun x v ↦ by
      rw [pullbackOneForm]
      refine (ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ v).trans ?_
      exact ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 1)
        (by simp only [Function.comp_apply, mfderiv_const]; rfl)
    simp [loopPeriod, h0]⟩

/-- Non-instance: `ħ = 1` is not admissible for the constant map `ℂ → ℂ²`, though its periods
all vanish (`isBohrSommerfeld_const`): its differential is zero, so it is no immersion. -/
theorem not_isAdmissible_const :
    ¬IsAdmissible 𝓘(ℝ, ℂ) (fun _ ↦ omega 1 1) (canonicalOneForm 1 1)
      (fun _ : ℂ ↦ (0 : ℂ × ℂ)) 1 := by
  rintro ⟨hL, -⟩
  have h0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun _ : ℂ ↦ (0 : ℂ × ℂ)) 0 (0 : ℂ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun _ : ℂ ↦ (0 : ℂ × ℂ)) 0 (1 : ℂ) := by
    simp only [mfderiv_const]; rfl
  exact (zero_ne_one : (0 : ℂ) ≠ 1) (hL.injective_mfderiv 0 h0)

/-- Non-instance: the constant map `ℂ → ℂ²` is not quantizable, though its periods all vanish. -/
theorem not_isQuantizable_const :
    ¬IsQuantizable 𝓘(ℝ, ℂ) (fun _ ↦ omega 1 1) (canonicalOneForm 1 1)
      (fun _ : ℂ ↦ (0 : ℂ × ℂ)) := by
  rintro ⟨hL, -⟩
  have h0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun _ : ℂ ↦ (0 : ℂ × ℂ)) 0 (0 : ℂ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun _ : ℂ ↦ (0 : ℂ × ℂ)) 0 (1 : ℂ) := by
    simp only [mfderiv_const]; rfl
  exact (zero_ne_one : (0 : ℂ) ≠ 1) (hL.injective_mfderiv 0 h0)

/-- Characterisation: the clause `ħ ≠ 0` of `IsQuantizable` may be dropped: at `ħ = 0` every
period vanishes, and then the condition holds at `ħ = 1` too. -/
theorem isQuantizable_iff_exists {E E' H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E' H) {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {𝕜 : Type*} [RCLike 𝕜] (Ω : E → E [⋀^Fin 2]→L[ℝ] 𝕜) (θ : E → E [⋀^Fin 1]→L[ℝ] 𝕜)
    (ι : N → E) :
    IsQuantizable I Ω θ ι ↔ IsLagrangianImmersion I Ω ι ∧ ∃ ħ : ℝ, IsBohrSommerfeld I θ ι ħ := by
  refine ⟨fun ⟨hL, ħ, _, hB⟩ ↦ ⟨hL, ħ, hB⟩, fun ⟨hL, ħ, hB⟩ ↦ ?_⟩
  by_cases hħ : ħ = 0
  · subst hħ
    refine ⟨hL, 1, one_ne_zero, fun γ hp hs ↦ ?_⟩
    obtain ⟨m, hm⟩ := hB γ hp hs
    exact ⟨0, by rw [hm]; simp⟩
  · exact ⟨hL, ħ, hħ, hB⟩

section Circle

open Complex

/-- Winding: for a `C¹` loop `z` in the unit circle of `ℂ`, `∫₀¹ Im z · Re z' = π k`, `k ∈ ℤ`. -/
theorem exists_integral_im_mul_deriv_re {z : ℝ → ℂ} (hz : ContDiff ℝ 1 z) (h1 : ∀ t, ‖z t‖ = 1)
    (hper : z 1 = z 0) :
    ∃ k : ℤ, ∫ t in (0 : ℝ)..1, (z t).im * (deriv z t).re = π * k := by
  have hz0 : ∀ t, z t ≠ 0 := fun t h ↦ by simpa [h] using h1 t
  have hdc : Continuous (deriv z) := hz.continuous_deriv le_rfl
  have hd : ∀ t, HasDerivAt z (deriv z t) t :=
    fun t ↦ ((hz.differentiable one_ne_zero) t).hasDerivAt
  set w : ℝ → ℂ := fun t ↦ deriv z t / z t with hw
  have hwc : Continuous w := hdc.div hz.continuous hz0
  set A : ℝ → ℂ := fun u ↦ ∫ t in (0 : ℝ)..u, w t with hA
  have hAd : ∀ u, HasDerivAt A (w u) u := fun u ↦ (hwc.integral_hasStrictDerivAt 0 u).hasDerivAt
  set F : ℝ → ℂ := fun t ↦ z t * exp (-A t) with hF
  have hFd : ∀ t, HasDerivAt F 0 t := fun t ↦ by
    refine ((hd t).mul ((hAd t).neg.cexp)).congr_deriv ?_
    have hzw : z t * w t = deriv z t := mul_div_cancel₀ _ (hz0 t)
    linear_combination (-exp (-A t)) * hzw
  have hFc : F 1 = F 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hFd t).differentiableAt) (fun t ↦ (hFd t).deriv) 1 0
  have hA0 : A 0 = 0 := by simp [hA]
  have hexp : exp (-A 1) = 1 := by
    simp only [hF, hA0, neg_zero, exp_zero, mul_one, ← hper] at hFc
    exact (mul_eq_left₀ (hz0 1)).1 hFc
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 hexp
  have hsq : ∫ t in (0 : ℝ)..1, z t * deriv z t = 0 := by
    have : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ z t ^ 2 / 2) (z t * deriv z t) t :=
      fun t _ ↦ by exact (((hd t).pow 2).div_const 2).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this
      ((hz.continuous.mul hdc).intervalIntegrable _ _), hper, sub_self]
  have hpt : ∀ t, (z t).im * (deriv z t).re = ((z t * deriv z t).im - (w t).im) / 2 := fun t ↦ by
    have hn1 : (z t).re ^ 2 + (z t).im ^ 2 = 1 := by
      have := h1 t
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one] at this
      linarith
    simp only [hw, div_im, mul_im, normSq_apply]
    rw [show (z t).re * (z t).re + (z t).im * (z t).im = 1 by nlinarith]
    simp only [div_one]; ring
  have hint : ∫ t in (0 : ℝ)..1, (z t).im * (deriv z t).re =
      ((∫ t in (0 : ℝ)..1, z t * deriv z t).im - (A 1).im) / 2 := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
      (f := fun x ↦ (z x * deriv z x).im) (g := fun x ↦ (w x).im)
      ((continuous_im.comp (hz.continuous.mul hdc)).intervalIntegrable _ _)
      ((continuous_im.comp hwc).intervalIntegrable _ _)]
    congr 2
    · exact (imCLM.intervalIntegral_comp_comm ((hz.continuous.mul hdc).intervalIntegrable _ _))
    · exact (imCLM.intervalIntegral_comp_comm (hwc.intervalIntegrable _ _))
  refine ⟨n, ?_⟩
  rw [hint, hsq, show A 1 = -(n * (2 * π * I)) by rw [← hn, neg_neg]]
  simp; ring

attribute [local instance] finrank_real_complex_fact'

/-- `w ↦ (R Re w, R Im w)`, `ℂ → T*ℝ`. -/
def circleCLM (R : ℝ) : ℂ →L[ℝ] (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  (ContinuousLinearMap.pi fun _ ↦ R • reCLM).prod (ContinuousLinearMap.pi fun _ ↦ R • imCLM)

/-- The circle `L_R` of radius `R` in `T*ℝ` (`q = R cos φ`, `p = R sin φ`), parametrised by
Mathlib's `Circle`. -/
def circleOfRadius (R : ℝ) (z : Circle) : (Fin 1 → ℝ) × (Fin 1 → ℝ) := circleCLM R z

theorem contMDiff_circleOfRadius (R : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∞ (circleOfRadius R) :=
  (circleCLM R).contDiff.contMDiff.comp contMDiff_coe_sphere

/-- Along a smooth loop `γ` of `Circle`, `(ι*θ)(γ') = R² Im z · Re z'` for `z = γ` in `ℂ`. -/
theorem pullback_circleOfRadius_apply (R : ℝ) {γ : ℝ → Circle}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ) (t : ℝ) :
    pullbackOneForm (𝓡 1) (liouvilleForm 1) (circleOfRadius R) (γ t)
        ![mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t (1 : ℝ)] =
      R ^ 2 * ((γ t : ℂ).im * (deriv (fun t ↦ (γ t : ℂ)) t).re) := by
  have hz : ContDiff ℝ ∞ (fun t ↦ (γ t : ℂ)) :=
    contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hγ)
  have hd : HasDerivAt (circleOfRadius R ∘ γ) (circleCLM R (deriv (fun t ↦ (γ t : ℂ)) t)) t :=
    (circleCLM R).hasFDerivAt.comp_hasDerivAt t
      ((hz.differentiable (by simp)) t).hasDerivAt
  have hc : mfderiv (𝓡 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) (circleOfRadius R) (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t (1 : ℝ)) = circleCLM R (deriv (fun t ↦ (γ t : ℂ)) t) := by
    refine (mfderiv_comp_apply t ((contMDiff_circleOfRadius R).mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp)) (1 : ℝ)).symm.trans ?_
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    exact one_smul ℝ _
  change liouvilleForm 1 (circleOfRadius R (γ t))
    ![mfderiv (𝓡 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) (circleOfRadius R) (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t (1 : ℝ))] = _
  rw [hc]
  simp [liouvilleForm, circleOfRadius, circleCLM]
  ring

theorem loopPeriod_circleOfRadius (R : ℝ) {γ : ℝ → Circle} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ) :
    loopPeriod (𝓡 1) (liouvilleForm 1) (circleOfRadius R) γ =
      R ^ 2 * ∫ t in (0 : ℝ)..1, (γ t : ℂ).im * (deriv (fun t ↦ (γ t : ℂ)) t).re := by
  rw [loopPeriod, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ ↦ pullback_circleOfRadius_apply R hγ t

/-- Test (as we read it, differs from the print): the circle `L_R` of radius `R` in `T*ℝ`, enclosing area `πR²`, satisfies
the Bohr–Sommerfeld condition (3.25) at `ħ` iff `πR² ∈ 2πħℤ`. The `+ 1/2` of the harmonic
oscillator rule `∮ p dq = 2πħ(n + 1/2)` is the Maslov term of (3.19), not part of (3.25). -/
theorem isBohrSommerfeld_circleOfRadius_iff (R ħ : ℝ) :
    IsBohrSommerfeld (𝓡 1) (liouvilleForm 1) (circleOfRadius R) ħ ↔
      ∃ m : ℤ, π * R ^ 2 = 2 * π * ħ * m := by
  constructor
  · intro h
    let γ : ℝ → Circle := fun t ↦ Circle.exp (2 * π * t)
    have hper : Function.Periodic γ 1 := fun t ↦ by
      simp only [γ, mul_add, mul_one]; exact Circle.periodic_exp _
    have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ :=
      contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
    have hd : ∀ t, HasDerivAt (fun t ↦ (γ t : ℂ)) (exp (↑(2 * π * t) * I) * (2 * π * I)) t :=
      fun t ↦ (((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp.mul_const I).cexp.congr_deriv
        (by simp only [id]; push_cast; ring)
    obtain ⟨m, hm⟩ := h γ hper hsm
    rw [loopPeriod_circleOfRadius R hsm] at hm
    rw [intervalIntegral.integral_congr (g := fun t ↦ -(2 * π) * Real.sin (2 * π * t) ^ 2)
      fun t _ ↦ by
        rw [(hd t).deriv]
        simp only [γ, Circle.coe_exp, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
        simp
        ring] at hm
    have hsub : ∫ t in (0 : ℝ)..1, Real.sin (2 * π * t) ^ 2 =
        (2 * π)⁻¹ • ∫ x in 2 * π * 0..2 * π * 1, Real.sin x ^ 2 :=
      intervalIntegral.integral_comp_mul_left (fun x ↦ Real.sin x ^ 2)
        (show (2 * π : ℝ) ≠ 0 by positivity)
    rw [intervalIntegral.integral_const_mul, hsub, integral_sin_sq, smul_eq_mul] at hm
    simp only [mul_zero, mul_one, Real.sin_zero, Real.cos_zero, Real.sin_two_pi,
      Real.cos_two_pi] at hm
    refine ⟨-m, ?_⟩
    change _ = (2 * π * ħ * m : ℝ) at hm
    field_simp at hm
    push_cast
    linear_combination -hm / 2
  · rintro ⟨m, hm⟩ γ hper hsm
    have hz : ContDiff ℝ ∞ (fun t ↦ (γ t : ℂ)) :=
      contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hsm)
    obtain ⟨k, hk⟩ := exists_integral_im_mul_deriv_re (hz.of_le (by simp))
      (fun t ↦ Circle.norm_coe _) (by simpa using congrArg (fun z : Circle ↦ (z : ℂ)) (hper 0))
    refine ⟨m * k, ?_⟩
    rw [loopPeriod_circleOfRadius R hsm, hk]
    change _ = (2 * π * ħ * ((m * k : ℤ) : ℝ) : ℝ)
    push_cast
    linear_combination (k : ℝ) * hm

/-- The standard loop `t ↦ e^{2πit}` of `Circle`, of period `1`. -/
def expLoop (t : ℝ) : Circle := Circle.exp (2 * π * t)

theorem periodic_expLoop : Function.Periodic expLoop 1 := fun t ↦ by
  simp only [expLoop, mul_add, mul_one]; exact Circle.periodic_exp _

theorem contMDiff_expLoop : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ expLoop :=
  contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff

/-- Along `e^{2πit}`, `(ι*θ)(γ') = -2πR² sin²(2πt)` on the circle of radius `R`. -/
theorem pullback_circleOfRadius_expLoop (R t : ℝ) :
    pullbackOneForm (𝓡 1) (liouvilleForm 1) (circleOfRadius R) (expLoop t)
        ![mfderiv 𝓘(ℝ, ℝ) (𝓡 1) expLoop t (1 : ℝ)] =
      R ^ 2 * (-(2 * π) * Real.sin (2 * π * t) ^ 2) := by
  have hd : HasDerivAt (fun t ↦ (expLoop t : ℂ)) (exp (↑(2 * π * t) * I) * (2 * π * I)) t :=
    (((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp.mul_const I).cexp.congr_deriv
      (by simp only [id]; push_cast; ring)
  have h : (expLoop t : ℂ).im * (exp (↑(2 * π * t) * I) * (2 * π * I)).re =
      -(2 * π) * Real.sin (2 * π * t) ^ 2 := by
    simp only [expLoop, Circle.coe_exp, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    simp
    ring
  rw [pullback_circleOfRadius_apply R contMDiff_expLoop t, hd.deriv, h]

theorem injective_circleCLM {R : ℝ} (hR : R ≠ 0) : Function.Injective (circleCLM R) := by
  intro a b h
  have h1 := congrFun (congrArg Prod.fst h) 0
  have h2 := congrFun (congrArg Prod.snd h) 0
  simp [circleCLM, hR] at h1 h2
  exact Complex.ext h1 h2

theorem injective_mfderiv_circleOfRadius {R : ℝ} (hR : R ≠ 0) (z : Metric.sphere (0 : ℂ) 1) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ))
      (circleCLM R ∘ ((↑) : Metric.sphere (0 : ℂ) 1 → ℂ)) z) := by
  have hs := injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) z
  simp only [mvfderiv, ContinuousLinearMap.coe_comp] at hs
  rw [mfderiv_comp z (((circleCLM R).contDiff (n := 1)).contMDiff.mdifferentiableAt one_ne_zero)
    ((contMDiff_coe_sphere (n := 1)).mdifferentiableAt one_ne_zero), mfderiv_eq_fderiv,
    (circleCLM R).fderiv]
  intro a b h
  refine hs.of_comp (injective_circleCLM hR h)

/-- The circle of radius `R` in `T*ℝ` is Lagrangian for `dθ` (it is one-dimensional). -/
theorem isLagrangianImmersion_circleOfRadius {R : ℝ} (hR : R ≠ 0) :
    IsLagrangianImmersion (𝓡 1) (extDeriv (liouvilleForm 1)) (circleOfRadius R) := by
  rw [extDeriv_liouvilleForm]
  refine .of_const (eq_zero_of_liouvilleTwoForm 1) (contMDiff_circleOfRadius R)
    (fun z ↦ injective_mfderiv_circleOfRadius hR z) (by simp) fun z v w ↦ ?_
  · set D : EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
      mfderiv (𝓡 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) (circleOfRadius R) z
    refine (liouvilleTwoForm 1).toAlternatingMap.map_linearDependent _ fun hli ↦ ?_
    have h2 : LinearIndependent ℝ (![v, w] : Fin 2 → EuclideanSpace ℝ (Fin 1)) :=
      LinearIndependent.of_comp D.toLinearMap (by
        convert hli using 1
        all_goals first | rfl | (funext i; fin_cases i <;> rfl))
    have := h2.fintype_card_le_finrank
    simp at this

/-- Non-instance: the circle of radius `R ≠ 0` in `T*ℝ` has nonzero Liouville class, since its
period `∮ p dq = -πR²` is nonzero while every exact form has zero periods. -/
theorem liouvilleClass_circleOfRadius_ne_zero {R : ℝ} (hR : R ≠ 0) :
    liouvilleClass (𝓡 1) (liouvilleForm 1) (circleOfRadius R) ≠ 0 := by
  rw [liouvilleClass, Ne, Submodule.Quotient.mk_eq_zero]
  intro h
  have key : ∀ α ∈ exactOneForms (N := Circle) (F := ℝ) (𝓡 1), ∃ S : ℝ → ℝ, S 1 = S 0 ∧
      ∀ t, HasDerivAt S (α (expLoop t) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 1) expLoop t (1 : ℝ)]) t := by
    intro α hα
    induction hα using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨S, hS, rfl⟩ := hx
      refine ⟨S ∘ expLoop, by simpa using congrArg S (periodic_expLoop 0), fun t ↦ ?_⟩
      have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) expLoop t :=
        contMDiff_expLoop.mdifferentiableAt (by simp)
      have hc := mfderiv_comp_apply t (hS (expLoop t)) hγd (1 : ℝ)
      rw [mfderiv_eq_fderiv] at hc
      have h := (mdifferentiableAt_iff_differentiableAt.1 ((hS (expLoop t)).comp t hγd)).hasDerivAt
      exact h.congr_deriv hc
    | zero => exact ⟨fun _ ↦ 0, rfl, fun t ↦ by simpa using hasDerivAt_const t (0 : ℝ)⟩
    | add x y _ _ hx hy =>
      obtain ⟨S, hS1, hS⟩ := hx
      obtain ⟨T, hT1, hT⟩ := hy
      exact ⟨fun t ↦ S t + T t, by simp [hS1, hT1], fun t ↦ (hS t).add (hT t)⟩
    | smul c x _ hx =>
      obtain ⟨S, hS1, hS⟩ := hx
      exact ⟨fun t ↦ c * S t, by simp [hS1], fun t ↦ (hS t).const_mul c⟩
  obtain ⟨S, hS1, hS⟩ := key _ h
  have hS' : ∀ t, HasDerivAt S (R ^ 2 * (-(2 * π) * Real.sin (2 * π * t) ^ 2)) t := fun t ↦ by
    simpa only [pullback_circleOfRadius_expLoop] using hS t
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ ↦ hS' t) (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hsub : ∫ t in (0 : ℝ)..1, Real.sin (2 * π * t) ^ 2 =
      (2 * π)⁻¹ • ∫ x in 2 * π * 0..2 * π * 1, Real.sin x ^ 2 :=
    intervalIntegral.integral_comp_mul_left (fun x ↦ Real.sin x ^ 2)
      (show (2 * π : ℝ) ≠ 0 by positivity)
  rw [hS1, sub_self, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hsub, integral_sin_sq, smul_eq_mul] at hint
  simp only [mul_zero, mul_one, Real.sin_zero, Real.cos_zero, Real.sin_two_pi,
    Real.cos_two_pi] at hint
  field_simp at hint
  exact hR (by simpa [Real.pi_ne_zero] using hint)

/-- Non-instance (Lagrangian, not exact): the unit circle of `T*ℝ` is a Lagrangian immersion for
`dθ`, `θ = p dq`, but not an exact one: its Liouville class is nonzero. -/
theorem not_isExactLagrangianImmersion_circleOfRadius_one :
    IsLagrangianImmersion (𝓡 1) (extDeriv (liouvilleForm 1)) (circleOfRadius 1) ∧
      ¬IsExactLagrangianImmersion (𝓡 1) (extDeriv (liouvilleForm 1)) (liouvilleForm 1)
        (circleOfRadius 1) :=
  ⟨isLagrangianImmersion_circleOfRadius one_ne_zero,
    fun h ↦ liouvilleClass_circleOfRadius_ne_zero one_ne_zero h.liouvilleClass_eq_zero⟩

/-- Model: the circle `q² + p² = 4` of `T*ℝ`, a Lagrangian immersion for `dθ`, `θ = p dq`, with
nonzero Liouville class (`liouvilleClass_circleOfRadius_ne_zero`).
Catalogue: qt-def-exact-lagrangian-immersion. -/
theorem isLagrangian_circleTwo :
    IsLagrangianImmersion (𝓡 1) (extDeriv (liouvilleForm 1)) (circleOfRadius 2) :=
  isLagrangianImmersion_circleOfRadius two_ne_zero

end Circle

/-- The loop `ι ∘ γ` on `[0, 1]` as a Mathlib `Path`, for `γ` of period `1`. -/
def loopPath {E N' : Type*} [TopologicalSpace E] {ι : N' → E} {γ : ℝ → N'}
    (hc : Continuous (ι ∘ γ)) (hper : Function.Periodic γ 1) : Path (ι (γ 0)) (ι (γ 0)) where
  toFun t := ι (γ t)
  continuous_toFun := hc.comp continuous_subtype_val
  source' := rfl
  target' := by simpa using congrArg ι (hper 0)

/-- `loopPeriod` agrees with Mathlib's `curveIntegral` of `θ`, read as `E →L[ℝ] 𝕜`, along the
loop `ι ∘ γ` in `E`, for `ι` of class `C¹` and `γ` smooth of period `1`. -/
theorem loopPeriod_eq_curveIntegral {E E' H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E' H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {𝕜 : Type*} [RCLike 𝕜] (θ : E → E [⋀^Fin 1]→L[ℝ] 𝕜) {ι : N → E}
    (hι : ContMDiff I 𝓘(ℝ, E) 1 ι) {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hper : Function.Periodic γ 1) :
    loopPeriod I θ ι γ =
      curveIntegral (fun x ↦ (ContinuousAlternatingMap.ofSubsingleton ℝ E 𝕜 0).symm (θ x))
        (loopPath (hι.continuous.comp hγ.continuous) hper) := by
  rw [loopPeriod, curveIntegral_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hιd := hι.mdifferentiableAt (x := γ t) one_ne_zero
  have hγd := hγ.mdifferentiableAt (x := t) (by simp)
  have hc := mfderiv_comp_apply t hιd hγd (1 : ℝ)
  rw [mfderiv_eq_fderiv] at hc
  have hd : HasDerivAt (ι ∘ γ) (mfderiv I 𝓘(ℝ, E) ι (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))) t := by
    have h := (mdifferentiableAt_iff_differentiableAt.1 (hιd.comp t hγd)).hasDerivAt
    exact h.congr_deriv hc
  have heq : EqOn (loopPath (hι.continuous.comp hγ.continuous) hper).extend (ι ∘ γ) (Icc 0 1) :=
    fun s hs ↦ Path.extend_apply _ hs
  rw [curveIntegralFun_def, derivWithin_congr heq (heq ht),
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht), heq ht]
  rw [pullbackOneForm]
  exact congrArg (θ (ι (γ t))) (funext fun i ↦ by fin_cases i; rfl)

section Superposition

variable {G B : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace B]

theorem continuous_proj (P : PrincipalBundle G B) : Continuous P.proj :=
  continuous_iff_continuousAt.2 fun p ↦ by
    obtain ⟨e, he, -⟩ := P.exists_trivialization (P.proj p)
    exact e.continuousAt_proj (e.mem_source.2 he)

variable {n : ℕ} {α : Type*} [Fintype α]

/-- The half-density `∑ g ψ` for functions `g` of the position and half-densities `ψ`. -/
def superpose (P : PrincipalBundle (GL (Fin n) ℝ) B) (ψ : α → P.halfDensities)
    (g : α → C(B, ℂ)) : P.halfDensities :=
  ⟨∑ a, (g a).comp ⟨P.proj, continuous_proj P⟩ * (ψ a : C(P.E, ℂ)),
    Submodule.sum_mem _ fun a _ γ p ↦ by
      simp only [ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        P.proj_smul, (ψ a).2 γ p]
      ring⟩

/-- The half-density `∑ ψ e^{iS/ħ} e^{iπη/4}`. -/
def leadingTerm (P : PrincipalBundle (GL (Fin n) ℝ) B) (ψ : α → P.halfDensities)
    (S : α → C(B, ℂ)) (η : α → ℤ) (ħ : ℝ) : P.halfDensities :=
  superpose P ψ fun a ↦ ⟨fun x ↦ Complex.exp (Complex.I * S a x / ħ) *
    Complex.exp (Complex.I * π * η a / 4), by fun_prop⟩

theorem leadingTerm_apply (P : PrincipalBundle (GL (Fin n) ℝ) B) (ψ : α → P.halfDensities)
    (S : α → C(B, ℂ)) (η : α → ℤ) (ħ : ℝ) (p : P.E) :
    (leadingTerm P ψ S η ħ : C(P.E, ℂ)) p =
      wkbSum (fun a ↦ (ψ a : C(P.E, ℂ)) p) (fun a ↦ S a (P.proj p)) η ħ := by
  simp only [leadingTerm, superpose, wkbSum, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- A wave function may be equal to its leading term. -/
theorem exists_leadingTerm_eq (P : PrincipalBundle (GL (Fin n) ℝ) B) (ψ : α → P.halfDensities)
    (S : α → C(B, ℂ)) (η : α → ℤ) (p : P.E) :
    ∃ r : α → ℝ → ℂ, (∀ a, r a =O[𝓝[>] 0] fun ħ ↦ ħ) ∧
      ∀ᶠ ħ in 𝓝[>] 0, (leadingTerm P ψ S η ħ : C(P.E, ℂ)) p =
        wkbSum (fun a ↦ (ψ a : C(P.E, ℂ)) p + r a ħ) (fun a ↦ S a (P.proj p)) η ħ :=
  ⟨fun _ _ ↦ 0, fun _ ↦ Asymptotics.isBigO_zero _ _, .of_forall fun ħ ↦ by
    rw [leadingTerm_apply]; simp only [add_zero]⟩

end Superposition

section Lines

open ComplementaryLemmas.HalfDensity

/-- The form `ω` in coordinates. -/
theorem omega_apply (k : ℤ) (s : ℂ) (v w : ℂ × ℂ) : omega k s ![v, w] =
    (k / π : ℂ) *
        ((v.2.re * w.1.re - w.2.re * v.1.re + v.1.im * w.2.im - w.1.im * v.2.im : ℝ) : ℂ) +
      (Complex.I * sigma s / π) *
        ((v.2.re * w.1.im - w.2.re * v.1.im + w.1.re * v.2.im - v.1.re * w.2.im : ℝ) : ℂ) := by
  simp [omega, omegaK, omegaSigma, alternatizeUncurryFin_two]
  ring

/-- The position map `(u, v) ↦ u` of `ℂ²` is smooth. -/
theorem contMDiff_fst_complex :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (Prod.fst : ℂ × ℂ → ℂ) :=
  contMDiff_iff_contDiff.2 contDiff_fst

/-- The fibres `u = const` of the position map of `ℂ²` are isotropic for `ω`: together with their
dimension this makes the positions `u` a real polarization. -/
theorem omega_eq_zero_of_mfderiv_fst_eq_zero (k : ℤ) (s : ℂ) (z v w : ℂ × ℂ)
    (hv : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (Prod.fst : ℂ × ℂ → ℂ) z v = 0)
    (hw : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (Prod.fst : ℂ × ℂ → ℂ) z w = 0) :
    omega k s ![v, w] = 0 := by
  have hd : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (Prod.fst : ℂ × ℂ → ℂ) z =
      ContinuousLinearMap.fst ℝ ℂ ℂ := by
    rw [mfderiv_eq_fderiv]; exact hasFDerivAt_fst.fderiv
  rw [hd] at hv hw
  have hv' : v.1 = 0 := hv
  have hw' : w.1 = 0 := hw
  simp [omega_apply, hv', hw']

/-- The horizontal line `u ↦ (u, c)` in `ℂ²`, `c` real. -/
def hSheet (c : ℝ) : ℂ → ℂ × ℂ := fun u ↦ (u, (c : ℂ))

theorem mfderiv_hSheet (c : ℝ) (u : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (hSheet c) u = ContinuousLinearMap.inl ℝ ℂ ℂ := by
  rw [mfderiv_eq_fderiv]
  exact ((hasFDerivAt_id u).prodMk (hasFDerivAt_const _ u)).fderiv

/-- The action integral along `v = c`: `S(u) = c ((k/π) Re u + i (σ/π) Im u)`. -/
def linPhase (k : ℤ) (s : ℂ) (c : ℝ) : ℂ →L[ℝ] ℂ :=
  c • ((k / π : ℂ) • (Complex.ofRealCLM ∘L Complex.reCLM) +
    (Complex.I * sigma s / π) • (Complex.ofRealCLM ∘L Complex.imCLM))

/-- `dS = θ|_L` along the line `v = c`, for each constant of integration. -/
theorem isActionIntegral_hSheet (k : ℤ) (s : ℂ) (c : ℝ) (t : ℂ) :
    IsActionIntegral 𝓘(ℝ, ℂ) (canonicalOneForm k s) (hSheet c) fun u ↦ linPhase k s c u + t := by
  refine ⟨mdifferentiable_iff_differentiable.2 ((linPhase k s c).differentiable.add_const t), ?_⟩
  funext u
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hS : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun u ↦ linPhase k s c u + t) u = linPhase k s c := by
    rw [mfderiv_eq_fderiv]; exact ((linPhase k s c).hasFDerivAt.add_const t).fderiv
  rw [dFun, pullbackOneForm, hS, mfderiv_hSheet]
  simp [linPhase, canonicalOneForm, thetaK, thetaSigma, hSheet]
  ring

/-- At a nonzero level the line `v = c` is an exact Lagrangian immersion into `(ℂ², ω, θ)`. -/
theorem isExactLagrangianImmersion_hSheet {k : ℤ} (hk : k ≠ 0) (s : ℂ) (c : ℝ) :
    IsExactLagrangianImmersion 𝓘(ℝ, ℂ) (fun _ ↦ omega k s) (canonicalOneForm k s) (hSheet c) := by
  refine ⟨.of_const (eq_zero_of_omega_eq_zero hk s) ?_ (fun u ↦ ?_) ?_ fun u v w ↦ ?_,
    fun _ ↦ (contDiff_canonicalOneForm k s).contDiffAt,
    fun _ ↦ .of_forall (extDeriv_canonicalOneForm k s), ?_⟩
  · exact contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)
  · rw [mfderiv_hSheet]; exact fun a b h ↦ congrArg Prod.fst h
  · rw [Module.finrank_prod, two_mul]
  · rw [mfderiv_hSheet]
    exact (omega_apply k s (v, 0) (w, 0)).trans (by simp)
  · have h := isActionIntegral_hSheet k s c 0
    rw [liouvilleClass, Submodule.Quotient.mk_eq_zero, ← h.2]
    exact Submodule.subset_span ⟨_, h.1, rfl⟩

/-- The map `t ↦ ω((y, 0), (0, t))`. -/
def omegaLine (k : ℤ) (s : ℂ) (y : ℂ) : ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t ↦ omega k s ![(y, 0), (0, t)]
      map_add' := fun a b ↦ by simp only [omega_apply]; simp; ring
      map_smul' := fun a b ↦ by simp only [omega_apply]; simp; ring }

/-- The function `ω((y, 0), (0, g v))` of the point `(u, v)`. -/
def lineEquation (k : ℤ) (s : ℂ) (g : ℂ → ℂ) (y : ℂ) (z : ℂ × ℂ) : ℂ := omegaLine k s y (g z.2)

/-- On a line `v = c` the Hamiltonian vector field of this function is constant. -/
theorem fderiv_lineEquation (k : ℤ) (s : ℂ) {g : ℂ → ℂ} (y : ℂ) {r : ℝ} {z : ℂ × ℂ}
    (hg : HasDerivAt g r z.2) (w : ℂ × ℂ) :
    fderiv ℝ (lineEquation k s g y) z w = omega k s ![(r • y, 0), w] := by
  have h1 : HasFDerivAt g
      ((ContinuousLinearMap.toSpanSingleton ℂ (r : ℂ)).restrictScalars ℝ) z.2 :=
    hg.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (lineEquation k s g y) _ z :=
    (omegaLine k s y).hasFDerivAt.comp z (h1.comp z hasFDerivAt_snd)
  rw [h2.fderiv]
  change omega k s ![(y, 0), (0, w.2 • (r : ℂ))] = _
  simp only [omega_apply]
  simp
  ring

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The polynomial with the simple roots `c`. -/
def rootPoly (c : α → ℝ) (v : ℂ) : ℂ := ∏ b, (v - c b)

theorem hasDerivAt_rootPoly (c : α → ℝ) (a : α) : HasDerivAt (rootPoly c)
    ((∏ b ∈ Finset.univ.erase a, (c a - c b) : ℝ) : ℂ) (c a) := by
  have h : HasDerivAt (rootPoly c) (∑ i, (∏ j ∈ Finset.univ.erase i, ((c a : ℂ) - c j)) • (1 : ℂ))
      (c a) :=
    HasDerivAt.fun_finsetProd fun i _ ↦ (hasDerivAt_id (c a : ℂ)).sub_const _
  refine h.congr_deriv ?_
  rw [Finset.sum_eq_single a]
  · push_cast
    simp
  · intro b _ hb
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hb.symm, Finset.mem_univ a⟩) (sub_self _),
      zero_smul]
  · simp

omit [DecidableEq α] in
theorem contDiff_rootPoly (c : α → ℝ) : ContDiff ℝ ∞ (rootPoly c) :=
  contDiff_prod fun _ _ ↦ contDiff_id.sub contDiff_const

variable {n : ℕ} {h : Module.finrank ℝ ℂ = n}

/-- Example: the lines `v = c` in `ℂ²` for finitely many real numbers `c`. Their amplitudes are
constant multiples `ψ` of `|du|^{1/2}`, and their phases are linear. -/
def lines {k : ℤ} (hk : k ≠ 0) (s : ℂ) {c : α → ℝ} (hc : Function.Injective c)
    (ψ : α → (Bundle.frameBundle ℂ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type) h).halfDensities)
    (hψ : ∀ a, ∃ z : ℂ, (ψ a : C(_, ℂ)) = liftHalf h (fun _ ↦ z) continuous_const)
    (t : α → ℂ) (η : α → ℤ) :
    WKBAnsatz 𝓘(ℝ, ℂ) ℂ h (fun _ ↦ omega k s) (canonicalOneForm k s) α where
  sheet a := hSheet (c a)
  position_sheet _ _ := rfl
  sheet_ne a b hab x h := hab (hc (Complex.ofReal_injective (congrArg Prod.snd h)))
  isExactLagrangianImmersion a := isExactLagrangianImmersion_hSheet hk s (c a)
  contMDiffAt_position _ _ := contMDiff_fst_complex.contMDiffAt
  isotropic_position _ _ := .of_forall fun z v w ↦ omega_eq_zero_of_mfderiv_fst_eq_zero k s z v w
  equations := range (lineEquation k s (rootPoly c))
  contDiffAt_equation := by
    rintro _ ⟨y, rfl⟩ a x
    exact ((omegaLine k s y).contDiff.comp ((contDiff_rootPoly c).comp contDiff_snd)).contDiffAt
  equation_sheet := by
    rintro _ ⟨y, rfl⟩ a x
    have : rootPoly c (c a) = 0 := Finset.prod_eq_zero (Finset.mem_univ a) (sub_self _)
    simp [lineEquation, hSheet, this]
  mem_range_mfderiv a x v hv := by
    set r := ∏ b ∈ Finset.univ.erase a, (c a - c b) with hr
    have hr0 : r ≠ 0 := Finset.prod_ne_zero_iff.2 fun b hb ↦
      sub_ne_zero.2 fun h ↦ (Finset.ne_of_mem_erase hb) (hc h).symm
    have h1 (y : ℂ) : omega k s ![(r • y, 0), v] = 0 :=
      (fderiv_lineEquation k s y (z := hSheet (c a) x) (hasDerivAt_rootPoly c a) v).symm.trans
        (hv _ ⟨y, rfl⟩)
    have h2 : ((0 : ℂ), v.2) = 0 := eq_zero_of_omega_eq_zero hk s _ fun w ↦ by
      have h3 := h1 (r⁻¹ • w.1)
      rw [smul_inv_smul₀ hr0] at h3
      simp only [omega_apply] at h3 ⊢
      simp at h3 ⊢
      linear_combination -h3
    rw [mfderiv_hSheet]
    exact ⟨v.1, Prod.ext rfl (congrArg Prod.snd h2).symm⟩
  phase a u := linPhase k s (c a) u + t a
  isActionIntegral a := isActionIntegral_hSheet k s (c a) (t a)
  amplitude a := ψ a
  isSmoothDensity_amplitude a := by
    obtain ⟨z, hz⟩ := hψ a
    rw [hz]
    exact liftHalf_isSmoothDensity h _ contDiff_const
  solvesTransportEquation := by
    rintro _ ⟨y, rfl⟩ a
    obtain ⟨z, hz⟩ := hψ a
    refine ⟨fun _ ↦ (∏ b ∈ Finset.univ.erase a, (c a - c b)) • y, fun x w ↦ ?_, ?_⟩
    · rw [mfderiv_hSheet]
      exact (fderiv_lineEquation k s y (z := hSheet (c a) x) (hasDerivAt_rootPoly c a) w).symm
    · rw [hz]
      exact isInvariantDensity_of_fderiv (φ := fun _ ↦ z) (differentiable_const z) (fun _ ↦ rfl)
        (Y := fun _ ↦ (∏ b ∈ Finset.univ.erase a, (c a - c b)) • y) fun x ↦ by simp
  maslov := η
  wave := leadingTerm _ ψ (fun a ↦ ⟨fun u ↦ linPhase k s (c a) u + t a, by fun_prop⟩) η
  wave_eq := exists_leadingTerm_eq _ ψ _ η

variable (h)

/-- One branch over `ℂ`: the line `v = 0` of `(ℂ², ω, θ)` at a nonzero level `k`, with the constant
phase `c`, a constant multiple `ψ` of `|du|^{1/2}` as amplitude and the Maslov index `η`. -/
def oneBranch (k : ℤ) (s : ℂ)
    (ψ : (Bundle.frameBundle ℂ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type) h).halfDensities) (c : ℂ)
    (η : ℤ) (hk : k ≠ 0 := by decide)
    (hψ : ∃ z : ℂ, (ψ : C(_, ℂ)) = liftHalf h (fun _ ↦ z) continuous_const := by exact ⟨1, rfl⟩) :
    WKBAnsatz 𝓘(ℝ, ℂ) ℂ h (fun _ ↦ omega k s) (canonicalOneForm k s) Unit :=
  lines hk s (c := fun _ ↦ 0) (Function.injective_of_subsingleton _) (fun _ ↦ ψ) (fun _ ↦ hψ)
    (fun _ ↦ c) fun _ ↦ η

theorem linPhase_zero (k : ℤ) (s u : ℂ) : linPhase k s 0 u = 0 := by simp [linPhase]

/-- Phase and Maslov conventions: one branch with phase `c` and `η = 2` has the leading term
`e^{ic/ħ} · e^{iπ/2} · ψ = i e^{ic/ħ} ψ`. -/
theorem waveFunction_oneBranch (k : ℤ) (s : ℂ)
    (ψ : (Bundle.frameBundle ℂ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type) h).halfDensities) (c : ℂ)
    (ħ : ℝ) (p : (Bundle.frameBundle ℂ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type) h).E) (hk : k ≠ 0)
    (hψ : ∃ z : ℂ, (ψ : C(_, ℂ)) = liftHalf h (fun _ ↦ z) continuous_const) :
    (oneBranch h k s ψ c 2 hk hψ).waveFunction ħ p =
      Complex.exp (Complex.I * c / ħ) * Complex.I * (ψ : C(_, ℂ)) p := by
  have h : Complex.I * π * ((2 : ℤ) : ℂ) / 4 = π / 2 * Complex.I := by push_cast; ring
  simp only [WKBAnsatz.waveFunction, wkbSum, oneBranch, lines, Finset.univ_unique,
    Finset.sum_singleton, h, Complex.exp_pi_div_two_mul_I, linPhase_zero, zero_add]
  ring

/-- The half-density `|du|^{1/2}` on `ℂ`. -/
def TwoSheetModel.lebesgueHalfT : C((Bundle.frameBundle ℂ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type)
    Complex.finrank_real_complex).E, ℂ) :=
  liftHalf Complex.finrank_real_complex (fun _ ↦ 1) continuous_const

theorem TwoSheetModel.lebesgueHalfT_mem : TwoSheetModel.lebesgueHalfT ∈
    (Bundle.frameBundle ℂ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type)
      Complex.finrank_real_complex).halfDensities :=
  liftHalf_mem _ _ _

/-- Model: two branches over `ℂ` in `(ℂ², ω, θ)` at `k = 1`, `s = 1`, on the Lagrangian lines
`v = 0` and `v = 1`. The action integrals are `S_a(u) = a (Re u / π + i (σ/π) Im u)` for `a = 0, 1`,
the amplitude is `|du|^{1/2}`, and the Maslov indices are `0` and `2`.
Catalogue: qt-def-wkb-approximation-with-maslov-correction. -/
def twoSheetWKB_prepWitness : WKBAnsatz 𝓘(ℝ, ℂ) ℂ Complex.finrank_real_complex
    (fun _ ↦ omega 1 1) (canonicalOneForm 1 1) (Fin 2) :=
  lines one_ne_zero 1 (c := fun a ↦ (a.val : ℝ))
    (fun _ _ h ↦ Fin.ext (Nat.cast_injective (R := ℝ) h))
    (fun _ ↦ ⟨TwoSheetModel.lebesgueHalfT, TwoSheetModel.lebesgueHalfT_mem⟩) (fun _ ↦ ⟨1, rfl⟩)
    (fun _ ↦ 0) ![0, 2]

/-- The two branches of `twoSheetWKB_prepWitness` lie on distinct sheets.
Catalogue: qt-def-wkb-approximation-with-maslov-correction. -/
theorem twoSheetWKB_prepWitness_sheet_ne :
    twoSheetWKB_prepWitness.sheet 0 ≠ twoSheetWKB_prepWitness.sheet 1 := fun h ↦ by
  have := congrArg Prod.snd (congrFun h 0)
  simp [twoSheetWKB_prepWitness, lines, hSheet] at this

/-- The phase of branch `1` of `twoSheetWKB_prepWitness` is nonconstant: `S_1(1) = 1 / π ≠ 0`.
Catalogue: qt-def-wkb-approximation-with-maslov-correction. -/
theorem twoSheetWKB_prepWitness_phase_one :
    twoSheetWKB_prepWitness.phase 1 1 = 1 / π := by
  simp [twoSheetWKB_prepWitness, lines, linPhase]

end Lines

section General

variable {E E' H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {n : ℕ} {h : Module.finrank ℝ E' = n} {Ω : E → E [⋀^Fin 2]→L[ℝ] ℂ}
  {θ : E → E [⋀^Fin 1]→L[ℝ] ℂ} {α : Type*} [Fintype α] {q : E → N}

/-- Characterisation: the leading term is a half-density, `Z(p·g) = |det g|^{1/2} Z(p)`. -/
theorem waveFunction_smul (Z : WKBAnsatz I N h Ω θ α q) (ħ : ℝ) (g : GL (Fin n) ℝ)
    (p : (Bundle.frameBundle E' (TangentSpace I : N → Type _) h).E) :
    Z.waveFunction ħ (op g • p) =
      ((|(g : Matrix (Fin n) (Fin n) ℝ).det| ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Z.waveFunction ħ p := by
  simp only [WKBAnsatz.waveFunction, wkbSum,
    (Bundle.frameBundle E' (TangentSpace I : N → Type _) h).proj_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [(Z.isSmoothDensity_amplitude a).1 g p]; ring

/-- Degenerate: with no branches (`α` empty) the leading term is `0`. -/
theorem waveFunction_of_isEmpty [IsEmpty α] (Z : WKBAnsatz I N h Ω θ α q) (ħ : ℝ) :
    Z.waveFunction ħ = 0 := by
  funext p; simp [WKBAnsatz.waveFunction, wkbSum]

/-- Encoding (junk value): at `ħ = 0`, `x / 0 = 0` makes every phase factor `e^{iS/ħ}` equal to
`1`, so the leading term is `Σ_a ψ_a e^{iπη_a/4}`; the source has `ħ ≠ 0`. -/
theorem waveFunction_zero (Z : WKBAnsatz I N h Ω θ α q)
    (p : (Bundle.frameBundle E' (TangentSpace I : N → Type _) h).E) :
    Z.waveFunction 0 p =
      ∑ a, Z.amplitude a p * Complex.exp (Complex.I * π * Z.maslov a / 4) := by
  simp [WKBAnsatz.waveFunction, wkbSum]

/-- **The asymptotic formula.** If the phases are real, the wave function differs from
`∑ ψ e^{iS/ħ} e^{iπη/4}` by `O(ħ)`. -/
theorem isBigO_wave_sub_waveFunction (Z : WKBAnsatz I N h Ω θ α q)
    (hS : ∀ a x, (Z.phase a x).im = 0)
    (p : (Bundle.frameBundle E' (TangentSpace I : N → Type _) h).E) :
    (fun ħ ↦ (Z.wave ħ : C(_, ℂ)) p - Z.waveFunction ħ p) =O[𝓝[>] 0] fun ħ ↦ ħ := by
  obtain ⟨r, hr, he⟩ := Z.wave_eq p
  have h1 : (fun ħ ↦ (Z.wave ħ : C(_, ℂ)) p - Z.waveFunction ħ p) =ᶠ[𝓝[>] 0] fun ħ ↦
      ∑ a, r a ħ * (Complex.exp (Complex.I * Z.phase a
        ((Bundle.frameBundle E' (TangentSpace I) h).proj p) / ħ) *
          Complex.exp (Complex.I * π * Z.maslov a / 4)) := by
    filter_upwards [he] with ħ hħ
    rw [hħ, WKBAnsatz.waveFunction, wkbSum, wkbSum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  refine h1.trans_isBigO (IsBigO.fun_sum fun a _ ↦ ?_)
  refine IsBigO.trans (IsBigO.of_bound 1 (.of_forall fun ħ ↦ ?_)) (hr a)
  have h2 : Complex.I * Z.phase a ((Bundle.frameBundle E' (TangentSpace I) h).proj p) / ħ =
      ((Z.phase a ((Bundle.frameBundle E' (TangentSpace I) h).proj p)).re / ħ : ℝ) *
        Complex.I := by
    conv_lhs => rw [← Complex.re_add_im (Z.phase a _), hS]
    push_cast
    ring
  have h3 : Complex.I * π * Z.maslov a / 4 = ((π * Z.maslov a / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h2, h3, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
  simp

/-- The wave function at the position `x` has one term for each point of `L` over `x`: the branches
correspond to these points. -/
theorem bijOn_sheet (Z : WKBAnsatz I N h Ω θ α q) (x : N) :
    BijOn (fun a ↦ Z.sheet a x) univ {z | (∃ a, z ∈ range (Z.sheet a)) ∧ q z = x} := by
  refine ⟨fun a _ ↦ ⟨⟨a, x, rfl⟩, Z.position_sheet a x⟩, fun a _ b _ hab ↦ ?_, ?_⟩
  · by_contra hne
    exact Z.sheet_ne hne x hab
  · rintro z ⟨⟨a, y, rfl⟩, hx⟩
    rw [Z.position_sheet] at hx
    exact ⟨a, mem_univ a, by rw [hx]⟩

end General

section Schrodinger

open ComplementaryLemmas.HalfDensity ComplementaryLemmas.WKB

/-- The curve `p = P(q)` in `T*ℝ`. -/
def momentumCurve (P : ℝ → ℝ) (q : ℝ) : ℝ × ℝ := (q, P q)

variable {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P)

/-- The differential of this curve. -/
def momentumVelocity (P : ℝ → ℝ) (q : ℝ) : ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).prod (deriv P q • ContinuousLinearMap.id ℝ ℝ)

include hP in
theorem mfderiv_momentumCurve (q : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (momentumCurve P) q = momentumVelocity P q := by
  have h : HasFDerivAt (momentumCurve P) _ q :=
    (hasFDerivAt_id q).prodMk ((hP.differentiable (by simp)) q).hasFDerivAt
  rw [mfderiv_eq_fderiv, h.fderiv]
  refine ContinuousLinearMap.ext fun v ↦ Prod.ext rfl ?_
  change fderiv ℝ P q v = deriv P q • v
  rw [fderiv_eq_smul_deriv, smul_eq_mul, smul_eq_mul, mul_comm]

include hP in
/-- The action integral along `p = P(q)` is a primitive of `P`. -/
theorem isActionIntegral_momentumCurve {S : ℝ → ℝ} (hS : ∀ q, HasDerivAt S (P q) q) :
    IsActionIntegral 𝓘(ℝ, ℝ) cotangentOne (momentumCurve P) fun q ↦ (S q : ℂ) := by
  have h (q : ℝ) : HasFDerivAt (fun q ↦ (S q : ℂ)) _ q :=
    Complex.ofRealCLM.hasFDerivAt.comp q (hS q).hasFDerivAt
  refine ⟨mdifferentiable_iff_differentiable.2 fun q ↦ (h q).differentiableAt, ?_⟩
  funext q
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [dFun, mfderiv_eq_fderiv, (h q).fderiv, pullbackOneForm, mfderiv_momentumCurve hP]
  refine Eq.trans ?_ (cotangentOne_apply (momentumCurve P q)
    fun i ↦ momentumVelocity P q (v i)).symm
  simp [momentumVelocity, momentumCurve, mul_comm]

include hP in
theorem isExactLagrangianImmersion_momentumCurve {S : ℝ → ℝ} (hS : ∀ q, HasDerivAt S (P q) q) :
    IsExactLagrangianImmersion 𝓘(ℝ, ℝ) (fun _ ↦ cotangentTwo ℝ) cotangentOne (momentumCurve P) := by
  refine ⟨.of_const eq_zero_of_cotangentTwo ?_ (fun q ↦ ?_) ?_ fun q v w ↦ ?_,
    fun _ ↦ contDiff_cotangentOne.contDiffAt, fun _ ↦ .of_forall extDeriv_cotangentOne, ?_⟩
  · exact contMDiff_iff_contDiff.2 (contDiff_id.prodMk hP)
  · rw [mfderiv_momentumCurve hP]; exact fun a b h ↦ congrArg Prod.fst h
  · rw [Module.finrank_prod, two_mul]
  · rw [mfderiv_momentumCurve hP]
    refine (cotangentTwo_real_apply (v, deriv P q * v) (w, deriv P q * w)).trans ?_
    simp only [Complex.ofReal_eq_zero]
    ring
  · have h := isActionIntegral_momentumCurve hP hS
    rw [liouvilleClass, Submodule.Quotient.mk_eq_zero, ← h.2]
    exact Submodule.subset_span ⟨_, h.1, rfl⟩

/-- The function `p² - P(q)²`, the symbol of the operator `-ħ² Z'' - P² Z`. -/
def schrodingerSymbol (P : ℝ → ℝ) (z : ℝ × ℝ) : ℂ := ((z.2 ^ 2 - P z.1 ^ 2 : ℝ) : ℂ)

include hP in
theorem contDiff_schrodingerSymbol : ContDiff ℝ ∞ (schrodingerSymbol P) :=
  Complex.ofRealCLM.contDiff.comp ((contDiff_snd.pow 2).sub ((hP.comp contDiff_fst).pow 2))

include hP in
theorem fderiv_schrodingerSymbol (z w : ℝ × ℝ) : fderiv ℝ (schrodingerSymbol P) z w =
    ((2 * z.2 * w.2 - 2 * P z.1 * deriv P z.1 * w.1 : ℝ) : ℂ) := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ P z.1) _ z :=
    ((hP.differentiable (by simp)) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h2 : HasFDerivAt (schrodingerSymbol P) _ z :=
    Complex.ofRealCLM.hasFDerivAt.comp z ((hasFDerivAt_snd.pow 2).sub (h1.pow 2))
  rw [h2.fderiv]
  have h3 : fderiv ℝ P z.1 w.1 = w.1 * deriv P z.1 := by rw [fderiv_eq_smul_deriv, smul_eq_mul]
  simp [h3]
  ring

variable (h0 : ∀ q, 0 < P q) {S : ℝ → ℝ} (hS : ∀ q, HasDerivAt S (P q) q)

include hP h0 in
theorem contDiff_invSqrt : ContDiff ℝ ∞ fun q ↦ ((P q ^ (-1 / 2 : ℝ) : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (hP.rpow_const_of_ne fun q ↦ (h0 q).ne')

/-- The half-density `|dq|^{1/2} / √P` on the line. -/
def invSqrtHalf : (Bundle.frameBundle ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)
    (Module.finrank_self ℝ)).halfDensities :=
  ⟨liftHalf _ _ (contDiff_invSqrt hP h0).continuous, liftHalf_mem _ _ _⟩

include hP h0 in
theorem hasDerivAt_rpow (q : ℝ) : HasDerivAt (fun q ↦ ((P q ^ (-1 / 2 : ℝ) : ℝ) : ℂ))
    ((deriv P q * (-1 / 2) * P q ^ (-1 / 2 - 1 : ℝ) : ℝ) : ℂ) q :=
  (((hP.differentiable (by simp)) q).hasDerivAt.rpow_const (Or.inl (h0 q).ne')).ofReal_comp

/-- Example: the approximate solutions of the Schrödinger equation `-ħ² Z'' = P² Z` on the line, for
a function `P > 0` with primitive `S`. The Lagrangian submanifold `p² = P(q)²` has the branches
`p = P(q)` and `p = -P(q)`, with phases `S` and `-S`. The amplitude is `1 / √P`. -/
def schrodinger : WKBAnsatz 𝓘(ℝ, ℝ) ℝ (Module.finrank_self ℝ) (fun _ ↦ cotangentTwo ℝ)
    cotangentOne ℤˣ where
  sheet e := momentumCurve fun q ↦ (e : ℤ) * P q
  position_sheet _ _ := rfl
  sheet_ne a b hab x h := hab <| by
    have h1 : ((a : ℤ) : ℝ) * P x = (b : ℤ) * P x := congrArg Prod.snd h
    exact Units.ext (by exact_mod_cast mul_right_cancel₀ (h0 x).ne' h1)
  isExactLagrangianImmersion e := isExactLagrangianImmersion_momentumCurve
    (contDiff_const.mul hP) fun q ↦ (hS q).const_mul _
  contMDiffAt_position _ _ := contMDiff_fst_real.contMDiffAt
  isotropic_position _ _ := .of_forall isotropic_fst_real
  equations := {schrodingerSymbol P}
  contDiffAt_equation := by
    rintro _ rfl a x
    exact (contDiff_schrodingerSymbol hP).contDiffAt
  equation_sheet := by
    rintro _ rfl a x
    have ha : ((a : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast Int.isUnit_sq a.isUnit
    simp [schrodingerSymbol, momentumCurve, mul_pow, ha]
  mem_range_mfderiv a x v hv := by
    have ha : ((a : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast Int.isUnit_sq a.isUnit
    have h1 := (fderiv_schrodingerSymbol hP _ v).symm.trans (hv _ rfl)
    have h2 : (2 * P x) * ((a : ℤ) * v.2 - deriv P x * v.1) = 0 := by
      have h3 : 2 * ((a : ℤ) * P x) * v.2 - 2 * P x * deriv P x * v.1 = 0 := by exact_mod_cast h1
      linear_combination h3
    have h4 := (mul_eq_zero.1 h2).resolve_left (mul_pos two_pos (h0 x)).ne'
    rw [mfderiv_momentumCurve (contDiff_const.mul hP)]
    refine ⟨v.1, Prod.ext rfl ?_⟩
    change deriv (fun q ↦ ((a : ℤ) : ℝ) * P q) x * v.1 = v.2
    rw [deriv_const_mul_field]
    linear_combination (-(a : ℤ) : ℝ) * h4 + v.2 * ha
  phase e q := (((e : ℤ) * S q : ℝ) : ℂ)
  isActionIntegral e := isActionIntegral_momentumCurve (contDiff_const.mul hP) fun q ↦
    (hS q).const_mul _
  amplitude _ := invSqrtHalf hP h0
  isSmoothDensity_amplitude _ := liftHalf_isSmoothDensity _ _ (contDiff_invSqrt hP h0)
  solvesTransportEquation := by
    rintro _ rfl a
    have ha : ((a : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast Int.isUnit_sq a.isUnit
    have hY : ContDiff ℝ ∞ fun q ↦ (-2 * (a : ℤ) : ℝ) * P q := contDiff_const.mul hP
    refine ⟨fun q ↦ ((-2 * (a : ℤ) : ℝ) * P q : ℝ), fun q w ↦ ?_, ?_⟩
    · rw [mfderiv_momentumCurve (contDiff_const.mul hP)]
      refine (cotangentTwo_real_apply (momentumVelocity _ q _) w).trans
        (Eq.trans ?_ (fderiv_schrodingerSymbol hP _ w).symm)
      simp only [momentumVelocity, momentumCurve]
      have h1 : deriv (fun q ↦ ((a : ℤ) : ℝ) * P q) q = (a : ℤ) * deriv P q :=
        deriv_const_mul_field _
      have ha' : ((a : ℤ) : ℂ) ^ 2 = 1 := by exact_mod_cast ha
      simp [h1]
      linear_combination (-2 * P q * deriv P q * w.1 : ℂ) * ha'
    · refine (isInvariantDensity_line_iff (φ := fun q ↦ ((P q ^ (-1 / 2 : ℝ) : ℝ) : ℂ))
        ((contDiff_invSqrt hP h0).differentiable (by simp)) (fun _ ↦ rfl) hY fun q ↦ ?_).2
          fun q ↦ ?_
      · have ha0 : ((a : ℤ) : ℝ) ≠ 0 := fun h ↦ by simp [h] at ha
        exact mul_ne_zero (mul_ne_zero (by norm_num) ha0) (h0 q).ne'
      · rw [(hasDerivAt_rpow hP h0 q).deriv, deriv_const_mul_field,
          Real.rpow_sub_one (h0 q).ne']
        have h1 : (P q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (h0 q).ne'
        push_cast
        field_simp
        ring
  maslov _ := 0
  wave := leadingTerm _ (fun _ ↦ invSqrtHalf hP h0)
    (fun e : ℤˣ ↦ ⟨fun q ↦ (((e : ℤ) * S q : ℝ) : ℂ), by
      have := continuous_iff_continuousAt.2 fun q ↦ (hS q).continuousAt
      fun_prop⟩) fun _ ↦ 0
  wave_eq := exists_leadingTerm_eq _ _ _ _

/-- The leading term of this example is `2 cos(S/ħ) |dq|^{1/2} / √P`. For `P = 1` this is the
standing wave `2 cos(q/ħ)` of a free particle, a solution of `-ħ² Z'' = Z`. -/
theorem waveFunction_schrodinger (ħ : ℝ) (p : (Bundle.frameBundle ℝ
    (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) (Module.finrank_self ℝ)).E) :
    (schrodinger hP h0 hS).waveFunction ħ p =
      2 * Complex.cos ((S p.proj : ℝ) / ħ) * (invSqrtHalf hP h0 : C(_, ℂ)) p := by
  have hp : (Bundle.frameBundle ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)
    (Module.finrank_self ℝ)).proj p = p.proj := rfl
  have h1 : Complex.I * (S p.proj : ℝ) / ħ = ((S p.proj : ℝ) / ħ : ℂ) * Complex.I := by ring
  have h2 : -(Complex.I * (S p.proj : ℝ)) / ħ = -((S p.proj : ℝ) / ħ * Complex.I) := by ring
  rw [Complex.two_cos]
  simp [WKBAnsatz.waveFunction, wkbSum, schrodinger, UnitsInt.univ, hp]
  rw [h1, h2]
  ring

theorem eq_of_cotangentTwo_eq {u u' : ℝ × ℝ}
    (h : ∀ w, cotangentTwo ℝ ![u, w] = cotangentTwo ℝ ![u', w]) : u = u' := by
  refine sub_eq_zero.1 (eq_zero_of_cotangentTwo _ fun w ↦ ?_)
  have h1 := h w
  rw [cotangentTwo_real_apply, cotangentTwo_real_apply, Complex.ofReal_inj] at h1
  rw [cotangentTwo_real_apply, Complex.ofReal_eq_zero]
  simp only [Prod.snd_sub, Prod.fst_sub]
  linear_combination h1

/-- **The transport equation on the line.** The coefficient `φ` of the amplitude solves
`Y φ' + (1/2) Y' φ = 0`, where `Y` is the Hamiltonian vector field of an equation of `L`. -/
theorem amplitude_ode {α : Type} [Fintype α] (Z : WKBAnsatz 𝓘(ℝ, ℝ) ℝ (Module.finrank_self ℝ)
      (fun _ ↦ cotangentTwo ℝ) cotangentOne α) {f : ℝ × ℝ → ℂ} (hf : f ∈ Z.equations) {a : α}
    {Y : ℝ → ℝ} (hY : ContDiff ℝ ∞ Y) (hY0 : ∀ q, Y q ≠ 0)
    (hYf : ∀ q w, cotangentTwo ℝ ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (Z.sheet a) q (Y q), w] =
      fderiv ℝ f (Z.sheet a q) w) {φ : ℝ → ℂ} (hφ : Differentiable ℝ φ)
    (hψ : Z.amplitude a = liftHalf (Module.finrank_self ℝ) φ hφ.continuous) (q : ℝ) :
    Y q * deriv φ q + (1 / 2) * deriv Y q * φ q = 0 := by
  obtain ⟨Y', hY', hinv⟩ := Z.solvesTransportEquation f hf a
  have e : Y' = Y := funext fun q ↦ (Z.isExactLagrangianImmersion a).injective_mfderiv q
    (eq_of_cotangentTwo_eq fun w ↦ (hY' q w).trans (hYf q w).symm)
  rw [e, hψ] at hinv
  exact (isInvariantDensity_line_iff hφ (fun _ ↦ rfl) hY hY0).1 hinv q

/-- A curve in `T*ℝ` has an equation, so that the transport equation says something. -/
theorem equations_nonempty {α : Type} [Fintype α] (Z : WKBAnsatz 𝓘(ℝ, ℝ) ℝ (Module.finrank_self ℝ)
    (fun _ ↦ cotangentTwo ℝ) cotangentOne α) (a : α) : Z.equations.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h1 : Function.Surjective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (Z.sheet a) 0) := fun v ↦
    Z.mem_range_mfderiv a 0 v fun f hf ↦ by simp [h] at hf
  have h2 : Module.finrank ℝ (ℝ × ℝ) ≤ Module.finrank ℝ ℝ :=
    LinearMap.finrank_le_finrank_of_surjective
      (f := (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (Z.sheet a) 0 : ℝ →L[ℝ] ℝ × ℝ).toLinearMap) h1
  simp at h2

/-- Non-instance: the line `p = 0` of `T*ℝ` with its points relabelled by `q ↦ q + 1` is no branch,
since the point `(q + 1, 0)` does not lie over the position `q`. -/
theorem not_exists_sheet_eq_shift :
    ¬ ∃ Z : WKBAnsatz 𝓘(ℝ, ℝ) ℝ (Module.finrank_self ℝ) (fun _ ↦ cotangentTwo ℝ) cotangentOne Unit,
      Z.sheet () = fun q ↦ (q + 1, 0) := by
  rintro ⟨Z, hZ⟩
  have h0 := Z.position_sheet () 0
  rw [hZ] at h0
  simp at h0

/-- Non-instance: the zero form is no symplectic form. -/
theorem isEmpty_zero_form : IsEmpty (WKBAnsatz 𝓘(ℝ, ℝ) ℝ (Module.finrank_self ℝ)
    (0 : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ) 0 Unit) :=
  ⟨fun Z ↦ by simpa using (Z.isExactLagrangianImmersion ()).nondegenerate 0 (1, 0) fun _ ↦ rfl⟩

/-- Non-instance: the forms `dp ∧ dq` and `2 p dq` do not belong together. -/
theorem isEmpty_two_smul_form : IsEmpty (WKBAnsatz 𝓘(ℝ, ℝ) ℝ (Module.finrank_self ℝ)
    (fun _ ↦ cotangentTwo ℝ) (fun z ↦ (2 : ℝ) • cotangentOne z) Unit) := by
  refine ⟨fun Z ↦ ?_⟩
  have h := ((Z.isExactLagrangianImmersion ()).extDeriv_potential 0).self_of_nhds
  have h1 : extDeriv (fun z : ℝ × ℝ ↦ (2 : ℝ) • cotangentOne z) (Z.sheet () 0) =
      (2 : ℝ) • cotangentTwo ℝ := by
    exact (extDeriv_smul (2 : ℝ) (cotangentOne : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)).trans
      (congrArg ((2 : ℝ) • ·) (extDeriv_cotangentOne _))
  have h2 := congrArg (fun t ↦ t ![((0 : ℝ), (1 : ℝ)), (1, 0)]) (h1.symm.trans h)
  simp [cotangentTwo_real_apply] at h2

end Schrodinger

/-- Non-instance: a real line in `(ℂ², ω)` is isotropic, but too small for a Lagrangian
submanifold. -/
theorem not_isLagrangianImmersion_realLine :
    ¬ IsLagrangianImmersion 𝓘(ℝ, ℝ) (fun _ ↦ omega 1 1) fun t : ℝ ↦ ((t : ℂ), (0 : ℂ)) := fun h ↦ by
  have h1 := h.finrank_eq
  rw [Module.finrank_self, Module.finrank_prod, Complex.finrank_real_complex] at h1
  norm_num at h1

/-- Non-instance: `(u, v) ↦ Re u + i Re v` is no position map for `T*ℝ² = ℂ²`, since `dp ∧ dq` does
not vanish on its fibres. -/
theorem isEmpty_position_re : IsEmpty (WKBAnsatz 𝓘(ℝ, ℂ) ℂ Complex.finrank_real_complex
    (fun _ ↦ ComplementaryLemmas.WKB.cotangentTwo ℂ) ComplementaryLemmas.WKB.cotangentOne Unit
      fun z ↦ ⟨z.1.re, z.2.re⟩) := by
  refine ⟨fun Z ↦ ?_⟩
  let D : ℂ × ℂ →L[ℝ] ℂ := Complex.ofRealCLM ∘L Complex.reCLM ∘L fst ℝ ℂ ℂ +
    Complex.I • (Complex.ofRealCLM ∘L Complex.reCLM ∘L snd ℝ ℂ ℂ)
  have hD : (fun z : ℂ × ℂ ↦ (⟨z.1.re, z.2.re⟩ : ℂ)) = D := by
    funext z
    exact Complex.ext (by simp [D]) (by simp [D])
  have hd (z v : ℂ × ℂ) : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ)
      (fun z : ℂ × ℂ ↦ (⟨z.1.re, z.2.re⟩ : ℂ)) z v = D v := by
    rw [hD, mfderiv_eq_fderiv, D.fderiv]
    rfl
  have h1 : D (Complex.I, 0) = 0 := by simp [D]
  have h2 : D (0, Complex.I) = 0 := by simp [D]
  have h := (Z.isotropic_position () 0).self_of_nhds (Complex.I, 0) (0, Complex.I)
    ((hd _ _).trans h1) ((hd _ _).trans h2)
  rw [ComplementaryLemmas.WKB.cotangentTwo_apply] at h
  simp at h

end ChernSimons.WKBSanity
