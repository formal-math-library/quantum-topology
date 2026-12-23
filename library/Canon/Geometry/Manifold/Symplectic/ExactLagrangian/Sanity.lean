import Canon.Geometry.Manifold.Symplectic.ExactLagrangian
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Sheaves.Sheafify

open Manifold Set CliffordAlgebra
open scoped Manifold ContDiff

noncomputable section

universe u

namespace ExactLagrangianSanity

/-- The Liouville form `p dq` on `T*ℝ ≅ ℂ`.
Catalogue: rt-def-exact-lagrangian. -/
def liouvilleC (z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ := z.im • Complex.reCLM

/-- The primitive `p dq + dq` of the same symplectic form `dp ∧ dq`.
Catalogue: rt-def-exact-lagrangian. -/
def liouvilleC' (z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ := (z.im + 1) • Complex.reCLM

/-- The 2-form `dp ∧ dq = d(p dq)` on `ℂ`.
Catalogue: rt-def-exact-lagrangian. -/
def areaFormC : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (Complex.imCLM.smulRight
    (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.reCLM))

/-- `(dp ∧ dq)(v, w) = v_p w_q - w_p v_q`.
Catalogue: rt-def-exact-lagrangian. -/
theorem areaFormC_apply (v w : ℂ) : areaFormC ![v, w] = v.im * w.re - w.im * v.re := by
  simp [areaFormC, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Fin.removeNth_apply]
  ring

/-- On a model space with its identity chart, the chart expression of a field of 2-forms is the
field itself.
Catalogue: rt-def-exact-lagrangian. -/
theorem localTwoForm_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : (x : E) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (x : E) :
    localTwoForm 𝓘(ℝ, E) E σ x = fun y => σ y := by
  funext y
  ext v
  simp [localTwoForm, chartAt_self_eq]
  rfl

/-- The chart expression of the constant field `dp ∧ dq` on `ℂ`.
Catalogue: rt-def-exact-lagrangian. -/
theorem localTwoForm_areaFormC (x : ℂ) :
    localTwoForm 𝓘(ℝ, ℂ) ℂ (fun _ => areaFormC) x = fun _ => areaFormC :=
  localTwoForm_self (fun _ => areaFormC) x

/-- A constant form has exterior derivative `0`.
Catalogue: rt-def-exact-lagrangian. -/
theorem extDerivWithin_const_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (c : E [⋀^Fin k]→L[ℝ] ℝ) (s : Set E) (y : E) :
    extDerivWithin (fun _ : E => c) s y = 0 := by
  simp only [extDerivWithin, fderivWithin_const_apply]
  rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]

/-- `dp ∧ dq` is nondegenerate.
Catalogue: rt-def-exact-lagrangian. -/
theorem areaFormC_nondegenerate (v : ℂ) (hv : ∀ w : ℂ, areaFormC ![v, w] = 0) : v = 0 := by
  have h1 := hv 1
  have hI := hv Complex.I
  rw [areaFormC_apply] at h1 hI
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] at h1 hI
  exact Complex.ext (by simp; linarith) (by simp; linarith)

/-- `(T*ℝ ≅ ℂ, dp ∧ dq)` as a symplectic manifold.
Catalogue: rt-def-exact-lagrangian. -/
def stdSymplecticC : SymplecticForm 𝓘(ℝ, ℂ) ℂ where
  toFun _ := areaFormC
  contDiffWithinAt x := (congrArg (fun f => ContDiffWithinAt ℝ ∞ f (range 𝓘(ℝ, ℂ))
    (extChartAt 𝓘(ℝ, ℂ) x x)) (localTwoForm_areaFormC x)).mpr contDiffWithinAt_const
  closed x := (congrArg (fun f => extDerivWithin f (range 𝓘(ℝ, ℂ)) (extChartAt 𝓘(ℝ, ℂ) x x) = 0)
    (localTwoForm_areaFormC x)).mpr (extDerivWithin_const_eq_zero _ _ _)
  nondegenerate _ v hv := areaFormC_nondegenerate v hv

/-- On a model space, `θ` is a smooth primitive of `σ` iff the 1-form `θ` is smooth with `dθ = σ`.
Catalogue: rt-def-exact-lagrangian. -/
theorem isSmoothPrimitive_self_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : SymplecticForm 𝓘(ℝ, E) E) (θ : (x : E) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) :
    IsSmoothPrimitive 𝓘(ℝ, E) σ θ ↔ ∀ w,
      ContDiffAt ℝ ∞ (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (θ y)) w ∧
        extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (θ y)) w =
          σ.toFun w := by
  have hθ : ∀ w, (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
      ((θ ((extChartAt 𝓘(ℝ, E) w).symm y)).comp
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) w).symm (range 𝓘(ℝ, E)) y))) =
      fun y => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (θ y) := fun w => by
    funext y
    simp [chartAt_self_eq]
    rfl
  refine forall_congr' fun w => ?_
  dsimp only
  rw [hθ w, localTwoForm_self]
  simp [extDerivWithin_univ, contDiffWithinAt_univ, chartAt_self_eq]

/-- `(q + a) ↦ (p + a) dq` is a smooth primitive of `dp ∧ dq`, for every constant `a`.
Catalogue: rt-def-exact-lagrangian. -/
theorem isSmoothPrimitive_liouville (a : ℝ) :
    IsSmoothPrimitive 𝓘(ℝ, ℂ) stdSymplecticC
      fun z => ((z.im + a) • Complex.reCLM : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ) := by
  refine (isSmoothPrimitive_self_iff _ _).mpr fun w => ?_
  set c := ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) Complex.reCLM
  have hfun : (fun y : ℂ => ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
      ((y.im + a) • Complex.reCLM)) = fun y => (Complex.imCLM y + a) • c := by
    funext y
    ext v
    simp [c]
  have hd : HasFDerivAt (fun y : ℂ => (Complex.imCLM y + a) • c) (Complex.imCLM.smulRight c) w :=
    (Complex.imCLM.hasFDerivAt.add_const a).smul_const c
  rw [hfun]
  refine ⟨(Complex.imCLM.contDiff.add contDiff_const).smul contDiff_const |>.contDiffAt, ?_⟩
  rw [extDeriv, hd.fderiv]
  rfl

/-- The zero section `ℝ → ℂ` is a smooth embedding.
Catalogue: rt-def-exact-lagrangian. -/
theorem isSmoothEmbedding_ofReal :
    IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (Complex.ofRealCLM : ℝ → ℂ) := by
  refine ⟨IsImmersionOfComplement.isImmersion (F := ℝ) fun x => ?_,
    Complex.isometry_ofReal.isEmbedding⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt (by fun_prop) Complex.equivRealProdCLM.symm
    (chartAt ℝ x) (chartAt ℂ (Complex.ofRealCLM x)) (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas _) ?_
  intro y _
  simp [mfld_simps, Complex.ext_iff, chartAt_self_eq]

/-- The zero section of `(T*ℝ, dp ∧ dq = d(p dq))` is an exact Lagrangian (`i*θ = 0 = d0`).
Catalogue: rt-def-exact-lagrangian. -/
theorem zeroSection_isExactLagrangian :
    IsExactLagrangian 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) stdSymplecticC liouvilleC (Complex.ofRealCLM : ℝ → ℂ) := by
  refine ⟨isSmoothEmbedding_ofReal, by simp [Complex.finrank_real_complex],
    ⟨fun _ => 0, mdifferentiable_const, fun x => ?_⟩, by
      have h := isSmoothPrimitive_liouville 0
      simp only [add_zero] at h
      exact h⟩
  simp only [mfderiv_const, ContinuousLinearMap.mfderiv_eq]
  refine ContinuousLinearMap.ext fun v => ?_
  change (0 : ℝ) = (Complex.ofRealCLM x).im * (Complex.ofRealCLM v).re
  simp

/-- For the primitive `p dq + dq`, the zero section is exact but `i*θ = dq ≠ 0`.
Catalogue: rt-def-exact-lagrangian. -/
theorem zeroSection_isExactLagrangian_shifted :
    IsExactLagrangian 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) stdSymplecticC liouvilleC'
      (Complex.ofRealCLM : ℝ → ℂ) := by
  refine ⟨isSmoothEmbedding_ofReal, by simp [Complex.finrank_real_complex],
    ⟨id, mdifferentiable_id, fun x => ?_⟩, isSmoothPrimitive_liouville 1⟩
  simp only [mfderiv_id, ContinuousLinearMap.mfderiv_eq]
  refine ContinuousLinearMap.ext fun v => ?_
  change v = ((Complex.ofRealCLM x).im + 1) * (Complex.ofRealCLM v).re
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_im, zero_add, one_mul]
  exact (Complex.ofReal_re v).symm

/-- The zero 1-form is not a primitive of `dp ∧ dq`, so no map is an exact Lagrangian for it
(for an unconstrained `θ = 0` every half-dimensional embedding would be one).
Catalogue: rt-def-exact-lagrangian. -/
theorem not_isExactLagrangian_zeroForm (i : ℝ → ℂ) :
    ¬ IsExactLagrangian 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) stdSymplecticC (fun _ => 0) i := fun h => by
  have h0 := ((isSmoothPrimitive_self_iff _ _).mp h.2.2.2 0).2
  have hz : (fun y : ℂ => ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
      (0 : TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] ℝ)) = fun _ => 0 := by
    funext y
    ext v
    rfl
  rw [hz, ← extDerivWithin_univ, extDerivWithin_const_eq_zero] at h0
  have h1 := congrArg (fun f : ℂ [⋀^Fin 2]→L[ℝ] ℝ => f ![Complex.I, 1]) h0
  change (0 : ℝ) = areaFormC ![Complex.I, 1] at h1
  rw [areaFormC_apply] at h1
  simp at h1

/-- A point is not an exact Lagrangian in `(T*ℝ ≅ ℂ, dp ∧ dq = d(p dq))`: `dim ℂ ≠ 2 dim ℝ⁰`
(its inclusion satisfies every other clause).
Catalogue: rt-def-exact-lagrangian. -/
theorem point_not_isExactLagrangian :
    ¬ IsExactLagrangian 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ, ℂ) stdSymplecticC liouvilleC
      (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℂ)) := fun h => by
  have := h.2.1
  simp [Complex.finrank_real_complex] at this

/-- A constant map `ℝ → ℂ` is not an exact Lagrangian (not an embedding), for any `θ`.
Catalogue: rt-def-exact-lagrangian. -/
theorem const_not_isExactLagrangian (σ : SymplecticForm 𝓘(ℝ, ℂ) ℂ)
    (θ : (z : ℂ) → TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ) :
    ¬ IsExactLagrangian 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) σ θ (fun _ : ℝ => (0 : ℂ)) := fun h =>
  zero_ne_one (h.1.isEmbedding.injective (a₁ := (0 : ℝ)) (a₂ := 1) rfl)

/-- The covector `dq` on `ℝ`.
Catalogue: rt-def-conormal-bundle. -/
def dq : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ

section GraphConormal

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M W : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace W] [ChartedSpace H' W]

/-- The conormal bundle of the graph of a differentiable map `f` is the conormal bundle of the
submanifold `x ↦ (x, f x)` of the product, where the pair of covectors `α`, `β` is the covector
`(v, w) ↦ α v + β w`. -/
theorem mem_graphConormal_iff_mem_conormalBundle {f : M → W} (hf : MDifferentiable I J f)
    (p : CotangentBundle I M × CotangentBundle J W) :
    p ∈ graphConormal I J f ↔
      (⟨(p.1.proj, p.2.proj), (show E →L[ℝ] ℝ from p.1.2).coprod (show E' →L[ℝ] ℝ from p.2.2)⟩ :
        CotangentBundle (I.prod J) (M × W)) ∈
          conormalBundle (I.prod J) I fun x => (x, f x) := by
  have hd : ∀ (a : M) (v : E),
      (show E →L[ℝ] E × E' from mfderiv I (I.prod J) (fun x => (x, f x)) a) v =
        (v, (show E →L[ℝ] E' from mfderiv I J f a) v) := fun a v =>
    congrArg (fun φ : E →L[ℝ] E × E' => φ v)
      ((hasMFDerivAt_id a).prodMk (hf a).hasMFDerivAt).mfderiv
  obtain ⟨⟨x, α⟩, ⟨y, β⟩⟩ := p
  let γ : E × E' →L[ℝ] ℝ := (show E →L[ℝ] ℝ from α).coprod (show E' →L[ℝ] ℝ from β)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨x, Prod.ext rfl h1.symm, fun v => (congrArg γ (hd x v)).trans (h2 v)⟩
  · rintro ⟨a, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    exact ⟨rfl, fun v => (congrArg γ (hd a v)).symm.trans (h2 v)⟩

/-- With the factor `-1` on the covectors of the target, the conormal bundle of the graph of `f`
consists of the pairs with `α = f*β`. -/
theorem neg_mem_graphConormal_iff (f : M → W) (p : CotangentBundle I M × CotangentBundle J W) :
    (p.1, (⟨p.2.proj, -p.2.2⟩ : CotangentBundle J W)) ∈ graphConormal I J f ↔
      p.2.proj = f p.1.proj ∧
        p.1.2 = (show E' →L[ℝ] ℝ from p.2.2).comp (mfderiv I J f p.1.proj) := by
  refine and_congr_right fun _ => ⟨fun h => ContinuousLinearMap.ext fun v => ?_, fun h v => ?_⟩
  · exact add_neg_eq_zero.1 (h v)
  · exact add_neg_eq_zero.2 (congrArg (fun φ : E →L[ℝ] ℝ => φ v) h)

end GraphConormal

/-- The pair `(dq, -dq)` at `(0, 0)` vanishes on the tangent vector `(1, 1)` of the diagonal of
`ℝ × ℝ`, so it is conormal to the graph of the identity. -/
theorem antidiagonal_mem_graphConormal_id :
    ((⟨0, dq⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ), (⟨0, -dq⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ)) ∈
      graphConormal 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) := by
  refine ⟨rfl, fun v => ?_⟩
  rw [mfderiv_id]
  exact add_neg_cancel (dq v)

/-- The pair `(dq, dq)` at `(0, 0)` takes the value `2` on the tangent vector `(1, 1)` of the
diagonal of `ℝ × ℝ`, so it is not conormal to the graph of the identity. -/
theorem diagonal_not_mem_graphConormal_id :
    ((⟨0, (ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ)⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ),
      (⟨0, (ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ)⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ)) ∉
        graphConormal 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) := by
  rintro ⟨-, h⟩
  have h1 := h (1 : ℝ)
  rw [mfderiv_id] at h1
  change (1 : ℝ) + 1 = 0 at h1
  norm_num at h1

/-- `Λ_id` lies over the graph: `((0, 0), (1, 0)) ∉ Λ_id`.
Catalogue: rt-def-conormal-bundle. -/
theorem basepoint_not_mem_graphConormal_id :
    ((⟨0, 0⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ), (⟨1, 0⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ)) ∉
      graphConormal 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) := by
  simp [graphConormal]

/-- The conormal bundle of `ℝ` in itself is the zero section: `(0, dq) ∉ T*_ℝ ℝ`.
Catalogue: rt-def-conormal-bundle. -/
theorem dq_not_mem_conormalBundle_id :
    (⟨0, dq⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) ∉ conormalBundle 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) := by
  rintro ⟨a, -, h⟩
  have h1 := h (1 : ℝ)
  rw [mfderiv_id] at h1
  exact one_ne_zero h1

/-- The conormal bundle of the point `0` contains the whole fibre: `(0, dq) ∈ T*_0 ℝ`.
Catalogue: rt-def-conormal-bundle. -/
theorem dq_mem_conormalBundle_const :
    (⟨0, dq⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) ∈
      conormalBundle 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) :=
  ⟨0, rfl, fun v => by rw [mfderiv_const]; exact map_zero dq⟩

/-- `T*ℝ` is a manifold (Mathlib's hom-bundle charts) whose zero section is smooth, and the
conormal bundle of `ℝ` in itself is exactly that zero section (`T*_M M = 0_M`).
Catalogue: rt-def-conormal-bundle. -/
theorem conormalBundle_id_eq_range_zeroSection :
    ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞
        (fun x : ℝ => (⟨x, 0⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ)) ∧
      conormalBundle 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) =
        range fun x : ℝ => (⟨x, 0⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) := by
  refine ⟨Bundle.contMDiff_zeroSection ℝ _, Set.ext fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨x, φ⟩ := p
    simp only [id] at ha
    subst ha
    have hφ : φ = 0 := ContinuousLinearMap.ext fun v => by
      have := h v
      rw [mfderiv_id] at this
      exact this
    exact ⟨a, by rw [hφ]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl, fun v => rfl⟩

/-- The model `ℝ¹` of a Lagrangian line.
Catalogue: rt-def-squared-phase-function. -/
abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-- `η² = dz²` on `ℂ ≅ T*ℝ`, complex-linear for the complex structure `i`.
Catalogue: rt-def-squared-phase-function. -/
def etaSq : QuadraticVolumeForm 𝓘(ℝ, ℂ) ℂ 1 where
  toFun _ v := (@id ℂ (v 0)) ^ 2
  complexStructure _ := ContinuousLinearMap.mul ℝ ℂ Complex.I
  complexStructure_sq _ v := by
    change Complex.I * (Complex.I * (show ℂ from v)) = -(show ℂ from v)
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  finrank_eq := Complex.finrank_real_complex
  exists_sq _ := ⟨AlternatingMap.ofSubsingleton ℝ ℂ ℂ 0 LinearMap.id,
    fun h => one_ne_zero (α := ℂ) (DFunLike.congr_fun h ![(1 : ℂ)]),
    fun v j => by
      fin_cases j
      rfl, fun _ => rfl⟩
  contDiffWithinAt x v := by
    have h : ∀ y, mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm (range 𝓘(ℝ, ℂ)) y
        (v 0) = v 0 := fun y => by
      simp [chartAt_self_eq]
      rfl
    simp only [id, h]
    exact contDiffWithinAt_const

/-- The non-complex `(Re dz)²` on `ℂ ≅ T*ℝ` is no quadratic volume form, for any complex
structure: its `Ω = ±Re dz` is real, and a real `Ω` with `Ω(Jc v) = i Ω(v)` vanishes. (Without
`ℂ`-multilinearity it would be one, with the junk phase `1` on the Lagrangian fibre `iℝ`.)
Catalogue: rt-def-squared-phase-function. -/
theorem not_exists_quadraticVolumeForm_reSq :
    ¬ ∃ η : QuadraticVolumeForm 𝓘(ℝ, ℂ) ℂ 1, ∀ w v, η.toFun w v = (((v 0 : ℂ).re : ℂ)) ^ 2 := by
  rintro ⟨η, hη⟩
  obtain ⟨Ω, hΩ0, hlin, hsq⟩ := η.exists_sq 0
  have hreal : ∀ v, (Ω v).im = 0 := fun v => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hsq v).symm.trans (hη 0 v)) with h | h <;> simp [h]
  apply hΩ0
  ext v
  have h := congrArg Complex.im (hlin v 0)
  rw [hreal, Complex.mul_im, Complex.I_re, Complex.I_im, hreal v] at h
  exact Complex.ext (by simpa using h.symm) (hreal v)

/-- The zero section `ℝ¹ → ℂ`.
Catalogue: rt-def-squared-phase-function. -/
def zeroSec1 : E1 →L[ℝ] ℂ := (EuclideanSpace.proj (0 : Fin 1)).smulRight (1 : ℂ)

/-- The fibre `ℝ¹ → iℝ ⊂ ℂ`.
Catalogue: rt-def-squared-phase-function. -/
def fibre1 : E1 →L[ℝ] ℂ := (EuclideanSpace.proj (0 : Fin 1)).smulRight Complex.I

/-- The squared phase of the zero section is `1`.
Catalogue: rt-def-squared-phase-function. -/
theorem squaredPhaseFunction_zeroSec1 (x : E1) :
    squaredPhaseFunction 𝓘(ℝ, ℂ) 𝓘(ℝ, E1) etaSq zeroSec1 x = 1 := by
  have h0 : zeroSec1 (EuclideanSpace.single 0 1) = 1 := by simp [zeroSec1]
  have h : mfderiv 𝓘(ℝ, E1) 𝓘(ℝ, ℂ) zeroSec1 x (EuclideanSpace.single 0 1) = (1 : ℂ) := by
    rw [ContinuousLinearMap.mfderiv_eq]
    exact h0
  show Circle.exp (Complex.arg ((@id ℂ
    (mfderiv 𝓘(ℝ, E1) 𝓘(ℝ, ℂ) zeroSec1 x (EuclideanSpace.single 0 1))) ^ 2)) = 1
  rw [h]
  simp

/-- The squared phase of the fibre `iℝ` is `i² = -1`.
Catalogue: rt-def-squared-phase-function. -/
theorem squaredPhaseFunction_fibre1 (x : E1) :
    (squaredPhaseFunction 𝓘(ℝ, ℂ) 𝓘(ℝ, E1) etaSq fibre1 x : ℂ) = -1 := by
  have h0 : fibre1 (EuclideanSpace.single 0 1) = Complex.I := by simp [fibre1]
  have h : mfderiv 𝓘(ℝ, E1) 𝓘(ℝ, ℂ) fibre1 x (EuclideanSpace.single 0 1) = Complex.I := by
    rw [ContinuousLinearMap.mfderiv_eq]
    exact h0
  show ((Circle.exp (Complex.arg ((@id ℂ
    (mfderiv 𝓘(ℝ, E1) 𝓘(ℝ, ℂ) fibre1 x (EuclideanSpace.single 0 1))) ^ 2)) : Circle) : ℂ) = -1
  rw [h]
  simp [Complex.exp_pi_mul_I]

/-- `α*(dt) = dt` for `α(t) = e^{2πit}`: the angular form integrates to `1` on the circle.
Catalogue: rt-def-maslov-class. -/
theorem angularPullback_circleExp (x : ℝ) :
    angularPullback 𝓘(ℝ, ℝ) (fun t : ℝ => Circle.exp (2 * Real.pi * t)) x (1 : ℝ) = 1 := by
  have h1 : HasDerivAt (fun t : ℝ => ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
      (2 * Real.pi * Complex.I) x := by
    simpa using (((hasDerivAt_id x).const_mul (2 * Real.pi)).ofReal_comp).mul_const Complex.I
  have h2 : HasDerivAt (fun t : ℝ => (Circle.exp (2 * Real.pi * t) : ℂ))
      (Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) * (2 * Real.pi * Complex.I)) x := by
    simpa [Circle.coe_exp] using h1.cexp
  have hD : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => (Circle.exp (2 * Real.pi * t) : ℂ)) x =
      (1 : ℝ →L[ℝ] ℝ).smulRight
        (Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) * (2 * Real.pi * Complex.I)) := by
    rw [mfderiv_eq_fderiv]
    exact h2.hasFDerivAt.fderiv
  have key : ∀ θ : ℝ, (2 * Real.pi)⁻¹ * ((Complex.exp (θ * Complex.I)).re *
      (Complex.exp (θ * Complex.I) * (2 * Real.pi * Complex.I)).im -
      (Complex.exp (θ * Complex.I)).im *
      (Complex.exp (θ * Complex.I) * (2 * Real.pi * Complex.I)).re) = 1 := by
    intro θ
    have hπ : (2 * Real.pi) ≠ 0 := by positivity
    have hre : (Complex.exp (θ * Complex.I) * (2 * Real.pi * Complex.I)).re =
        -(2 * Real.pi * Real.sin θ) := by
      simp [Complex.mul_re]
      ring
    have him : (Complex.exp (θ * Complex.I) * (2 * Real.pi * Complex.I)).im =
        2 * Real.pi * Real.cos θ := by
      simp [Complex.mul_im]
      ring
    rw [hre, him, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      show Real.cos θ * (2 * Real.pi * Real.cos θ) - Real.sin θ * -(2 * Real.pi * Real.sin θ) =
        2 * Real.pi * (Real.sin θ ^ 2 + Real.cos θ ^ 2) by ring,
      Real.sin_sq_add_cos_sq, mul_one, inv_mul_cancel₀ hπ]
  have hD1 : (@id (ℝ →L[ℝ] ℂ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
      (fun t : ℝ => (Circle.exp (2 * Real.pi * t) : ℂ)) x)) 1 =
      Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) * (2 * Real.pi * Complex.I) := by
    simp only [id]
    rw [hD]
    simp
  have hval : angularPullback 𝓘(ℝ, ℝ) (fun t : ℝ => Circle.exp (2 * Real.pi * t)) x (1 : ℝ) =
      (2 * Real.pi)⁻¹ * ((Circle.exp (2 * Real.pi * x) : ℂ).re * ((@id (ℝ →L[ℝ] ℂ) (mfderiv
        𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => (Circle.exp (2 * Real.pi * t) : ℂ)) x)) 1).im -
        (Circle.exp (2 * Real.pi * x) : ℂ).im * ((@id (ℝ →L[ℝ] ℂ) (mfderiv
        𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => (Circle.exp (2 * Real.pi * t) : ℂ)) x)) 1).re) :=
    rfl
  rw [hval, hD1, Circle.coe_exp]
  exact key _

/-- The Maslov class of the zero section vanishes (`α ≡ 1`).
Catalogue: rt-def-maslov-class. -/
theorem maslovClass_zeroSec1 :
    maslovClass 𝓘(ℝ, ℂ) 𝓘(ℝ, E1) etaSq zeroSec1 = Quot.mk _ 0 := by
  have hα : (fun y => (squaredPhaseFunction 𝓘(ℝ, ℂ) 𝓘(ℝ, E1) etaSq zeroSec1 y : ℂ)) =
      fun _ => 1 := by
    funext y
    simp [squaredPhaseFunction_zeroSec1]
  have hzero : ∀ x, angularPullback 𝓘(ℝ, E1)
      (squaredPhaseFunction 𝓘(ℝ, ℂ) 𝓘(ℝ, E1) etaSq zeroSec1) x = 0 := by
    intro x
    have hmf : mfderiv 𝓘(ℝ, E1) 𝓘(ℝ, ℂ)
        (fun y => (squaredPhaseFunction 𝓘(ℝ, ℂ) 𝓘(ℝ, E1) etaSq zeroSec1 y : ℂ)) x = 0 := by
      rw [hα]
      exact mfderiv_const
    have hlin : ∀ (a b : ℝ) (D : TangentSpace 𝓘(ℝ, E1) x →L[ℝ] ℂ), D = 0 →
        (2 * Real.pi)⁻¹ • (a • Complex.imCLM.comp D - b • Complex.reCLM.comp D) = 0 := by
      rintro a b D rfl
      simp
    unfold angularPullback
    exact hlin _ _ _ hmf
  unfold maslovClass
  refine Quot.sound ⟨fun _ => 0, mdifferentiable_const, fun x => ?_⟩
  rw [Pi.sub_apply, hzero, Pi.zero_apply, sub_zero, mfderiv_const]
  exact rfl

/-- The zero section has the grading `α̃ = 0`.
Catalogue: rt-def-grading. -/
theorem nonempty_grading_zeroSec1 : Nonempty (Grading 𝓘(ℝ, ℂ) 𝓘(ℝ, E1) etaSq zeroSec1) :=
  ⟨{ toFun := fun _ => 0
     continuous_toFun := continuous_const
     exp_eq := fun x => by simp [squaredPhaseFunction_zeroSec1] }⟩

/-- The grading `α̃ = 1/2` of the fibre `iℝ` (`e^{2πi/2} = -1`, the squared phase `i² = -1`).
Catalogue: rt-def-grading. -/
def gradingFibre1 : Grading 𝓘(ℝ, ℂ) 𝓘(ℝ, E1) etaSq fibre1 where
  toFun _ := 1 / 2
  continuous_toFun := continuous_const
  exp_eq x := by
    apply Subtype.ext
    rw [squaredPhaseFunction_fibre1]
    show Complex.exp (((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I) = -1
    rw [show (2 * Real.pi * (1 / 2 : ℝ)) = Real.pi by ring]
    exact Complex.exp_pi_mul_I

/-- The fibre `iℝ` has the grading `α̃ = 1/2` (`e^{2πi/2} = -1`).
Catalogue: rt-def-grading. -/
theorem nonempty_grading_fibre1 : Nonempty (Grading 𝓘(ℝ, ℂ) 𝓘(ℝ, E1) etaSq fibre1) :=
  ⟨gradingFibre1⟩

section General

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H' W] {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H L]

/-- Gradings are shifted by integers: `α̃ + 1` is a grading whenever `α̃` is.
Catalogue: rt-def-grading. -/
theorem exists_grading_add_one {η : QuadraticVolumeForm J W n} {i : L → W}
    (g : Grading J I η i) : ∃ g' : Grading J I η i, ∀ x, g'.toFun x = g.toFun x + 1 :=
  ⟨{ toFun := fun x => g.toFun x + 1
     continuous_toFun := g.continuous_toFun.add continuous_const
     exp_eq := fun x => by
       show Circle.exp (2 * Real.pi * (g.toFun x + 1)) = _
       rw [← g.exp_eq x, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one] },
    fun _ => rfl⟩

/-- The constant cocycle `w ≡ -1` (cover by the whole space).
Catalogue: rt-def-relative-pin-structure. -/
def negOneCocycle (M : Type*) [TopologicalSpace M] : CechTwoCocycle M where
  V _ := univ
  isOpen_V _ := isOpen_univ
  mem_V _ := mem_univ _
  toFun _ _ _ _ := -1
  continuousOn _ _ _ := continuousOn_const
  cocycle _ _ _ _ _ _ _ _ _ := rfl

variable [IsManifold I 1 L]

/-- Relative to `w ≡ -1`, every diagonal transition is `g_aa = -1` (twisted, not a cocycle).
Catalogue: rt-def-relative-pin-structure. -/
theorem transition_self_eq_neg_one {M : Type*} [TopologicalSpace M] {i : L → M}
    (P : RelativePinStructure I (negOneCocycle M) i) (a y : L) (hy : y ∈ P.U a) :
    (P.transition a a y).val.val = -1 := by
  have h := P.twisted_cocycle a a a y hy hy hy
  simp only [negOneCocycle, Subgroup.coe_mul, Units.val_mul, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, neg_one_mul] at h
  generalize (P.transition a a y :
    (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ)))ˣ) = g at h ⊢
  calc g.val = g.val * g.val * (g⁻¹).val := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = -1 := by rw [h, neg_mul, Units.mul_inv]

/-- The shift `[1]` of a brane: grading `α̃ + 1`, the same pin structure.
Catalogue: rt-def-brane-structure. -/
theorem exists_braneStructure_shift {η : QuadraticVolumeForm J W n} {w : CechTwoCocycle W}
    {i : L → W} (b : BraneStructure I J η w i) :
    ∃ b' : BraneStructure I J η w i, b'.pin = b.pin ∧
      ∀ x, b'.grading.toFun x = b.grading.toFun x + 1 := by
  obtain ⟨g', hg'⟩ := exists_grading_add_one b.grading
  exact ⟨⟨g', b.pin⟩, rfl, hg'⟩

end General

/-- The neutral element of `Pin⁺(n)` covers the unit matrix. -/
theorem pinPlusTwistedAd_one (n : ℕ) : pinPlusTwistedAd n 1 = 1 := by
  let _inst : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  set Q := QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ)
  have hext : ∀ w, ExteriorAlgebra.ιInv (R := ℝ) (equivExterior Q (ι Q w)) = w := fun w => by
    rw [show equivExterior Q (ι Q w) = ExteriorAlgebra.ι ℝ w by
      simp [equivExterior, changeFormEquiv]]
    exact ExteriorAlgebra.ι_leftInverse w
  ext r s
  show ExteriorAlgebra.ιInv (R := ℝ) (equivExterior Q (involute
    ((1 : Lorentz.pinPlusGroup n) : (CliffordAlgebra Q)ˣ).val * ι Q (Pi.single s 1) *
      ((1⁻¹ : Lorentz.pinPlusGroup n) : (CliffordAlgebra Q)ˣ).val)) r = _
  rw [inv_one, OneMemClass.coe_one, Units.val_one, map_one, one_mul, mul_one, hext]
  simp [Matrix.one_apply, Pi.single_apply]

/-- The form `∑ xᵢ²` on `ℝ¹`.
Catalogue: rt-def-relative-pin-structure. -/
abbrev Q1 : QuadraticForm ℝ (Fin 1 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ fun _ : Fin 1 => (1 : ℝ)

/-- The unit vector `e₀ ∈ ℝ¹`.
Catalogue: rt-def-relative-pin-structure. -/
abbrev v1 : Fin 1 → ℝ := Pi.single 0 1

/-- `Q e₀ = 1`.
Catalogue: rt-def-relative-pin-structure. -/
theorem Q1_v1 : Q1 v1 = 1 := by simp [QuadraticMap.weightedSumSquares_apply]

/-- `e₀² = 1` in `Cl(ℝ¹)`.
Catalogue: rt-def-relative-pin-structure. -/
theorem ι_v1_mul_self : ι Q1 v1 * ι Q1 v1 = 1 := by rw [ι_sq_scalar, Q1_v1, map_one]

/-- The reflection `e₀ ∈ Pin⁺(1)`.
Catalogue: rt-def-relative-pin-structure. -/
def e0 : Lorentz.pinPlusGroup 1 :=
  ⟨⟨ι Q1 v1, ι Q1 v1, ι_v1_mul_self, ι_v1_mul_self⟩, Subgroup.subset_closure ⟨v1, Q1_v1, rfl⟩⟩

/-- `e₀ ∈ Pin⁺(1)` covers the reflection `-1 ∈ O(1)` (the untwisted adjoint would give `+1`).
Catalogue: rt-def-relative-pin-structure. -/
theorem pinPlusTwistedAd_e0 : pinPlusTwistedAd 1 e0 0 0 = -1 := by
  let _inst : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have key : involute (ι Q1 v1) * ι Q1 v1 * ι Q1 v1 = ι Q1 (-v1) := by
    simp only [involute_ι, neg_mul, ι_v1_mul_self, one_mul, map_neg]
  have hext : ∀ w, ExteriorAlgebra.ιInv (R := ℝ) (equivExterior Q1 (ι Q1 w)) = w := fun w => by
    rw [show equivExterior Q1 (ι Q1 w) = ExteriorAlgebra.ι ℝ w by
      simp [equivExterior, changeFormEquiv]]
    exact ExteriorAlgebra.ι_leftInverse w
  have h2 : pinPlusTwistedAd 1 e0 0 0 = ExteriorAlgebra.ιInv (R := ℝ)
      (equivExterior Q1 (involute (ι Q1 v1) * ι Q1 v1 * ι Q1 v1)) 0 := rfl
  rw [h2, key, hext]
  simp

/-- The reflection `-e₀ ∈ Pin⁺(1)`.
Catalogue: rt-def-relative-pin-structure. -/
def negE0 : Lorentz.pinPlusGroup 1 :=
  ⟨⟨ι Q1 (-v1), ι Q1 (-v1), by rw [map_neg, neg_mul_neg, ι_v1_mul_self],
    by rw [map_neg, neg_mul_neg, ι_v1_mul_self]⟩,
    Subgroup.subset_closure ⟨-v1, by rw [QuadraticMap.map_neg, Q1_v1], rfl⟩⟩

/-- `-1 = (-e₀) e₀ ∈ Pin⁺(1)`.
Catalogue: rt-def-relative-pin-structure. -/
def negOnePin : Lorentz.pinPlusGroup 1 := negE0 * e0

/-- `negOnePin` is `-1` in `Cl(ℝ¹)`.
Catalogue: rt-def-relative-pin-structure. -/
theorem negOnePin_val : (negOnePin : (CliffordAlgebra Q1)ˣ).val = -1 := by
  show ι Q1 (-v1) * ι Q1 v1 = -1
  rw [map_neg, neg_mul, ι_v1_mul_self]

/-- `-1 ∈ Pin⁺(1)` covers `1 ∈ O(1)`.
Catalogue: rt-def-relative-pin-structure. -/
theorem pinPlusTwistedAd_negOnePin : pinPlusTwistedAd 1 negOnePin = 1 := by
  let _inst : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hext : ∀ w, ExteriorAlgebra.ιInv (R := ℝ) (equivExterior Q1 (ι Q1 w)) = w := fun w => by
    rw [show equivExterior Q1 (ι Q1 w) = ExteriorAlgebra.ι ℝ w by
      simp [equivExterior, changeFormEquiv]]
    exact ExteriorAlgebra.ι_leftInverse w
  have hinv : ((negOnePin⁻¹ : Lorentz.pinPlusGroup 1) : (CliffordAlgebra Q1)ˣ).val = -1 := by
    rw [Subgroup.coe_inv]
    have h := negOnePin_val
    generalize (negOnePin : (CliffordAlgebra Q1)ˣ) = u at h ⊢
    calc (u⁻¹).val = (u⁻¹).val * u.val * u.val := by
          rw [mul_assoc, h, neg_mul_neg, mul_one, mul_one]
      _ = -1 := by rw [Units.inv_mul, one_mul, h]
  ext r s
  show ExteriorAlgebra.ιInv (R := ℝ) (equivExterior Q1 (involute
    (negOnePin : (CliffordAlgebra Q1)ˣ).val * ι Q1 (Pi.single s 1) *
      ((negOnePin⁻¹ : Lorentz.pinPlusGroup 1) : (CliffordAlgebra Q1)ˣ).val)) r = _
  rw [negOnePin_val, hinv, map_neg, map_one, neg_one_mul, neg_mul_neg, mul_one, hext]
  simp [Matrix.one_apply, Pi.single_apply]

/-- The background cocycle `w ≡ -1` on `T*ℝ ≅ ℂ`: a Čech representative of `π*w₂(ℝ) = 0` (it
is the coboundary of the constant 1-cochain `-1`).
Catalogue: rt-def-relative-pin-structure. -/
def negOneCocycleC : CechTwoCocycle ℂ := negOneCocycle ℂ

/-- On the model space `ℝ¹` the tangent coordinate changes are `1`.
Catalogue: rt-def-relative-pin-structure. -/
theorem tangentCoordMatrix_E1 (a b y : E1) :
    tangentCoordMatrix 𝓘(ℝ, E1) E1 (achart _ a) (achart _ b) y = 1 := by
  ext r s
  simp [tangentCoordMatrix, Matrix.one_apply]

attribute [local instance]
  Manifold.instTopologicalSpaceCliffordAlgebraRealForallFinWeightedSumSquaresOfNat_canon in
/-- The zero section `ℝ¹ → T*ℝ ≅ ℂ` is pin relative to `w ≡ -1`: one chart, frames `1`,
transitions `g ≡ -1 ∈ Pin⁺(1)` (covering `1 ∈ O(1)`, with `g g = w g`).
Catalogue: rt-def-relative-pin-structure. -/
def relPinZeroSec1 : RelativePinStructure 𝓘(ℝ, E1) negOneCocycleC zeroSec1 where
  U _ := univ
  isOpen_U _ := isOpen_univ
  mem_U _ := mem_univ _
  chart a := achart _ a
  U_subset _ := by simp [negOneCocycleC, negOneCocycle, chartAt_self_eq]
  frame _ _ := 1
  continuousOn_frame _ := continuousOn_const
  transition _ _ _ := negOnePin
  continuousOn_transition _ _ := continuousOn_const
  twistedAd a b y _ _ := by
    rw [pinPlusTwistedAd_negOnePin, tangentCoordMatrix_E1, inv_one, Units.val_one, one_mul,
      mul_one]
  twisted_cocycle _ _ _ _ _ _ _ := by
    simp only [negOneCocycleC, negOneCocycle, Subgroup.coe_mul, Units.val_mul, negOnePin_val,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul_neg, mul_one]

/-- The grading `α̃ = 0` of the zero section `ℝ¹ → T*ℝ ≅ ℂ` for `η² = dz²`.
Catalogue: rt-def-grading. -/
def gradingZeroSec1 : Grading 𝓘(ℝ, ℂ) 𝓘(ℝ, E1) etaSq zeroSec1 where
  toFun _ := 0
  continuous_toFun := continuous_const
  exp_eq x := by simp [squaredPhaseFunction_zeroSec1]

/-- The zero section of `T*ℝ ≅ ℂ` as a brane: grading `α̃ = 0` and the pin structure
relative to `w ≡ -1`, for `η² = dz²`.
Catalogue: rt-def-brane-structure. -/
def braneZeroSec1 : BraneStructure 𝓘(ℝ, E1) 𝓘(ℝ, ℂ) etaSq negOneCocycleC zeroSec1 :=
  ⟨gradingZeroSec1, relPinZeroSec1⟩

/-- The zero section of `T*ℝ` carries a brane structure (for `η² = dz²`, `w ≡ -1`).
Catalogue: rt-def-brane-structure. -/
theorem nonempty_braneStructure_zeroSec1 :
    Nonempty (BraneStructure 𝓘(ℝ, E1) 𝓘(ℝ, ℂ) etaSq negOneCocycleC zeroSec1) :=
  ⟨braneZeroSec1⟩

/-- Every brane on the zero section of `T*ℝ` has an integer-valued grading (its phase is `1`).
Catalogue: rt-def-brane-structure. -/
theorem braneStructure_zeroSec1_grading_int
    (b : BraneStructure 𝓘(ℝ, E1) 𝓘(ℝ, ℂ) etaSq negOneCocycleC zeroSec1) (x : E1) :
    ∃ k : ℤ, b.grading.toFun x = k := by
  have h := b.grading.exp_eq x
  rw [squaredPhaseFunction_zeroSec1, Circle.exp_eq_one] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  apply mul_left_cancel₀ hπ
  linarith

/-- Every brane on the zero section of `T*ℝ` relative to `w ≡ -1` has pin transitions
`g_aa = -1`.
Catalogue: rt-def-brane-structure. -/
theorem braneStructure_zeroSec1_transition_self
    (b : BraneStructure 𝓘(ℝ, E1) 𝓘(ℝ, ℂ) etaSq negOneCocycleC zeroSec1) (a y : E1)
    (hy : y ∈ b.pin.U a) : (b.pin.transition a a y).val.val = -1 :=
  transition_self_eq_neg_one b.pin a y hy

section Orientation

variable {ET : Type*} [NormedAddCommGroup ET] [NormedSpace ℝ ET] {HT : Type*}
  [TopologicalSpace HT] {IT : ModelWithCorners ℝ ET HT} {T : Type u} [TopologicalSpace T]
  [ChartedSpace HT T] [IsManifold IT 1 T] {EY : Type*} [NormedAddCommGroup EY]
  [NormedSpace ℝ EY] {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y] {k : Type u} [Field k] {π : T → Y}

/-- Reversing the fibre orientation changes the generator of `ω_{T/Y}` (char `k ≠ 2`): the system
is the orientation system, not the constant one.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
theorem gen_ne_gen_neg [CharZero k] (σ : RelativeOrientationLocalSystem IT IY k π) (t : T)
    (o : Orientation ℝ (LinearMap.ker (mfderiv IT IY π t).toLinearMap)
      (Fin (Module.finrank ℝ ET - Module.finrank ℝ EY))) :
    σ.gen t o ≠ σ.gen t (-o) := by
  intro h
  rw [σ.gen_neg] at h
  have h2 : (2 : k) • σ.gen t o = 0 := by
    rw [two_smul]
    conv_lhs => arg 1; rw [h]
    exact neg_add_cancel _
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact two_ne_zero h3
  · exact σ.gen_ne_zero t o h3

/-- Every stalk of `ω_{T/Y}` is a line.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
theorem finrank_stalk_eq_one (σ : RelativeOrientationLocalSystem IT IY k π) (t : T)
    (o : Orientation ℝ (LinearMap.ker (mfderiv IT IY π t).toLinearMap)
      (Fin (Module.finrank ℝ ET - Module.finrank ℝ EY))) :
    Module.finrank k (σ.sheaf.presheaf.stalk t) = 1 := by
  have := σ.finiteDimensional_stalk t
  exact finrank_eq_one_iff'.mpr ⟨σ.gen t o, σ.gen_ne_zero t o,
    fun v => (σ.exists_smul_gen t o v).imp fun _ h => h.symm⟩

end Orientation

section OmegaProj0

open CategoryTheory Limits TopologicalSpace Opposite TopCat

/-- The plane `ℝ²`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The constant presheaf `ℚ` on `ℝ²`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
abbrev constPresheaf : (TopCat.of E2).Presheaf (ModuleCat.{0} ℚ) :=
  (Functor.const _).obj (ModuleCat.of ℚ ℚ)

/-- The constant sheaf `ℚ` on `ℝ²`, the sheafification of `constPresheaf`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
abbrev constSheaf : (TopCat.of E2).Sheaf (ModuleCat.{0} ℚ) :=
  (presheafToSheaf (Opens.grothendieckTopology (TopCat.of E2)) (ModuleCat.{0} ℚ)).obj constPresheaf

/-- The restriction of the constant sheaf to an open `U` is constant (restriction along the open
embedding commutes with sheafification).
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
theorem isConstant_sheafRestrict_constSheaf (U : Opens (TopCat.of E2)) :
    (U.sheafRestrict.obj constSheaf).IsConstant (Opens.grothendieckTopology U) := by
  have H : Topology.IsOpenEmbedding
      (TopCat.Hom.hom (TopCat.ofHom (X := TopCat.of U) ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  have := H.functor_isContinuous
  have : H.isOpenMap.functor.IsCocontinuous (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology (TopCat.of E2)) := by
    rw [H.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving]
    exact coverPreserving_opens_map (X := TopCat.of U) (Y := TopCat.of E2)
      (TopCat.ofHom ⟨_, continuous_subtype_val⟩)
  exact Sheaf.isConstant_of_iso _
    ((H.isOpenMap.functor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{0} ℚ)
      (Opens.grothendieckTopology U) (Opens.grothendieckTopology (TopCat.of E2))).app
        ((Functor.const _).obj (ModuleCat.of ℚ ℚ))).symm

attribute [local instance] IsFiltered.isConnected in
/-- The stalk of the constant presheaf is `ℚ` (the neighbourhoods form a connected category).
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
def presheafStalkIso (t : E2) : constPresheaf.stalk t ≅ ModuleCat.of ℚ ℚ :=
  colimit.isoColimitCocone ⟨constCocone _ _, isColimitConstCocone _ _⟩

attribute [local instance] IsFiltered.isConnected in
/-- The presheaf germ of `1` is `1`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
theorem presheafStalkIso_germ (t : E2) :
    (presheafStalkIso t).hom.hom ((constPresheaf.germ ⊤ t trivial).hom (1 : ℚ)) = 1 := by
  have h := colimit.isoColimitCocone_ι_hom
    (⟨constCocone _ _, isColimitConstCocone _ _⟩ : ColimitCocone ((OpenNhds.inclusion
      (t : TopCat.of E2)).op ⋙ constPresheaf)) (op ⟨⊤, trivial⟩)
  exact congrArg (fun f => f.hom (1 : ℚ)) h

/-- Sheafification does not change stalks.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
def sheafStalkIso (t : E2) : constPresheaf.stalk t ≅ constSheaf.presheaf.stalk t :=
  @asIso _ _ _ _ ((Presheaf.stalkFunctor (ModuleCat.{0} ℚ) (X := TopCat.of E2) t).map
    (toSheafify (Opens.grothendieckTopology (TopCat.of E2)) constPresheaf))
    (Presheaf.stalkFunctor_map_unit_toSheafify_isIso (X := TopCat.of E2) t (ModuleCat.{0} ℚ)
      constPresheaf)

/-- The stalk of the constant sheaf `ℚ` at `t` is `ℚ`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
def stalkIso (t : E2) : constSheaf.presheaf.stalk t ≅ ModuleCat.of ℚ ℚ :=
  (sheafStalkIso t).symm ≪≫ presheafStalkIso t

/-- The global section `1` of the constant sheaf.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
def globalOne : constSheaf.presheaf.obj (op ⊤) :=
  (toSheafify (Opens.grothendieckTopology (TopCat.of E2)) constPresheaf).app (op ⊤) (1 : ℚ)

/-- The germ of the global section `1` is the generator `1` of every stalk.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
theorem germ_globalOne (t : E2) :
    (constSheaf.presheaf.germ ⊤ t trivial).hom globalOne = (stalkIso t).inv.hom (1 : ℚ) := by
  have h1 : (constSheaf.presheaf.germ ⊤ t trivial).hom globalOne =
      (sheafStalkIso t).hom.hom ((constPresheaf.germ ⊤ t trivial).hom (1 : ℚ)) := by
    unfold globalOne sheafStalkIso
    erw [asIso_hom]
    exact (Presheaf.stalkFunctor_map_germ_apply (F := constPresheaf) (G := constSheaf.presheaf) ⊤ t
      trivial (toSheafify (Opens.grothendieckTopology (TopCat.of E2)) constPresheaf) (1 : ℚ)).symm
  have key : (stalkIso t).hom.hom ((constSheaf.presheaf.germ ⊤ t trivial).hom globalOne) = 1 := by
    rw [h1]
    change (presheafStalkIso t).hom.hom ((sheafStalkIso t).inv.hom
      ((sheafStalkIso t).hom.hom ((constPresheaf.germ ⊤ t trivial).hom (1 : ℚ)))) = 1
    rw [Iso.hom_inv_id_apply]
    exact presheafStalkIso_germ t
  rw [← key]
  exact (Iso.hom_inv_id_apply (stalkIso t) _).symm

/-- The projection `π : ℝ² → ℝ`, `(x, y) ↦ x`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
def proj0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)

/-- `dπ_t = π`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
theorem mfderiv_proj0 (t : E2) : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) proj0 t = proj0 :=
  ContinuousLinearMap.mfderiv_eq _

/-- The fibre `ker dπ_t`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
abbrev fibreKer (t : E2) := LinearMap.ker (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) proj0 t).toLinearMap

/-- The vertical vector `e₂ ∈ ker dπ_t`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
def e2 (t : E2) : fibreKer t :=
  ⟨show E2 from EuclideanSpace.single 1 1, by
    change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) proj0 t (EuclideanSpace.single 1 1) = 0
    rw [mfderiv_proj0]
    show (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : E2) 0 = 0
    simp⟩

/-- `e₂ = (0, 1)`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
theorem coe_e2 (t : E2) : (show E2 from (e2 t).1) = EuclideanSpace.single 1 1 := rfl

/-- Every vector of `ker dπ_t` is `v₂ e₂`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
theorem eq_smul_e2 (t : E2) (v : fibreKer t) : v = (show E2 from v.1) 1 • e2 t := by
  have h0 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) proj0 t v.1 = 0 := v.2
  rw [mfderiv_proj0] at h0
  have h1 : (show E2 from v.1) 0 = 0 := h0
  apply Subtype.ext
  change (show E2 from v.1) = (show E2 from v.1) 1 • (show E2 from (e2 t).1)
  rw [coe_e2]
  ext i
  fin_cases i
  · simpa using h1
  · simp

/-- The fibre dimension `dim ℝ² - dim ℝ` is `1`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
theorem fibreIndex : 1 = Module.finrank ℝ E2 - Module.finrank ℝ ℝ := by simp

/-- The basis `(e₂)` of `ker dπ_t`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
def fibreBasis (t : E2) :
    Module.Basis (Fin (Module.finrank ℝ E2 - Module.finrank ℝ ℝ)) ℝ (fibreKer t) :=
  (Module.Basis.mk (v := fun _ : Fin 1 => e2 t)
    (linearIndependent_unique_iff.mpr fun h => by
      have := congrArg (fun v : fibreKer t => (show E2 from v.1) 1) h
      change (1 : ℝ) = (0 : E2) 1 at this
      simp at this)
    (fun v _ => by
      rw [eq_smul_e2 t v]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_of_mem ⟨0, rfl⟩))).reindex
    (finCongr fibreIndex)

/-- The basis vector is `e₂`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
theorem fibreBasis_apply (t : E2) (j) : fibreBasis t j = e2 t := by
  simp [fibreBasis]

open Classical in
/-- The sign of an orientation of `ker dπ_t` against `e₂`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
def orientSign (t : E2) (o : Orientation ℝ (fibreKer t) (Fin (Module.finrank ℝ E2 -
    Module.finrank ℝ ℝ))) : ℚ :=
  if o = (fibreBasis t).orientation then 1 else -1

/-- The sign is odd in the orientation.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
theorem orientSign_neg (t : E2) (o) : orientSign t (-o) = -orientSign t o := by
  classical
  rcases (fibreBasis t).orientation_eq_or_eq_neg o with rfl | rfl
  · rw [orientSign, if_neg (Module.Ray.ne_neg_self _).symm, orientSign, if_pos rfl]
  · have hnn : - -(fibreBasis t).orientation = (fibreBasis t).orientation :=
      @neg_neg (Orientation ℝ (fibreKer t) (Fin (Module.finrank ℝ E2 - Module.finrank ℝ ℝ)))
        Module.Ray.instInvolutiveNeg _
    rw [hnn, orientSign, if_pos rfl, orientSign, if_neg (Module.Ray.ne_neg_self _).symm,
      _root_.neg_neg]

/-- The sign squares to `1`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
theorem orientSign_mul_self (t : E2) (o) : orientSign t o * orientSign t o = 1 := by
  unfold orientSign
  split_ifs <;> norm_num

/-- The generator of the stalk of `ω_{T/Y}` at `t` for the orientation `o`: `± 1`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
def orientGen (t : E2) (o : Orientation ℝ (fibreKer t) (Fin (Module.finrank ℝ E2 -
    Module.finrank ℝ ℝ))) : constSheaf.presheaf.stalk t :=
  orientSign t o • (stalkIso t).inv.hom (1 : ℚ)

/-- The generators are nonzero.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
theorem orientGen_ne_zero (t : E2) (o) : orientGen t o ≠ 0 := by
  intro h
  have h1 := congrArg (stalkIso t).hom.hom h
  rw [orientGen, map_smul, Iso.inv_hom_id_apply, map_zero, smul_eq_mul, mul_one] at h1
  have h2 := orientSign_mul_self t o
  rw [h1, zero_mul] at h2
  exact zero_ne_one h2

/-- The relative orientation local system `ω_{ℝ²/ℝ}` of `π : ℝ² → ℝ`, `(x, y) ↦ x`, with
coefficients in `ℚ`: the constant sheaf `ℚ`, generated at `t` by `± 1` according to whether the
orientation of the fibre `ker dπ_t = ℝ e₂` agrees with `e₂`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
def omegaProj0 : RelativeOrientationLocalSystem 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ℚ proj0 where
  sheaf := constSheaf
  isLocallyConstant _ := ⟨⊤, trivial, isConstant_sheafRestrict_constSheaf ⊤⟩
  finiteDimensional_stalk t := Module.Finite.equiv (stalkIso t).toLinearEquiv.symm
  gen := orientGen
  gen_neg t o := by rw [orientGen, orientGen, orientSign_neg, neg_smul]
  gen_ne_zero := orientGen_ne_zero
  exists_smul_gen t o v := ⟨(stalkIso t).hom.hom v * orientSign t o, by
    rw [orientGen, smul_smul, mul_assoc, orientSign_mul_self, mul_one, ← map_smul, smul_eq_mul,
      mul_one]
    exact (Iso.hom_inv_id_apply (stalkIso t) v).symm⟩
  locally_gen _ := ⟨⊤, trivial, globalOne, fun _ _ => EuclideanSpace.single 1 1,
    continuousOn_const, fun t ht => ⟨fibreBasis t, fun j => by
      rw [fibreBasis_apply,
        ← Bundle.Trivialization.symmL_apply (R := ℝ) _ (by simp [chartAt_self_eq]),
        TangentBundle.symmL_model_space]
      rfl, by
      rw [orientGen, orientSign, if_pos rfl, one_smul]
      exact germ_globalOne t⟩⟩

end OmegaProj0

/-- `ω_{ℝ²/ℝ}` exists for the projection `ℝ² → ℝ`, `(x, y) ↦ x`, with coefficients `ℚ`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
theorem nonempty_relativeOrientationLocalSystem_proj0 :
    Nonempty (RelativeOrientationLocalSystem 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ℚ proj0) :=
  ⟨omegaProj0⟩

/-- No `ω_{T/Y}` exists for the constant map `ℝ → ℝ`: its fibre `ker dπ = ℝ` is a line, but the
generators are indexed by orientations in dimension `dim ℝ - dim ℝ = 0`.
Catalogue: rt-def-relative-orientation-local-system-t-y. -/
theorem isEmpty_relativeOrientationLocalSystem_const (k : Type) [Field k] :
    IsEmpty (RelativeOrientationLocalSystem 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) k fun _ : ℝ => (0 : ℝ)) := by
  constructor
  intro S
  obtain ⟨U, hU, _s, _e, -, h⟩ := S.locally_gen (0 : ℝ)
  obtain ⟨b, -⟩ := h 0 hU
  have hmem : (1 : ℝ) ∈ LinearMap.ker
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) 0).toLinearMap := by
    rw [mfderiv_const]
    rfl
  have : Nontrivial (LinearMap.ker
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) 0).toLinearMap) :=
    ⟨⟨⟨(1 : ℝ), hmem⟩, 0, fun h => one_ne_zero (α := ℝ) (congrArg Subtype.val h)⟩⟩
  obtain ⟨j⟩ := b.index_nonempty
  exact absurd j.isLt (by simp)

end ExactLagrangianSanity
