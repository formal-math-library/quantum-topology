import Canon.Geometry.Manifold.Symplectic.DualPair
import Canon.Geometry.Manifold.Symplectic.Hamiltonian.Sanity
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

open Set Function Manifold
open scoped Manifold ContDiff RightActions

noncomputable section

local notation "E2" => Fin 2 → ℝ
local notation "E0" => Fin 0 → ℝ

/-- The Poisson bivector `∂x ∧ ∂y` on `ℝ²`. -/
def stdBivector : (E2 →L[ℝ] ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousLinearMap.apply ℝ ℝ (![1, 0] : E2)).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℝ (E2 →L[ℝ] ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.apply ℝ ℝ (![0, 1] : E2))))

theorem stdBivector_apply (a b : E2 →L[ℝ] ℝ) :
    stdBivector ![a, b] = a ![1, 0] * b ![0, 1] - b ![1, 0] * a ![0, 1] := by
  simp [stdBivector, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Fin.removeNth_apply, ContinuousLinearMap.apply_apply]
  ring

theorem bivectorBracket_std (f g : E2 → ℝ) (x : E2) :
    bivectorBracket 𝓘(ℝ, E2) (fun _ => stdBivector) f g x =
      fderiv ℝ f x ![1, 0] * fderiv ℝ g x ![0, 1] -
        fderiv ℝ g x ![1, 0] * fderiv ℝ f x ![0, 1] := by
  simp only [bivectorBracket, mfderiv_eq_fderiv]
  exact stdBivector_apply _ _

theorem bivectorBracket_zero {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (f g : M → ℝ) : bivectorBracket I (fun _ => 0) f g = 0 := by
  funext x
  simp [bivectorBracket]

/-- The zero Poisson structure. -/
def zeroPoisson {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    PoissonStructure I M where
  bivector _ := 0
  contMDiff_bracket f g _ _ := by rw [bivectorBracket_zero]; exact contMDiff_const
  jacobi f g k _ _ _ := by simp only [bivectorBracket_zero, add_zero]

theorem poissonBracket_std (F G : E2 → ℝ) (p : E2) :
    stdSymplectic.poissonBracket F G p =
      fderiv ℝ F p ![1, 0] * fderiv ℝ G p ![0, 1] -
        fderiv ℝ F p ![0, 1] * fderiv ℝ G p ![1, 0] := by
  simp only [SymplecticForm.poissonBracket]
  rw [hamiltonianVectorField_std, hamiltonianVectorField_std]
  show areaForm ![_, _] = _
  simp [areaForm_apply]
  ring

theorem fderiv_comp_coord0 (v : ℝ → ℝ) (hv : Differentiable ℝ v) (p w : E2) :
    fderiv ℝ (v ∘ fun q : E2 => q 0) p w = deriv v (p 0) * w 0 := by
  have h := (hv (p 0)).hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_apply (𝕜 := ℝ) 0 p)
  rw [h.fderiv]
  simp [mul_comm]

theorem differentiable_of_contMDiff {v : ℝ → ℝ} (hv : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ v) :
    Differentiable ℝ v :=
  (contMDiff_iff_contDiff.mp hv).differentiable (by simp)

theorem poissonBracket_comp_coord0 (u v : ℝ → ℝ) (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) :
    stdSymplectic.poissonBracket (u ∘ fun q : E2 => q 0) (v ∘ fun q : E2 => q 0) = 0 := by
  funext p
  rw [poissonBracket_std, fderiv_comp_coord0 u hu, fderiv_comp_coord0 u hu,
    fderiv_comp_coord0 v hv, fderiv_comp_coord0 v hv]
  simp

/-- Functions of `x` are exactly the smooth functions Poisson-commuting with every function of
`x` on `(ℝ², dx ∧ dy)`. -/
theorem poissonOrthogonal_coord0 :
    poissonOrthogonal 𝓘(ℝ, E2) stdSymplectic.poissonBracket
        (pullbackSmoothFunctions 𝓘(ℝ, ℝ) fun p : E2 => p 0) =
      pullbackSmoothFunctions 𝓘(ℝ, ℝ) fun p : E2 => p 0 := by
  ext F
  constructor
  · rintro ⟨hF, hA⟩
    have hF' : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.mp hF
    have hd : Differentiable ℝ F := hF'.differentiable (by simp)
    have h1 : ∀ p, fderiv ℝ F p ![0, 1] = 0 := fun p => by
      have h := congrFun (hA (fun q : E2 => q 0) ⟨id, contMDiff_id, rfl⟩) p
      rw [poissonBracket_std, fderiv_coord] at h
      simpa using h
    refine ⟨fun s => F (s • ![1, 0]), contMDiff_iff_contDiff.mpr
      (hF'.comp (contDiff_id.smul contDiff_const)), funext fun p => ?_⟩
    let γ : ℝ → E2 := fun s => p 0 • ![1, 0] + s • ![0, 1]
    have hγ : ∀ s, HasDerivAt γ ![0, 1] s := fun s => by
      have h := ((hasDerivAt_id s).smul_const (![0, 1] : E2)).const_add (p 0 • ![1, 0])
      rw [one_smul] at h
      exact h
    have hc := is_const_of_deriv_eq_zero (f := F ∘ γ)
      (fun s => ((hd (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)).differentiableAt)
      (fun s => by rw [((hd (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)).deriv, h1]) (p 1) 0
    have hp : γ (p 1) = p := by funext i; fin_cases i <;> simp [γ]
    simp only [comp_apply, hp] at hc
    simp [hc, γ]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨hu.comp (contMDiff_iff_contDiff.mpr (contDiff_apply ℝ ℝ 0)), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact poissonBracket_comp_coord0 u v (differentiable_of_contMDiff hu)
      (differentiable_of_contMDiff hv)

theorem isSubmersion_coord0 : IsSubmersion 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ fun p : E2 => p 0 :=
  IsSubmersionOfComplement.isSubmersion (F := ℝ) fun x =>
    IsSubmersionAtOfComplement.mk_of_continuousAt (continuous_apply 0).continuousAt
      (ContinuousLinearEquiv.piFinTwo ℝ fun _ => ℝ) (chartAt E2 x) (chartAt ℝ (x 0))
      (mem_chart_source _ _) (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
      (IsManifold.chart_mem_maximalAtlas _) (fun y _ => by simp [chartAt_self_eq])

/-- Agreement (sign): the bracket of `∂x ∧ ∂y` is the Poisson bracket of `dx ∧ dy` on the
coordinates, `{x, y} = 1`. -/
theorem bivectorBracket_std_coord :
    bivectorBracket 𝓘(ℝ, E2) (fun _ => stdBivector) (fun p => p 0) (fun p => p 1) =
      stdSymplectic.poissonBracket (fun p => p 0) (fun p => p 1) := by
  funext x
  rw [poissonBracket_coord, bivectorBracket_std, fderiv_coord, fderiv_coord]
  simp

/-- On `(ℝ², {x, y} = 1)` the Hamiltonian flow of `H = y` is `φₜ(p) = p - t e₁`
(`dx/dt = {y, x} = -1`, `dy/dt = 0`). -/
theorem exists_hamiltonianFlow_coord1 :
    ∃ φ : HamiltonianFlow 𝓘(ℝ, E2) (fun _ => stdBivector) (fun p => p 1),
      ∀ t p, φ.toFun t p = p - t • ![1, 0] := by
  refine ⟨⟨fun t p => p - t • ![1, 0], fun p => by simp, fun g hg p t => ?_⟩, fun _ _ => rfl⟩
  have hd : Differentiable ℝ g := (contMDiff_iff_contDiff.mp hg).differentiable (by simp)
  have hc : HasDerivAt (fun s : ℝ => p - s • (![1, 0] : E2)) (-(![1, 0] : E2)) t := by
    simpa using ((hasDerivAt_id t).smul_const (![1, 0] : E2)).const_sub p
  refine ((hd _).hasFDerivAt.comp_hasDerivAt t hc).congr_deriv ?_
  rw [bivectorBracket_std, fderiv_coord, map_neg]
  simp

/-- Non-instance: the identity is not a Hamiltonian flow of `y` on `(ℝ², {x, y} = 1)`. -/
theorem not_exists_hamiltonianFlow_coord1_id :
    ¬ ∃ φ : HamiltonianFlow 𝓘(ℝ, E2) (fun _ : E2 => stdBivector) (fun p : E2 => p 1),
      ∀ t p, φ.toFun t p = p := by
  rintro ⟨φ, hφ⟩
  have h := φ.hasDerivAt (fun p : E2 => p 0)
    (contMDiff_iff_contDiff.mpr (contDiff_apply ℝ ℝ (0 : Fin 2))) 0 0
  simp only [hφ] at h
  rw [bivectorBracket_std, fderiv_coord, fderiv_coord] at h
  have h0 := h.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simp at h0

/-- Degenerate case: for the zero bivector every Hamiltonian flow is stationary. -/
theorem hamiltonianFlow_zero_eq (h : E2 → ℝ)
    (φ : HamiltonianFlow 𝓘(ℝ, E2) (fun _ => 0) h) (t : ℝ) (p : E2) : φ.toFun t p = p := by
  funext i
  have hd := fun s => φ.hasDerivAt (fun q : E2 => q i)
    (contMDiff_iff_contDiff.mpr (contDiff_apply ℝ ℝ i)) p s
  simp only [bivectorBracket_zero, Pi.zero_apply] at hd
  have hc := is_const_of_deriv_eq_zero (f := fun s => φ.toFun s p i)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa [φ.map_zero] using hc

/-- Instance: `ℝ ← (ℝ², dx ∧ dy) → ℝ`, both legs the coordinate `x`, with the zero Poisson
structure on `ℝ`, is a dual pair. -/
theorem isDualPair_coord0_coord0 :
    stdSymplectic.IsDualPair (zeroPoisson 𝓘(ℝ, ℝ) ℝ) (zeroPoisson 𝓘(ℝ, ℝ) ℝ)
      (fun p : E2 => p 0) (fun p : E2 => p 0) where
  surjective_left s := ⟨![s, 0], rfl⟩
  isSubmersion_left := isSubmersion_coord0
  surjective_right s := ⟨![s, 0], rfl⟩
  isSubmersion_right := isSubmersion_coord0
  poisson_left u v hu hv := by
    rw [poissonBracket_comp_coord0 u v (differentiable_of_contMDiff hu)
      (differentiable_of_contMDiff hv)]
    exact (congrArg (· ∘ fun p : E2 => p 0) (bivectorBracket_zero _ u v)).symm
  poisson_right u v hu hv := by
    rw [poissonBracket_comp_coord0 u v (differentiable_of_contMDiff hu)
      (differentiable_of_contMDiff hv)]
    exact (congrArg (· ∘ fun p : E2 => p 0) (bivectorBracket_zero _ u v)).symm
  orthogonal_left := poissonOrthogonal_coord0
  orthogonal_right := poissonOrthogonal_coord0

/-- Non-instance: `(x, y) : ℝ ← ℝ² → ℝ` is not a dual pair, since `{x, y} = 1 ≠ 0`. -/
theorem not_isDualPair_coord0_coord1 :
    ¬ stdSymplectic.IsDualPair (zeroPoisson 𝓘(ℝ, ℝ) ℝ) (zeroPoisson 𝓘(ℝ, ℝ) ℝ)
      (fun p : E2 => p 0) (fun p : E2 => p 1) := by
  intro h
  have hx : (fun p : E2 => p 0) ∈ pullbackSmoothFunctions 𝓘(ℝ, ℝ) fun p : E2 => p 0 :=
    ⟨id, contMDiff_id, rfl⟩
  rw [← h.orthogonal_right] at hx
  have h0 := congrFun (hx.2 (fun p => p 1) ⟨id, contMDiff_id, rfl⟩) 0
  rw [poissonBracket_coord] at h0
  exact one_ne_zero h0

/-- Non-instance (the submersion clause matters): `p ↦ (x, 0) : ℝ² → ℝ²` (zero Poisson structure
on the target) satisfies the orthogonality condition with itself but is not a dual pair. -/
theorem not_isDualPair_embed_coord0 :
    poissonOrthogonal 𝓘(ℝ, E2) stdSymplectic.poissonBracket
        (pullbackSmoothFunctions 𝓘(ℝ, E2) fun p : E2 => ![p 0, 0]) =
      pullbackSmoothFunctions 𝓘(ℝ, E2) (fun p : E2 => ![p 0, 0]) ∧
    ¬ stdSymplectic.IsDualPair (zeroPoisson 𝓘(ℝ, E2) E2) (zeroPoisson 𝓘(ℝ, E2) E2)
      (fun p : E2 => ![p 0, 0]) (fun p : E2 => ![p 0, 0]) := by
  have he : pullbackSmoothFunctions 𝓘(ℝ, E2) (fun p : E2 => ![p 0, 0]) =
      pullbackSmoothFunctions 𝓘(ℝ, ℝ) fun p : E2 => p 0 := by
    ext F
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hi : ContDiff ℝ ∞ fun s : ℝ => (![s, 0] : E2) := by
        have h : (fun s : ℝ => (![s, 0] : E2)) = fun s => s • ![1, 0] := by
          funext s i; fin_cases i <;> simp
        rw [h]; exact contDiff_id.smul contDiff_const
      exact ⟨fun s => u ![s, 0], hu.comp (contMDiff_iff_contDiff.mpr hi), rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨fun q => v (q 0), hv.comp (contMDiff_iff_contDiff.mpr (contDiff_apply ℝ ℝ 0)), rfl⟩
  refine ⟨by rw [he, poissonOrthogonal_coord0], fun h => ?_⟩
  obtain ⟨p, hp⟩ := h.surjective_left ![0, 1]
  simpa using congrFun hp 1

theorem localTwoForm_zero {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (x : M) : localTwoForm I M (fun _ => 0) x = fun _ => 0 := by
  funext y
  exact map_zero (ContinuousAlternatingMap.compContinuousLinearMapₗ (ι := Fin 2) (N := ℝ) _)

theorem isSubmersion_toPoint : IsSubmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, E0) ∞ fun _ : ℝˣ => (0 : E0) :=
  IsSubmersionOfComplement.isSubmersion (F := ℝ) fun x =>
    IsSubmersionAtOfComplement.mk_of_continuousAt continuousAt_const
      (ContinuousLinearEquiv.uniqueProd ℝ ℝ E0).symm (chartAt ℝ x) (chartAt E0 0)
      (mem_chart_source _ _) (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
      (IsManifold.chart_mem_maximalAtlas _) (fun _ _ => Subsingleton.elim _ _)

/-- The trivial bundle `ℝˣ → pt` with `ℝˣ` acting by right multiplication and the zero form. -/
def unitsBundle : PrincipalBundleWithForm 𝓘(ℝ, ℝ) 𝓘(ℝ, E0) 𝓘(ℝ, ℝ) ℝˣ E0 ℝˣ where
  proj _ := 0
  surjective_proj _ := ⟨1, Subsingleton.elim _ _⟩
  isSubmersion_proj := isSubmersion_toPoint
  contMDiff_smul := contMDiff_mul 𝓘(ℝ, ℝ) ∞
  proj_eq_proj_iff p q := ⟨fun _ => ⟨p⁻¹ * q, by simp⟩,
    fun _ => Subsingleton.elim _ _⟩
  free p g h := by simpa using h
  form _ := 0
  contDiffWithinAt_form p := by rw [localTwoForm_zero]; exact contDiffWithinAt_const
  closed_form p := by rw [localTwoForm_zero]; exact extDerivWithin_const_eq_zero _ _ _
  pullbackTwoForm_smul g := by
    funext p
    exact map_zero (ContinuousAlternatingMap.compContinuousLinearMapₗ (ι := Fin 2) (N := ℝ) _)

/-- Instance (degenerate base): a Lie group over a point is a principal bundle with the zero
form. -/
theorem nonempty_principalBundleWithForm_units :
    Nonempty (PrincipalBundleWithForm 𝓘(ℝ, ℝ) 𝓘(ℝ, E0) 𝓘(ℝ, ℝ) ℝˣ E0 ℝˣ) :=
  ⟨unitsBundle⟩

/-- The trivial action of `ℝˣ` on the point. -/
abbrev trivialAction : MulAction ℝˣᵐᵒᵖ E0 where
  smul _ p := p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Non-instance: the trivial action of `ℝˣ` on a point, over that point, is not a principal
bundle (it is not free), although its orbits are the fibres of the submersion `id`. -/
theorem not_nonempty_principalBundle_trivialAction :
    letI := trivialAction
    ¬ Nonempty (ContMDiffPrincipalBundle 𝓘(ℝ, E0) 𝓘(ℝ, E0) 𝓘(ℝ, ℝ) E0 E0 ℝˣ) := by
  let _ : MulAction ℝˣᵐᵒᵖ E0 := trivialAction
  rintro ⟨B⟩
  have h := congrArg Units.val (B.free 0 (Units.mk0 2 two_ne_zero) (Subsingleton.elim _ _))
  norm_num at h

/-- The map `p ↦ p (1 + p²)` on `ℝˣ`. -/
def cubicUnit (p : ℝˣ) : ℝˣ := p * Units.mk0 (1 + (p : ℝ) ^ 2) (by positivity)

/-- Non-instance (equivariance): `p ↦ p (1 + p²)` is smooth and preserves the zero form but is not
a morphism `ℝˣ → ℝˣ` of principal bundles for any group homomorphism. -/
theorem not_exists_hom_cubicUnit :
    ¬ ∃ φ : PrincipalBundleWithForm.Hom unitsBundle unitsBundle, φ.toFun = cubicUnit := by
  rintro ⟨φ, hφ⟩
  obtain ⟨ψ, hψ⟩ := φ.exists_groupHom
  let two : ℝˣ := Units.mk0 2 two_ne_zero
  have h1 := congrArg Units.val (hψ 1 two)
  have h2 := congrArg Units.val (hψ two two)
  simp only [hφ, op_smul_eq_mul, cubicUnit, Units.val_mul, Units.val_mk0, Units.val_one, two]
    at h1 h2
  nlinarith

/-- Characterisation: inversion `p ↦ p⁻¹`, along the homomorphism `g ↦ g⁻¹`, is a morphism
`ℝˣ → ℝˣ` (the group homomorphism of a morphism need not be the identity). -/
theorem exists_hom_inv :
    ∃ φ : PrincipalBundleWithForm.Hom unitsBundle unitsBundle, ∀ p, φ.toFun p = p⁻¹ :=
  ⟨{ toFun := fun p => p⁻¹, contMDiff := contMDiff_inv 𝓘(ℝ, ℝ) ∞
     exists_groupHom := ⟨invMonoidHom, fun p g => by simp [mul_comm]⟩
     pullbackTwoForm_form := by
       funext p
       exact map_zero (ContinuousAlternatingMap.compContinuousLinearMapₗ (ι := Fin 2) (N := ℝ) _) },
   fun _ => rfl⟩

set_option quotPrecheck false in
local notation "I2" => (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))

/-- `ℝˣ` acting on `ℝˣ × ℝ` by right multiplication on the first factor. -/
abbrev unitsLineAction : MulAction ℝˣᵐᵒᵖ (ℝˣ × ℝ) where
  smul g p := (p.1 * g.unop, p.2)
  one_smul p := by
    show (p.1 * (1 : ℝˣᵐᵒᵖ).unop, p.2) = p
    simp
  mul_smul g h p := by
    show (p.1 * (g * h).unop, p.2) = ((p.1 * h.unop) * g.unop, p.2)
    simp [mul_assoc]

attribute [local instance] unitsLineAction

theorem unitsLine_smul (p : ℝˣ × ℝ) (g : ℝˣ) : p <• g = (p.1 * g, p.2) := rfl

theorem extChartAt_unitsLine_apply (p q : ℝˣ × ℝ) :
    extChartAt I2 p q = ((q.1 : ℝ), q.2) := rfl

theorem extChartAt_unitsLine_eq (p q : ℝˣ × ℝ) : extChartAt I2 p = extChartAt I2 q := rfl

theorem extChartAt_unitsLine_symm_fst {p : ℝˣ × ℝ} {y : ℝ × ℝ}
    (hy : y ∈ (extChartAt I2 p).target) : (((extChartAt I2 p).symm y).1 : ℝ) = y.1 :=
  congrArg Prod.fst ((extChartAt I2 p).right_inv hy)

/-- The area form `dx ∧ dy` on `ℝ × ℝ`. -/
def areaProd : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.snd ℝ ℝ ℝ)))

theorem areaProd_apply (v : Fin 2 → ℝ × ℝ) :
    areaProd v = (v 0).1 * (v 1).2 - (v 1).1 * (v 0).2 := by
  simp [areaProd, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Fin.removeNth_apply]
  ring

/-- The invariant form `x⁻¹ dx ∧ dy` on `ℝˣ × ℝ`. -/
def unitsLineForm (p : ℝˣ × ℝ) : TangentSpace I2 p [⋀^Fin 2]→L[ℝ] ℝ :=
  ((p.1 : ℝ)⁻¹) • areaProd

theorem localTwoForm_unitsLine (p : ℝˣ × ℝ) :
    localTwoForm I2 (ℝˣ × ℝ) unitsLineForm p =ᶠ[nhds (extChartAt I2 p p)]
      fun y => (y.1)⁻¹ • areaProd := by
  filter_upwards [isOpen_extChartAt_target (I := I2) p |>.mem_nhds (mem_extChartAt_target p)]
    with y hy
  set q := (extChartAt I2 p).symm y
  have hq : extChartAt I2 q q = y := (extChartAt I2 p).right_inv hy
  have h : localTwoForm I2 (ℝˣ × ℝ) unitsLineForm p y =
      localTwoForm I2 (ℝˣ × ℝ) unitsLineForm q (extChartAt I2 q q) := by
    rw [hq]; rfl
  rw [h, localTwoForm, (extChartAt I2 q).left_inv (mem_extChartAt_source q),
    mfderivWithin_range_extChartAt_symm, ← hq]
  ext v
  simp only [unitsLineForm]
  rfl

/-- `(x, y) ↦ (a x, c y)` written as a continuous linear map. -/
def scaleCLM (a c : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem mfderiv_unitsLine_scale (a : ℝˣ) (c : ℝ) (q : ℝˣ × ℝ) :
    mfderiv I2 I2 (fun z : ℝˣ × ℝ => (z.1 * a, c * z.2)) q = scaleCLM a c := by
  have hc : Continuous fun z : ℝˣ × ℝ => (z.1 * a, c * z.2) := by fun_prop
  refine (HasMFDerivAt.mfderiv ⟨hc.continuousAt, ?_⟩)
  have he : writtenInExtChartAt I2 I2 q (fun z : ℝˣ × ℝ => (z.1 * a, c * z.2)) =ᶠ[nhds
      (extChartAt I2 q q)] scaleCLM a c := by
    filter_upwards [isOpen_extChartAt_target (I := I2) q |>.mem_nhds (mem_extChartAt_target q)]
      with y hy
    have h1 := extChartAt_unitsLine_symm_fst hy
    have h2 := congrArg Prod.snd ((extChartAt I2 q).right_inv hy)
    simp only [writtenInExtChartAt, comp_apply, extChartAt_unitsLine_apply, Units.val_mul,
      scaleCLM] at h2 ⊢
    ext <;> simp_all [mul_comm]
  exact ((scaleCLM a c).hasFDerivAt.congr_of_eventuallyEq he).hasFDerivWithinAt

theorem isSubmersion_unitsLine_snd : IsSubmersion I2 𝓘(ℝ, ℝ) ∞ (Prod.snd : ℝˣ × ℝ → ℝ) :=
  IsSubmersionOfComplement.isSubmersion (F := ℝ) fun x =>
    IsSubmersionAtOfComplement.mk_of_continuousAt continuous_snd.continuousAt
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) (chartAt _ x) (chartAt ℝ x.2)
      (mem_chart_source _ _) (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
      (IsManifold.chart_mem_maximalAtlas _) (fun _ _ => rfl)

theorem smul_unitsLine_eq (g : ℝˣ) :
    (fun z : ℝˣ × ℝ => z <• g) = fun z => (z.1 * g, 1 * z.2) := by
  funext z; simp [unitsLine_smul]

theorem areaProd_comp_scaleCLM (a c : ℝ) (v : Fin 2 → ℝ × ℝ) :
    areaProd (scaleCLM a c ∘ v) = a * c * areaProd v := by
  simp only [areaProd_apply, comp_apply, scaleCLM, ContinuousLinearMap.prod_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

/-- The form `dx ∧ dy` on `ℝˣ × ℝ` (not invariant). -/
def dxdyForm (p : ℝˣ × ℝ) : TangentSpace I2 p [⋀^Fin 2]→L[ℝ] ℝ := areaProd

theorem pullbackTwoForm_unitsLine_scale (a : ℝˣ) (c : ℝ) :
    pullbackTwoForm I2 I2 (fun z : ℝˣ × ℝ => (z.1 * a, c * z.2)) unitsLineForm =
      c • unitsLineForm := by
  funext q
  refine ContinuousAlternatingMap.ext fun v : Fin 2 → ℝ × ℝ => ?_
  show ((q.1 * a : ℝˣ) : ℝ)⁻¹ *
      areaProd (mfderiv I2 I2 (fun z : ℝˣ × ℝ => (z.1 * a, c * z.2)) q ∘ v) =
    c * ((q.1 : ℝ)⁻¹ * areaProd v)
  rw [mfderiv_unitsLine_scale]
  refine (congrArg (((q.1 * a : ℝˣ) : ℝ)⁻¹ * ·) (areaProd_comp_scaleCLM a c v)).trans ?_
  rw [Units.val_mul]
  field_simp

theorem pullbackTwoForm_unitsLine_scale_dxdy (a : ℝˣ) (c : ℝ) :
    pullbackTwoForm I2 I2 (fun z : ℝˣ × ℝ => (z.1 * a, c * z.2)) dxdyForm =
      ((a : ℝ) * c) • dxdyForm := by
  funext q
  refine ContinuousAlternatingMap.ext fun v : Fin 2 → ℝ × ℝ => ?_
  show areaProd (mfderiv I2 I2 (fun z : ℝˣ × ℝ => (z.1 * a, c * z.2)) q ∘ v) =
    (a : ℝ) * c * areaProd v
  rw [mfderiv_unitsLine_scale]
  exact areaProd_comp_scaleCLM a c v

/-- The principal `ℝˣ`-bundle `ℝˣ × ℝ → ℝ` with the invariant closed form `x⁻¹ dx ∧ dy`. -/
def unitsLineBundle : PrincipalBundleWithForm I2 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ℝˣ × ℝ) ℝ ℝˣ where
  proj := Prod.snd
  surjective_proj y := ⟨(1, y), rfl⟩
  isSubmersion_proj := isSubmersion_unitsLine_snd
  contMDiff_smul := by
    show ContMDiff _ _ ∞ fun q : (ℝˣ × ℝ) × ℝˣ => (q.1.1 * q.2, q.1.2)
    exact ((contMDiff_mul 𝓘(ℝ, ℝ) ∞).comp (contMDiff_fst.fst.prodMk contMDiff_snd)).prodMk
      contMDiff_fst.snd
  proj_eq_proj_iff p q := ⟨fun h => ⟨p.1⁻¹ * q.1, by rw [unitsLine_smul]; ext <;> simp [h]⟩,
    fun ⟨g, hg⟩ => by rw [hg]; rfl⟩
  free p g h := by simpa [unitsLine_smul] using congrArg Prod.fst h
  form := unitsLineForm
  contDiffWithinAt_form p := by
    refine (ContDiffAt.congr_of_eventuallyEq ?_ (localTwoForm_unitsLine p)).contDiffWithinAt
    refine (contDiffAt_fst.inv ?_).smul contDiffAt_const
    simp
  closed_form p := by
    ext v
    refine (extDerivWithin _ _ _).toAlternatingMap.map_linearDependent (K := ℝ) v fun h => ?_
    have := h.fintype_card_le_finrank
    simp at this
  pullbackTwoForm_smul g := by
    rw [smul_unitsLine_eq, pullbackTwoForm_unitsLine_scale, one_smul]

/-- Instance (nonzero form): `ℝˣ × ℝ → ℝ`, with `ℝˣ` acting by right multiplication on the first
factor, is a principal bundle with the invariant closed form `x⁻¹ dx ∧ dy`, which is nonzero. -/
theorem exists_principalBundleWithForm_unitsLine :
    ∃ W : PrincipalBundleWithForm I2 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ℝˣ × ℝ) ℝ ℝˣ,
      W.form = unitsLineForm ∧ W.form (1, 0) ![(1, 0), (0, 1)] = 1 :=
  ⟨unitsLineBundle, rfl, by
    show ((1 : ℝˣ) : ℝ)⁻¹ * areaProd ![(1, 0), (0, 1)] = 1
    simp [areaProd_apply]⟩

/-- Non-instance (invariance): no principal bundle structure on `ℝˣ × ℝ → ℝ` carries the form
`dx ∧ dy`, which right translation by `2` scales by `2`. -/
theorem not_exists_principalBundleWithForm_dxdy :
    ¬ ∃ W : PrincipalBundleWithForm I2 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ℝˣ × ℝ) ℝ ℝˣ, W.form = dxdyForm := by
  rintro ⟨W, hW⟩
  have h := W.pullbackTwoForm_smul (Units.mk0 2 two_ne_zero)
  rw [hW, smul_unitsLine_eq, pullbackTwoForm_unitsLine_scale_dxdy] at h
  have h1 := congrArg (fun β => β (1, 0) ![(1, 0), (0, 1)]) h
  simp only [Pi.smul_apply, dxdyForm, Units.val_mk0] at h1
  change (2 * 1 : ℝ) * areaProd ![(1, 0), (0, 1)] = areaProd ![(1, 0), (0, 1)] at h1
  simp [areaProd_apply] at h1

/-- Non-instance (`f*α₂ = α₁`): `(x, y) ↦ (x, 2y)` is smooth and equivariant along the identity of
`ℝˣ`, but is not an endomorphism of `ℝˣ × ℝ → ℝ` with `x⁻¹ dx ∧ dy`: it pulls the form back to
twice itself. -/
theorem not_exists_hom_scaleSnd :
    ContMDiff I2 I2 ∞ (fun z : ℝˣ × ℝ => (z.1, 2 * z.2)) ∧
      (∀ (p : ℝˣ × ℝ) (g : ℝˣ), (p <• g).1 = p.1 * g ∧
        (fun z : ℝˣ × ℝ => (z.1, 2 * z.2)) (p <• g) = (p.1 * g, 2 * p.2)) ∧
      ¬ ∃ F : unitsLineBundle.Hom unitsLineBundle, F.toFun = fun z => (z.1, 2 * z.2) := by
  have hf : (fun z : ℝˣ × ℝ => (z.1, 2 * z.2)) = fun z => (z.1 * 1, 2 * z.2) := by
    funext z; simp
  refine ⟨contMDiff_fst.prodMk ((contMDiff_iff_contDiff.2 (contDiff_const.mul contDiff_id)).comp
    contMDiff_snd), fun p g => ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨F, hF⟩
  have h : pullbackTwoForm I2 I2 F.toFun unitsLineForm = unitsLineForm := F.pullbackTwoForm_form
  rw [hF, hf, pullbackTwoForm_unitsLine_scale] at h
  have h1 := congrArg (fun β => β (1, 0) ![(1, 0), (0, 1)]) h
  simp only [Pi.smul_apply, unitsLineForm] at h1
  change (2 : ℝ) * (((1 : ℝˣ) : ℝ)⁻¹ * areaProd ![(1, 0), (0, 1)]) =
    ((1 : ℝˣ) : ℝ)⁻¹ * areaProd ![(1, 0), (0, 1)] at h1
  simp [areaProd_apply] at h1

theorem bivectorBracket_std_fun (f g : E2 → ℝ) :
    bivectorBracket 𝓘(ℝ, E2) (fun _ => stdBivector) f g = fun x =>
      fderiv ℝ f x ![1, 0] * fderiv ℝ g x ![0, 1] - fderiv ℝ g x ![1, 0] * fderiv ℝ f x ![0, 1] :=
  funext fun x => bivectorBracket_std f g x

theorem contDiff_fderiv_of_contMDiff {f : E2 → ℝ} (hf : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ f) :
    ContDiff ℝ ∞ (fderiv ℝ f) :=
  (contDiff_infty_iff_fderiv.mp (contMDiff_iff_contDiff.mp hf)).2

theorem hasFDerivAt_fderiv_apply {f : E2 → ℝ} (hf : ContDiff ℝ ∞ (fderiv ℝ f)) (v x : E2) :
    HasFDerivAt (fun y => fderiv ℝ f y v) ((fderiv ℝ (fderiv ℝ f) x).flip v) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := (hf.differentiable (by simp)).differentiableAt
  simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)

/-- The derivative of the bracket `{f, g} = ∂ₓf ∂ᵧg − ∂ᵧf ∂ₓg` of `∂x ∧ ∂y` (product rule). -/
theorem fderiv_bracket_std {f g : E2 → ℝ} (hf : ContDiff ℝ ∞ (fderiv ℝ f))
    (hg : ContDiff ℝ ∞ (fderiv ℝ g)) (x w : E2) :
    fderiv ℝ (bivectorBracket 𝓘(ℝ, E2) (fun _ => stdBivector) f g) x w =
      fderiv ℝ f x ![1, 0] * fderiv ℝ (fderiv ℝ g) x w ![0, 1] +
        fderiv ℝ g x ![0, 1] * fderiv ℝ (fderiv ℝ f) x w ![1, 0] -
      (fderiv ℝ g x ![1, 0] * fderiv ℝ (fderiv ℝ f) x w ![0, 1] +
        fderiv ℝ f x ![0, 1] * fderiv ℝ (fderiv ℝ g) x w ![1, 0]) := by
  have hA := hasFDerivAt_fderiv_apply hf ![1, 0] x
  have hB := hasFDerivAt_fderiv_apply hg ![0, 1] x
  have hC := hasFDerivAt_fderiv_apply hg ![1, 0] x
  have hD := hasFDerivAt_fderiv_apply hf ![0, 1] x
  have h := (hA.mul hB).sub (hC.mul hD)
  rw [bivectorBracket_std_fun]
  refine (congrArg (fun L => L w) h.fderiv).trans ?_
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]

theorem two_le_infty : minSmoothness ℝ 2 ≤ ∞ := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr le_top

/-- Model: the standard Poisson structure `∂x ∧ ∂y` on `ℝ²`, `{f, g} = ∂ₓf ∂ᵧg − ∂ᵧf ∂ₓg`
(`{x, y} = 1`, `bivectorBracket_std_coord`); Jacobi holds by the symmetry of second
derivatives. -/
def stdPoisson : PoissonStructure 𝓘(ℝ, E2) E2 where
  bivector _ := stdBivector
  contMDiff_bracket f g hf hg := by
    rw [bivectorBracket_std_fun, contMDiff_iff_contDiff]
    have hf' := contDiff_fderiv_of_contMDiff hf
    have hg' := contDiff_fderiv_of_contMDiff hg
    exact ((hf'.clm_apply contDiff_const).mul (hg'.clm_apply contDiff_const)).sub
      ((hg'.clm_apply contDiff_const).mul (hf'.clm_apply contDiff_const))
  jacobi f g k hf hg hk := by
    have hf' := contDiff_fderiv_of_contMDiff hf
    have hg' := contDiff_fderiv_of_contMDiff hg
    have hk' := contDiff_fderiv_of_contMDiff hk
    funext x
    have sf := ((contMDiff_iff_contDiff.mp hf).contDiffAt (x := x)).isSymmSndFDerivAt two_le_infty
    have sg := ((contMDiff_iff_contDiff.mp hg).contDiffAt (x := x)).isSymmSndFDerivAt two_le_infty
    have sk := ((contMDiff_iff_contDiff.mp hk).contDiffAt (x := x)).isSymmSndFDerivAt two_le_infty
    simp only [Pi.add_apply, Pi.zero_apply, bivectorBracket_std, fderiv_bracket_std hg' hk',
      fderiv_bracket_std hk' hf', fderiv_bracket_std hf' hg', sf.eq ![0, 1] ![1, 0],
      sg.eq ![0, 1] ![1, 0], sk.eq ![0, 1] ![1, 0]]
    ring

/-- Agreement: `stdPoisson` has the bracket `{x, y} = 1` of `dx ∧ dy`. -/
theorem stdPoisson_bracket_coord :
    bivectorBracket 𝓘(ℝ, E2) stdPoisson.bivector (fun p => p 0) (fun p => p 1) =
      stdSymplectic.poissonBracket (fun p => p 0) (fun p => p 1) :=
  bivectorBracket_std_coord

/-- Model: the Hamiltonian flow of `H = y` on `(ℝ², {x, y} = 1)` is the translation
`φₜ(p) = p - t e₁` (`dx/dt = {y, x} = -1`, `dy/dt = 0`). -/
def hamiltonianFlowCoord1 :
    HamiltonianFlow 𝓘(ℝ, E2) (fun _ : E2 => stdBivector) (fun p : E2 => p 1) where
  toFun t p := p - t • (![1, 0] : E2)
  map_zero p := by simp
  hasDerivAt g hg p t := by
    have hd : Differentiable ℝ g := (contMDiff_iff_contDiff.mp hg).differentiable (by simp)
    have hc : HasDerivAt (fun s : ℝ => p - s • (![1, 0] : E2)) (-(![1, 0] : E2)) t := by
      simpa using ((hasDerivAt_id t).smul_const (![1, 0] : E2)).const_sub p
    refine ((hd _).hasFDerivAt.comp_hasDerivAt t hc).congr_deriv ?_
    rw [bivectorBracket_std, fderiv_coord, map_neg]
    simp

theorem hamiltonianFlowCoord1_apply (t : ℝ) (p : E2) :
    hamiltonianFlowCoord1.toFun t p = p - t • ![1, 0] := rfl

/-- Model: the principal `ℝˣ`-bundle `ℝˣ × ℝ → ℝ` (right multiplication on the first factor),
the smooth principal bundle underlying `unitsLineBundle`, built field by field. -/
def unitsLinePrincipalBundle :
    ContMDiffPrincipalBundle I2 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ℝˣ × ℝ) ℝ ℝˣ where
  proj := Prod.snd
  surjective_proj y := ⟨(1, y), rfl⟩
  isSubmersion_proj := isSubmersion_unitsLine_snd
  contMDiff_smul := by
    show ContMDiff _ _ ∞ fun q : (ℝˣ × ℝ) × ℝˣ => (q.1.1 * q.2, q.1.2)
    exact ((contMDiff_mul 𝓘(ℝ, ℝ) ∞).comp (contMDiff_fst.fst.prodMk contMDiff_snd)).prodMk
      contMDiff_fst.snd
  proj_eq_proj_iff p q := ⟨fun h => ⟨p.1⁻¹ * q.1, by rw [unitsLine_smul]; ext <;> simp [h]⟩,
    fun ⟨g, hg⟩ => by rw [hg]; rfl⟩
  free p g h := by simpa [unitsLine_smul] using congrArg Prod.fst h

theorem unitsLinePrincipalBundle_proj (p : ℝˣ × ℝ) : unitsLinePrincipalBundle.proj p = p.2 := rfl

/-- Model: the gauge translation `(x, y) ↦ (2x, y)` of `ℝˣ × ℝ`, equivariant along the identity
of `ℝˣ`, is an endomorphism of `unitsLineBundle`: it preserves `x⁻¹ dx ∧ dy`. -/
def unitsLineHomScale : PrincipalBundleWithForm.Hom unitsLineBundle unitsLineBundle where
  toFun z := (z.1 * Units.mk0 2 two_ne_zero, z.2)
  contMDiff := ((contMDiff_mul 𝓘(ℝ, ℝ) ∞).comp (contMDiff_fst.prodMk contMDiff_const)).prodMk
    contMDiff_snd
  exists_groupHom := ⟨MonoidHom.id ℝˣ, fun p g => by
    simp only [unitsLine_smul, MonoidHom.id_apply]
    exact Prod.ext (mul_right_comm _ _ _) rfl⟩
  pullbackTwoForm_form := by
    have hf : (fun z : ℝˣ × ℝ => (z.1 * Units.mk0 2 two_ne_zero, z.2)) =
        fun z => (z.1 * Units.mk0 2 two_ne_zero, 1 * z.2) := by
      funext z; simp
    show pullbackTwoForm I2 I2 (fun z : ℝˣ × ℝ => (z.1 * Units.mk0 2 two_ne_zero, z.2))
      unitsLineForm = unitsLineForm
    rw [hf, pullbackTwoForm_unitsLine_scale, one_smul]

/-- The gauge translation is not the identity. -/
theorem unitsLineHomScale_ne_id : unitsLineHomScale.toFun (1, 0) ≠ (1, 0) := by
  intro h
  have h1 := congrArg (fun z : ℝˣ × ℝ => (z.1 : ℝ)) h
  norm_num [unitsLineHomScale] at h1

local notation "𝔼1" => EuclideanSpace ℝ (Fin 1)
local notation "𝔼2" => EuclideanSpace ℝ (Fin 2)

namespace TransPrep

/-- The translation group `(ℝ, +)`, written multiplicatively. -/
def TransLine : Type := Multiplicative 𝔼1

instance : CommGroup TransLine := inferInstanceAs (CommGroup (Multiplicative 𝔼1))
instance : TopologicalSpace TransLine := inferInstanceAs (TopologicalSpace 𝔼1)
instance : ChartedSpace 𝔼1 TransLine := inferInstanceAs (ChartedSpace 𝔼1 𝔼1)
instance : T2Space TransLine := inferInstanceAs (T2Space 𝔼1)
instance : SecondCountableTopology TransLine := inferInstanceAs (SecondCountableTopology 𝔼1)
instance : IsManifold (𝓡 1) ∞ TransLine := inferInstanceAs (IsManifold (𝓡 1) ∞ 𝔼1)

/-- The additive coordinate of a translation. -/
def TransLine.toE (g : TransLine) : 𝔼1 := Multiplicative.toAdd g

/-- The translation by a vector. -/
def TransLine.ofE (v : 𝔼1) : TransLine := Multiplicative.ofAdd v

@[simp] theorem TransLine.toE_mul (g h : TransLine) : (g * h).toE = g.toE + h.toE := rfl
@[simp] theorem TransLine.toE_one : (1 : TransLine).toE = 0 := rfl
@[simp] theorem TransLine.toE_ofE (v : 𝔼1) : (TransLine.ofE v).toE = v := rfl
theorem TransLine.ext_toE {g h : TransLine} (e : g.toE = h.toE) : g = h := e

instance : LieGroup (𝓡 1) ∞ TransLine where
  contMDiff_mul := contMDiff_add (𝓡 1) ∞ (G := 𝔼1)
  contMDiff_inv := contMDiff_neg (𝓡 1) ∞ (G := 𝔼1)

/-- `v ↦ v₀ e₀ : ℝ¹ → ℝ²`, the direction of the translations. -/
def embedX : 𝔼1 →L[ℝ] 𝔼2 :=
  (EuclideanSpace.proj (0 : Fin 1)).smulRight (EuclideanSpace.single 0 1)

/-- `p ↦ p₁ : ℝ² → ℝ¹`, the projection to the base. -/
def projY : 𝔼2 →L[ℝ] 𝔼1 :=
  (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 0 1)

@[simp] theorem embedX_apply (v : 𝔼1) (i : Fin 2) : embedX v i = if i = 0 then v 0 else 0 := by
  fin_cases i <;> simp [embedX]

@[simp] theorem projY_apply (p : 𝔼2) (i : Fin 1) : projY p i = p 1 := by
  fin_cases i; simp [projY]

/-- The area form `dx ∧ dy` on `ℝ²`. -/
def areaE2 : 𝔼2 [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((EuclideanSpace.proj (0 : Fin 2)).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℝ 𝔼2 ℝ (0 : Fin 1) (EuclideanSpace.proj 1)))

theorem areaE2_apply (v : Fin 2 → 𝔼2) : areaE2 v = v 0 0 * v 1 1 - v 1 0 * v 0 1 := by
  simp [areaE2, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Fin.removeNth_apply]
  ring

/-- The splitting `p ↦ (p₁, p₀) : ℝ² ≃ ℝ¹ × ℝ`. -/
def splitE2 : 𝔼2 ≃L[ℝ] 𝔼1 × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun p := (projY p, p 0)
      invFun q := EuclideanSpace.single 0 q.2 + EuclideanSpace.single 1 (q.1 0)
      map_add' p q := by ext <;> simp
      map_smul' c p := by ext <;> simp
      left_inv p := by ext i; fin_cases i <;> simp
      right_inv q := by
        ext i
        · fin_cases i; simp
        · simp }

theorem isSubmersion_projY : IsSubmersion (𝓡 2) (𝓡 1) ∞ projY :=
  IsSubmersionOfComplement.isSubmersion (F := ℝ) fun x =>
    IsSubmersionAtOfComplement.mk_of_continuousAt projY.continuous.continuousAt
      splitE2 (chartAt 𝔼2 x) (chartAt 𝔼1 (projY x))
      (mem_chart_source _ _) (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
      (IsManifold.chart_mem_maximalAtlas _) (fun y _ => by simp [chartAt_self_eq, splitE2])

/-- Translations act on the plane along the first coordinate: `p <• g = p + g e₀`. -/
instance transAction : MulAction TransLineᵐᵒᵖ 𝔼2 where
  smul g p := p + embedX g.unop.toE
  one_smul p := by
    show p + embedX (1 : TransLine).toE = p
    simp [TransLine.toE_one]
  mul_smul g h p := by
    show p + embedX (g * h).unop.toE = (p + embedX h.unop.toE) + embedX g.unop.toE
    simp only [MulOpposite.unop_mul, TransLine.toE_mul, map_add]
    abel

theorem trans_smul (p : 𝔼2) (g : TransLine) : p <• g = p + embedX g.toE := rfl

theorem pullbackTwoForm_translate (c : 𝔼2) :
    pullbackTwoForm (𝓡 2) (𝓡 2) (· + c) (fun _ => areaE2) = fun _ => areaE2 := by
  funext p
  simp only [pullbackTwoForm, mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
  ext v
  rfl

/-- The principal `ℝ`-bundle `ℝ² → ℝ`, `(x, y) ↦ y`, with `ℝ` translating `x`, and the invariant
closed form `dx ∧ dy` on the total space. -/
def translationBundle : PrincipalBundleWithForm (𝓡 2) (𝓡 1) (𝓡 1) 𝔼2 𝔼1 TransLine where
  proj := projY
  surjective_proj b := ⟨EuclideanSpace.single 1 (b 0), by ext i; fin_cases i; simp⟩
  isSubmersion_proj := isSubmersion_projY
  contMDiff_smul := by
    show ContMDiff _ _ ∞ fun q : 𝔼2 × TransLine => q.1 + embedX q.2.toE
    exact contMDiff_fst.add (embedX.contMDiff.comp (contMDiff_snd (M := 𝔼2) (N := 𝔼1)))
  proj_eq_proj_iff p q := by
    constructor
    · intro h
      refine ⟨TransLine.ofE (EuclideanSpace.single 0 (q 0 - p 0)), ?_⟩
      have h1 := congrArg (fun b : 𝔼1 => b 0) h
      simp only [projY_apply] at h1
      ext i; fin_cases i <;> simp [trans_smul, h1, TransLine.toE_ofE]
    · rintro ⟨g, rfl⟩
      ext i
      simp [trans_smul]
  free p g h := by
    refine TransLine.ext_toE ?_
    have h0 := congrArg (fun q : 𝔼2 => q 0) h
    simp only [trans_smul, PiLp.add_apply, embedX_apply, add_eq_left] at h0
    ext i; fin_cases i; simpa using h0
  form _ := areaE2
  contDiffWithinAt_form p := (congrArg (fun f => ContDiffWithinAt ℝ ∞ f (range (𝓡 2))
    (extChartAt (𝓡 2) p p)) (localTwoForm_self (fun _ => areaE2) p)).mpr contDiffWithinAt_const
  closed_form p := (congrArg (fun f => extDerivWithin f (range (𝓡 2)) (extChartAt (𝓡 2) p p) = 0)
    (localTwoForm_self (fun _ => areaE2) p)).mpr (extDerivWithin_const_eq_zero _ _ _)
  pullbackTwoForm_smul g := pullbackTwoForm_translate (embedX g.toE)

/-- The form of `translationBundle` is `dx ∧ dy`, which is nonzero: `(dx ∧ dy)(e₀, e₁) = 1`. -/
theorem translationBundle_form :
    translationBundle.form = (fun _ => areaE2) ∧
      areaE2 ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] = 1 :=
  ⟨rfl, by simp [areaE2_apply]⟩

/-- Example: the translation bundle `ℝ² → ℝ` (total space `ℝ²`, base `ℝ`, structure group
`(ℝ, +)` translating the first coordinate, invariant closed form `dx ∧ dy`, nonzero) as an object
of the category of principal bundles with an invariant closed 2-form.
Catalogue: qt-def-category-of-principal-bundles-with-an-invariant-2-form. -/
def translationObject_prepWitness : PrincipalBundleWithFormCat where
  dimP := 2
  dimB := 1
  dimG := 1
  P := 𝔼2
  B := 𝔼1
  G := TransLine
  bundle := translationBundle

/-- The object's form is nonzero: its 2-form evaluates to `1` on `(e₀, e₁)` at the origin.
Catalogue: qt-def-category-of-principal-bundles-with-an-invariant-2-form. -/
theorem translationObject_prepWitness_form_ne_zero :
    translationObject_prepWitness.bundle.form (0 : 𝔼2)
      ![(EuclideanSpace.single (0 : Fin 2) 1 : 𝔼2), (EuclideanSpace.single (1 : Fin 2) 1 : 𝔼2)] =
        1 :=
  translationBundle_form.2

end TransPrep

/-- Catalogue: qt-def-dual-pair-weinstein. -/
theorem pullbackSmoothFunctions_coord0_test :
    (fun p : E2 => p 0) ∈ pullbackSmoothFunctions 𝓘(ℝ, ℝ) (fun p : E2 => p 0) ∧
      (fun p : E2 => p 1) ∉ pullbackSmoothFunctions 𝓘(ℝ, ℝ) (fun p : E2 => p 0) := by
  refine ⟨⟨id, contMDiff_id, rfl⟩, ?_⟩
  rintro ⟨u, -, hu⟩
  have h0 : u 0 = 0 := by simpa using congrFun hu ![0, 0]
  have h1 : u 0 = 1 := by simpa using congrFun hu ![0, 1]
  exact zero_ne_one (h0.symm.trans h1)
