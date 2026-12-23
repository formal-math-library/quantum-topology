/-
An invariant form with the periods of a level on a base that sits in a tower of tubes.
-/
import Canon.Lemmas.ChernSimons.Universal.Classifying
import Canon.Lemmas.ChernSimons.Universal.LevelCochain
import Canon.Lemmas.Gauge.ClassifyingCylinder
import Canon.Lemmas.Geometry.Manifold.PeriodRealisation.Compact
import Canon.Lemmas.ChernSimons.Universal.Transgression
import Canon.Lemmas.Geometry.Manifold.ChainHomotopy

/-!
# The periods of a level on one stage

Let a smooth bundle with connection `Θ` map equivariantly through three manifolds, along maps
that make closed forms exact, into the part over a relatively compact open set of the base of a
bundle.  A closed form there has the periods of a given integral class of the classifying space,
so by transgression the Chern–Weil form of one invariant form has those periods on the first base.

## Main results

* `ChernSimons.Universal.exists_form_periods_of_tower`: the invariant form.
-/

open Bundle MulOpposite AlgebraicTopology Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SecondCountableTopology B]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : PrincipalBundle.{0} G B} [ChartedSpace HP P.E] [IsManifold IP ∞ P.E]
  {E₁ H₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {J₁ : ModelWithCorners ℝ E₁ H₁} [J₁.Boundaryless]
  {W₁ : Type} [TopologicalSpace W₁] [ChartedSpace H₁ W₁] [IsManifold J₁ ∞ W₁] [MulAction Gᵐᵒᵖ W₁]
  {E₂ H₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [TopologicalSpace H₂] {J₂ : ModelWithCorners ℝ E₂ H₂} [J₂.Boundaryless]
  {W₂ : Type} [TopologicalSpace W₂] [ChartedSpace H₂ W₂] [IsManifold J₂ ∞ W₂] [MulAction Gᵐᵒᵖ W₂]
  {E₃ H₃ : Type} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [TopologicalSpace H₃] {J₃ : ModelWithCorners ℝ E₃ H₃}
  {W₃ : Type} [TopologicalSpace W₃] [ChartedSpace H₃ W₃] [IsManifold J₃ ∞ W₃] [MulAction Gᵐᵒᵖ W₃]
  {EB' HB' : Type} [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [FiniteDimensional ℝ EB']
  [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'} [IB'.Boundaryless]
  {B' : Type} [TopologicalSpace B'] [ChartedSpace HB' B'] [IsManifold IB' ∞ B'] [T2Space B']
  {EP' HP' : Type} [NormedAddCommGroup EP'] [NormedSpace ℝ EP'] [TopologicalSpace HP']
  {IP' : ModelWithCorners ℝ EP' HP'} {P' : PrincipalBundle.{0} G B'} [ChartedSpace HP' P'.E]
  [IsManifold IP' ∞ P'.E] [RegularSpace P'.E] [SecondCountableTopology P'.E]

/-- **The periods of a level on one stage of a tower.** There is an invariant form whose
Chern–Weil form has on the cycles of the base the values of a given cocycle of the classifying
space. -/
theorem exists_form_periods_of_tower (hξ : IsUniversalPrincipalBundle G ξ)
    {hP : P.IsSmooth IB I IP} {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
    (hΘ : P.IsConnection I IP hP Θ) (hP' : P'.IsSmooth IB' I IP')
    (h₁ : ContMDiff (J₁.prod I) J₁ ∞ fun z : W₁ × G => op z.2 • z.1)
    (h₂ : ContMDiff (J₂.prod I) J₂ ∞ fun z : W₂ × G => op z.2 • z.1)
    {f₀ : P.E → W₁} (hf₀ : ContMDiff IP J₁ ∞ f₀)
    (hf₀g : ∀ (g : G) p, f₀ (op g • p) = op g • f₀ p)
    {f₁ : W₁ → W₂} (hf₁ : ContMDiff J₁ J₂ ∞ f₁)
    (hf₁g : ∀ (g : G) w, f₁ (op g • w) = op g • f₁ w)
    {f₂ : W₂ → W₃} (hf₂ : ContMDiff J₂ J₃ ∞ f₂)
    (hf₂g : ∀ (g : G) w, f₂ (op g • w) = op g • f₂ w)
    {f₃ : W₃ → P'.E} (hf₃ : ContMDiff J₃ IP' ∞ f₃)
    (hf₃g : ∀ (g : G) w, f₃ (op g • w) = op g • f₃ w)
    {O : TopologicalSpace.Opens B'} (hO : IsCompact (closure (O : Set B')))
    (hfO : ∀ w, P'.proj (f₃ w) ∈ O)
    (hex₂ : ∀ τ : (w : W₃) → TangentSpace J₃ w [⋀^Fin 4]→L[ℝ] ℝ, IsSmoothForm J₃ τ →
      extDeriv J₃ τ = 0 → ∃ β : (w : W₂) → TangentSpace J₂ w [⋀^Fin 3]→L[ℝ] ℝ,
        IsSmoothForm J₂ β ∧ extDeriv J₂ β = Manifold.pullback J₂ J₃ f₂ τ)
    (hex₁ : ∀ τ : (w : W₂) → TangentSpace J₂ w [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothForm J₂ τ →
      extDeriv J₂ τ = 0 → ∃ μ : (w : W₁) → TangentSpace J₁ w [⋀^Fin 1]→L[ℝ] ℝ,
        IsSmoothForm J₁ μ ∧ extDeriv J₁ μ = Manifold.pullback J₁ J₂ f₁ τ)
    (hconst : ∀ φ : W₁ → ℝ, ContMDiff J₁ 𝓘(ℝ, ℝ) ∞ φ → (∀ w, mfderiv J₁ 𝓘(ℝ, ℝ) φ w = 0) →
      ∀ p q, φ (f₀ p) = φ (f₀ q))
    {γ : C(B, BG)}
    (hγ : letI : MulAction G P.E := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
      IsPrincipalBundle.IsClassifyingMap G ξ P.proj γ)
    (α : singularCocyclesB ℤ BG ℤ 4) :
    ∃ pol : LieGroup.InvariantQuadraticForm I G,
      ∀ Ω : (b : B) → TangentSpace IB b [⋀^Fin 4]→L[ℝ] ℝ, Manifold.IsSmoothForm IB Ω →
        Manifold.pullback IP IB P.proj Ω = LieGroup.invariantForms.chernWeilForm I IP pol Θ →
        ∀ z : SmoothSimplex IB B 4 →₀ ℤ, chainBoundary 3 z = 0 →
          chainIntegral IB Ω z = (pulledCochain IB γ α.1 z : ℝ) := by
  obtain ⟨γ', hγ'⟩ := P'.exists_isClassifyingMap_inv hξ
  let c : (SmoothSimplex IB' B' 4 →₀ ℤ) →+ ℝ :=
    (Int.castAddHom ℝ).comp (pulledCochain IB' γ' α.1).toAddMonoidHom
  have hc : ∀ D, c (chainBoundary 4 D) = 0 := fun D => by
    have h := pulledCochain_mem_smoothCocycles (I := IB') γ' α
    rw [smoothCocycles, LinearMap.mem_ker] at h
    have hD : pulledCochain IB' γ' α.1 (chainBoundary 4 D) = 0 := LinearMap.congr_fun h D
    show ((pulledCochain IB' γ' α.1 (chainBoundary 4 D) : ℤ) : ℝ) = 0
    rw [hD, Int.cast_zero]
  obtain ⟨η, hη, hηd, hηper⟩ := PeriodRealisation.exists_closedForm_of_isCompact O hO c hc
  have hF : ContMDiff IP IP' ∞ fun p => f₃ (f₂ (f₁ (f₀ p))) :=
    hf₃.comp (hf₂.comp (hf₁.comp hf₀))
  have hFg : ∀ (g : G) p, f₃ (f₂ (f₁ (f₀ (op g • p)))) = op g • f₃ (f₂ (f₁ (f₀ p))) :=
    fun g p => by rw [hf₀g, hf₁g, hf₂g, hf₃g]
  obtain ⟨f, hf, hfF⟩ := hP.exists_baseMap hP' hF hFg
  have hfmem : ∀ b, f b ∈ O := fun b => by
    obtain ⟨p, rfl⟩ := P.surjective_proj b
    rw [hfF]
    exact hfO _
  let fO : B → O := fun b => ⟨f b, hfmem b⟩
  have hfO' : ContMDiff IB IB' ∞ fO := fun b =>
    (ContMDiffWithinAt.subtypeVal_comp_iff (I := IB) (I' := IB') O fO _ b).1 (hf b)
  let π₃ : W₃ → O := fun w => ⟨P'.proj (f₃ w), hfO w⟩
  have hπ₃ : ContMDiff J₃ IB' ∞ π₃ := fun w =>
    (ContMDiffWithinAt.subtypeVal_comp_iff (I := J₃) (I' := IB') O π₃ _ w).1
      ((hP'.contMDiff_proj.comp hf₃) w)
  have hπ₃g : ∀ (g : G) w, π₃ (op g • w) = π₃ w := fun g w => Subtype.ext (by
    show P'.proj (f₃ (op g • w)) = P'.proj (f₃ w)
    rw [hf₃g, P'.proj_smul])
  obtain ⟨pol, hpol⟩ := exists_transgression hΘ h₁ h₂ hf₀ hf₀g hf₁ hf₁g hf₂ hf₂g hπ₃ hπ₃g
    hfO' (fun p => Subtype.ext (hfF p).symm) hex₂ hex₁ hconst hη hηd
  refine ⟨pol, fun Ω hΩs hΩ z hz => ?_⟩
  have hval : ContMDiff IB' IB' ∞ (Subtype.val : O → B') := contMDiff_subtype_val
  rw [hpol Ω hΩs hΩ z hz, ← chainIntegral_pushChain hfO',
    hηper _ (by rw [chainBoundary_pushChain, hz, map_zero])]
  show ((pulledCochain IB' γ' α.1 (pushChain hval 4 (pushChain hfO' 4 z)) : ℤ) : ℝ) = _
  rw [pushChain_pushChain hfO' hval, pulledCochain_pushChain]
  let _ : MulAction G P.E := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
  let _ : MulAction G P'.E := MulAction.compHom P'.E (MulEquiv.inv' G).toMonoidHom
  have h : IsPrincipalBundle.IsClassifyingMap G ξ P.proj (γ'.comp ⟨f, hf.continuous⟩) :=
    hγ'.comp P.isPrincipalBundle_inv ⟨_, hF.continuous⟩ (fun g p => hFg g⁻¹ p)
      ⟨f, hf.continuous⟩ fun p => (hfF p).symm
  have := Manifold.locallyCompact_of_finiteDimensional (M := B) IB
  exact congrArg Int.cast (pulledCochain_eq_of_homotopic (h.homotopic hγ) α hz)

end ChernSimons.Universal
