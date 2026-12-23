import Canon.Geometry.Manifold.FlatConnection.Torsion
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.QuaternionBracket
import Canon.Lemmas.Manifold.TorusDeRham
import Canon.Lemmas.Manifold.TwistedDeRham
import Canon.Manifold.DeRham
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Fin.Basic

open Set Filter Topology
open scoped Manifold ContDiff TensorProduct

noncomputable section

/-- Over a field, the determinant line of every vector space is a line: `⋀^{dim V} V` for
finite-dimensional `V`, and `⋀^0 V = K` otherwise (`finrank` is then `0`). -/
theorem Module.finrank_detLine_eq_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    Module.finrank K (Module.detLine K V) = 1 := by
  by_cases h : Module.Finite K V
  · exact (exteriorPower.finrank_eq (R := K) (M := V) (n := Module.finrank K V)).trans
      (Nat.choose_self _)
  · show Module.finrank K (⋀[K]^(Module.finrank K V) V) = 1
    rw [Module.finrank_of_not_finite h]
    exact (exteriorPower.zeroEquiv K V).finrank_eq.trans (Module.finrank_self K)

/-- A finite tensor product of determinant lines is a line. -/
theorem Module.finrank_piTensorProduct_detLine {K ι : Type*} [Field K] [Finite ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] :
    Module.finrank K (⨂[K] i, Module.detLine K (V i)) = 1 := by
  have : ∀ i, Module.Finite K (Module.detLine K (V i)) := fun i ↦
    Module.finite_of_finrank_eq_succ Module.finrank_detLine_eq_one
  have := Fintype.ofFinite ι
  let b : ∀ i, Module.Basis (Fin 1) K (Module.detLine K (V i)) := fun i ↦
    Module.finBasisOfFinrankEq K _ Module.finrank_detLine_eq_one
  rw [Module.finrank_eq_card_basis (Basis.piTensorProduct b)]
  simp

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [LieGroup I (minSmoothness ℝ 3) G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]

/-- For the trivial connection `A = 0`, `d_A` is the de Rham differential `d`. -/
theorem twistedDiff_zero {k : ℕ} (σ : M → E' [⋀^Fin k]→L[ℝ] E) :
    twistedDiff I I' (0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) σ =
      extDerivForm I' σ := by
  funext x
  show extDerivForm I' σ x + ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E' E E (Fin k)).flip (σ x) ∘L
      lieBracketL I G ∘L (0 : E' →L[ℝ] E)) = extDerivForm I' σ x
  rw [ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero,
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero, add_zero]

/-- On a constant 0-form `c`, `d_A c (v) = ⁅A v, c⁆` (sign and order of the bracket). -/
theorem twistedDiff_const (A : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) (c : E)
    (x : M) (v : E') :
    twistedDiff I I' A (fun _ : M ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E' (Fin 0) c) x
      (fun _ ↦ v) = (⁅A x v, @id (GroupLieAlgebra I G) c⁆ : GroupLieAlgebra I G) := by
  have hc : formInChartFin I'
      (fun _ : M ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E' (Fin 0) c) x =
        fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E' (Fin 0) c := by
    funext y; ext w; rfl
  have hd : extDerivForm I' (fun _ : M ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E' (Fin 0) c)
      x = 0 := by
    rw [extDerivForm, hc, extDerivWithin, fderivWithin_const_apply,
      ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
  simp only [twistedDiff, hd, zero_add]
  rw [lieWedge, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp [lieBracketL]
  rfl

variable (A : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G)

/-- The class of a `d_A`-exact form `d_A η` in `H^{k+1}(M, d_A)` is zero. -/
theorem twistedCohomology_mk_exact {k : ℕ} (η : M → E' [⋀^Fin k]→L[ℝ] E)
    (hη : IsSmoothForm I' η) (h : twistedDiff I I' A η ∈ twistedCocycles I I' A (k + 1)) :
    (Submodule.Quotient.mk ⟨_, h⟩ : twistedCohomology I I' A (k + 1)) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  exact Submodule.subset_span ⟨η, hη, rfl⟩

/-- The torsion line is a line for every 1-form `A`: each `det H^i(M, d_A)` is a line (for an
infinite-dimensional `H^i`, `finrank` is `0` and `⋀^0 = ℝ`). -/
theorem finrank_torsionLine [CompactSpace M] : Module.finrank ℝ (torsionLine I I' A) = 1 := by
  show Module.finrank ℝ ((⨂[ℝ] i : {i : Fin (Module.finrank ℝ E' + 1) // Even (i : ℕ)},
    Module.detLine ℝ (twistedCohomology I I' A i.1)) ⊗[ℝ]
    Module.Dual ℝ (⨂[ℝ] i : {i : Fin (Module.finrank ℝ E' + 1) // ¬ Even (i : ℕ)},
      Module.detLine ℝ (twistedCohomology I I' A i.1))) = 1
  rw [Module.finrank_tensorProduct, Subspace.dual_finrank_eq,
    Module.finrank_piTensorProduct_detLine, Module.finrank_piTensorProduct_detLine]

/-- Degenerate: for `dim M = 0` the only index is `0`, even, and the odd factor is the empty
tensor product `ℝ`, so the torsion line is `det H^0(M, d_A) ⊗ ℝ^*`. -/
def torsionLineEquivOfFinrankEqZero [CompactSpace M] (h : Module.finrank ℝ E' = 0) :
    torsionLine I I' A ≃ₗ[ℝ]
      Module.detLine ℝ (twistedCohomology I I' A 0) ⊗[ℝ] Module.Dual ℝ ℝ :=
  have : Subsingleton {i : Fin (Module.finrank ℝ E' + 1) // Even (i : ℕ)} :=
    ⟨fun a b ↦ Subtype.ext (Fin.ext (by have := a.1.2; have := b.1.2; omega))⟩
  have : IsEmpty {i : Fin (Module.finrank ℝ E' + 1) // ¬ Even (i : ℕ)} :=
    ⟨fun i ↦ i.2 (by have := i.1.2; rw [show (i.1 : ℕ) = 0 by omega]; exact ⟨0, rfl⟩)⟩
  TensorProduct.congr
    (PiTensorProduct.subsingletonEquiv (R := ℝ)
      (s := fun i : {i : Fin (Module.finrank ℝ E' + 1) // Even (i : ℕ)} ↦
        Module.detLine ℝ (twistedCohomology I I' A i.1))
      ⟨⟨0, Nat.succ_pos _⟩, ⟨0, rfl⟩⟩)
    (PiTensorProduct.isEmptyEquiv (R := ℝ)
      {i : Fin (Module.finrank ℝ E' + 1) // ¬ Even (i : ℕ)}
      (s := fun i ↦ Module.detLine ℝ (twistedCohomology I I' A i.1))).symm.dualMap

/-- Degenerate: for `dim M = 0` the torsion line is `det H^0(M, d_A) ⊗ ℝ^*`. -/
theorem nonempty_torsionLine_equiv_of_finrank_eq_zero [CompactSpace M]
    (h : Module.finrank ℝ E' = 0) :
    Nonempty (torsionLine I I' A ≃ₗ[ℝ]
      Module.detLine ℝ (twistedCohomology I I' A 0) ⊗[ℝ] Module.Dual ℝ ℝ) :=
  ⟨torsionLineEquivOfFinrankEqZero I I' A h⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] [LieGroup I (minSmoothness ℝ 3) G]
  [IsManifold I' ∞ M] in
/-- The chart expression of the 1-form of the zero connection vanishes. -/
theorem formInChartFin_ofSubsingleton_zero (x : M) :
    formInChartFin I' (fun y : M ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1)
      ((0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) y : E' →L[ℝ] E)) x =
        0 := by
  funext y
  ext v
  simp [formInChartFin]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Degenerate: the trivial connection `A = 0` is flat. -/
theorem isFlatConnection_zero :
    IsSmoothForm I' (fun x : M ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1)
        ((0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) x : E' →L[ℝ] E)) ∧
      ∀ x v w, curvatureForm I I'
        (0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) x v w = 0 := by
  refine ⟨fun x ↦ ?_, fun x v w ↦ ?_⟩
  · rw [formInChartFin_ofSubsingleton_zero]
    exact contDiffOn_const
  · have h : formInChart I I' (0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) x =
        fun _ ↦ 0 := by
      funext y
      ext u
      simp [formInChart]
      rfl
    simp only [curvatureForm, h, extDerivWithin, fderivWithin_const_apply,
      ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
    simp
    rfl

/-- The constant path at the trivial connection. -/
def constPath :
    ConnectionPath I I' (0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) where
  toFun _ := 0
  source := rfl
  target := rfl
  isSmoothForm _ := (isFlatConnection_zero I I').1
  continuousOn x := by
    simp only [formInChartFin_ofSubsingleton_zero]
    exact continuousOn_const
  isFlatConnection_target := isFlatConnection_zero I I'

omit [FiniteDimensional ℝ E] in
/-- Degenerate: the trivial connection is joined to itself by a path of connections. -/
theorem nonempty_connectionPath_zero :
    Nonempty
      (ConnectionPath I I' (0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G)) :=
  ⟨constPath I I'⟩

end LieGroup

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [LieGroup I (minSmoothness ℝ 3) G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem lieBracketL_apply (p q : E) :
    lieBracketL I G p q = @Bracket.bracket (GroupLieAlgebra I G) (GroupLieAlgebra I G) _ p q := rfl

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem formInChartFin_modelSpace {k : ℕ} (σ : E' → E' [⋀^Fin k]→L[ℝ] E) (x : E') :
    formInChartFin 𝓘(ℝ, E') σ x = σ := by
  funext y
  ext v
  simp [formInChartFin, chartAt_self_eq]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem extDerivForm_modelSpace {k : ℕ} (σ : E' → E' [⋀^Fin k]→L[ℝ] E) :
    extDerivForm 𝓘(ℝ, E') σ = extDeriv σ := by
  funext x
  simp [extDerivForm, formInChartFin_modelSpace, extDerivWithin_univ, chartAt_self_eq]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem isSmoothForm_modelSpace_iff {k : ℕ} (σ : E' → E' [⋀^Fin k]→L[ℝ] E) :
    IsSmoothForm 𝓘(ℝ, E') σ ↔ ContDiff ℝ ∞ σ := by
  simp [IsSmoothForm, formInChartFin_modelSpace, chartAt_self_eq, contDiffOn_univ]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [LieGroup I (minSmoothness ℝ 3) G] in
theorem formInChart_modelSpace (a : E' → E' →L[ℝ] E) (x : E') :
    formInChart (G := G) I 𝓘(ℝ, E') a x =
      fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1) (a y) := by
  funext y
  ext v
  simp [formInChart, chartAt_self_eq]
  rfl

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem extDeriv_ofSubsingleton_apply (g : E' → E' →L[ℝ] E) (y : E') (v : Fin 2 → E') :
    extDeriv (fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1) (g z)) y v =
      fderiv ℝ g y (v 0) (v 1) - fderiv ℝ g y (v 1) (v 0) := by
  have h : (fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1) (g z)) =
      ⇑(ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E') (F := E)
        (0 : Fin 1)) ∘ g := rfl
  rw [h, extDeriv, (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E') (F := E)
      (0 : Fin 1)).comp_fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp [sub_eq_add_neg, Fin.removeNth]

/-- On the model space, `d_A` of a 0-form `f` is the 1-form `df + [A, f]`. -/
theorem twistedDiff_constOfIsEmpty_modelSpace (a : E' → E' →L[ℝ] E) (f : E' → E) :
    twistedDiff (G := G) I 𝓘(ℝ, E') a
        (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E' (Fin 0) (f y)) =
      fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1)
        (fderiv ℝ f y + ((lieBracketL I G).flip (f y)).comp (a y)) := by
  funext y
  ext v
  simp [twistedDiff, extDerivForm_modelSpace, extDeriv_constOfIsEmpty, lieWedge,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- The constant 0-forms `c ↦ (y ↦ c)` on `E'`. -/
def constForm : E →ₗ[ℝ] (E' → E' [⋀^Fin 0]→L[ℝ] E) :=
  LinearMap.pi fun _ ↦
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E' E (Fin 0)).toLinearEquiv.toLinearMap

theorem twistedCocycles_zero_modelSpace :
    twistedCocycles (G := G) I 𝓘(ℝ, E')
      (0 : ∀ x : E', TangentSpace 𝓘(ℝ, E') x →L[ℝ] GroupLieAlgebra I G) 0 =
      LinearMap.range (constForm (E := E) (E' := E')) := by
  have hd : ∀ f : E' → E, twistedDiff (G := G) I 𝓘(ℝ, E')
      (0 : ∀ x : E', TangentSpace 𝓘(ℝ, E') x →L[ℝ] GroupLieAlgebra I G)
        (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E' (Fin 0) (f y)) =
      fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1) (fderiv ℝ f y) := by
    intro f
    refine (twistedDiff_constOfIsEmpty_modelSpace (G := G) I (0 : E' → E' →L[ℝ] E) f).trans ?_
    funext y
    simp
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro σ ⟨hσ, h0⟩
    rw [isSmoothForm_modelSpace_iff] at hσ
    set f : E' → E := fun y ↦ σ y 0
    have hσf : σ = fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E' (Fin 0) (f y) := by
      funext y; ext v; simp [f, Subsingleton.elim v 0]
    have hf : ContDiff ℝ ∞ f :=
      (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E' E (Fin 0)).symm.contDiff.comp hσ
    rw [hσf, hd] at h0
    have hf0 : ∀ y, fderiv ℝ f y = 0 := fun y ↦ by
      ext v
      simpa using congrArg (fun τ ↦ τ y fun _ ↦ v) h0
    refine ⟨f 0, ?_⟩
    rw [hσf]
    funext y
    ext v
    simp [constForm, is_const_of_fderiv_eq_zero (hf.differentiable (by simp)) hf0 0 y]
  · rintro _ ⟨c, rfl⟩
    refine Submodule.subset_span ⟨(isSmoothForm_modelSpace_iff _).2 contDiff_const, ?_⟩
    rw [show constForm c = fun _ : E' ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E' (Fin 0) c
      from rfl, hd]
    funext y; ext v; simp

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem constForm_injective : Function.Injective (constForm (E := E) (E' := E')) := by
  intro c d h
  have := congrArg (fun σ ↦ σ 0 0) h
  simpa [constForm] using this

/-- Test (degree 0): on the model space, `H^0(E', d_0)` is the space of constant `𝔤`-valued
functions, so it has dimension `dim 𝔤`. -/
theorem finrank_twistedCohomology_zero_modelSpace :
    Module.finrank ℝ (twistedCohomology (G := G) I 𝓘(ℝ, E')
      (0 : ∀ x : E', TangentSpace 𝓘(ℝ, E') x →L[ℝ] GroupLieAlgebra I G) 0) =
      Module.finrank ℝ E := by
  have hbot : (twistedCoboundaries (G := G) I 𝓘(ℝ, E')
      (0 : ∀ x : E', TangentSpace 𝓘(ℝ, E') x →L[ℝ] GroupLieAlgebra I G) 0).comap
      (twistedCocycles (G := G) I 𝓘(ℝ, E')
        (0 : ∀ x : E', TangentSpace 𝓘(ℝ, E') x →L[ℝ] GroupLieAlgebra I G) 0).subtype =
        ⊥ := by
    rw [show twistedCoboundaries (G := G) I 𝓘(ℝ, E')
      (0 : ∀ x : E', TangentSpace 𝓘(ℝ, E') x →L[ℝ] GroupLieAlgebra I G) 0 = ⊥ from rfl,
      Submodule.comap_bot, Submodule.ker_subtype]
  rw [(Submodule.quotEquivOfEqBot _ hbot).finrank_eq,
    (LinearEquiv.ofEq _ _ (twistedCocycles_zero_modelSpace I)).finrank_eq,
    LinearMap.finrank_range_of_inj constForm_injective]

/-- Positive degree: `H^1(ℝ, d_0) = 0` (Poincaré lemma): every smooth 1-form `g dx` on `ℝ` is
`d` of its primitive `x ↦ ∫_0^x g`. -/
theorem subsingleton_twistedCohomology_one_real :
    Subsingleton (twistedCohomology (G := G) I 𝓘(ℝ, ℝ)
      (0 : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] GroupLieAlgebra I G) 1) := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  refine Submodule.span_le.2 ?_
  rintro σ ⟨hσ, -⟩
  rw [isSmoothForm_modelSpace_iff] at hσ
  let g : ℝ → ℝ →L[ℝ] E := fun y ↦
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ) (F := E) (0 : Fin 1)).symm
      (σ y)
  have hg : ContDiff ℝ ∞ g :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ) (F := E)
      (0 : Fin 1)).symm.contDiff.comp hσ
  let h : ℝ → E := fun t ↦ g t 1
  have hh : ContDiff ℝ ∞ h := hg.clm_apply contDiff_const
  let F : ℝ → E := fun x ↦ ∫ t in (0 : ℝ)..x, h t
  have hF : ∀ y, HasDerivAt F (h y) y := fun y ↦
    (hh.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hdF : deriv F = h := funext fun y ↦ (hF y).deriv
  have hFs : ContDiff ℝ ∞ F :=
    contDiff_infty_iff_deriv.2 ⟨fun y ↦ (hF y).differentiableAt, hdF ▸ hh⟩
  refine Submodule.subset_span
    ⟨fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (F y),
      (isSmoothForm_modelSpace_iff _).2
        ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℝ E (Fin 0)).contDiff.comp hFs), ?_⟩
  refine (twistedDiff_constOfIsEmpty_modelSpace (G := G) I (0 : ℝ → ℝ →L[ℝ] E) F).trans ?_
  funext y
  have hσy : σ y = ContinuousAlternatingMap.ofSubsingleton ℝ ℝ E (0 : Fin 1) (g y) := by
    simp [g]
  rw [hσy]
  congr 1
  ext
  simp [(hF y).hasFDerivAt.fderiv, h]

/-- On the model space, `d_A` of a 1-form `g`. -/
theorem twistedDiff_ofSubsingleton_modelSpace_apply (a : E' → E' →L[ℝ] E)
    (g : E' → E' →L[ℝ] E) (y : E') (v : Fin 2 → E') :
    twistedDiff (G := G) I 𝓘(ℝ, E') a
        (fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1) (g z)) y v =
      (fderiv ℝ g y (v 0) (v 1) - fderiv ℝ g y (v 1) (v 0)) +
        (lieBracketL I G (a y (v 0)) (g y (v 1)) - lieBracketL I G (a y (v 1)) (g y (v 0))) := by
  simp only [twistedDiff, extDerivForm_modelSpace, ContinuousAlternatingMap.add_apply,
    extDeriv_ofSubsingleton_apply, lieWedge,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp [sub_eq_add_neg, Fin.removeNth]

/-- On the model space, the curvature of `A` is `dA(v, w) + ⁅A v, A w⁆` in coordinates. -/
theorem curvatureForm_modelSpace (a : E' → E' →L[ℝ] E) (x v w : E') :
    @Eq E (curvatureForm (G := G) I 𝓘(ℝ, E') a x v w)
      ((fderiv ℝ a x v w - fderiv ℝ a x w v) + lieBracketL I G (a x v) (a x w)) := by
  have := extDeriv_ofSubsingleton_apply a x ![v, w]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [← this]
  simp only [curvatureForm, formInChart_modelSpace, extChartAt_model_space_eq_id,
    ModelWithCorners.range_eq_univ, extDerivWithin_univ]
  rfl

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem fderiv_apply_const {g : E' → E' →L[ℝ] E} {y : E'} (hg : DifferentiableAt ℝ g y)
    (u w : E') : fderiv ℝ (fun z ↦ g z w) y u = fderiv ℝ g y u w := by
  rw [fderiv_clm_apply hg (differentiableAt_const w)]
  simp

theorem lieBracketL_lieBracketL (p q r : E) :
    lieBracketL I G (lieBracketL I G p q) r =
      lieBracketL I G p (lieBracketL I G q r) - lieBracketL I G q (lieBracketL I G p r) :=
  lie_lie (L := GroupLieAlgebra I G) (M := GroupLieAlgebra I G) p q r

/-- `d_A ∘ d_A = 0` in degree 1 for a flat connection on the model space `E'`: every
`d_A`-exact 1-form is `d_A`-closed (in coordinates, `d_A d_A f = [F_A, f]`). -/
theorem twistedCoboundaries_one_le_twistedCocycles_modelSpace (a : E' → E' →L[ℝ] E)
    (ha : IsSmoothForm 𝓘(ℝ, E')
        (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1) (a y)) ∧
      ∀ x v w, curvatureForm (G := G) I 𝓘(ℝ, E') a x v w = 0) :
    twistedCoboundaries (G := G) I 𝓘(ℝ, E') a 1 ≤
      twistedCocycles (G := G) I 𝓘(ℝ, E') a 1 := by
  have hr : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]; norm_cast
  have hsm : ContDiff ℝ ∞ a := by
    have h := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E') (F := E)
      (0 : Fin 1)).symm.contDiff.comp ((isSmoothForm_modelSpace_iff _).1 ha.1)
    convert h using 1
    funext y
    simp
  refine Submodule.span_le.2 ?_
  rintro _ ⟨η, hη, rfl⟩
  rw [Set.mem_ofPred_eq, isSmoothForm_modelSpace_iff] at hη
  set f : E' → E := fun y ↦ η y 0 with hfdef
  have hηf : η = fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E' (Fin 0) (f y) := by
    funext y; ext v; simp [f, Subsingleton.elim v 0]
  have hf : ContDiff ℝ ∞ f :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E' E (Fin 0)).symm.contDiff.comp hη
  rw [hηf, twistedDiff_constOfIsEmpty_modelSpace]
  set g : E' → E' →L[ℝ] E := fun y ↦
    fderiv ℝ f y + ((lieBracketL I G).flip (f y)).comp (a y) with hgdef
  have hg : ContDiff ℝ ∞ g :=
    (hf.fderiv_right (m := ∞) (by simp)).add
      (((lieBracketL I G).flip.contDiff.comp hf).clm_comp hsm)
  refine Submodule.subset_span ⟨(isSmoothForm_modelSpace_iff _).2
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E') (F := E)
      (0 : Fin 1)).contDiff.comp hg), ?_⟩
  funext y
  ext v
  have hdf : ∀ z, DifferentiableAt ℝ f z := fun z ↦ (hf.differentiable (by simp)) z
  have hdf' : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
  have hda : DifferentiableAt ℝ a y := (hsm.differentiable (by simp)) y
  have hgd : ∀ u w, fderiv ℝ g y u w = fderiv ℝ (fderiv ℝ f) y u w +
      (lieBracketL I G (fderiv ℝ a y u w) (f y) +
        lieBracketL I G (a y w) (fderiv ℝ f y u)) := by
    intro u w
    rw [← fderiv_apply_const ((hg.differentiable (by simp)) y)]
    have : (fun z ↦ g z w) = fun z ↦ fderiv ℝ f z w + lieBracketL I G (a z w) (f z) := by
      funext z; simp [g]
    have hd2 : DifferentiableAt ℝ (fun z ↦ lieBracketL I G (a z w) (f z)) y :=
      ((lieBracketL I G).differentiableAt.comp y
        (hda.clm_apply (differentiableAt_const w))).clm_apply (hdf y)
    rw [this, fderiv_fun_add (hdf'.clm_apply (differentiableAt_const w)) hd2,
      ContinuousLinearMap.add_apply, (lieBracketL I G).fderiv_of_bilinear
        (hda.clm_apply (differentiableAt_const w)) (hdf y),
      fderiv_apply_const hdf']
    simp [fderiv_apply_const hda, add_comm]
  have hsymm := (hf.contDiffAt (x := y)).isSymmSndFDerivAt hr (v 0) (v 1)
  have hcurv := curvatureForm_modelSpace (G := G) I a y (v 0) (v 1)
  rw [ha.2 y (v 0) (v 1)] at hcurv
  rw [twistedDiff_ofSubsingleton_modelSpace_apply]
  have key : (fderiv ℝ g y (v 0) (v 1) - fderiv ℝ g y (v 1) (v 0)) +
      (lieBracketL I G (a y (v 0)) (g y (v 1)) - lieBracketL I G (a y (v 1)) (g y (v 0))) =
      lieBracketL I G ((fderiv ℝ a y (v 0) (v 1) - fderiv ℝ a y (v 1) (v 0)) +
        lieBracketL I G (a y (v 0)) (a y (v 1))) (f y) := by
    simp only [hgd, hsymm, g, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, map_add, map_sub, lieBracketL_lieBracketL,
      ContinuousLinearMap.sub_apply]
    abel
  rw [key, ← hcurv]
  change lieBracketL I G (0 : E) (f y) = 0
  simp

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- On `ℝ`, every alternating 2-form vanishes. -/
theorem continuousAlternatingMap_real_two (φ : ℝ [⋀^Fin 2]→L[ℝ] E) (v w : ℝ) :
    φ ![v, w] = 0 :=
  φ.toAlternatingMap.map_linearDependent _ fun h ↦ by
    have := h.fintype_card_le_finrank
    simp at this

/-- On `ℝ`, every `𝔤`-valued 1-form has zero curvature. -/
theorem curvatureForm_real (a : ℝ → ℝ →L[ℝ] E) (x v w : ℝ) :
    curvatureForm (G := G) I 𝓘(ℝ, ℝ) a x v w = 0 := by
  have hv : ∀ u, a x u = u • a x 1 := fun u ↦ by
    rw [← (a x).map_smul, smul_eq_mul, mul_one]
  have hself : lieBracketL I G (a x 1) (a x 1) = 0 :=
    lie_self (L := GroupLieAlgebra I G) (a x 1)
  have h2 : lieBracketL I G (a x v) (a x w) = 0 := by
    rw [hv v, hv w]
    simp only [map_smul, ContinuousLinearMap.coe_smul', Pi.smul_apply, hself, smul_zero]
  change (extDerivWithin (formInChart I 𝓘(ℝ, ℝ) a x) (range 𝓘(ℝ, ℝ))
    (extChartAt 𝓘(ℝ, ℝ) x x) ![v, w] : E) + lieBracketL I G (a x v) (a x w) = 0
  rw [continuousAlternatingMap_real_two, h2, zero_add]

/-- Non-instance: `A = x₁ dx₂ ⊗ ξ` on `ℝ²` (`ξ ≠ 0`) is smooth but not flat, its
curvature being `dx₁ ∧ dx₂ ⊗ ξ`. -/
theorem exists_isSmoothForm_not_curvatureForm_eq_zero [Nontrivial E] :
    ∃ a : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] E,
      IsSmoothForm 𝓘(ℝ, ℝ × ℝ)
        (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) E (0 : Fin 1) (a y)) ∧
      ¬ ∀ x v w, curvatureForm (G := G) I 𝓘(ℝ, ℝ × ℝ) a x v w = 0 := by
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : E)
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ξ)
  refine ⟨L, (isSmoothForm_modelSpace_iff _).2
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℝ) (F := E)
      (0 : Fin 1)).contDiff.comp L.contDiff), fun h ↦ hξ ?_⟩
  have hc := curvatureForm_modelSpace (G := G) I L 0 (1, 0) (0, 1)
  rw [h 0 (1, 0) (0, 1), L.fderiv] at hc
  simp [L] at hc
  exact hc.symm

/-- Smoothness is part of flatness: `A = |x| dx ⊗ ξ` on `ℝ` (`ξ ≠ 0`) has zero curvature
(the junk value of `fderiv` at `0`), but it is not flat. -/
theorem exists_curvatureForm_eq_zero_not_isSmoothForm [Nontrivial E] :
    ∃ a : ℝ → ℝ →L[ℝ] E,
      (∀ x v w, curvatureForm (G := G) I 𝓘(ℝ, ℝ) a x v w = 0) ∧
      ¬ IsSmoothForm 𝓘(ℝ, ℝ)
        (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ ℝ E (0 : Fin 1) (a y)) := by
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : E)
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ ξ (norm_ne_zero_iff.2 hξ)
  let C : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight ξ
  refine ⟨fun x ↦ |x| • C, fun x v w ↦ curvatureForm_real I _ x v w, fun h ↦ ?_⟩
  have hs := (isSmoothForm_modelSpace_iff _).1 h
  have hd : DifferentiableAt ℝ (fun x : ℝ ↦ ℓ ((ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := ℝ) (F := E) (0 : Fin 1)).symm
        (ContinuousAlternatingMap.ofSubsingleton ℝ ℝ E (0 : Fin 1) (|x| • C)) 1)) 0 :=
    ((ℓ.contDiff.comp (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ)
      (F := E) (0 : Fin 1)).symm.contDiff.comp hs).clm_apply contDiff_const)).differentiable
        (by simp)) 0
  have he : (fun x : ℝ ↦ ℓ ((ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := ℝ) (F := E) (0 : Fin 1)).symm
        (ContinuousAlternatingMap.ofSubsingleton ℝ ℝ E (0 : Fin 1) (|x| • C)) 1)) =
      fun x ↦ |x| * ‖ξ‖ := by
    funext x
    simp [C, hℓ]
  rw [he] at hd
  apply not_differentiableAt_abs_zero
  have h' := hd.mul_const ‖ξ‖⁻¹
  have habs : (fun x : ℝ ↦ |x| * ‖ξ‖ * ‖ξ‖⁻¹) = abs := by
    funext x
    field_simp [norm_ne_zero_iff.2 hξ]
  rwa [habs] at h'

/-- Non-instance: the path jumping from `0` to the nonzero constant flat connection
`A = dx ⊗ ξ` on `ℝ` at `t = 1` is not a path of connections (it is not continuous). -/
theorem exists_not_connectionPath_jump [Nontrivial E] :
    ∃ a : ℝ → ℝ →L[ℝ] E,
      (IsSmoothForm 𝓘(ℝ, ℝ)
          (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ ℝ E (0 : Fin 1) (a y)) ∧
        ∀ x v w, curvatureForm (G := G) I 𝓘(ℝ, ℝ) a x v w = 0) ∧
      ¬ ∃ γ : ConnectionPath (G := G) I 𝓘(ℝ, ℝ) a,
        ∀ t, γ.toFun t = if t = 1 then a else 0 := by
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : E)
  let C : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight ξ
  refine ⟨fun _ ↦ C, ⟨(isSmoothForm_modelSpace_iff _).2 contDiff_const,
    fun x v w ↦ curvatureForm_real I _ x v w⟩, ?_⟩
  rintro ⟨γ, hγ⟩
  have hc := γ.continuousOn 0
  simp only [formInChartFin_modelSpace, extChartAt_model_space_eq_id, PartialEquiv.refl_target,
    univ_prod_univ, continuousOn_univ] at hc
  have hcont : Continuous fun t : unitInterval ↦ if t = 1 then ξ else (0 : E) := by
    have h0 : Continuous fun t : unitInterval ↦
        ContinuousAlternatingMap.ofSubsingleton ℝ ℝ E (0 : Fin 1) (γ.toFun t 0) :=
      hc.comp (continuous_id.prodMk
        (continuous_const : Continuous fun _ : unitInterval ↦ (0 : ℝ)))
    have := ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ) (F := E)
      (0 : Fin 1)).symm.continuous.comp h0).clm_apply
        (continuous_const : Continuous fun _ : unitInterval ↦ (1 : ℝ))
    convert this using 1
    funext t
    by_cases ht : t = 1 <;> simp [hγ, ht, C]
  have hcl : IsClopen {t : unitInterval | t ≠ 1} := by
    refine ⟨?_, isOpen_ne⟩
    have : {t : unitInterval | t ≠ 1} =
        (fun t : unitInterval ↦ if t = 1 then ξ else (0 : E)) ⁻¹' {0} := by
      ext t
      by_cases ht : t = 1 <;> simp [ht, hξ]
    rw [this]
    exact isClosed_singleton.preimage hcont
  rcases isClopen_iff.1 hcl with h | h
  · have h0 : (0 : unitInterval) ∈ {t : unitInterval | t ≠ 1} := by simp
    rw [h] at h0
    exact h0
  · have h1 : (1 : unitInterval) ∈ {t : unitInterval | t ≠ 1} := by
      rw [h]; trivial
    exact h1 rfl

end LieGroup

namespace LieGroup.TorsionPrep

/-- The constant connection `A = dx ⊗ 1` on `ℝ`, valued in the Lie algebra `ℝ` of `ℝˣ`. -/
def dxConnection : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ :=
  fun _ ↦ ContinuousLinearMap.id ℝ ℝ

/-- The constant connection `dx ⊗ 1` on `ℝ` is flat. -/
theorem isFlatConnection_dxConnection :
    IsSmoothForm 𝓘(ℝ, ℝ)
        (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (dxConnection x)) ∧
      ∀ x v w, curvatureForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) dxConnection x v w = 0 :=
  ⟨(isSmoothForm_modelSpace_iff _).2 (by unfold dxConnection; exact contDiff_const),
    fun x v w ↦ curvatureForm_real 𝓘(ℝ, ℝ) _ x v w⟩

/-- Inhabitant: the linear path `A_t = t · (dx ⊗ 1)` of connections on `ℝ` for the Lie group
`ℝˣ`, from the trivial connection `A_0 = 0` to the non-zero flat connection `A_1 = dx ⊗ 1`.
Catalogue: qt-con-spectral-flow. -/
def linearConnectionPath_prepWitness : ConnectionPath 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) dxConnection where
  toFun t _ := (t : ℝ) • ContinuousLinearMap.id ℝ ℝ
  source := by
    funext x
    rw [Set.Icc.coe_zero, zero_smul]
    rfl
  target := by
    funext x
    simp [dxConnection]
  isSmoothForm _ := (isSmoothForm_modelSpace_iff _).2 contDiff_const
  continuousOn x := by
    simp only [formInChartFin_modelSpace]
    exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      (0 : Fin 1)).continuous.comp ((continuous_subtype_val.comp continuous_fst).smul
        continuous_const)).continuousOn
  isFlatConnection_target := isFlatConnection_dxConnection

/-- The path `linearConnectionPath_prepWitness` is not constant: `A_1 ≠ A_0`. -/
theorem linearConnectionPath_prepWitness_one_ne_zero :
    linearConnectionPath_prepWitness.toFun 1 ≠ linearConnectionPath_prepWitness.toFun 0 := by
  intro h
  have := congrArg (fun f : ∀ x : ℝ, ℝ →L[ℝ] ℝ ↦ f 0 1) h
  simp [linearConnectionPath_prepWitness] at this

end LieGroup.TorsionPrep

namespace Quaternion

open scoped Quaternion ContDiff

/-- The derivative of `x ↦ cos x + s sin x i` in the quaternions. -/
theorem hasDerivAt_ofFour_cos_sin (s x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ofFour (Real.cos y) (s * Real.sin y) 0 0)
      (ofFour (-Real.sin x) (s * Real.cos x) 0 0) x := by
  have h := ((Real.hasDerivAt_cos x).smul_const (1 : ℍ[ℝ])).add
    (((Real.hasDerivAt_sin x).const_mul s).smul_const (ofFour 0 1 0 0))
  have e1 : (fun y : ℝ ↦ ofFour (Real.cos y) (s * Real.sin y) 0 0) =
      fun y ↦ Real.cos y • (1 : ℍ[ℝ]) + (s * Real.sin y) • ofFour 0 1 0 0 := by
    funext y
    ext <;> simp
  have e2 : ofFour (-Real.sin x) (s * Real.cos x) 0 0 =
      (-Real.sin x) • (1 : ℍ[ℝ]) + (s * Real.cos x) • ofFour 0 1 0 0 := by
    ext <;> simp
  rw [e1, e2]
  exact h

/-- The function `x ↦ cos x + s sin x i` with values in the quaternions is smooth. -/
theorem contDiff_ofFour_cos_sin (s : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ ↦ ofFour (Real.cos y) (s * Real.sin y) 0 0) := by
  have h : ContDiff ℝ ∞ (fun y : ℝ ↦ Real.cos y • (1 : ℍ[ℝ]) +
      (s * Real.sin y) • ofFour 0 1 0 0) :=
    (Real.contDiff_cos.smul contDiff_const).add
      ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const)
  have e1 : (fun y : ℝ ↦ ofFour (Real.cos y) (s * Real.sin y) 0 0) =
      fun y ↦ Real.cos y • (1 : ℍ[ℝ]) + (s * Real.sin y) • ofFour 0 1 0 0 := by
    funext y
    ext <;> simp
  rw [e1]
  exact h

/-- `(cos x - sin x i) (cos x + sin x i) = 1`. -/
theorem ofFour_cos_neg_sin_mul (x : ℝ) :
    ofFour (Real.cos x) (-1 * Real.sin x) 0 0 *
      ofFour (Real.cos x) (1 * Real.sin x) 0 0 = 1 := by
  rw [ofFour_mul]
  ext <;> simp
  · nlinarith [Real.sin_sq_add_cos_sq x]
  · ring

end Quaternion

namespace LieGroup

open scoped Quaternion

section Eval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [LieGroup I (minSmoothness ℝ 3) G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  (A : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G)

/-- Evaluation at a point `x` of `M`: the linear map `H^0(M, d_A) → 𝔤`, `[f] ↦ f(x)`. -/
def twistedCohomologyEval (x : M) : twistedCohomology I I' A 0 →ₗ[ℝ] E :=
  Submodule.liftQ _
    ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E' E (Fin 0)).symm.toLinearEquiv.toLinearMap ∘ₗ
      LinearMap.proj x ∘ₗ (twistedCocycles I I' A 0).subtype)
    (by
      rw [show twistedCoboundaries I I' A 0 = ⊥ from rfl, Submodule.comap_bot,
        Submodule.ker_subtype]
      exact bot_le)

/-- The value at `x` of the class of a `d_A`-closed function `σ` is `σ(x)`. -/
theorem twistedCohomologyEval_mk (x : M) (σ : twistedCocycles I I' A 0) :
    twistedCohomologyEval I I' A x (Submodule.Quotient.mk σ) = σ.1 x 0 := rfl

/-- On every manifold and for every connection `A`: a constant `c` whose bracket with all the
values of `A` vanishes is `d_A`-closed, and its class in `H^0(M, d_A)` has the value `c` at
every point. -/
theorem exists_twistedCohomologyEval_eq_of_lie_eq_zero (c : E)
    (hc : ∀ (x : M) (v : E'),
      (⁅A x v, @id (GroupLieAlgebra I G) c⁆ : GroupLieAlgebra I G) = 0) :
    ∃ κ : twistedCohomology I I' A 0, ∀ x, twistedCohomologyEval I I' A x κ = c := by
  have hmem : (fun _ : M ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E' (Fin 0) c) ∈
      twistedCocycles I I' A 0 := by
    refine Submodule.subset_span ⟨fun x ↦ ?_, ?_⟩
    · have h : formInChartFin I'
          (fun _ : M ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E' (Fin 0) c) x =
            fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E' (Fin 0) c := by
        funext y; ext w; rfl
      rw [h]
      exact contDiffOn_const
    · funext x
      ext v
      have hv : v = fun _ ↦ v 0 := funext fun i ↦ by
        rw [show i = 0 from Fin.ext (by have := i.2; omega)]
      rw [hv, twistedDiff_const]
      exact hc x (v 0)
  exact ⟨Submodule.Quotient.mk ⟨_, hmem⟩, fun x ↦ rfl⟩

/-- The submodule that `twistedCohomology` divides out, carried into `Ω^k(M; 𝔤)`, is the whole
image of `d_A` exactly when the `d_A`-exact `k`-forms are `d_A`-closed: the quotient by
`im d_A ∩ ker d_A` departs from `ker d_A / im d_A` only off that condition. -/
theorem map_comap_twistedCoboundaries_eq_iff (k : ℕ) :
    ((twistedCoboundaries I I' A k).comap (twistedCocycles I I' A k).subtype).map
        (twistedCocycles I I' A k).subtype = twistedCoboundaries I I' A k ↔
      twistedCoboundaries I I' A k ≤ twistedCocycles I I' A k := by
  rw [Submodule.map_comap_subtype, inf_eq_right]

/-- Where the `d_A`-exact `k`-forms are `d_A`-closed, `H^k(M, d_A)` is the `d_A`-closed smooth
`k`-forms modulo the `d_A`-exact ones, included among them: kernel modulo image. -/
theorem nonempty_twistedCohomology_equiv_quotient_of_le (k : ℕ)
    (hle : twistedCoboundaries I I' A k ≤ twistedCocycles I I' A k) :
    Nonempty (twistedCohomology I I' A k ≃ₗ[ℝ]
      twistedCocycles I I' A k ⧸ LinearMap.range (Submodule.inclusion hle)) :=
  ⟨Submodule.quotEquivOfEq _ _ (Submodule.range_inclusion _ _ hle).symm⟩

end Eval

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [LieGroup I (minSmoothness ℝ 3) G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- `d_A ∘ d_A = 0` on functions, for a flat connection `a` on the model space `E'`: the
1-form `d_a η` is `d_a`-closed, and its class in `H^1(E', d_a)` is zero. -/
theorem exists_twistedCohomology_mk_twistedDiff_eq_zero_modelSpace (a : E' → E' →L[ℝ] E)
    (ha : IsSmoothForm 𝓘(ℝ, E')
        (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1) (a y)) ∧
      ∀ x v w, curvatureForm (G := G) I 𝓘(ℝ, E') a x v w = 0)
    (η : E' → E' [⋀^Fin 0]→L[ℝ] E) (hη : IsSmoothForm 𝓘(ℝ, E') η) :
    ∃ h : twistedDiff (G := G) I 𝓘(ℝ, E') a η ∈ twistedCocycles (G := G) I 𝓘(ℝ, E') a 1,
      (Submodule.Quotient.mk ⟨_, h⟩ : twistedCohomology (G := G) I 𝓘(ℝ, E') a 1) = 0 :=
  ⟨twistedCoboundaries_one_le_twistedCocycles_modelSpace I a ha
      (Submodule.subset_span ⟨η, hη, rfl⟩),
    twistedCohomology_mk_exact I 𝓘(ℝ, E') a η hη _⟩

/-- For a flat connection `a` on the model space `E'`, the `d_a`-exact 1-forms are
`d_a`-closed, and `H^1(E', d_a)` is kernel modulo image. -/
theorem exists_twistedCohomology_one_equiv_quotient_modelSpace (a : E' → E' →L[ℝ] E)
    (ha : IsSmoothForm 𝓘(ℝ, E')
        (fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1) (a y)) ∧
      ∀ x v w, curvatureForm (G := G) I 𝓘(ℝ, E') a x v w = 0) :
    ∃ hle : twistedCoboundaries (G := G) I 𝓘(ℝ, E') a 1 ≤
        twistedCocycles (G := G) I 𝓘(ℝ, E') a 1,
      Nonempty (twistedCohomology (G := G) I 𝓘(ℝ, E') a 1 ≃ₗ[ℝ]
        twistedCocycles (G := G) I 𝓘(ℝ, E') a 1 ⧸ LinearMap.range (Submodule.inclusion hle)) :=
  ⟨twistedCoboundaries_one_le_twistedCocycles_modelSpace I a ha,
    nonempty_twistedCohomology_equiv_quotient_of_le I 𝓘(ℝ, E') a 1 _⟩

/-- On a model space, `d_a` is additive on differentiable forms. -/
theorem twistedDiff_add_modelSpace {k : ℕ} (a : E' → E' →L[ℝ] E)
    (σ τ : E' → E' [⋀^Fin k]→L[ℝ] E) (x : E') (hσ : DifferentiableAt ℝ σ x)
    (hτ : DifferentiableAt ℝ τ x) :
    twistedDiff (G := G) I 𝓘(ℝ, E') a (σ + τ) x =
      twistedDiff (G := G) I 𝓘(ℝ, E') a σ x + twistedDiff (G := G) I 𝓘(ℝ, E') a τ x := by
  simp only [twistedDiff, extDerivForm_modelSpace, lieWedge, Pi.add_apply, map_add,
    ContinuousLinearMap.add_comp, extDeriv_add hσ hτ,
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  abel

/-- On a model space, `d_a` commutes with multiplication by a constant. -/
theorem twistedDiff_smul_modelSpace {k : ℕ} (a : E' → E' →L[ℝ] E) (c : ℝ)
    (σ : E' → E' [⋀^Fin k]→L[ℝ] E) (x : E') :
    twistedDiff (G := G) I 𝓘(ℝ, E') a (c • σ) x =
      c • twistedDiff (G := G) I 𝓘(ℝ, E') a σ x := by
  simp only [twistedDiff, extDerivForm_modelSpace, lieWedge, Pi.smul_apply, map_smul,
    ContinuousLinearMap.smul_comp, extDeriv_smul,
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, smul_add]

/-- On a model space, the span in the definition of the `d_a`-closed forms adds nothing: its
elements are smooth and `d_a`-closed. -/
theorem isSmoothForm_and_twistedDiff_eq_zero_of_mem_twistedCocycles_modelSpace {k : ℕ}
    (a : E' → E' →L[ℝ] E) (σ : E' → E' [⋀^Fin k]→L[ℝ] E)
    (hσ : σ ∈ twistedCocycles (G := G) I 𝓘(ℝ, E') a k) :
    IsSmoothForm 𝓘(ℝ, E') σ ∧ twistedDiff (G := G) I 𝓘(ℝ, E') a σ = 0 := by
  simp only [isSmoothForm_modelSpace_iff]
  induction hσ using Submodule.span_induction with
  | mem σ h => exact ⟨(isSmoothForm_modelSpace_iff _).1 h.1, h.2⟩
  | zero =>
    refine ⟨contDiff_const, funext fun x ↦ ?_⟩
    have h := twistedDiff_smul_modelSpace (G := G) I a 0 (0 : E' → E' [⋀^Fin k]→L[ℝ] E) x
    rw [zero_smul, zero_smul] at h
    exact h
  | add σ τ _ _ hσ hτ =>
    refine ⟨hσ.1.add hτ.1, funext fun x ↦ ?_⟩
    rw [twistedDiff_add_modelSpace I a σ τ x (hσ.1.differentiable (by simp) x)
      (hτ.1.differentiable (by simp) x), hσ.2, hτ.2]
    simp
  | smul c σ _ hσ =>
    refine ⟨hσ.1.const_smul c, funext fun x ↦ ?_⟩
    rw [twistedDiff_smul_modelSpace, hσ.2]
    simp

end ModelSpace

/-- The constant connection `A = i dx` on the line, with values in the Lie algebra `ℍ` of the
group `ℍˣ` of the non-zero quaternions. -/
def quaternionLineConnection :
    ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ :=
  fun _ ↦ ContinuousLinearMap.toSpanSingleton ℝ (⟨0, 1, 0, 0⟩ : ℍ[ℝ])

/-- A smooth `d_A`-closed function `f` on the line, for `A = i dx`, solves `f' = f i - i f`. -/
theorem hasDerivAt_of_twistedDiff_quaternionLineConnection_eq_zero
    (σ : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℍ[ℝ]) (hσ : IsSmoothForm 𝓘(ℝ, ℝ) σ)
    (h0 : twistedDiff 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ) quaternionLineConnection σ = 0) (y : ℝ) :
    HasDerivAt (fun z ↦ σ z 0)
      (σ y 0 * Quaternion.ofFour 0 1 0 0 - Quaternion.ofFour 0 1 0 0 * σ y 0) y := by
  rw [isSmoothForm_modelSpace_iff] at hσ
  set f : ℝ → ℍ[ℝ] := fun y ↦ σ y 0
  have hσf : σ = fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (f y) := by
    funext y
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    simp [f, Subsingleton.elim v 0]
  have hf : ContDiff ℝ ∞ f :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℝ ℍ[ℝ] (Fin 0)).symm.contDiff.comp hσ
  rw [hσf, twistedDiff_constOfIsEmpty_modelSpace (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ])
    quaternionLineConnection f] at h0
  have h1 : deriv f y +
      lieBracketL 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ (quaternionLineConnection y (1 : ℝ)) (f y) = 0 := by
    have h := congrArg (fun τ : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℍ[ℝ] ↦ τ y fun _ ↦ 1) h0
    simp at h
    exact h
  have h3 : quaternionLineConnection y (1 : ℝ) = Quaternion.ofFour 0 1 0 0 :=
    one_smul ℝ (Quaternion.ofFour 0 1 0 0)
  have h2 : lieBracketL 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ (quaternionLineConnection y (1 : ℝ)) (f y) =
      Quaternion.ofFour 0 1 0 0 * f y - f y * Quaternion.ofFour 0 1 0 0 := by
    rw [h3]
    exact Units.lie_eq_mul_sub_mul (R := ℍ[ℝ]) _ _
  rw [h2] at h1
  have h4 : HasDerivAt f (deriv f y) y :=
    ((hf.differentiable (by simp)) y).hasDerivAt
  have h5 : deriv f y = f y * Quaternion.ofFour 0 1 0 0 - Quaternion.ofFour 0 1 0 0 * f y := by
    rw [eq_neg_of_add_eq_zero_left h1]
    abel
  rw [h5] at h4
  exact h4

/-- Parallel transport for `A = i dx`: a smooth `d_A`-closed function `f` on the line is
`f(x) = (cos x - sin x i) f(0) (cos x + sin x i)`. -/
theorem apply_eq_of_twistedDiff_quaternionLineConnection_eq_zero
    (σ : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℍ[ℝ]) (hσ : IsSmoothForm 𝓘(ℝ, ℝ) σ)
    (h0 : twistedDiff 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ) quaternionLineConnection σ = 0) (x : ℝ) :
    σ x 0 = Quaternion.ofFour (Real.cos x) (-1 * Real.sin x) 0 0 * σ 0 0 *
      Quaternion.ofFour (Real.cos x) (1 * Real.sin x) 0 0 := by
  have hd := hasDerivAt_of_twistedDiff_quaternionLineConnection_eq_zero σ hσ h0
  set f : ℝ → ℍ[ℝ] := fun y ↦ σ y 0 with hf
  let g : ℝ → ℍ[ℝ] := fun y ↦ Quaternion.ofFour (Real.cos y) (1 * Real.sin y) 0 0 * f y *
    Quaternion.ofFour (Real.cos y) (-1 * Real.sin y) 0 0
  have hg : ∀ y, HasDerivAt g 0 y := fun y ↦ by
    have h := ((Quaternion.hasDerivAt_ofFour_cos_sin 1 y).mul (hd y)).mul (Quaternion.hasDerivAt_ofFour_cos_sin (-1) y)
    have e : (Quaternion.ofFour (-Real.sin y) (1 * Real.cos y) 0 0 * f y +
        Quaternion.ofFour (Real.cos y) (1 * Real.sin y) 0 0 *
          (f y * Quaternion.ofFour 0 1 0 0 - Quaternion.ofFour 0 1 0 0 * f y)) *
        Quaternion.ofFour (Real.cos y) (-1 * Real.sin y) 0 0 +
        Quaternion.ofFour (Real.cos y) (1 * Real.sin y) 0 0 * f y *
          Quaternion.ofFour (-Real.sin y) (-1 * Real.cos y) 0 0 = 0 := by
      ext <;> simp <;> ring
    rw [← e]
    exact h
  have hconst : g x = g 0 :=
    is_const_of_deriv_eq_zero (fun y ↦ (hg y).differentiableAt) (fun y ↦ (hg y).deriv) x 0
  have hg0 : g 0 = f 0 := by
    have e1 : Quaternion.ofFour (Real.cos 0) (1 * Real.sin 0) 0 0 = 1 := by ext <;> simp
    have e2 : Quaternion.ofFour (Real.cos 0) (-1 * Real.sin 0) 0 0 = 1 := by ext <;> simp
    show Quaternion.ofFour (Real.cos 0) (1 * Real.sin 0) 0 0 * f 0 *
      Quaternion.ofFour (Real.cos 0) (-1 * Real.sin 0) 0 0 = f 0
    rw [e1, e2, one_mul, mul_one]
  calc f x = Quaternion.ofFour (Real.cos x) (-1 * Real.sin x) 0 0 *
        Quaternion.ofFour (Real.cos x) (1 * Real.sin x) 0 0 * f x *
        (Quaternion.ofFour (Real.cos x) (-1 * Real.sin x) 0 0 *
          Quaternion.ofFour (Real.cos x) (1 * Real.sin x) 0 0) := by
        rw [Quaternion.ofFour_cos_neg_sin_mul, one_mul, mul_one]
    _ = Quaternion.ofFour (Real.cos x) (-1 * Real.sin x) 0 0 * g x *
        Quaternion.ofFour (Real.cos x) (1 * Real.sin x) 0 0 := by
        simp only [g, mul_assoc]
    _ = _ := by rw [hconst, hg0]

/-- Parallel transport in a non-abelian example: for the flat connection `A = i dx` on the
line, with values in the quaternions, a class of `H^0(ℝ, d_A)` has the value
`(cos x - sin x i) q (cos x + sin x i)` at `x` if it has the value `q` at `0`. -/
theorem twistedCohomologyEval_quaternionLineConnection
    (c : twistedCohomology 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ) quaternionLineConnection 0) (x : ℝ) :
    twistedCohomologyEval 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ) quaternionLineConnection x c =
      ⟨Real.cos x, -Real.sin x, 0, 0⟩ *
        twistedCohomologyEval 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ) quaternionLineConnection 0 c *
        ⟨Real.cos x, Real.sin x, 0, 0⟩ := by
  have e1 : Quaternion.ofFour (Real.cos x) (-1 * Real.sin x) 0 0 =
      ⟨Real.cos x, -Real.sin x, 0, 0⟩ := by
    rw [neg_one_mul]; rfl
  have e2 : Quaternion.ofFour (Real.cos x) (1 * Real.sin x) 0 0 =
      ⟨Real.cos x, Real.sin x, 0, 0⟩ := by
    rw [one_mul]; rfl
  induction c using Submodule.Quotient.induction_on with
  | H σ =>
    obtain ⟨σ, hσ⟩ := σ
    show σ x 0 = ⟨Real.cos x, -Real.sin x, 0, 0⟩ * σ 0 0 * ⟨Real.cos x, Real.sin x, 0, 0⟩
    rw [← e1, ← e2]
    induction hσ using Submodule.span_induction with
    | mem σ h => exact apply_eq_of_twistedDiff_quaternionLineConnection_eq_zero σ h.1 h.2 x
    | zero => simp
    | add σ τ _ _ hσ hτ =>
      rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, hσ, hτ, Pi.add_apply,
        ContinuousAlternatingMap.add_apply, mul_add, add_mul]
    | smul r σ _ hσ =>
      rw [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, hσ, Pi.smul_apply,
        ContinuousAlternatingMap.smul_apply, mul_smul_comm, smul_mul_assoc]

/-- For `A = i dx`, the function `x ↦ (cos x - sin x i) q (cos x + sin x i)` is smooth and
`d_A`-closed. -/
theorem mem_twistedCocycles_quaternionLineConnection (q : ℍ[ℝ]) :
    (fun y : ℝ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0)
      (Quaternion.ofFour (Real.cos y) (-1 * Real.sin y) 0 0 * q *
        Quaternion.ofFour (Real.cos y) (1 * Real.sin y) 0 0)) ∈
      twistedCocycles 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ) quaternionLineConnection 0 := by
  set f : ℝ → ℍ[ℝ] := fun y ↦ Quaternion.ofFour (Real.cos y) (-1 * Real.sin y) 0 0 * q *
    Quaternion.ofFour (Real.cos y) (1 * Real.sin y) 0 0 with hf
  have hsm : ContDiff ℝ ∞ f :=
    ((Quaternion.contDiff_ofFour_cos_sin (-1)).mul contDiff_const).mul (Quaternion.contDiff_ofFour_cos_sin 1)
  refine Submodule.subset_span ⟨(isSmoothForm_modelSpace_iff _).2
    ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℝ ℍ[ℝ] (Fin 0)).contDiff.comp hsm), ?_⟩
  rw [twistedDiff_constOfIsEmpty_modelSpace (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ])
    quaternionLineConnection f]
  funext y
  have hd : HasDerivAt f (Quaternion.ofFour (-Real.sin y) (-1 * Real.cos y) 0 0 * q *
      Quaternion.ofFour (Real.cos y) (1 * Real.sin y) 0 0 +
      Quaternion.ofFour (Real.cos y) (-1 * Real.sin y) 0 0 * q *
        Quaternion.ofFour (-Real.sin y) (1 * Real.cos y) 0 0) y :=
    ((Quaternion.hasDerivAt_ofFour_cos_sin (-1) y).mul_const q).mul (Quaternion.hasDerivAt_ofFour_cos_sin 1 y)
  have h3 : quaternionLineConnection y (1 : ℝ) = Quaternion.ofFour 0 1 0 0 :=
    one_smul ℝ (Quaternion.ofFour 0 1 0 0)
  have h2 : lieBracketL 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ (quaternionLineConnection y (1 : ℝ)) (f y) =
      Quaternion.ofFour 0 1 0 0 * f y - f y * Quaternion.ofFour 0 1 0 0 := by
    rw [h3]
    exact Units.lie_eq_mul_sub_mul (R := ℍ[ℝ]) _ _
  refine (congrArg (ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℍ[ℝ] (0 : Fin 1))
    (?_ : _ = (0 : ℝ →L[ℝ] ℍ[ℝ]))).trans (ContinuousAlternatingMap.ext fun v ↦ rfl)
  refine ContinuousLinearMap.ext_ring ?_
  show deriv f y +
    lieBracketL 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ (quaternionLineConnection y (1 : ℝ)) (f y) = 0
  rw [h2, hd.deriv]
  ext <;> simp [f] <;> ring

/-- For the flat connection `A = i dx` on the line, with values in the quaternions, evaluation
at `0` identifies `H^0(ℝ, d_A)` with the Lie algebra: every value is taken by exactly one
class. -/
theorem bijective_twistedCohomologyEval_quaternionLineConnection :
    Function.Bijective
      (twistedCohomologyEval 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ) quaternionLineConnection 0) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
    have h := twistedCohomologyEval_quaternionLineConnection c
    induction c using Submodule.Quotient.induction_on with
    | H σ =>
      have hσ : σ = 0 := by
        refine Subtype.ext (funext fun y ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
        have hy : twistedCohomologyEval 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ) quaternionLineConnection y
            (Submodule.Quotient.mk σ) = Quaternion.ofFour (Real.cos y) (-Real.sin y) 0 0 *
              twistedCohomologyEval 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ) quaternionLineConnection 0
                (Submodule.Quotient.mk σ) * Quaternion.ofFour (Real.cos y) (Real.sin y) 0 0 :=
          h y
        rw [hc, mul_zero, zero_mul] at hy
        rw [Subsingleton.elim v 0]
        exact hy
      rw [hσ, Submodule.Quotient.mk_zero]
  · intro q
    refine ⟨Submodule.Quotient.mk ⟨_, mem_twistedCocycles_quaternionLineConnection q⟩, ?_⟩
    have e1 : Quaternion.ofFour (Real.cos 0) (1 * Real.sin 0) 0 0 = 1 := by ext <;> simp
    have e2 : Quaternion.ofFour (Real.cos 0) (-1 * Real.sin 0) 0 0 = 1 := by ext <;> simp
    show Quaternion.ofFour (Real.cos 0) (-1 * Real.sin 0) 0 0 * q *
      Quaternion.ofFour (Real.cos 0) (1 * Real.sin 0) 0 0 = q
    rw [e1, e2, one_mul, mul_one]

/-- Value: `h^0_A = 4 = dim ℍ` for the flat connection `A = i dx` on the line. -/
theorem finrank_twistedCohomology_zero_quaternionLineConnection :
    Module.finrank ℝ (twistedCohomology 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ) quaternionLineConnection 0) = 4 :=
  (LinearEquiv.ofBijective _
    bijective_twistedCohomologyEval_quaternionLineConnection).finrank_eq.trans
    Quaternion.finrank_eq_four

/-- Value (sign and order of the bracket, and its normalisation): for `A = i dx`, the class of
`H^0(ℝ, d_A)` with the value `j` at `0` has the value `cos 2x j - sin 2x k` at `x`. -/
theorem twistedCohomologyEval_quaternionLineConnection_of_eq
    (c : twistedCohomology 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ) quaternionLineConnection 0)
    (hc : twistedCohomologyEval 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ) quaternionLineConnection 0 c =
      ⟨0, 0, 1, 0⟩) (x : ℝ) :
    twistedCohomologyEval 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ) quaternionLineConnection x c =
      ⟨0, 0, Real.cos (2 * x), -Real.sin (2 * x)⟩ := by
  rw [twistedCohomologyEval_quaternionLineConnection, hc, Real.cos_two_mul, Real.sin_two_mul]
  show Quaternion.ofFour (Real.cos x) (-Real.sin x) 0 0 * Quaternion.ofFour 0 0 1 0 *
    Quaternion.ofFour (Real.cos x) (Real.sin x) 0 0 =
      Quaternion.ofFour 0 0 (2 * Real.cos x ^ 2 - 1) (-(2 * Real.sin x * Real.cos x))
  rw [Quaternion.ofFour_mul, Quaternion.ofFour_mul]
  ext <;> simp
  · nlinarith [Real.sin_sq_add_cos_sq x]
  · ring

/-- Non-instance: for `A = i dx` the constant function `j` is not `d_A`-closed, so that no
class of `H^0(ℝ, d_A)` has the value `j` everywhere. -/
theorem not_exists_twistedCohomologyEval_quaternionLineConnection_eq :
    ¬ ∃ c : twistedCohomology 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ) quaternionLineConnection 0,
      ∀ x, twistedCohomologyEval 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ) quaternionLineConnection x c =
        ⟨0, 0, 1, 0⟩ := by
  rintro ⟨c, hc⟩
  have h := twistedCohomologyEval_quaternionLineConnection_of_eq c (hc 0) (Real.pi / 2)
  rw [hc, mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.cos_pi, Real.sin_pi] at h
  have h' := congrArg QuaternionAlgebra.imJ h
  norm_num at h'

/-- Positive degree with a non-zero connection: `H^1(ℝ, d_A) = 0` for `A = i dx`. Every smooth
1-form `g dx` on the line is `d_A f`, for
`f(x) = (cos x - sin x i) (∫_0^x (cos t + sin t i) g(t) (cos t - sin t i) dt) (cos x + sin x i)`. -/
theorem subsingleton_twistedCohomology_one_quaternionLineConnection :
    Subsingleton (twistedCohomology 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ) quaternionLineConnection 1) := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  refine Submodule.span_le.2 ?_
  rintro σ ⟨hσ, -⟩
  rw [isSmoothForm_modelSpace_iff] at hσ
  let g : ℝ → ℝ →L[ℝ] ℍ[ℝ] := fun y ↦
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ) (F := ℍ[ℝ]) (0 : Fin 1)).symm
      (σ y)
  have hg : ContDiff ℝ ∞ g :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ) (F := ℍ[ℝ])
      (0 : Fin 1)).symm.contDiff.comp hσ
  let h : ℝ → ℍ[ℝ] := fun t ↦ g t 1
  have hh : ContDiff ℝ ∞ h := hg.clm_apply contDiff_const
  let w : ℝ → ℍ[ℝ] := fun t ↦ Quaternion.ofFour (Real.cos t) (1 * Real.sin t) 0 0 * h t *
    Quaternion.ofFour (Real.cos t) (-1 * Real.sin t) 0 0
  have hw : ContDiff ℝ ∞ w :=
    ((Quaternion.contDiff_ofFour_cos_sin 1).mul hh).mul (Quaternion.contDiff_ofFour_cos_sin (-1))
  let F : ℝ → ℍ[ℝ] := fun x ↦ ∫ t in (0 : ℝ)..x, w t
  have hF : ∀ y, HasDerivAt F (w y) y := fun y ↦
    (hw.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hdF : deriv F = w := funext fun y ↦ (hF y).deriv
  have hFs : ContDiff ℝ ∞ F :=
    contDiff_infty_iff_deriv.2 ⟨fun y ↦ (hF y).differentiableAt, hdF ▸ hw⟩
  let f : ℝ → ℍ[ℝ] := fun y ↦ Quaternion.ofFour (Real.cos y) (-1 * Real.sin y) 0 0 * F y *
    Quaternion.ofFour (Real.cos y) (1 * Real.sin y) 0 0
  have hfs : ContDiff ℝ ∞ f :=
    ((Quaternion.contDiff_ofFour_cos_sin (-1)).mul hFs).mul (Quaternion.contDiff_ofFour_cos_sin 1)
  refine Submodule.subset_span
    ⟨fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (f y),
      (isSmoothForm_modelSpace_iff _).2
        ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℝ ℍ[ℝ] (Fin 0)).contDiff.comp hfs), ?_⟩
  refine (twistedDiff_constOfIsEmpty_modelSpace (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ])
    quaternionLineConnection f).trans ?_
  funext y
  have hσy : σ y = ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℍ[ℝ] (0 : Fin 1) (g y) := by
    simp [g]
  rw [hσy]
  refine congrArg (ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℍ[ℝ] (0 : Fin 1)) ?_
  refine ContinuousLinearMap.ext_ring ?_
  have hd : HasDerivAt f ((Quaternion.ofFour (-Real.sin y) (-1 * Real.cos y) 0 0 * F y +
      Quaternion.ofFour (Real.cos y) (-1 * Real.sin y) 0 0 * w y) *
      Quaternion.ofFour (Real.cos y) (1 * Real.sin y) 0 0 +
      Quaternion.ofFour (Real.cos y) (-1 * Real.sin y) 0 0 * F y *
        Quaternion.ofFour (-Real.sin y) (1 * Real.cos y) 0 0) y :=
    ((Quaternion.hasDerivAt_ofFour_cos_sin (-1) y).mul (hF y)).mul (Quaternion.hasDerivAt_ofFour_cos_sin 1 y)
  have h3 : quaternionLineConnection y (1 : ℝ) = Quaternion.ofFour 0 1 0 0 :=
    one_smul ℝ (Quaternion.ofFour 0 1 0 0)
  have h2 : lieBracketL 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ (quaternionLineConnection y (1 : ℝ)) (f y) =
      Quaternion.ofFour 0 1 0 0 * f y - f y * Quaternion.ofFour 0 1 0 0 := by
    rw [h3]
    exact Units.lie_eq_mul_sub_mul (R := ℍ[ℝ]) _ _
  have hwy : Quaternion.ofFour (Real.cos y) (-1 * Real.sin y) 0 0 * w y *
      Quaternion.ofFour (Real.cos y) (1 * Real.sin y) 0 0 = h y := by
    calc Quaternion.ofFour (Real.cos y) (-1 * Real.sin y) 0 0 * w y *
          Quaternion.ofFour (Real.cos y) (1 * Real.sin y) 0 0
        = Quaternion.ofFour (Real.cos y) (-1 * Real.sin y) 0 0 *
            Quaternion.ofFour (Real.cos y) (1 * Real.sin y) 0 0 * h y *
            (Quaternion.ofFour (Real.cos y) (-1 * Real.sin y) 0 0 *
              Quaternion.ofFour (Real.cos y) (1 * Real.sin y) 0 0) := by
          simp only [w, mul_assoc]
      _ = h y := by rw [Quaternion.ofFour_cos_neg_sin_mul, one_mul, mul_one]
  show deriv f y +
    lieBracketL 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ (quaternionLineConnection y (1 : ℝ)) (f y) = h y
  rw [h2, hd.deriv, ← hwy]
  ext <;> simp [f] <;> ring

/-- The constant connection `A = i dx + j dy` on the plane, with values in the Lie algebra `ℍ`
of the group `ℍˣ` of the non-zero quaternions. It is not flat: its curvature is
`⁅i, j⁆ dx ∧ dy = 2k dx ∧ dy`. -/
def quaternionPlaneConnection : ∀ p : ℝ × ℝ,
    TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ :=
  fun _ ↦ ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ⟨0, 1, 0, 0⟩ +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ⟨0, 0, 1, 0⟩ : (ℝ × ℝ) →L[ℝ] ℍ[ℝ])

/-- Flatness cannot be dropped: for the connection `A = i dx + j dy` on the plane the 1-form
`d_A i` is not `d_A`-closed (`d_A d_A i = 4j dx ∧ dy`), so that it has no class in
`H^1(ℝ², d_A)`. -/
theorem not_exists_twistedCohomology_mk_twistedDiff_quaternionPlaneConnection :
    ¬ ∃ h : twistedDiff 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) quaternionPlaneConnection
        (fun _ ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (ℝ × ℝ) (Fin 0) ⟨0, 1, 0, 0⟩) ∈
          twistedCocycles 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) quaternionPlaneConnection 1,
      (Submodule.Quotient.mk ⟨_, h⟩ :
        twistedCohomology 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) quaternionPlaneConnection 1) = 0 := by
  rintro ⟨h, -⟩
  have h0 := (isSmoothForm_and_twistedDiff_eq_zero_of_mem_twistedCocycles_modelSpace
    (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ]) quaternionPlaneConnection _ h).2
  set a : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℍ[ℝ] := quaternionPlaneConnection with ha
  set qi : ℍ[ℝ] := Quaternion.ofFour 0 1 0 0 with hqi
  set qj : ℍ[ℝ] := Quaternion.ofFour 0 0 1 0 with hqj
  have hlie : ∀ p q : ℍ[ℝ], lieBracketL 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ p q = p * q - q * p := fun p q ↦
    Units.lie_eq_mul_sub_mul (R := ℍ[ℝ]) p q
  have ha1 : ∀ y, a y (1, 0) = qi := fun y ↦ by
    show (1 : ℝ) • qi + (0 : ℝ) • qj = qi
    rw [one_smul, zero_smul, add_zero]
  have ha2 : ∀ y, a y (0, 1) = qj := fun y ↦ by
    show (0 : ℝ) • qi + (1 : ℝ) • qj = qj
    rw [one_smul, zero_smul, zero_add]
  let g : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℍ[ℝ] := fun y ↦
    fderiv ℝ (fun _ : ℝ × ℝ ↦ qi) y + ((lieBracketL 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ).flip qi).comp (a y)
  have hg : g = fun _ ↦ ((lieBracketL 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ).flip qi).comp (a 0) := by
    funext y
    show fderiv ℝ (fun _ : ℝ × ℝ ↦ qi) y + _ = _
    rw [fderiv_fun_const]
    exact zero_add _
  have h1 := twistedDiff_constOfIsEmpty_modelSpace (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ]) a
    (fun _ : ℝ × ℝ ↦ qi)
  rw [show (twistedDiff 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) quaternionPlaneConnection fun _ ↦
    ContinuousAlternatingMap.constOfIsEmpty ℝ (ℝ × ℝ) (Fin 0) ⟨0, 1, 0, 0⟩) = _ from h1] at h0
  have h2 := congrArg (fun τ : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℍ[ℝ] ↦ τ 0 ![(1, 0), (0, 1)]) h0
  have h3 := twistedDiff_ofSubsingleton_modelSpace_apply (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ]) a g 0
    ![(1, 0), (0, 1)]
  have h4 : fderiv ℝ g 0 = 0 := by
    rw [hg, fderiv_fun_const]
    rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h4, ContinuousLinearMap.zero_apply,
    sub_zero, zero_add, ha1, ha2] at h3
  have h5 : g 0 (0, 1) = qj * qi - qi * qj := by
    rw [hg]
    show lieBracketL 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ (a 0 (0, 1)) qi = _
    rw [ha2, hlie]
  have h6 : g 0 (1, 0) = 0 := by
    rw [hg]
    show lieBracketL 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ (a 0 (1, 0)) qi = _
    rw [ha1, hlie, sub_self]
  rw [h5, h6, hlie, hlie] at h3
  have h7 : (qi * (qj * qi - qi * qj) - (qj * qi - qi * qj) * qi - (qj * 0 - 0 * qj)).imJ =
      4 := by
    simp [qi, qj]
    norm_num
  have h8 : (twistedDiff (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) a
      (fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℍ[ℝ] (0 : Fin 1) (g z)) 0
        ![(1, 0), (0, 1)]).imJ = 0 := by
    have : twistedDiff (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) a
        (fun z ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℍ[ℝ] (0 : Fin 1) (g z)) 0
          ![(1, 0), (0, 1)] = 0 := h2
    rw [this]
    rfl
  rw [h3, h7] at h8
  norm_num at h8

/-- For the flat connection `A = i dx` on the plane the 1-form `j dy` is not `d_A`-closed, as
`d_A (j dy) = 2k dx ∧ dy`, while `i dy` is closed and, being `d_A (y i)`, is zero in
`H^1(ℝ², d_A)`: in degree one `d_A` sees the bracket of forms. -/
theorem twistedCohomology_one_quaternion_fst_connection :
    letI a : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℍ[ℝ] := fun _ ↦
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Quaternion.ofFour 0 1 0 0)
    (fun _ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℍ[ℝ] (0 : Fin 1)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Quaternion.ofFour 0 0 1 0))) ∉
      twistedCocycles (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) a 1 ∧
    ∃ h : (fun _ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℍ[ℝ] (0 : Fin 1)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Quaternion.ofFour 0 1 0 0))) ∈
      twistedCocycles (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) a 1,
      (Submodule.Quotient.mk ⟨_, h⟩ :
        twistedCohomology (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) a 1) = 0 := by
  set qi : ℍ[ℝ] := Quaternion.ofFour 0 1 0 0 with hqi
  set qj : ℍ[ℝ] := Quaternion.ofFour 0 0 1 0 with hqj
  set a : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℍ[ℝ] := fun _ ↦
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight qi with ha
  have hlie : ∀ p q : ℍ[ℝ], lieBracketL 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ p q = p * q - q * p := fun p q ↦
    Units.lie_eq_mul_sub_mul (R := ℍ[ℝ]) p q
  have hd : ∀ (q : ℍ[ℝ]) (y : ℝ × ℝ) (v : Fin 2 → ℝ × ℝ),
      twistedDiff (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) a
        (fun _ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℍ[ℝ] (0 : Fin 1)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight q)) y v =
        ((v 0).1 * (v 1).2 - (v 1).1 * (v 0).2) • (qi * q - q * qi) := fun q y v ↦ by
    rw [twistedDiff_ofSubsingleton_modelSpace_apply (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ]) a
      (fun _ ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight q) y v, fderiv_fun_const]
    simp [a, hlie]
    module
  refine ⟨fun hj ↦ ?_, ?_⟩
  · have h0 := congrArg (fun τ : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℍ[ℝ] ↦
      τ 0 ![(1, 0), (0, 1)]) (isSmoothForm_and_twistedDiff_eq_zero_of_mem_twistedCocycles_modelSpace
        (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ]) a _ hj).2
    simp only [hd] at h0
    have h1 := congrArg QuaternionAlgebra.imK h0
    simp [qi, qj] at h1
  · have hc : (fun _ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℍ[ℝ] (0 : Fin 1)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight qi)) ∈
        twistedCocycles (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) a 1 :=
      Submodule.subset_span ⟨(isSmoothForm_modelSpace_iff _).2 contDiff_const,
        funext fun y ↦ ContinuousAlternatingMap.ext fun v ↦ (hd qi y v).trans (by simp)⟩
    let η : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 0]→L[ℝ] ℍ[ℝ] := fun p ↦
      ContinuousAlternatingMap.constOfIsEmpty ℝ (ℝ × ℝ) (Fin 0) (p.2 • qi)
    have hη : twistedDiff (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) a η =
        fun _ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℍ[ℝ] (0 : Fin 1)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight qi) := by
      rw [twistedDiff_constOfIsEmpty_modelSpace (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ]) a
        (fun p : ℝ × ℝ ↦ p.2 • qi)]
      funext y
      congr 1
      rw [show (fun p : ℝ × ℝ ↦ p.2 • qi) =
        ⇑((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight qi) from rfl, ContinuousLinearMap.fderiv]
      refine (add_eq_left.2 (ContinuousLinearMap.ext fun u ↦ ?_))
      simp [a, hlie]
    have hs : IsSmoothForm 𝓘(ℝ, ℝ × ℝ) η := (isSmoothForm_modelSpace_iff _).2
      ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (ℝ × ℝ) ℍ[ℝ] (Fin 0)).contDiff.comp
        (contDiff_snd.smul contDiff_const))
    have key : ∃ h : twistedDiff (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) a η ∈
        twistedCocycles (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) a 1,
        (Submodule.Quotient.mk ⟨_, h⟩ :
          twistedCohomology (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) a 1) = 0 :=
      ⟨hη.symm ▸ hc, twistedCohomology_mk_exact (G := (ℍ[ℝ])ˣ) 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ × ℝ) a η hs _⟩
    obtain ⟨h, hz⟩ := key
    exact ⟨hc, (congrArg Submodule.Quotient.mk (Subtype.ext hη.symm)).trans hz⟩

/-- For a smooth flat connection on a model space `d_A ∘ d_A = 0` on forms of every degree, so
exact forms are closed and `H^{k+1}` is kernel modulo image. -/
theorem twistedDiff_sq_and_exact_le_closed_modelSpace {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I (minSmoothness ℝ 3) G] [NormedAddCommGroup E'] [NormedSpace ℝ E'] (k : ℕ)
    (a : E' → E' →L[ℝ] E) (ha : ContDiff ℝ ∞ a)
    (hflat : ∀ x v w, curvatureForm (G := G) I 𝓘(ℝ, E') a x v w = 0)
    (σ : E' → E' [⋀^Fin k]→L[ℝ] E) (hσ : ContDiff ℝ ∞ σ) :
    twistedDiff (G := G) I 𝓘(ℝ, E') a (twistedDiff (G := G) I 𝓘(ℝ, E') a σ) = 0 ∧
      twistedCoboundaries (G := G) I 𝓘(ℝ, E') a (k + 1) ≤
        twistedCocycles (G := G) I 𝓘(ℝ, E') a (k + 1) :=
  ⟨twistedDiff_twistedDiff_of_curvatureForm_eq_zero I a (ha.differentiable (by simp)) hflat σ hσ,
    twistedCoboundaries_le_twistedCocycles_of_curvatureForm_eq_zero I k a ha hflat⟩

/-- On the two-torus the connection `i dx₀` is smooth, flat and not zero, its first cohomology
is not zero, and `d_A (j dx₁)` has `k`-coordinate `2` on the two standard vectors. -/
theorem twistedCohomology_quaternionTorusConnection :
    ((∀ x v w, curvatureForm 𝓘(ℝ, ℍ[ℝ]) (𝓡 2) quaternionTorusConnection x v w = 0) ∧
      quaternionTorusConnection ≠ 0) ∧
    Nontrivial (twistedCohomology 𝓘(ℝ, ℍ[ℝ]) (𝓡 2) quaternionTorusConnection 1) ∧
    ∀ x : Manifold.FlatTorus 2, ((twistedDiff 𝓘(ℝ, ℍ[ℝ]) (𝓡 2) quaternionTorusConnection
      (fun _ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
        (EuclideanSpace ℝ (Fin 2)) ℍ[ℝ] (0 : Fin 1)
          ((EuclideanSpace.proj (1 : Fin 2)).smulRight (Quaternion.ofFour 0 0 1 0 : ℍ[ℝ]))) x
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] : ℍ[ℝ])).imK = 2 :=
  ⟨isFlat_quaternionTorusConnection.2, nontrivial_twistedCohomology_one_quaternionTorusConnection,
    twistedDiff_quaternionTorusConnection_imK⟩

section DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [LieGroup I (minSmoothness ℝ 3) G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- In a chart, a form read by the derivative of the inverse chart is the form read by the
coordinate change. -/
theorem formInChartFin_eq_formInChartB {k : ℕ} (σ : M → E' [⋀^Fin k]→L[ℝ] E) (x : M) {y : E'}
    (hy : y ∈ (extChartAt I' x).target) :
    formInChartFin I' σ x y = Manifold.formInChartB I' x σ y := by
  have hp : extChartAt I' x ((extChartAt I' x).symm y) = y := (extChartAt I' x).right_inv hy
  have h : (mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' x).symm (range I') y : E' →L[ℝ] E') =
      tangentCoordChange I' x ((extChartAt I' x).symm y) ((extChartAt I' x).symm y) := by
    rw [(mdifferentiableWithinAt_extChartAt_symm hy).mfderivWithin, tangentCoordChange_def,
      hp]
    simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
    rfl
  simp only [formInChartFin, Manifold.formInChartB]
  exact congrArg _ h

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- The smooth forms are those of `Manifold.IsSmoothForm`. -/
theorem isSmoothForm_iff_manifoldIsSmoothForm {k : ℕ} (σ : M → E' [⋀^Fin k]→L[ℝ] E) :
    IsSmoothForm I' σ ↔ Manifold.IsSmoothForm I' σ :=
  forall_congr' fun x ↦ contDiffOn_congr fun _ hy ↦ formInChartFin_eq_formInChartB I' σ x hy

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- The differential `d` is `Manifold.extDeriv`. -/
theorem extDerivForm_eq_extDeriv {k : ℕ} (σ : M → E' [⋀^Fin k]→L[ℝ] E) :
    extDerivForm I' σ = Manifold.extDeriv I' σ := by
  funext x
  exact Filter.EventuallyEq.extDerivWithin_eq
    (Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin x)
      fun _ hy ↦ formInChartFin_eq_formInChartB I' σ x hy)
    (formInChartFin_eq_formInChartB I' σ x (mem_extChartAt_target x))

/-- On every manifold and in every degree: `d ∘ d = 0`, so for the trivial connection the
derivative of a smooth form is a closed smooth form, and its class is zero. -/
theorem exists_twistedCohomology_mk_twistedDiff_zero_eq_zero {k : ℕ}
    (η : M → E' [⋀^Fin k]→L[ℝ] E) (hη : IsSmoothForm I' η) :
    ∃ h : twistedDiff I I' (0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) η ∈
        twistedCocycles I I' (0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) (k + 1),
      (Submodule.Quotient.mk ⟨_, h⟩ : twistedCohomology I I'
        (0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) (k + 1)) = 0 := by
  have hη' := (isSmoothForm_iff_manifoldIsSmoothForm I' η).1 hη
  refine ⟨Submodule.subset_span ⟨?_, ?_⟩, twistedCohomology_mk_exact I I' _ η hη _⟩
  · rw [twistedDiff_zero, extDerivForm_eq_extDeriv]
    exact (isSmoothForm_iff_manifoldIsSmoothForm I' _).2 hη'.extDeriv
  · rw [twistedDiff_zero, twistedDiff_zero, extDerivForm_eq_extDeriv, extDerivForm_eq_extDeriv]
    exact Manifold.extDeriv_extDeriv hη'

set_option maxSynthPendingDepth 3 in
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- On every manifold and in every degree: for the trivial connection and values in the Lie
algebra `ℝ` of `ℝˣ`, `H^k(M, d_A)` is the de Rham cohomology of `M`. -/
theorem nonempty_twistedCohomology_equiv_deRhamCohomology (k : ℕ) :
    Nonempty (twistedCohomology (G := ℝˣ) 𝓘(ℝ, ℝ) I'
        (0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) k ≃ₗ[ℝ]
      Manifold.deRhamCohomology I' M k) := by
  have hd : ∀ {q : ℕ} (η : M → E' [⋀^Fin q]→L[ℝ] ℝ), twistedDiff (G := ℝˣ) 𝓘(ℝ, ℝ) I'
      (0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) η =
        Manifold.extDeriv I' η := fun η ↦
    (twistedDiff_zero (G := ℝˣ) 𝓘(ℝ, ℝ) I' η).trans (extDerivForm_eq_extDeriv I' η)
  set Z := twistedCocycles (G := ℝˣ) 𝓘(ℝ, ℝ) I'
    (0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) k with hZ
  have hcoc : ∀ σ ∈ Z, ∃ h : Manifold.IsSmoothForm I' σ,
      Manifold.extDerivLinear I' M k ⟨σ, h⟩ = 0 := fun σ hσ ↦ by
    induction hσ using Submodule.span_induction with
    | mem σ h =>
      exact ⟨(isSmoothForm_iff_manifoldIsSmoothForm I' σ).1 h.1, (hd σ).symm.trans h.2⟩
    | zero => exact ⟨Manifold.isSmoothForm_zero, map_zero (Manifold.extDerivLinear I' M k)⟩
    | add σ τ _ _ hσ hτ =>
      obtain ⟨h₁, e₁⟩ := hσ
      obtain ⟨h₂, e₂⟩ := hτ
      exact ⟨h₁.add h₂, (map_add (Manifold.extDerivLinear I' M k) ⟨σ, h₁⟩ ⟨τ, h₂⟩).trans
        (by rw [e₁, e₂]; exact add_zero _)⟩
    | smul c σ _ hσ =>
      obtain ⟨h, e⟩ := hσ
      exact ⟨h.const_smul c, (map_smul (Manifold.extDerivLinear I' M k) c ⟨σ, h⟩).trans
        (by rw [e]; exact smul_zero _)⟩
  let e : Z ≃ₗ[ℝ] LinearMap.ker (Manifold.extDerivLinear I' M k) :=
    { toFun := fun σ ↦ ⟨⟨σ.1, (hcoc σ.1 σ.2).1⟩, (hcoc σ.1 σ.2).2⟩
      invFun := fun η ↦ ⟨η.1.1, Submodule.subset_span
        ⟨(isSmoothForm_iff_manifoldIsSmoothForm I' _).2 η.1.2, (hd η.1.1).trans η.2⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hexact : ∀ (q : ℕ) (σ : M → E' [⋀^Fin q]→L[ℝ] ℝ), σ ∈ twistedCoboundaries (G := ℝˣ)
      𝓘(ℝ, ℝ) I' (0 : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) q ↔
      (σ : (x : M) → TangentSpace I' x [⋀^Fin q]→L[ℝ] ℝ) ∈ Manifold.exactForms I' M q := by
    rintro (_ | q) σ
    · exact Iff.rfl
    · constructor
      · intro hσ
        induction hσ using Submodule.span_induction with
        | mem σ h =>
          obtain ⟨η, hη, rfl⟩ := h
          exact ⟨⟨η, (isSmoothForm_iff_manifoldIsSmoothForm I' η).1 hη⟩, (hd η).symm⟩
        | zero => exact Submodule.zero_mem _
        | add σ τ _ _ hσ hτ => exact Submodule.add_mem _ hσ hτ
        | smul c σ _ hσ => exact Submodule.smul_mem _ c hσ
      · rintro ⟨⟨η, hη⟩, rfl⟩
        exact Submodule.subset_span
          ⟨η, (isSmoothForm_iff_manifoldIsSmoothForm I' η).2 hη, hd η⟩
  refine ⟨Submodule.Quotient.equiv _ _ e (Submodule.ext fun η ↦ ?_)⟩
  rw [Submodule.map_equiv_eq_comap_symm]
  exact hexact k η.1.1

end DeRham

section Circle

open Manifold

/-- Value in positive degree: on the circle, with the trivial connection and values in the Lie
algebra `ℝ` of `ℝˣ`, the class of `dt` is not zero, so `H¹` is not zero. -/
theorem nontrivial_twistedCohomology_one_circle :
    Nontrivial (twistedCohomology (G := ℝˣ) 𝓘(ℝ, ℝ) (𝓡 1)
      (0 : ∀ x : FlatTorus 1, TangentSpace (𝓡 1) x →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) 1) := by
  set σ : FlatTorus 1 → EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→L[ℝ] ℝ :=
    FlatTorus.constForm fun _ ↦ (1 : ℝ) with hσdef
  have hd : ∀ {k : ℕ} (η : FlatTorus 1 → EuclideanSpace ℝ (Fin 1) [⋀^Fin k]→L[ℝ] ℝ),
      twistedDiff (G := ℝˣ) 𝓘(ℝ, ℝ) (𝓡 1)
        (0 : ∀ x : FlatTorus 1, TangentSpace (𝓡 1) x →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) η =
      Manifold.extDeriv (𝓡 1) η := fun η ↦
    (twistedDiff_zero (G := ℝˣ) 𝓘(ℝ, ℝ) (𝓡 1) η).trans (extDerivForm_eq_extDeriv _ η)
  have hσ : σ ∈ twistedCocycles (G := ℝˣ) 𝓘(ℝ, ℝ) (𝓡 1)
      (0 : ∀ x : FlatTorus 1, TangentSpace (𝓡 1) x →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) 1 :=
    Submodule.subset_span ⟨(isSmoothForm_iff_manifoldIsSmoothForm _ _).2
      (FlatTorus.isSmoothForm_constForm _), (hd σ).trans (FlatTorus.extDeriv_constForm _)⟩
  refine nontrivial_of_ne (Submodule.Quotient.mk ⟨σ, hσ⟩) 0 fun h ↦ ?_
  have h' := (Submodule.Quotient.mk_eq_zero _).1 h
  obtain ⟨ζ, hζs, hζ⟩ : ∃ ζ : FlatTorus 1 → EuclideanSpace ℝ (Fin 1) [⋀^Fin 0]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 1) ζ ∧ Manifold.extDeriv (𝓡 1) ζ = σ := by
    refine Submodule.span_induction (p := fun τ _ ↦ ∃ ζ : FlatTorus 1 → EuclideanSpace ℝ (Fin 1) [⋀^Fin 0]→L[ℝ] ℝ,
      Manifold.IsSmoothForm (𝓡 1) ζ ∧ Manifold.extDeriv (𝓡 1) ζ = τ) ?_ ?_ ?_ ?_ (h' : σ ∈ twistedCoboundaries _ _ _ (0 + 1))
    · rintro τ ⟨ζ, hζ, rfl⟩
      exact ⟨ζ, (isSmoothForm_iff_manifoldIsSmoothForm _ _).1 hζ, (hd ζ).symm⟩
    · refine ⟨0, isSmoothForm_zero, ?_⟩
      have h0 := Manifold.extDeriv_smul (I := 𝓡 1) 0
        (0 : (q : FlatTorus 1) → TangentSpace (𝓡 1) q [⋀^Fin 0]→L[ℝ] ℝ)
      rw [zero_smul, zero_smul] at h0
      exact h0
    · rintro τ τ' _ _ ⟨ζ, hζ, rfl⟩ ⟨ζ', hζ', rfl⟩
      exact ⟨ζ + ζ', hζ.add hζ', Manifold.extDeriv_add hζ hζ'⟩
    · rintro c τ _ ⟨ζ, hζ, rfl⟩
      exact ⟨c • ζ, hζ.const_smul c, Manifold.extDeriv_smul c ζ⟩
  set f : FlatTorus 1 → ℝ := fun q ↦ ζ q ![] with hf
  have hζf : ζ = fun q : FlatTorus 1 ↦
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) q) (Fin 0) (f q) := by
    funext q
    ext v
    rw [show v = ![] from Subsingleton.elim _ _]
    rfl
  have hfsm : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ f :=
    (Manifold.isSmoothForm_constOfIsEmpty_iff f).mp (hζf ▸ hζs)
  have hL : (∑ i, (EuclideanSpace.proj i).smulRight (1 : ℝ) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) = 0 := by
    refine FlatTorus.eq_zero_of_forall_eq_extDeriv hfsm fun q v => ?_
    rw [← hζf, hζ]
    rfl
  have h2 := congrArg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ =>
    T (EuclideanSpace.single 0 (1 : ℝ))) hL
  simp at h2

end Circle

end LieGroup
