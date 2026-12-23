/-
Tests of the cotangent bundle and of its induced coordinates.
-/
import Canon.Geometry.Manifold.CotangentBundle
import Canon.Lemmas.Manifold.TorusCotangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Tests of the cotangent bundle

* Differentials of functions, the zero section and the projection are smooth, and so is the value
  on a vector field (`contMDiff_differential`, `contMDiff_zero`, `contMDiff_projection`,
  `contMDiff_evaluate`).
* The canonical one-form: its pull-back along a one-form is this one-form
  (`exists_canonicalForm`).
* The cotangent bundle of the circle is a cylinder with the canonical one-form `t dφ`
  (`exists_diffeomorph_circle`).
* Induced coordinates change by the inverse of the derivative of the change of charts
  (`covectorInChart_apply`, `covectorInChart_doubled`), and on a vector space they are global
  (`covectorInChart_modelSpace`).
-/

namespace CotangentBundleSanity

open Manifold Set
open scoped Manifold ContDiff

noncomputable section

/-- The differential of a smooth function is a smooth section of the cotangent bundle. -/
theorem contMDiff_differential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ∀ s : M → CotangentBundle I M, s = (fun x => ⟨x, mfderiv I 𝓘(ℝ, ℝ) f x⟩) →
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ s := by
  rintro s rfl x₀
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiff_id.contMDiffAt, ?_⟩
  have h := (hf x₀).mfderiv_const (m := ∞) le_rfl
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  ext v
  simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates]
  rfl

/-- The cotangent bundle of an `n`-dimensional manifold is modelled on a space of dimension `2n`,
and its fibre at a point is the dual of the tangent space there. -/
theorem finrank_model_and_fibre {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (x : M) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) = 2 * n ∧
      (Bundle.TotalSpace.proj ⁻¹' {x} : Set (CotangentBundle (𝓡 n) M)) =
        range fun φ : TangentSpace (𝓡 n) x →L[ℝ] ℝ => (⟨x, φ⟩ : CotangentBundle (𝓡 n) M) := by
  refine ⟨?_, ?_⟩
  · rw [Module.finrank_prod, ← (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin n)) (F' := ℝ)).finrank_eq]
    rw [Module.finrank_linearMap_self, finrank_euclideanSpace_fin]
    omega
  · ext ⟨y, φ⟩
    constructor
    · rintro (rfl : y = x)
      exact ⟨φ, rfl⟩
    · rintro ⟨ψ, h⟩
      exact congrArg Bundle.TotalSpace.proj h.symm

/-- The real line with a second coordinate, twice the usual one, preferred at the origin. -/
def Doubled : Type := ℝ

/-- The topology of the doubled line. -/
local instance : TopologicalSpace Doubled := inferInstanceAs (TopologicalSpace ℝ)

/-- The usual coordinate. -/
def usual : OpenPartialHomeomorph Doubled ℝ := OpenPartialHomeomorph.refl ℝ

/-- Twice the usual coordinate. -/
def twice : OpenPartialHomeomorph Doubled ℝ :=
  (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).toOpenPartialHomeomorph

open Classical in
/-- The doubled coordinate is preferred at the origin, the usual one elsewhere. -/
local instance : ChartedSpace ℝ Doubled where
  atlas := {usual, twice}
  chartAt x := if usual x = 0 then twice else usual
  mem_chart_source x := by split_ifs <;> trivial
  chart_mem_atlas x := by split_ifs <;> simp

/-- The changes of coordinates are linear. -/
local instance : IsManifold 𝓘(ℝ, ℝ) ∞ Doubled := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  have hlin : ∀ a : ℝ, ∀ t : Set ℝ, ContDiffOn ℝ ∞ (fun w => a * w) t := fun a t =>
    (contDiff_const.mul contDiff_id).contDiffOn
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  all_goals simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm]
  · exact (hlin 1 _).congr fun w _ => (one_mul w).symm
  · exact (hlin 2 _).congr fun w _ => rfl
  · refine (hlin (2 : ℝ)⁻¹ _).congr fun w _ => ?_
    rfl
  · refine (hlin 1 _).congr fun w _ => ?_
    change 2 * ((2 : ℝ)⁻¹ * w) = 1 * w
    ring

/-- The origin of the doubled line. -/
def origin : Doubled := (0 : ℝ)

/-- The point with usual coordinate `1`. -/
def unit : Doubled := (1 : ℝ)

/-- Covectors transform contravariantly: the covector `1` at the point with coordinate `1` has
coordinate `1/2` in the chart at the origin, whose coordinate is twice the usual one. -/
theorem covectorInChart_doubled :
    covectorInChart 𝓘(ℝ, ℝ) origin ⟨unit, ContinuousLinearMap.id ℝ ℝ⟩ 1 = (1 / 2 : ℝ) := by
  have h0 : chartAt ℝ origin = twice := if_pos rfl
  have h1 : chartAt ℝ unit = usual := if_neg one_ne_zero
  rw [covectorInChart, FiberBundle.chartedSpace_chartAt]
  simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  change ((trivializationAt (ℝ →L[ℝ] ℝ)
    (fun x : Doubled => TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] Bundle.Trivial Doubled ℝ x) origin)
      ⟨unit, ContinuousLinearMap.id ℝ ℝ⟩).2 1 = _
  rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates]
  rw [TangentBundle.symmL_trivializationAt_eq_core (by rw [h0]; trivial),
    tangentBundleCore_coordChange_achart]
  simp [h0, h1, usual, twice]
  change fderiv ℝ (fun w : ℝ => (2 : ℝ)⁻¹ * w) _ 1 = _
  rw [fderiv_const_mul differentiableAt_id]
  simp

/-- In the chart at its own base point a covector is its own coordinate. -/
theorem covectorInChart_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (p : CotangentBundle I M) :
    covectorInChart I p.proj p = (p.2 : E →L[ℝ] ℝ) := by
  rw [covectorInChart, FiberBundle.chartedSpace_chartAt]
  simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  change ((trivializationAt (E →L[ℝ] ℝ)
    (fun x : M => TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x) p.proj) p).2 = _
  rw [hom_trivializationAt_apply]
  ext v
  simp only [ContinuousLinearMap.inCoordinates]
  rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H p.proj)]
  simp
  change (p.2 : E →L[ℝ] ℝ)
    ((tangentBundleCore I M).coordChange (achart H p.proj) (achart H p.proj) p.proj v) = _
  rw [(tangentBundleCore I M).coordChange_self _ _ (mem_chart_source H p.proj)]
  rfl

/-- The law of change of coordinates: over the domain of the chart at `x₀` the coordinate of a
covector is the covector composed with the derivative of the change to the chart at its own base
point. -/
theorem covectorInChart_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {x₀ : M} (p : CotangentBundle I M)
    (hp : p.proj ∈ (chartAt H x₀).source) (v : E) :
    covectorInChart I x₀ p v = (p.2 : E →L[ℝ] ℝ)
      ((tangentBundleCore I M).coordChange (achart H x₀) (achart H p.proj) p.proj v) := by
  rw [covectorInChart, FiberBundle.chartedSpace_chartAt]
  simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
  change ((trivializationAt (E →L[ℝ] ℝ)
    (fun x : M => TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x) x₀) p).2 v = _
  rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates]
  rw [TangentBundle.symmL_trivializationAt_eq_core hp]
  simp
  rfl

/-- The projection of the cotangent bundle is smooth. -/
theorem contMDiff_projection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] :
    ∀ π : CotangentBundle I M → M, π = (fun p => p.proj) →
      ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I ∞ π := by
  rintro π rfl
  exact Bundle.contMDiff_proj _

/-- On a vector space the induced coordinates are the global ones of `E × E*`: the fibre
coordinate of a covector is the covector itself, in the chart at any point. -/
theorem covectorInChart_modelSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x₀ : E)
    (p : CotangentBundle 𝓘(ℝ, E) E) :
    covectorInChart 𝓘(ℝ, E) x₀ p = (p.2 : E →L[ℝ] ℝ) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hp : p.proj ∈ (chartAt E x₀).source := by simp [chartAt_self_eq]
  rw [covectorInChart_apply 𝓘(ℝ, E) p hp v, tangentBundleCore_coordChange_achart]
  simp [chartAt_self_eq]
  rfl

/-- The point is the only covector of a zero-dimensional manifold at it, the zero one. -/
theorem card_covectors_point :
    Nat.card (CotangentBundle (𝓡 0) (EuclideanSpace ℝ (Fin 0))) = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun p q => ?_⟩, ⟨⟨0, 0⟩⟩⟩
  obtain ⟨x, φ⟩ := p
  obtain ⟨y, ψ⟩ := q
  obtain rfl : x = y := Subsingleton.elim x y
  congr 1
  ext v
  have hv : v = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  simp [hv]

/-- The zero section is smooth. -/
theorem contMDiff_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] :
    ∀ s : M → CotangentBundle I M, s = (fun x => ⟨x, 0⟩) →
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ s := by
  rintro s rfl
  exact Bundle.contMDiff_zeroSection _ _

/-- The value of a covector on a smooth vector field at its base point is a smooth function on the
cotangent bundle. -/
theorem contMDiff_evaluate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {v : ∀ x : M, TangentSpace I x}
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ fun x => (⟨x, v x⟩ : TangentBundle I M)) :
    ∀ g : CotangentBundle I M → ℝ, g = (fun p => p.2 (v p.proj)) →
      ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) ∞ g := by
  rintro g rfl
  have hπ : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I ∞
      (fun p : CotangentBundle I M => p.proj) := Bundle.contMDiff_proj _
  have h1 : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun p : CotangentBundle I M =>
        Bundle.TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun x : M => TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x) p.proj p.2) := contMDiff_id
  have h2 := h1.clm_bundle_apply (v := fun p : CotangentBundle I M => v p.proj) (hv.comp hπ)
  exact fun p => ((Bundle.contMDiffAt_totalSpace).1 (h2 p)).2

/-- **The canonical one-form.**  The cotangent bundle carries a smooth one-form `θ`, `ξ dx` in
induced coordinates, whose pull-back along every smooth one-form `η` on the manifold, as a map to
the cotangent bundle, is `η`. -/
theorem exists_canonicalForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] :
    ∃ θ : ∀ p : CotangentBundle I M, TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) p →L[ℝ] ℝ,
      (∀ s : CotangentBundle I M →
          CotangentBundle (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M),
        s = (fun p => ⟨p, θ p⟩) → ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, (E × (E →L[ℝ] ℝ)) →L[ℝ] ℝ)) ∞ s) ∧
      ∀ (η : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) (s : M → CotangentBundle I M),
        s = (fun x => ⟨x, η x⟩) → ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ s → ∀ x v,
          θ (s x) (mfderiv I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) s x v) = η x v := by
  refine ⟨canonicalForm I, ?_, ?_⟩
  · rintro s rfl
    exact contMDiff_canonicalForm I
  · rintro η s rfl hs x v
    exact canonicalForm_mfderiv_section I ((hs x).mdifferentiableAt (by simp)) v

/-- **The circle.**  Its cotangent bundle is a cylinder, on which the canonical one-form is
`t dφ`. -/
theorem exists_diffeomorph_circle :
    ∃ Φ : CotangentBundle (𝓡 1) (FlatTorus 1)
        ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ), (𝓡 1).prod 𝓘(ℝ, ℝ)⟯
        FlatTorus 1 × ℝ,
      (∀ p, (Φ p).1 = p.proj) ∧ ∀ z (w : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℝ)) z),
        canonicalForm (𝓡 1) (Φ.symm z) (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ))
          ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) Φ.symm z w) =
          z.2 * (w.1 : EuclideanSpace ℝ (Fin 1)) 0 :=
  ⟨FlatTorus.cotangentCircle, fun _ => rfl, FlatTorus.canonicalForm_cotangentCircle⟩

end

end CotangentBundleSanity
