/-
Scaling a path of nearly symmetric almost complex structures towards the complex structure.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.Stab.CayleyTransform
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.HeegaardFloer.PathCoefficients
import Canon.Lemmas.SymmetricProduct.Holomorphic

/-!
# Scaled paths of nearly symmetric structures

On a complex manifold a path `J` of almost complex structures and a function `ρ` with values in
`[0, 1]` give the path `(s, x) ↦ J_s(x)` scaled towards `i` by `ρ s x`.  It is smooth where `ρ`
is, as scaling commutes with the holomorphic changes of coordinates; and on a symmetric product
it is nearly symmetric for the same data as `J`.  This is the cutoff by which the structure
`J_s × j_E` of a stabilised surface is carried to the complex structure near the connected sum.

## Main results

* `FloerAnalysis.Scaling.contMDiffOn_of_coefficients`: a family with smooth coefficients in every
  chart is a smooth map of `[0, 1] × TX` into the tangent bundle.
* `FloerAnalysis.Scaling.isAlmostComplexPath_scaledPath`: the scaled path is smooth.
* `FloerAnalysis.Scaling.isNearlySymmetricPathFor_scaledPath`: the scaled path is nearly symmetric.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis
namespace Scaling

/-- An endomorphism of a tangent space as an endomorphism of the model space. -/
abbrev modelMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] {x : X}
    (A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) : E →L[ℝ] E :=
  A

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- A family of endomorphisms of the tangent spaces, indexed by a set `s` of parameters, whose
coefficients are smooth in every chart is a smooth map from `s × TX` to the tangent bundle. -/
theorem contMDiffOn_of_coefficients_param {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {s : Set P} {J : P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun q : P × E => PathCoefficients.coefficients (fun _ => J q.1) x₀ ((0 : ℝ), q.2))
      (s ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) :
    ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : P × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
      (s ×ˢ univ) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  intro a₀ ha₀
  set x₀ := a₀.2.1 with hx₀
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) x₀ with he
  have hproj : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
      (fun a : P × TangentBundle 𝓘(ℝ, E) X => a.2.1) :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E))).comp contMDiff_snd
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨hproj.contMDiffAt.contMDiffWithinAt, ?_⟩
  set U : Set (P × TangentBundle 𝓘(ℝ, E) X) :=
    (fun a => a.2.1) ⁻¹' (chartAt E x₀).source with hU
  have hUo : IsOpen U := (chartAt E x₀).open_source.preimage hproj.continuous
  have haU : a₀ ∈ U := mem_chart_source E x₀
  have hy : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
      (fun a : P × TangentBundle 𝓘(ℝ, E) X => extChartAt 𝓘(ℝ, E) x₀ a.2.1) a₀ :=
    ContMDiffAt.comp a₀ (g := extChartAt 𝓘(ℝ, E) x₀)
      (f := fun a : P × TangentBundle 𝓘(ℝ, E) X => a.2.1) contMDiffAt_extChartAt hproj.contMDiffAt
  have hv : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
      (fun a : P × TangentBundle 𝓘(ℝ, E) X => (e a.2).2) a₀ :=
    (Bundle.contMDiffAt_totalSpace.1
      (contMDiff_snd.contMDiffAt : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
        (fun a : P × TangentBundle 𝓘(ℝ, E) X => a.2) a₀)).2
  have hp : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, P × E) ∞
      (fun a : P × TangentBundle 𝓘(ℝ, E) X => (a.1, extChartAt 𝓘(ℝ, E) x₀ a.2.1)) a₀ :=
    contMDiffAt_fst.prodMk_space hy
  have hc : ContMDiffWithinAt 𝓘(ℝ, P × E) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun q : P × E => PathCoefficients.coefficients (fun _ => J q.1) x₀ ((0 : ℝ), q.2))
      (s ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)
      (a₀.1, extChartAt 𝓘(ℝ, E) x₀ a₀.2.1) :=
    ((hJ x₀).contMDiffOn) _ ⟨ha₀.1, (extChartAt 𝓘(ℝ, E) x₀).map_source
      (mem_extChartAt_source x₀)⟩
  have hC : ContMDiffWithinAt (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun a : P × TangentBundle 𝓘(ℝ, E) X =>
        PathCoefficients.coefficients (fun _ => J a.1) x₀ ((0 : ℝ), extChartAt 𝓘(ℝ, E) x₀ a.2.1))
      (s ×ˢ univ ∩ U) a₀ :=
    ContMDiffWithinAt.comp a₀
      (g := fun q : P × E => PathCoefficients.coefficients (fun _ => J q.1) x₀ ((0 : ℝ), q.2))
      (f := fun a : P × TangentBundle 𝓘(ℝ, E) X => (a.1, extChartAt 𝓘(ℝ, E) x₀ a.2.1))
      hc hp.contMDiffWithinAt fun a ha => ⟨ha.1.1, (extChartAt 𝓘(ℝ, E) x₀).map_source (by
        rw [extChartAt_source]; exact ha.2)⟩
  have happ : ContMDiffWithinAt (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
      (fun a : P × TangentBundle 𝓘(ℝ, E) X =>
        PathCoefficients.coefficients (fun _ => J a.1) x₀ ((0 : ℝ), extChartAt 𝓘(ℝ, E) x₀ a.2.1) (e a.2).2)
      (s ×ˢ univ ∩ U) a₀ :=
    hC.clm_apply hv.contMDiffWithinAt
  refine (contMDiffWithinAt_inter (hUo.mem_nhds haU)).1 ?_
  refine happ.congr_of_eventuallyEq_of_mem ?_ ⟨ha₀, haU⟩
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hx : a.2.1 ∈ (chartAt E x₀).source := ha.2
  have hcoord : ∀ w : TangentSpace 𝓘(ℝ, E) a.2.1, (e ⟨a.2.1, w⟩).2 =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) a.2.1 w := fun w => by
    rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hx,
      TangentBundle.continuousLinearMapAt_trivializationAt hx]
    rfl
  have hxs : a.2.1 ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rw [extChartAt_source]; exact hx
  have hl : (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ a.2.1) = a.2.1 :=
    (extChartAt 𝓘(ℝ, E) x₀).left_inv hxs
  have hinv : ∀ w : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
      (extChartAt 𝓘(ℝ, E) x₀ a.2.1)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) a.2.1 w) = w := fun w => by
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E)) hxs
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
    exact ContinuousLinearMap.ext_iff.1 h w
  show (e ⟨a.2.1, J a.1 a.2.1 a.2.2⟩).2 =
    PathCoefficients.coefficients (fun _ => J a.1) x₀ ((0 : ℝ), extChartAt 𝓘(ℝ, E) x₀ a.2.1) (e ⟨a.2.1, a.2.2⟩).2
  rw [hcoord, hcoord]
  show _ = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀)
    ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ a.2.1))
    (J a.1 ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ a.2.1))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ a.2.1)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) a.2.1 a.2.2)))
  have h3 : ∀ (y : X) (_ : y = a.2.1),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y (J a.1 y a.2.2) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) a.2.1 (J a.1 a.2.1 a.2.2) := by
    rintro y rfl
    rfl
  exact ((congrArg (fun w : E => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) _
    (J a.1 ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ a.2.1)) w)) (hinv a.2.2)).trans
      (h3 _ hl)).symm

/-- A path of endomorphisms of the tangent spaces whose coefficients are smooth in every chart is
a smooth map from `[0, 1] × TX` to the tangent bundle. -/
theorem contMDiffOn_of_coefficients
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ x₀ : X, ContDiffOn ℝ ∞ (PathCoefficients.coefficients J x₀)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, E) X =>
        (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))
      (Icc (0 : ℝ) 1 ×ˢ univ) :=
  contMDiffOn_of_coefficients_param fun x₀ => hJ x₀

end Smooth

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- The path `J` scaled towards `i` by the function `ρ`. -/
def scaledPath (ρ : ℝ → X → ℝ)
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
    ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  fun s x => scaleToI (E := E) (ρ s x) (modelMap (J s x))

omit [FiniteDimensional ℝ E] in
/-- Where `J_s` is multiplication by `i`, so is the scaled structure. -/
theorem scaledPath_apply_of_eq {ρ : ℝ → X → ℝ}
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {s : ℝ} {x : X}
    (h : ∀ v : E, J s x v = Complex.I • v) (v : E) : scaledPath ρ J s x v = Complex.I • v := by
  have hJ : (modelMap (J s x)) = mulI E := ContinuousLinearMap.ext h
  show scaleToI (ρ s x) (modelMap (J s x)) v = _
  rw [hJ, scaleToI_mulI]
  rfl

variable [IsManifold 𝓘(ℂ, E) ω X] [IsManifold 𝓘(ℝ, E) ∞ X]

omit [FiniteDimensional ℝ E] in
/-- The derivative of a chart of a complex manifold commutes with `i`. -/
theorem mfderiv_chart_smul_I {x₀ x : X} (hx : x ∈ (chartAt E x₀).source) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x (Complex.I • v : E) =
      Complex.I • (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x v) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hcoord : ∀ w : TangentSpace 𝓘(ℝ, E) x,
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ ⟨x, w⟩).2 =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x w := fun w => by
    rw [← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt_apply_of_mem
      (R := ℝ) hx, TangentBundle.continuousLinearMapAt_trivializationAt hx]
    rfl
  exact (hcoord _).symm.trans
    ((ComplexStructurePath.trivializationAt_smul_I hx v).trans
      (congrArg (Complex.I • ·) (hcoord v)))

omit [FiniteDimensional ℝ E] in
/-- At a point of a chart there is a unit commuting with `i` by conjugation with which the
coefficients of every family are computed: the derivative of the chart. -/
theorem exists_chartUnit (x₀ : X) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    ∃ u : (E →L[ℝ] E)ˣ, (u : E →L[ℝ] E) * mulI E = mulI E * (u : E →L[ℝ] E) ∧
      ∀ (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (s : ℝ),
        PathCoefficients.coefficients J x₀ (s, y) = (u : E →L[ℝ] E) *
          (modelMap (J s ((extChartAt 𝓘(ℝ, E) x₀).symm y))) * (↑u⁻¹ : E →L[ℝ] E) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  have hxs : φ.symm y ∈ (chartAt E x₀).source := by
    have := φ.map_target hy
    rwa [extChartAt_source] at this
  have h1 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, E)) hy
  have h2 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) hy
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h1 h2
  let u : (E →L[ℝ] E)ˣ :=
    ⟨(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm y) : E →L[ℝ] E),
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm y : E →L[ℝ] E), h2, h1⟩
  exact ⟨u, ContinuousLinearMap.ext fun v => mfderiv_chart_smul_I hxs v, fun J s => rfl⟩

omit [FiniteDimensional ℝ E] in
/-- The coefficients of a scaled family are the scaled coefficients. -/
theorem coefficients_scaledPath {ρ : ℝ → X → ℝ}
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} (x₀ : X) {s : ℝ}
    {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (hu1 : IsUnit (modelMap (J s ((extChartAt 𝓘(ℝ, E) x₀).symm y)) + mulI E))
    (hu2 : IsUnit (1 + ρ s ((extChartAt 𝓘(ℝ, E) x₀).symm y) •
      deviation (modelMap (J s ((extChartAt 𝓘(ℝ, E) x₀).symm y))))) :
    IsUnit (PathCoefficients.coefficients J x₀ (s, y) + mulI E) ∧
      IsUnit (1 + ρ s ((extChartAt 𝓘(ℝ, E) x₀).symm y) •
        deviation (PathCoefficients.coefficients J x₀ (s, y))) ∧
      PathCoefficients.coefficients (scaledPath ρ J) x₀ (s, y) =
        scaleToI (ρ s ((extChartAt 𝓘(ℝ, E) x₀).symm y))
          (PathCoefficients.coefficients J x₀ (s, y)) := by
  obtain ⟨u, hcomm, hcoef⟩ := exists_chartUnit x₀ hy
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoef, ← conj_mulI u hcomm, ← add_mul, ← mul_add]
    exact (u.isUnit.mul hu1).mul u⁻¹.isUnit
  · rw [hcoef, deviation_conj u hcomm hu1, ← smul_mul_assoc, ← mul_smul_comm]
    have h1 : (1 : E →L[ℝ] E) = (u : E →L[ℝ] E) * 1 * (↑u⁻¹ : E →L[ℝ] E) := by
      rw [mul_one, u.mul_inv]
    rw [h1, ← add_mul, ← mul_add]
    exact (u.isUnit.mul hu2).mul u⁻¹.isUnit
  · rw [hcoef, hcoef, scaleToI_conj u hcomm _ hu1 hu2]
    rfl

/-- **A scaled path is a smooth path of almost complex structures.** -/
theorem isAlmostComplexPath_scaledPath
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) {ρ : ℝ → X → ℝ}
    (hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × X => ρ p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ))
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsUnit ((modelMap (J s x)) + mulI E) ∧
      IsUnit (1 + ρ s x • deviation (modelMap (J s x)))) :
    IsAlmostComplexPath 𝓘(ℝ, E) (scaledPath ρ J) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      scaledPath ρ J s x (scaledPath ρ J s x v) = -v := fun s hs x v =>
    ContinuousLinearMap.ext_iff.1 (scaleToI_mul_self (hu s hs x).2) v
  refine ⟨hsq, contMDiffOn_of_coefficients (J := scaledPath ρ J) fun x₀ => ?_⟩
  set φ := extChartAt 𝓘(ℝ, E) x₀ with hφ
  have hr : ContDiffOn ℝ ∞ (fun p : ℝ × E => ρ p.1 (φ.symm p.2))
      (Icc (0 : ℝ) 1 ×ˢ φ.target) := by
    have hs : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (fun p : ℝ × E => φ.symm p.2)
        (Icc (0 : ℝ) 1 ×ˢ φ.target) :=
      ContMDiffOn.comp (I' := 𝓘(ℝ, E)) (g := φ.symm) (f := fun p : ℝ × E => p.2)
        (contMDiffOn_extChartAt_symm x₀) contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
    have hpair : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × E => (p.1, φ.symm p.2)) (Icc (0 : ℝ) 1 ×ˢ φ.target) :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk hs
    have h := ContMDiffOn.comp (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
      (g := fun p : ℝ × X => ρ p.1 p.2) (f := fun p : ℝ × E => (p.1, φ.symm p.2))
      hρ hpair fun p hp => ⟨hp.1, mem_univ _⟩
    exact h.contDiffOn
  have hc := PathCoefficients.contDiffOn_coefficients hJ.2 x₀
  intro p hp
  have key : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ φ.target,
      (IsUnit (PathCoefficients.coefficients J x₀ q + mulI E) ∧
        IsUnit (1 + ρ q.1 (φ.symm q.2) • deviation (PathCoefficients.coefficients J x₀ q))) ∧
      PathCoefficients.coefficients (scaledPath ρ J) x₀ q =
        scaleToI (ρ q.1 (φ.symm q.2)) (PathCoefficients.coefficients J x₀ q) := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    obtain ⟨h1, h2, h3⟩ := coefficients_scaledPath (ρ := ρ) (J := J) x₀ hy
      (hu s hs (φ.symm y)).1 (hu s hs (φ.symm y)).2
    exact ⟨⟨h1, h2⟩, h3⟩
  obtain ⟨⟨hu1', hu2'⟩, -⟩ := key p hp
  have hg : ContDiffAt ℝ ∞ (fun w : ℝ × (E →L[ℝ] E) => scaleToI w.1 w.2)
      (ρ p.1 (φ.symm p.2), PathCoefficients.coefficients J x₀ p) :=
    contDiffAt_scaleToI hu1' hu2'
  have hr' : ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => ρ q.1 (φ.symm q.2))
      (Icc (0 : ℝ) 1 ×ˢ φ.target) p := hr p hp
  have hc' : ContDiffWithinAt ℝ ∞ (PathCoefficients.coefficients J x₀)
      (Icc (0 : ℝ) 1 ×ˢ φ.target) p := hc p hp
  have hcd := ContDiffAt.comp_contDiffWithinAt (g := fun w : ℝ × (E →L[ℝ] E) => scaleToI w.1 w.2)
    (f := fun q => (ρ q.1 (φ.symm q.2), PathCoefficients.coefficients J x₀ q))
    p hg (hr'.prodMk hc')
  exact hcd.congr (fun q hq => (key q hq).2) (key p hp).2

end Complex

section SymmetricProduct

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- Off `V`, the form of the metric, read on the tangent space of the symmetric product through
the derivative of the quotient map: it is symmetric, positive and invariant under `i`, it tames
the structures of a nearly symmetric path, and taming it is the taming condition. -/
theorem exists_form {V : Set (SymmetricProductSpace S d)}
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : ∀ (p : S) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : Fin d → S} (hp : SymmetricProductSpace.mk p ∉ V) :
    ∃ B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ, (∀ a b, B a b = B b a) ∧
      (∀ a b, B (Complex.I • a) (Complex.I • b) = B a b) ∧ (∀ a, a ≠ 0 → 0 < B a a) ∧
      (modelMap (J s (SymmetricProductSpace.mk p)) *
          modelMap (J s (SymmetricProductSpace.mk p)) = -1 ∧
        ∀ a, a ≠ 0 → 0 < B (Complex.I • a) (J s (SymmetricProductSpace.mk p) a)) ∧
      ∀ A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (∀ a, a ≠ 0 → 0 < B (Complex.I • a) (A a)) →
        ∀ v w : Fin d → ℂ, v ≠ 0 →
          mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p w =
            A (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p v) →
          0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
  have hinj : Function.Injective p := by
    by_contra h
    exact hp (hV ⟨p, h, rfl⟩)
  set D : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p with hD
  have hr : ∀ u : Fin d → ℂ,
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p u = D u :=
    ComplexStructurePath.mfderiv_mk_real p
  have hbij : Function.Bijective D := SymmetricProductSpace.bijective_mfderiv_mk hinj
  let e : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) := LinearEquiv.ofBijective (D : _ →ₗ[ℂ] _) hbij
  let R : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := e.symm.toLinearMap.toContinuousLinearMap
  have hDR : ∀ a, D (R a) = a := e.apply_symm_apply
  have hRD : ∀ a, R (D a) = a := e.symm_apply_apply
  let P : Fin d → ((Fin d → ℂ) →L[ℝ] ℂ) := fun k =>
    ((ContinuousLinearMap.proj k).comp R).restrictScalars ℝ
  let G : Fin d → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := fun k => g.inner (p k)
  refine ⟨∑ k, (G k).bilinearComp (P k) (P k), ?_⟩
  have hB : ∀ a b, (∑ k, (G k).bilinearComp (P k) (P k)) a b =
      ∑ k, g.inner (p k) (R a k) (R b k) := by
    intro a b
    simp [P, G]
    rfl
  have hRI : ∀ (a : Fin d → ℂ) k, R (Complex.I • a) k = Complex.I * R a k := fun a k => by
    rw [map_smul]; rfl
  have hBD : ∀ v w : Fin d → ℂ, (∑ k, (G k).bilinearComp (P k) (P k))
      (Complex.I • D v) (D w) = ∑ k, g.inner (p k) (Complex.I * v k) (w k) := fun v w => by
    rw [hB]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hRI, hRD, hRD]
  refine ⟨fun a b => ?_, fun a b => ?_, fun a ha => ?_, ⟨?_, fun a ha => ?_⟩,
    fun A hA v w hv hw => ?_⟩
  · rw [hB, hB]
    exact Finset.sum_congr rfl fun k _ => g.symm (p k) _ _
  · rw [hB, hB]
    exact Finset.sum_congr rfl fun k _ => by rw [hRI, hRI, hg]
  · rw [hB]
    have hnn : ∀ (x : S) (c : ℂ), 0 ≤ g.inner x c c := fun x c => by
      by_cases hc : c = 0
      · subst hc
        exact le_of_eq (map_zero (g.inner x (0 : ℂ))).symm
      · exact (g.pos x c hc).le
    obtain ⟨k₀, hk₀⟩ : ∃ k, R a k ≠ 0 := by
      by_contra h
      push Not at h
      refine ha ?_
      rw [← hDR a, show R a = 0 from funext h, map_zero]
    exact Finset.sum_pos' (fun k _ => hnn (p k) _)
      ⟨k₀, Finset.mem_univ _, g.pos (p k₀) _ hk₀⟩
  · exact ContinuousLinearMap.ext fun v => hJ.1.1 s hs _ v
  · set b := J s (SymmetricProductSpace.mk p) a with hb
    rw [← hDR a, ← hDR b, hBD]
    refine hJ.2.2 s hs p hp (R a) (R b) (fun h => ha ?_) ?_
    · rw [← hDR a, h, map_zero]
    · rw [hr, hr]
      exact (hDR b).trans (congrArg (modelMap (J s (SymmetricProductSpace.mk p))) (hDR a).symm)
  · rw [← hBD]
    rw [hr, hr] at hw
    rw [hw]
    refine hA _ fun h => hv ?_
    rw [← hRD v, h, map_zero]

/-- **A scaled path of nearly symmetric structures is nearly symmetric**, for the same data. -/
theorem isNearlySymmetricPathFor_scaledPath {V : Set (SymmetricProductSpace S d)}
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : ∀ (p : S) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    {ρ : ℝ → SymmetricProductSpace S d → ℝ}
    (hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × SymmetricProductSpace S d => ρ p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hρ01 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, ρ s x ∈ Icc (0 : ℝ) 1) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (scaledPath ρ J) := by
  have hunit : ∀ (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∀ x : SymmetricProductSpace S d,
      IsUnit ((modelMap (J s x)) + mulI (Fin d → ℂ)) ∧
        IsUnit (1 + ρ s x • deviation (modelMap (J s x))) := by
    intro s hs x
    by_cases hx : x ∈ V
    · have hxJ : (modelMap (J s x)) = mulI (Fin d → ℂ) :=
        ContinuousLinearMap.ext (hJ.2.1 s hs x hx)
      rw [hxJ, deviation_mulI, smul_zero, add_zero]
      refine ⟨isUnit_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_), isUnit_one⟩
      have h2 : (2 * Complex.I) • v = 0 := by rw [mul_smul, two_smul]; exact hv
      exact (smul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
      obtain ⟨B, hs', hI', hp', hB, -⟩ := exists_form hV hg hJ hs hx
      exact ⟨isUnit_add_mulI_of_pos B hp' hB.2, isUnit_one_add_smul_deviation B hs' hI' hp'
        hB.1 hB.2 (hρ01 s hs _)⟩
  refine ⟨isAlmostComplexPath_scaledPath hJ.1 hρ hunit, fun s hs x hx v =>
    scaledPath_apply_of_eq (hJ.2.1 s hs x hx) v, fun s hs p hp v w hv hw => ?_⟩
  obtain ⟨B, hs', hI', hp', hB, hBd⟩ := exists_form hV hg hJ hs hp
  exact hBd (scaledPath ρ J s (SymmetricProductSpace.mk p))
    (fun a ha => scaleToI_pos B hs' hI' hp' hB.1 hB.2 (hρ01 s hs _) ha) v w hv hw

end SymmetricProduct

end Scaling
end FloerAnalysis
