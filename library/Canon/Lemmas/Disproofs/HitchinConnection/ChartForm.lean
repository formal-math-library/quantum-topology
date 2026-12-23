/-
The connection form and the curvature of a circle bundle in a chart.
-/
import Canon.Lemmas.Manifold.VectorBundle.SmoothExtension
import Canon.QuantumRep.SUn.Prequantum.LineBundle

/-!
# The connection form in a chart

A connection form `θ` on a manifold is given as a one-form that is smooth on smooth vector fields,
and its curvature by the equation `dθ = -2πF` on such fields.  In a chart it is a smooth function
with values in covectors (`Disproofs.contDiffOn_pullForm`), and the equation holds for the
usual derivatives (`Disproofs.fderiv_pullForm_sub`).
-/

open Set Filter Module QuantumRep.SUn
open scoped Manifold Topology ContDiff

noncomputable section

namespace Disproofs

section CoordinateField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The constant vector field on a vector space. -/
def constField (v : V) (y : V) : TangentSpace 𝓘(ℝ, V) y := v

omit [FiniteDimensional ℝ V] in
/-- The constant vector field is smooth. -/
theorem contMDiff_constField (v : V) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞
      (fun y => (⟨y, constField v y⟩ : TangentBundle 𝓘(ℝ, V) V)) :=
  contMDiff_vectorSpace_iff_contDiff.2 contDiff_const

omit [FiniteDimensional ℝ E] [IsManifold I ∞ P] [FiniteDimensional ℝ V] in
/-- On the source of a chart the pullback of a constant vector field is its image under the
differential of the inverse. -/
theorem mpullback_constField {e : OpenPartialHomeomorph P V} (he : e.MDifferentiable I 𝓘(ℝ, V))
    {q : P} (hq : q ∈ e.source) (v : V) :
    VectorField.mpullback I 𝓘(ℝ, V) e (constField v) q = mfderiv 𝓘(ℝ, V) I e.symm (e q) v := by
  rw [VectorField.mpullback_apply]
  have h : mfderiv I 𝓘(ℝ, V) e q =
    (he.mfderiv hq : TangentSpace I q →L[ℝ] TangentSpace 𝓘(ℝ, V) (e q)) := rfl
  rw [h, ContinuousLinearMap.inverse_equiv]
  rfl

/-- A vector field with constant coordinates in a chart extends to a smooth vector field. -/
theorem exists_coordinateField [T2Space P] {e : OpenPartialHomeomorph P V}
    (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source) (hei : ContMDiffOn 𝓘(ℝ, V) I ∞ e.symm e.target)
    {p : P} (hp : p ∈ e.source) (v : V) :
    ∃ X : Π q : P, TangentSpace I q,
      ContMDiff I I.tangent ∞ (fun q => (⟨q, X q⟩ : TangentBundle I P)) ∧
        ∀ᶠ q in 𝓝 p, X q = mfderiv 𝓘(ℝ, V) I e.symm (e q) v := by
  have hd : e.MDifferentiable I 𝓘(ℝ, V) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨X, hX, hXe⟩ := FiberBundle.exists_contMDiff_section_eventuallyEq I E e.open_source
    (σ := VectorField.mpullback I 𝓘(ℝ, V) e (constField v)) (fun q hq =>
      (ContMDiffAt.mpullback_vectorField_preimage (n := ∞) (m := ∞) (contMDiff_constField v _)
        (he.contMDiffAt (e.open_source.mem_nhds hq)) ⟨hd.mfderiv hq, rfl⟩
        (by simp)).contMDiffWithinAt) hp
  refine ⟨X, hX, ?_⟩
  filter_upwards [hXe, e.open_source.mem_nhds hp] with q hq hqe
  rw [hq, mpullback_constField hd hqe]

/-- Vector fields with constant coordinates in one chart commute. -/
theorem mlieBracket_coordinateField {e : OpenPartialHomeomorph P V}
    (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source) (hei : ContMDiffOn 𝓘(ℝ, V) I ∞ e.symm e.target)
    {p : P} (hp : p ∈ e.source) {v w : V} {X Y : Π q : P, TangentSpace I q}
    (hX : ∀ᶠ q in 𝓝 p, X q = mfderiv 𝓘(ℝ, V) I e.symm (e q) v)
    (hY : ∀ᶠ q in 𝓝 p, Y q = mfderiv 𝓘(ℝ, V) I e.symm (e q) w) :
    VectorField.mlieBracket I X Y p = 0 := by
  have hd : e.MDifferentiable I 𝓘(ℝ, V) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have : IsManifold I (minSmoothness ℝ 2) P :=
    IsManifold.of_le (n := ∞) (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
  have hpe := e.open_source.mem_nhds hp
  have h1 : ∀ {v : V} {X : Π q : P, TangentSpace I q},
      (∀ᶠ q in 𝓝 p, X q = mfderiv 𝓘(ℝ, V) I e.symm (e q) v) →
        X =ᶠ[𝓝 p] VectorField.mpullback I 𝓘(ℝ, V) e (constField v) := fun {v X} h => by
    filter_upwards [h, hpe] with q hq hqe
    rw [hq, mpullback_constField hd hqe]
  have hm : ∀ v : V, MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V).tangent
      (fun y => (⟨y, constField v y⟩ : TangentBundle 𝓘(ℝ, V) V)) (e p) :=
    fun v => (contMDiff_constField v _).mdifferentiableAt (by simp)
  rw [(h1 hX).mlieBracket_vectorField_eq (h1 hY),
    ← VectorField.mpullback_mlieBracket (hm v) (hm w) (he.contMDiffAt hpe)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)]
  have h2 : VectorField.mlieBracket 𝓘(ℝ, V) (constField v) (constField w) = 0 := by
    have h3 : VectorField.lieBracketWithin ℝ (fun _ : V => v) (fun _ => w) univ = 0 := by
      rw [VectorField.lieBracketWithin_univ]
      funext y
      simp [VectorField.lieBracket]
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    exact h3
  rw [h2, VectorField.mpullback_zero]
  rfl

/-- The one-form `θ` read in a parametrisation `ε` of a part of the manifold. -/
def pullForm (θ : Π p : P, TangentSpace I p →L[ℝ] ℝ) (ε : V → P) (y : V) : V →L[ℝ] ℝ :=
  (θ (ε y)).comp (mfderiv 𝓘(ℝ, V) I ε y)

section Form

variable [T2Space P] {θ : Π p : P, TangentSpace I p →L[ℝ] ℝ}
  (hθ : ∀ X : Π p : P, TangentSpace I p,
    ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I P)) →
      ContMDiff I 𝓘(ℝ) ∞ fun p => θ p (X p))
  {e : OpenPartialHomeomorph P V} (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source)
  (hei : ContMDiffOn 𝓘(ℝ, V) I ∞ e.symm e.target)
include hθ he hei

/-- A one-form that is smooth on smooth vector fields is smooth in every chart. -/
theorem contDiffOn_pullForm : ContDiffOn ℝ ∞ (pullForm θ e.symm) e.target := by
  refine contDiffOn_clm_apply.2 fun v y hy => ?_
  obtain ⟨X, hX, hXe⟩ := exists_coordinateField he hei (e.map_target hy) v
  have h1 : (fun z => pullForm θ e.symm z v) =ᶠ[𝓝 y] fun z => θ (e.symm z) (X (e.symm z)) := by
    filter_upwards [(e.continuousAt_symm hy).eventually hXe, e.open_target.mem_nhds hy]
      with z hz hzt
    rw [hz, e.right_inv hzt]
    rfl
  have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ) ∞ (fun z => θ (e.symm z) (X (e.symm z))) y :=
    (hθ _ hX).contMDiffAt.comp y (hei.contMDiffAt (e.open_target.mem_nhds hy))
  exact (h2.contDiffAt.congr_of_eventuallyEq h1).contDiffWithinAt

/-- **The curvature in a chart.**  The equation `dθ = -2πF` on smooth vector fields is, in a chart,
the equation for the usual derivatives. -/
theorem fderiv_pullForm_sub {F : Π p : P, TangentSpace I p → TangentSpace I p → ℝ}
    (hF : HasCurvatureForm I θ F) {y : V} (hy : y ∈ e.target) (v w : V) :
    fderiv ℝ (pullForm θ e.symm) y v w - fderiv ℝ (pullForm θ e.symm) y w v =
      -(2 * Real.pi) * F (e.symm y) (mfderiv 𝓘(ℝ, V) I e.symm y v)
        (mfderiv 𝓘(ℝ, V) I e.symm y w) := by
  have hp := e.map_target hy
  choose X hX hXe using fun v : V => exists_coordinateField he hei hp v
  have h3 : DifferentiableAt ℝ (pullForm θ e.symm) y :=
    ((contDiffOn_pullForm hθ he hei).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt
      (by simp)
  have hsymm : MDifferentiableAt 𝓘(ℝ, V) I e.symm y :=
    (hei.contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have h4 : ∀ v w, fderiv ℝ (pullForm θ e.symm) y v w =
      (id (mfderiv I 𝓘(ℝ) (fun q => θ q (X w q)) (e.symm y) (X v (e.symm y))) : ℝ) := fun v w => by
    have h1 : (fun z => pullForm θ e.symm z w) =ᶠ[𝓝 y]
        (fun q => θ q (X w q)) ∘ e.symm := by
      filter_upwards [(e.continuousAt_symm hy).eventually (hXe w), e.open_target.mem_nhds hy]
        with z hz hzt
      rw [Function.comp_apply, hz, e.right_inv hzt]
      rfl
    have h5 := (((hθ _ (hX w)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      hsymm.hasMFDerivAt).mfderiv
    have h6 : fderiv ℝ (fun z => pullForm θ e.symm z w) y v =
        fderiv ℝ (pullForm θ e.symm) y v w := by
      rw [fderiv_clm_apply h3 (differentiableAt_const w)]
      simp
    rw [← h6, h1.fderiv_eq, ← mfderiv_eq_fderiv, h5, (hXe v).self_of_nhds, e.right_inv hy]
    rfl
  have h5 := hF (X v) (X w) (hX v) (hX w) (e.symm y)
  rw [mlieBracket_coordinateField he hei hp (hXe v) (hXe w), map_zero, sub_zero] at h5
  rw [h4, h4, h5, (hXe v).self_of_nhds, (hXe w).self_of_nhds, e.right_inv hy]

end Form

end CoordinateField

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
