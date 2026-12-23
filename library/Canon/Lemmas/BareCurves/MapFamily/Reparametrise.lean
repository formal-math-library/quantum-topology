/-
The linearised equation of holomorphic maps in another parametrisation.
-/
import Canon.Lemmas.BareCurves.ChartDimension
import Canon.Lemmas.BareCurves.MapFamily.Basic
import Canon.Lemmas.BareCurves.Slice.Basic
import Canon.Lemmas.FurtherTheory.VectorBundleCharts

/-!
# The linearised equation in another parametrisation

A map `θ` that carries the complex structure `j m` of a surface to that of a Riemann surface carries
the linearised equation of holomorphic maps to that of curves.

## Main results

* `BareCurves.mapVariation_comp`: the linearised equation.
* `BareCurves.eq_zero_of_curveDeriv_eq_zero`: a form that a map with a dense set of immersed points
  sends to zero is zero.
-/

open Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  {v : T → X}

/-- A form with values in the tangent spaces of a surface is zero if a map sends it to zero that is
immersed at a dense set of points. -/
theorem eq_zero_of_curveDeriv_eq_zero [BorderedRiemannSurface T]
    (hd : Dense {q | Injective (curveDeriv (E := E) v q)})
    {β : T → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hβ : ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞ (fun b : TangentBundle (𝓡∂ 2) T =>
      (⟨b.1, β b.1 b.2⟩ : TangentBundle (𝓡∂ 2) T)))
    (h : ∀ q b, curveDeriv (E := E) v q (β q b) = 0) : β = 0 := by
  let W := EuclideanSpace ℝ (Fin 2)
  have : T2Space (TangentBundle (𝓡∂ 2) T) :=
    FurtherTheory.VectorBundleCharts.t2Space_totalSpace W (TangentSpace (𝓡∂ 2) (M := T))
  have h1 := hβ.continuous.ext_on
    (hd.preimage (FiberBundle.isOpenMap_proj W (TangentSpace (𝓡∂ 2) (M := T))))
    (g := fun b => (⟨b.1, 0⟩ : TangentBundle (𝓡∂ 2) T))
    ((Bundle.Trivialization.continuous_zeroSection ℝ (F := W)
      (E := TangentSpace (𝓡∂ 2) (M := T))).comp (FiberBundle.continuous_proj W _))
      fun b (hb : Injective (curveDeriv (E := E) v b.1)) =>
        congrArg (Bundle.TotalSpace.mk b.1) (hb ((h b.1 b.2).trans (map_zero _).symm))
  exact funext fun q => ContinuousLinearMap.ext fun b =>
    eq_of_heq (Bundle.TotalSpace.mk.inj (congrFun h1 ⟨q, b⟩)).2

variable [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {K : Type} [NormedAddCommGroup K]
  [NormedSpace ℝ K] {J' : P → S → EndoField E X}
  {j : K → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T} {ξ : T → E}

/-- The derivative of a field along a map in another parametrisation. -/
theorem alongDeriv_comp (hξ : IsSmoothAlong v ξ) (p : S) :
    alongDeriv (v ∘ θ) (ξ ∘ θ) p = (alongDeriv v ξ (θ p)).comp (surfaceDeriv θ p) :=
  mfderiv_comp p ((contMDiffAt_field_iff.1 (hξ (θ p))).2.mdifferentiableAt (by simp))
    (θ.mdifferentiable (by simp) p)

/-- **The linearised equation in another parametrisation.**  A change of the complex structure of
the surface gives one more term. -/
theorem mapVariation_comp {e : P} {m : K} (hJ : ∀ p, IsSmoothFamily (fun e => J' e p) e)
    (hj : ∀ p b, DifferentiableAt ℝ (fun m => j m p b) m) (hθ : Straightens (j m) θ)
    (hvJ : ∀ q b, curveDeriv (E := E) v q (turn b) =
      structureAt (J' e (θ.symm q)) (v q) (curveDeriv v q b)) (hξ : IsSmoothAlong v ξ) (m' : K)
    (c : P) (p : S) (b : EuclideanSpace ℝ (Fin 2)) :
    mapVariation (fun q : K × P => J' q.2) (fun q => j q.1) (m, e) (v ∘ θ) (m', c) (ξ ∘ θ) p b =
      sheetEquation (fun e q => J' e (θ.symm q)) e v c ξ (θ p) (surfaceDeriv θ p b) +
        curveDeriv v (θ p) (turn (surfaceDeriv θ p (fderiv ℝ (fun m => j m p b) m m'))) := by
  have h1 : surfaceDeriv θ p (j m p b) = turn (surfaceDeriv θ p b) := hθ p b
  have h2 : variation (J' e p) (v ∘ θ) (ξ ∘ θ) p b (j m p b) =
      linearisedEquation (J' e p) v ξ (θ p) (surfaceDeriv θ p b) := by
    simp only [linearisedEquation_apply, variation, alongDeriv_comp hξ, curveDeriv_comp,
      ContinuousLinearMap.comp_apply, h1, comp_apply]
  have h3 : HasFDerivAt (fun m => curveDeriv (E := E) (v ∘ θ) p (j m p b))
      ((curveDeriv (E := E) (v ∘ θ) p).comp (fderiv ℝ (fun m => j m p b) m)) m :=
    (curveDeriv (E := E) (v ∘ θ) p).hasFDerivAt.comp m (hj p b).hasFDerivAt
  have h4 := ((hJ p).differentiableAt_structureAt (v (θ p))).hasFDerivAt
  have h5 : HasFDerivAt (fun q : K × P => structureAt (J' q.2 p) (v (θ p))
      (curveDeriv (E := E) (v ∘ θ) p (j q.1 p b)))
      ((structureAt (J' e p) (v (θ p))).comp (((curveDeriv (E := E) (v ∘ θ) p).comp
        (fderiv ℝ (fun m => j m p b) m)).comp (.fst ℝ K P)) +
        ((fderiv ℝ (fun e => structureAt (J' e p) (v (θ p))) e).comp (.snd ℝ K P)).flip
          (curveDeriv (v ∘ θ) p (j m p b))) (m, e) :=
    HasFDerivAt.clm_apply (HasFDerivAt.comp (f := Prod.snd) (m, e) h4 hasFDerivAt_snd)
      (HasFDerivAt.comp (f := Prod.fst) (m, e) h3 hasFDerivAt_fst)
  have h6 := h4.clm_apply (hasFDerivAt_const (curveDeriv (E := E) v (θ p)
    (turn (surfaceDeriv θ p b))) e)
  have h7 := hvJ (θ p) (surfaceDeriv θ p (fderiv ℝ (fun m => j m p b) m m'))
  rw [θ.symm_apply_apply] at h7
  have h8 : fderiv ℝ (fun q : K × P => structureAt (J' q.2 p) (v (θ p))
      (curveDeriv (E := E) (v ∘ θ) p (j q.1 p b))) (m, e) (m', c) =
      curveDeriv v (θ p) (turn (surfaceDeriv θ p (fderiv ℝ (fun m => j m p b) m m'))) +
        fderiv ℝ (fun e => structureAt (J' e p) (v (θ p))) e c
          (curveDeriv v (θ p) (turn (surfaceDeriv θ p b))) := by
    rw [h5.fderiv, h7, ← h1, curveDeriv_comp]
    rfl
  have h9 : fderiv ℝ (fun e => structureAt (J' e p) (v (θ p))
      (curveDeriv v (θ p) (turn (surfaceDeriv θ p b)))) e c =
        fderiv ℝ (fun e => structureAt (J' e p) (v (θ p))) e c
          (curveDeriv v (θ p) (turn (surfaceDeriv θ p b))) := by
    rw [h6.fderiv]
    simp
  rw [sheetEquation, θ.symm_apply_apply, h9, add_assoc]
  exact congrArg₂ (· + ·) h2 (h8.trans (add_comm _ _))

end BareCurves
