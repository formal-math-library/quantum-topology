/-
Maps that carry a complex structure of a surface to that of a Riemann surface.
-/
import Canon.Lemmas.BareCurves.CleanCurves
import Canon.Lemmas.BareCurves.MapFamily.Basic
import Canon.Lemmas.BareCurves.Slice.Basic

/-!
# Maps that straighten a complex structure

## Main results

* `BareCurves.Straightens.isBiholomorphism_trans`: two such maps differ by a biholomorphism.
* `BareCurves.IsMapSolution.bareMap_isHolomorphic`: in such a parametrisation the solutions of the
  equation are holomorphic.
* `BareCurves.IsSlice.contDiffAt`: the structures of a slice depend smoothly on the parameter.
-/

open Manifold Metric Set SkeinCount Topology
open BorderedRiemannSurface (IsBiholomorphism)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {j : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- The derivatives of the identity. -/
theorem surfaceDeriv_refl (p : S) :
    surfaceDeriv (Diffeomorph.refl (𝓡∂ 2) S ∞) p = .id ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mfderiv_id

/-- The identity straightens the complex structure of a Riemann surface. -/
theorem straightens_refl (h : ∀ p, j p = turn) :
    Straightens j (Diffeomorph.refl (𝓡∂ 2) S ∞) := fun p b => by
  change surfaceDeriv (Diffeomorph.refl (𝓡∂ 2) S ∞) p (j p b) =
    turn (surfaceDeriv (Diffeomorph.refl (𝓡∂ 2) S ∞) p b)
  rw [surfaceDeriv_refl, h]
  rfl

section Surfaces

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  {θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T}

/-- **Two maps that straighten the same complex structure** differ by a biholomorphism. -/
theorem Straightens.isBiholomorphism_trans [BorderedRiemannSurface T] {T' : Type}
    [TopologicalSpace T'] [ChartedSpace (EuclideanHalfSpace 2) T'] [BorderedRiemannSurface T']
    {e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T'} (hθ : Straightens j θ) (he : Straightens j e) :
    IsBiholomorphism (θ.symm.trans e) :=
  isBiholomorphism_of_surfaceDeriv fun q => by
    obtain ⟨p, rfl⟩ : ∃ p, θ p = q := θ.surjective q
    let g := θ.symm.trans e
    have h1 := mfderiv_comp p (g.mdifferentiable (by simp) (θ p)) (θ.mdifferentiable (by simp) p)
    rw [show g ∘ θ = e from funext fun p => congrArg e (θ.symm_apply_apply p)] at h1
    have h2 (b) : surfaceDeriv g (θ p) (surfaceDeriv θ p b) = surfaceDeriv e p b :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L b) h1.symm
    obtain ⟨b, hb⟩ : ∃ b, surfaceDeriv θ p b = EuclideanSpace.single 1 1 :=
      (θ.mfderivToContinuousLinearEquiv (by simp) p).surjective _
    rw [show (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) =
      turn (EuclideanSpace.single 1 1) by simp [turn], ← hb]
    exact (congrArg (surfaceDeriv g (θ p)) (hθ p b)).symm.trans ((h2 _).trans
      ((he p b).trans (congrArg turn (h2 b).symm)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {J : S → EndoField E X} {L : Set X}

/-- A solution in a parametrisation that straightens the complex structure of the surface. -/
theorem IsMapSolution.curveDeriv_turn {v : T → X} (h : IsMapSolution L J j (v ∘ θ))
    (hθ : Straightens j θ) (q : T) (b : EuclideanSpace ℝ (Fin 2)) :
    curveDeriv (E := E) v q (turn b) =
      structureAt (J (θ.symm q)) (v q) (curveDeriv v q b) := by
  obtain ⟨p, rfl⟩ : ∃ p, θ p = q := θ.surjective q
  obtain ⟨b, rfl⟩ : ∃ b', surfaceDeriv θ p b' = b :=
    (θ.mfderivToContinuousLinearEquiv (by simp) p).surjective b
  have h1 := h.isHolomorphic p b
  rw [curveDeriv_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    show surfaceDeriv θ p (j p b) = turn (surfaceDeriv θ p b) from hθ p b] at h1
  rw [θ.symm_apply_apply]
  exact h1

/-- **A solution in such a parametrisation** is a holomorphic bare map. -/
theorem IsMapSolution.bareMap_isHolomorphic {L' : Set X} {v : BareMap L'}
    {θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier} (h : IsMapSolution L J j (v.toFun ∘ θ))
    (hθ : Straightens j θ) : v.IsHolomorphic fun q => J (θ.symm q) := by
  refine ⟨?_, fun q => ?_⟩
  · have h1 := h.contMDiff.comp θ.symm.contMDiff
    rwa [Function.comp_assoc, show θ ∘ θ.symm = id from funext θ.apply_symm_apply,
      Function.comp_id] at h1
  · have h1 := h.curveDeriv_turn hθ q (EuclideanSpace.single 1 1)
    rwa [show turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 by simp [turn]] at h1

end Surfaces

/-- The structures of a slice depend smoothly on the parameter. -/
theorem IsSlice.contDiffAt [IsManifold (𝓡∂ 2) ∞ S] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Q : Set S} {r : ℝ}
    {j : V → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (h : IsSlice Q r j)
    {m : V} (hm : m ∈ ball 0 r) (p : S) (b : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ ∞ (fun m => j m p b) m := by
  have h1 : ContMDiffAt 𝓘(ℝ, V) (𝓡∂ 2).tangent ∞
      (fun m => (⟨p, j m p b⟩ : TangentBundle (𝓡∂ 2) S)) m :=
    (h.contMDiffOn.contMDiffAt (x := (m, ⟨p, b⟩)) (prod_mem_nhds (isOpen_ball.mem_nhds hm)
      Filter.univ_mem)).comp m (f := fun m => (m, (⟨p, b⟩ : TangentBundle (𝓡∂ 2) S)))
        (contMDiffAt_id.prodMk contMDiffAt_const)
  refine (Bundle.contMDiffAt_totalSpace.1 h1).2.contDiffAt.congr_of_eventuallyEq
    (.of_forall fun m => ?_)
  exact (tangentCoordChange_self (I := 𝓡∂ 2) (mem_extChartAt_source p)).symm

end BareCurves
