/-
Cobordisms from a knot to the empty link whose components meet the bottom.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.SurfaceType
import Canon.Lemmas.FloerApplications.HaydenSundberg.WindowSaddle

/-!
# Surfaces of knot cobordisms whose components meet the bottom

A knot is one circle, so a cobordism from a knot whose components all meet the bottom has a
connected surface.  To the empty link it is then a surface in the ball of some genus.

## Main results

* `FarFloer.HaydenSundberg.connectedSpace_surface_of_meetsBottom`;
* `FarFloer.HaydenSundberg.exists_isProperBallSurface_of_meetsBottom`.
-/

open scoped Manifold
open Set Function
open TopologicalFour.BallSurfaces (point bandFun bandLevel bandShift)

noncomputable section

namespace FarFloer.HaydenSundberg

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- **A cobordism from a knot whose components meet the bottom has a connected surface.** -/
theorem connectedSpace_surface_of_meetsBottom (S : Knot.LinkCobordism L L')
    (h : ∀ p : S.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0) : ConnectedSpace S.surface := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  have hmem : ∀ θ, (L 0 θ, (0 : ℝ)) ∈ S.surface := fun θ =>
    ⟨((hb 0 hε).1 _).2 (mem_iUnion.2 ⟨0, θ, rfl⟩), le_rfl, zero_le_one⟩
  let γ : ℝ → S.surface := fun θ => ⟨(L 0 θ, 0), hmem θ⟩
  have hγ : Continuous γ :=
    ((L.contDiff 0).continuous.prodMk continuous_const).subtype_mk _
  refine connectedSpace_iff_connectedComponent.2 ⟨γ 0, eq_univ_of_forall fun p => ?_⟩
  obtain ⟨q, hq, h0⟩ := h p
  obtain ⟨i, θ, hi⟩ : ∃ i θ, q.1 = (L i θ, (0 : ℝ)) := by
    obtain ⟨i, θ, hθ⟩ := mem_iUnion.1 (((hb q.1.2 (h0 ▸ hε)).1 q.1.1).1 q.2.1)
    exact ⟨i, θ, Prod.ext hθ.symm h0⟩
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  obtain rfl : q = γ θ := Subtype.ext hi
  have hθ : γ θ ∈ connectedComponent (γ 0) :=
    (isPreconnected_range hγ).subset_connectedComponent ⟨0, rfl⟩ ⟨θ, rfl⟩
  rw [connectedComponent_eq hθ, ← connectedComponent_eq hq]
  exact mem_connectedComponent

/-- **A cobordism from a knot to the empty link whose components meet the bottom gives a surface
in the ball of some genus.** -/
theorem exists_isProperBallSurface_of_meetsBottom
    {E : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}
    (C : Knot.LinkCobordism L E) (h : ∀ p : C.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0) :
    ∃ g, Knot.IsProperBallSurface L.toSphere C.ballSurface g :=
  have := connectedSpace_surface_of_meetsBottom C h
  exists_isProperBallSurface_of_connectedSpace C

end FarFloer.HaydenSundberg

end
