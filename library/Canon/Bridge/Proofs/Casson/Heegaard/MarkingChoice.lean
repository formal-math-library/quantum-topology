/-
Every Heegaard splitting of an oriented homology sphere has a marking.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.BoundaryBasis
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingExists
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingPositive
import Canon.Bridge.Proofs.Manifold.HomologySphere
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Lemmas.Casson.PolygonLoop

/-!
# Every Heegaard splitting of an oriented homology sphere has a marking

After a positive choice of free generators, the basis with the sense of a boundary and those of the
handlebodies are a marking, in which the inclusions of the surface have the words of the marking of
the other part of the library.

## Main results

* `Bridge.exists_isMarking_heegaardMarking`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff unitInterval
open FundamentalGroup (RepresentsLoop fundamentalGroupMulEquivOfPath)
open Casson.IsCassonOrientation (puncturedSurface IsMarking IsPositiveBasis)
open Canon.SurfaceWord (orientableWord)
open Canon.CassonHeegaard (IsSideChart)

namespace Bridge

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {g : ℕ}
  [T2Space M] [ConnectedSpace M]

/-- A marking of the other part of the library with positive determinant and a basis over its generators with
the sense of a boundary give a marking at any point of the surface, with the same words. -/
theorem exists_isMarking_of_det_pos (m : Canon.HeegaardMarking o.toOther g H₁ H₂)
    (hv : HasBoundaryBasis o H₁ H₂ fun j => ![m.a j.1, m.b j.1] j.2)
    (hdet : 0 < (Canon.CassonHeegaard.homologyMatrix m.leftWord m.rightWord).det)
    (x₀ : M) (hx₀ : x₀ ∈ H₁ ∩ H₂) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ)
      (ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ)))
      (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩))
      (x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩))
      (x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)),
      IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂ ∧
      ∀ j, x₁.repr (FundamentalGroup.map
          ⟨Set.inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ ⟨x₀, hψ⟩
          (c ((pairIdx g).symm j))) = m.leftWord j ∧
        x₂.repr (FundamentalGroup.map
          ⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ ⟨x₀, hψ⟩
          (c ((pairIdx g).symm j))) = m.rightWord j := by
  obtain ⟨ψ, hψ, ℓ, θ, C, hd, hℓ, hR, hgen⟩ := hv.exists_puncturedSurface m.splitting x₀ hx₀
  let i₁ : C(↥(H₁ ∩ H₂), ↥H₁) :=
    ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩
  let i₂ : C(↥(H₁ ∩ H₂), ↥H₂) :=
    ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩
  let J : C(↥(puncturedSurface H₁ H₂ ψ), ↥(H₁ ∩ H₂)) :=
    ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩
  let x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩) :=
    ⟨(fundamentalGroupMulEquivOfPath (C.map i₁.continuous)).symm.trans m.freeLeft.symm⟩
  let x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩) :=
    ⟨(fundamentalGroupMulEquivOfPath (C.map i₂.continuous)).symm.trans m.freeRight.symm⟩
  have hw : ∀ s, x₁.repr (FundamentalGroup.map
      ⟨Set.inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ ⟨x₀, hψ⟩
      (pairBasis θ s)) = m.leftWord (pairIdx g s) ∧ x₂.repr (FundamentalGroup.map
      ⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ ⟨x₀, hψ⟩
      (pairBasis θ s)) = m.rightWord (pairIdx g s) := fun s => by
    rw [pairBasis_apply]
    refine ⟨congrArg m.freeLeft.symm ((MulEquiv.symm_apply_eq _).2 ?_),
      congrArg m.freeRight.symm ((MulEquiv.symm_apply_eq _).2 ?_)⟩
    · refine (Canon.fundamentalGroup_map_comp i₁ J _).trans ?_
      rw [hgen]
      exact Canon.map_equivOfPath i₁ C _
    · refine (Canon.fundamentalGroup_map_comp i₂ J _).trans ?_
      rw [hgen]
      exact Canon.map_equivOfPath i₂ C _
  refine ⟨ψ, hψ, ℓ, pairBasis θ, x₁, x₂, ⟨hd, hℓ, ?_, ?_⟩, fun j => ?_⟩
  · rw [Casson.IsCassonOrientation.fromPath_symm_polygonLoop, commutatorWord_pairBasis]
    exact hR
  · show 0 < Matrix.det _
    rw [det_homologyMatrix_eq _ x₁ x₂ _ _ m.leftWord m.rightWord (fun s => (hw s).1)
      fun s => (hw s).2]
    exact hdet
  · simpa using hw ((pairIdx g).symm j)

omit [ConnectedSpace M] in
/-- A splitting of an oriented homology sphere has a marking at each point of the surface, with
the words of a marking of the other part of the library. -/
theorem exists_isMarking_heegaardMarking (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (o : Manifold.Orientation (𝓡 3) M) (x₀ : M)
    (hx₀ : x₀ ∈ H₁ ∩ H₂) :
    ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ)
      (ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ)))
      (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩))
      (x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩))
      (x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩))
      (m : Canon.HeegaardMarking o.toOther g H₁ H₂),
      IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂ ∧
      ∀ j, x₁.repr (FundamentalGroup.map
          ⟨Set.inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ ⟨x₀, hψ⟩
          (c ((pairIdx g).symm j))) = m.leftWord j ∧
        x₂.repr (FundamentalGroup.map
          ⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ ⟨x₀, hψ⟩
          (c ((pairIdx g).symm j))) = m.rightWord j := by
  have := hs.connectedSpace
  obtain ⟨m, hv⟩ :=
    exists_heegaardMarking_hasBoundaryBasis (o := o) (isHeegaardSplitting_iff_other.1 hs)
  have := (hM.toOther o).subsingleton_firstHomology (m.base : M)
  obtain ⟨e, hdet⟩ := exists_freeLeft_det_pos m
  obtain ⟨ψ, hψ, ℓ, c, x₁, x₂, hm, hw⟩ :=
    exists_isMarking_of_det_pos { m with freeLeft := e } hv hdet x₀ hx₀
  exact ⟨ψ, hψ, ℓ, c, x₁, x₂, _, hm, hw⟩

end Bridge
