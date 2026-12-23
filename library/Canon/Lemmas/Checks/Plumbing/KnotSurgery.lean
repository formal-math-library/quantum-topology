/-
Rational surgery on a knot as a solid torus glued to its exterior.
-/
import Canon.GukovManolescu.KnotSurgery
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgeryMoves
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.Manifold3.DehnSurgeryUnique
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Bridge

/-!
# Rational surgery on a knot as a gluing

The surgery `S³_{p/r}(K)` is the exterior of `K` with a solid torus `S¹ × D²` glued in so that the
curve `p μ + r λ`, with `λ` the Seifert longitude, becomes the boundary of a disc `pt × D²`.
`GukovManolescu.IsKnotSurgery` speaks of any tube of `K`, corrected by the linking number of its
parallel, and of a map from the 3-sphere.  Up to homeomorphism it gives exactly the glued spaces.

## Main results

* `KnotSurgery.isDehnSurgery_iff`: the spaces glued with the Seifert longitude are the manifolds
  exhibited as `S³_{p/r}(K)`.
* `KnotSurgery.nonempty_homeomorph`: the coefficient determines the manifold.
-/

open Metric GukovManolescu Manifold3
open scoped Manifold ContDiff

namespace Checks.KnotSurgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p r : ℤ}

/-- A manifold exhibited as `S³_{p/r}(K)` is the exterior of `K` with a solid torus glued in along
`p μ + r λ`, with `λ` the Seifert longitude. -/
theorem isDehnSurgery_of_isKnotSurgery (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hl : (T.corePair 0).sphereLinkingNumber 0 1 = 0) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (h : IsKnotSurgery K p r o ψ) : IsDehnSurgery T (fun _ ↦ p) (fun _ ↦ r) M := by
  obtain ⟨U, hU⟩ := h
  have htwist := hU.twist fun _ ↦ -(U.corePair 0).sphereLinkingNumber 0 1
  have hcoeff : (fun _ : Fin 1 ↦ p - r * (U.corePair 0).sphereLinkingNumber 0 1 -
      -(U.corePair 0).sphereLinkingNumber 0 1 * r) = fun _ ↦ p := by
    funext
    ring
  rw [hcoeff] at htwist
  refine (U.twist _).isDehnSurgery_of_sphereLinkingNumber_eq T htwist.2.1 hT (fun i ↦ ?_)
    (TorusKnotSurgery.isDehnSurgery_of_isOrientedDehnSurgery htwist.isOrientedDehnSurgery)
  rw [Fin.fin_one_eq_zero i, hl,
    Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hU.2.1, add_neg_cancel]

/-- **The glued spaces are the surgeries.**  Let the parallel of the tube `T` of `K` be the Seifert
longitude `λ`.  The spaces obtained from the exterior of `K` by gluing in a solid torus along
`p μ + r λ` are, up to homeomorphism, the manifolds exhibited as `S³_{p/r}(K)`. -/
theorem isDehnSurgery_iff (T : Knot.Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hl : (T.corePair 0).sphereLinkingNumber 0 1 = 0) (W : Type*) [TopologicalSpace W] :
    IsDehnSurgery T (fun _ ↦ p) (fun _ ↦ r) W ↔
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
        (ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
        IsKnotSurgery K p r o ψ ∧ Nonempty (W ≃ₜ M) := by
  refine ⟨fun hW ↦ ?_, ?_⟩
  · obtain ⟨M, _, _, _, o, ho, e⟩ := hW.exists_isOrientedDehnSurgery _ hT
    obtain ⟨ψ, hψ⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 ho
    refine ⟨M, inferInstance, inferInstance, inferInstance, o, ψ, ⟨T, ?_⟩, e⟩
    rwa [hl, mul_zero, sub_zero]
  · rintro ⟨M, _, _, _, o, ψ, h, ⟨e⟩⟩
    exact (isDehnSurgery_of_isKnotSurgery T hT hl h).of_homeomorph e.symm

/-- **The coefficient determines the manifold**, up to homeomorphism. -/
theorem nonempty_homeomorph {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'}
    {ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {ψ' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M'} (h : IsKnotSurgery K p r o ψ)
    (h' : IsKnotSurgery K p r o' ψ') : Nonempty (M ≃ₜ M') := by
  obtain ⟨U, hU⟩ := id h
  have hT := (hU.twist fun _ ↦ -(U.corePair 0).sphereLinkingNumber 0 1).2.1
  have hl := Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hU.2.1
    (fun _ ↦ -(U.corePair 0).sphereLinkingNumber 0 1) 0
  rw [add_neg_cancel] at hl
  exact (isDehnSurgery_of_isKnotSurgery _ hT hl h).nonempty_homeomorph
    (isDehnSurgery_of_isKnotSurgery _ hT hl h')

end Checks.KnotSurgery
