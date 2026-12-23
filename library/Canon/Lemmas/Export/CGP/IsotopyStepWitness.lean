/-
Isotopy steps between presentations of the 3-sphere with different links.
-/
import Canon.Export.CGP.SpherePresentation
import Canon.Lemmas.Export.CGP.SphereGluing.Moves
import Canon.Lemmas.Export.CGP.SphereSwapIsotopy

/-!
# Presentations moved by an isotopy

An isotopy of the 3-sphere moves every surgery presentation to another one, with the moved link, the
same framings and the gluing after the inverse.  So the great circle framed `±1` is one isotopy step
from the great circle in the orthogonal plane.

## Main results

* `Export.SurgeryPresentation.moved`: a presentation moved by a diffeomorphism of the sphere.
* `Export.SpherePresentation.isIsotopyStep_moved`: a step leads to the presentation moved by the
  end of an isotopy.
* `Export.SpherePresentation.exists_isIsotopyStep_disjoint`: a step between disjoint circles.
-/

open Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace Export

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The surgery presentation moved by an orientation-preserving diffeomorphism of the sphere. -/
def SurgeryPresentation.moved (P : SurgeryPresentation o)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ) :
    SurgeryPresentation o where
  components := P.components
  link := ⟨P.link.toLink.mapDiffeo Φ, P.link.framing⟩
  glue := P.glue ∘ Φ.symm
  exists_isSurgeryAlong := by
    obtain ⟨T, hf, hg⟩ := P.exists_isSurgeryAlong
    refine ⟨T.mapDiffeo Φ, fun i => ?_, SphereGluing.isSurgeryMap_comp_of_eqOn hg
      (Knot.Tube.PreservesOrientation.mapDiffeo hg.2.1 hΦ) Φ.symm hΦ.diffeomorph_symm
      fun i t w _ => Φ.symm_apply_apply _⟩
    rw [SphereGluing.sphereLinkingNumber_corePair_of_eq (T := T) Φ hΦ (i := i) fun p => rfl]
    exact hf i

namespace SpherePresentation

/-- One isotopy step leads from a presentation to the one moved by the end of an isotopy. -/
theorem isIsotopyStep_moved (A : SpherePresentation)
    {Φ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => Φ p.1 p.2)
    (h0 : ∀ x, Φ 0 x = x)
    (h1 : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (Φ 1)) :
    A.IsIsotopyStep (A.moved (Φ 1) h1) :=
  ⟨Φ, Equiv.refl _, hΦ, h0, fun i => (range_comp (Φ 1) (A.link.toLink i)).symm, fun _ => rfl,
    fun x _ => congrArg A.glue ((Φ 1).symm_apply_apply x)⟩

/-- One isotopy step leads from a great circle framed `ε = ±1` to one that misses it. -/
theorem exists_isIsotopyStep_disjoint {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ∃ A B : SpherePresentation, A.IsIsotopyStep B ∧ A.components = 1 ∧
      (∀ i, A.link.framing i = ε) ∧ ∀ i j s t, A.link.toLink i s ≠ B.link.toLink j t := by
  have h1 : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (swapIsotopy 1) := by
    rw [show ⇑(swapIsotopy 1) = Kirby.swapDiffeomorph from funext swapIsotopy_one]
    exact Kirby.preserves_swapDiffeomorph
  let A : SpherePresentation := ⟨1, ⟨Knot.SphereTube.greatCircle, fun _ => ε⟩,
    Kirby.fullTwistSphere (-ε), Knot.SphereTube.tube ε, fun i => by
      rw [Subsingleton.elim i 0]
      exact Knot.SphereTube.sphereLinkingNumber_corePair_tube ε,
    SphereGluing.isSurgeryMap_circleTwist hε⟩
  have hne : ∀ (i j : Fin 1) (s t : ℝ), Knot.SphereTube.greatCircle i s ≠
      Kirby.swapDiffeomorph (Knot.SphereTube.greatCircle j t) := fun i j s t h => by
    have h2 : (Knot.SphereTube.greatCircle i s : EuclideanSpace ℝ (Fin 4)) = Manifold.swapPairs
      (Knot.SphereTube.greatCircle j t : EuclideanSpace ℝ (Fin 4)) := congrArg Subtype.val h
    rw [Knot.SphereTube.coe_greatCircle, Knot.SphereTube.coe_greatCircle,
      Manifold.swapPairs_apply] at h2
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h2
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h2
    simp at e0 e1
    have := Real.cos_sq_add_sin_sq s
    simp [e0, e1] at this
  exact ⟨A, A.moved (swapIsotopy 1) h1,
    A.isIsotopyStep_moved contMDiff_differenceRot swapIsotopy_zero h1, rfl, fun _ => rfl,
    fun i j s t h => hne i j s t (h.trans (swapIsotopy_one _))⟩

end SpherePresentation

end Export

end
