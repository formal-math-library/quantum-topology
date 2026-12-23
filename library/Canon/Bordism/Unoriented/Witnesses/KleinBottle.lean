/-
Mapping tori without an orientation; the Klein bottle.
-/
import Canon.Manifold3.Models.TorusBundles
import Canon.Lemmas.Manifold.KleinBottle
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Mapping tori without an orientation

The mapping torus of a diffeomorphism which does not preserve an orientation of a connected
manifold is not orientable.  The Klein bottle over the half-plane, `Manifold.KleinBottle`, is
imported from `Canon.Lemmas.Manifold.KleinBottle`.

## Main results

* `MappingTorusB.not_isOrientable_of_not_preserves`: the mapping torus of a diffeomorphism of a
  connected oriented manifold which does not preserve the orientation is not orientable.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace MappingTorusB

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S]

/-- The mapping torus of a diffeomorphism `f` of a connected oriented manifold is not orientable
when `f` does not preserve the orientation: an orientation of the mapping torus pulls back to the
product orientation of `S × ℝ` or to its opposite, and the monodromy of a mapping torus with such
an orientation preserves the orientation of the fibre. -/
theorem not_isOrientable_of_not_preserves [ConnectedSpace S] (oS : Orientation J S)
    (f : S ≃ₘ^∞⟮J, J⟯ S) (hf : ¬ oS.Preserves oS f) :
    ¬ IsOrientableB (J.prod 𝓘(ℝ, ℝ)) (MappingTorusB f.toHomeomorph) := by
  rintro ⟨oM⟩
  have hq := MappingTorusB.isLocalDiffeomorph_mk f
  have hc : ContMDiff (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) 1 (MappingTorusB.mk f.toHomeomorph) :=
    hq.contMDiff.of_le (by simp)
  have hb : ∀ p, Function.Bijective (mfderiv (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ))
      (MappingTorusB.mk f.toHomeomorph) p) := fun p =>
    IsLocalDiffeomorphAt.bijective_mfderiv (hq p) (by simp)
  have ho := Orientation.preserves_comap oM _ hc hb
  have key : ∀ o' : Orientation (J.prod 𝓘(ℝ, ℝ)) (MappingTorusB f.toHomeomorph),
      ¬ (oS.prod Manifold3.realLine).Preserves o' (MappingTorusB.mk f.toHomeomorph) := by
    intro o' h'
    have hmap : Manifold3.IsMappingTorusMap oS f o' (MappingTorusB.mk f.toHomeomorph) :=
      Manifold3.isMappingTorusMap_iff.2 ⟨MappingTorusB.isPresentation_mk _, hq, h'⟩
    exact hf hmap.preserves_self
  rcases Manifold.Orientation.eq_or_eq_neg (oM.comap _ hc hb) (oS.prod Manifold3.realLine)
    with h | h
  · rw [h] at ho
    exact key oM ho
  · rw [h] at ho
    refine key (-oM) ?_
    rw [← Orientation.preserves_neg_neg_iff, Orientation.neg_neg]
    exact ho

end MappingTorusB
