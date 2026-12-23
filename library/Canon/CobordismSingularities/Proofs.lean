import Canon.CobordismSingularities.Statements
import Canon.CobordismSingularities.Test.Proofs.Final
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# The cobordism hypothesis with singularities: proofs

The bordisms of manifolds whose singularity has the end of the half-interval as link are the
framed bordisms with free boundary, by the map that forgets the singular stratum.
-/

open CategoryTheory Simplicial HigherCat HigherBord CobordismProgram

namespace CobordismSingularities

/-- Proof of `CobordismSingularities.exists_levelwise_weakEquivalence_freeBoundaryBord`.

Route: the source observes that a manifold with a point as link is the same as a manifold with
boundary, the singular stratum being the boundary. Here the map is `Test.forgetStratum`, which
forgets the stratum. It is injective with image the bordisms with exact collar and boundary on the
positions of the stratum (`Test.range_forgetStratum`), and these include into all bordisms with
free boundary by levelwise weak equivalences, by flattening collars and spreading positions
(`Test.isWeakEquivalence_collaredSupported_ι`). The inclusions agree by
`Test.baseInclusion_forgetStratum`, and the cone is joined to the half-interval by
`Test.π₀_mk_forgetStratum_cone`. Departure: one map stands for the zigzag, as the span with
the identity as its other leg and the inclusion as the map into its apex. -/
theorem exists_levelwise_weakEquivalence_freeBoundaryBord_proved (n : ℕ) :
    ∃ (W : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1))
      (f : W ⟶ (halfIntervalEnd n).datum.bord) (g : W ⟶ freeBoundaryBord n),
      (∀ (m : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ),
        IsWeakEquivalence ((f.app m).app K) ∧ IsWeakEquivalence ((g.app m).app K)) ∧
      (∃ h : PBordFrGamma (n + 1) (n + 1) ⟶ W,
        AreNaturallyHomotopic (Functor.uncurry.map (h ≫ f))
          (Functor.uncurry.map (halfIntervalEnd n).frInclusion) ∧
        AreNaturallyHomotopic (Functor.uncurry.map (h ≫ g))
          (Functor.uncurry.map (freeBoundaryInclusion n))) ∧
      SendsConeToHalfInterval (halfIntervalEnd n) f g :=
  let ⟨g, hg, hi, hc⟩ := Test.exists_levelwise_weakEquivalence n
  ⟨_, 𝟙 _, g, fun m K => ⟨isWeakEquivalence_id _, hg m K⟩,
    ⟨(halfIntervalEnd n).frInclusion,
      (Category.comp_id (halfIntervalEnd n).frInclusion).symm ▸ Relation.EqvGen.refl _,
      hi ▸ Relation.EqvGen.refl _⟩, hc⟩

end CobordismSingularities
