import Canon.CobordismSingularities.DomainWall.Statements
import Canon.CobordismSingularities.Walls.Proofs.Inclusion
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Two points as link give domain walls: proof

The comparison map glues the two halves of a bordism with singularities to a bordism with a
domain wall.

## Main results

* `CobordismSingularities.exists_levelwise_weakEquivalence_wallBord_proved`: the theorem.
-/

namespace CobordismSingularities

open CategoryTheory HigherCat HigherBord CobordismProgram

/-- Proof of `CobordismSingularities.exists_levelwise_weakEquivalence_wallBord`.

Route: the source unwinds the definitions and proves nothing further.  Here a bordism of the datum
gives two halves with one boundary, which glue (`Walls.exists_glue`) to a bordism with a
domain wall (`Walls.comparisonMap`).  The map is injective and its image consists of the bordisms
with collared sides, supported wall and translated sides apart (`Walls.range_comparisonMap`),
which include by a weak equivalence, by flattening and spreading
(`Walls.isWeakEquivalence_modelSub_ι`).  It carries the positive side to the positive side and
the negative one to a translate of the negative side, naturally homotopic to it
(`Walls.areNaturallyHomotopic_baseInclusion`).  Departures: the decomposition is recovered up to
this weak equivalence, since the bordisms with a domain wall here need no collar, and one map
stands for the zigzag, as the span with the identity as its other leg. -/
theorem exists_levelwise_weakEquivalence_wallBord_proved (n : ℕ) :
    ∃ (W : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1))
      (f : W ⟶ (wallDatum n).bord) (g : W ⟶ PBordFrWallGamma n (n + 1)),
      (∀ (m : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ),
        IsWeakEquivalence ((f.app m).app K) ∧ IsWeakEquivalence ((g.app m).app K)) ∧
      ∀ s : Bool, ∃ h : PBordFrGamma (n + 1) (n + 1) ⟶ W,
        AreNaturallyHomotopic (Functor.uncurry.map (h ≫ f))
          (Functor.uncurry.map ((wallDatum n).baseInclusion s)) ∧
        AreNaturallyHomotopic (Functor.uncurry.map (h ≫ g))
          (Functor.uncurry.map (wallSideInclusion n s)) :=
  ⟨_, 𝟙 _, Walls.comparisonMap n,
    fun m K => ⟨isWeakEquivalence_id _, Walls.isWeakEquivalence_comparisonMap m K⟩,
    fun s => ⟨(wallDatum n).baseInclusion s,
      (Category.comp_id ((wallDatum n).baseInclusion s)).symm ▸ Relation.EqvGen.refl _,
      Walls.areNaturallyHomotopic_baseInclusion n s⟩⟩

end CobordismSingularities
