import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationLeft

/-!
# Maps to the mapping object from maps of pairs

For a left fibration `T`, every map over the base from `T ×_S N` to `W` is the composite of a map
from `T` to the mapping object with evaluation: the triples retract onto the pairs, as points can
be transported along arrows.

## Main result

* `InfinityCat.mappingFibration.exists_uncurry_eq`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {N W T : Over S}

/-- Every map out of the pairs is a map to the mapping object followed by evaluation. -/
theorem exists_uncurry_eq (hT : SSet.leftFibrations T.hom)
    (φ : Over.mk (pullback.snd T.hom N.hom ≫ N.hom) ⟶ W) :
    ∃ e : T ⟶ mappingFibration N W, uncurry e = φ := by
  obtain ⟨r, -, hr, hcr, -⟩ := exists_deformation T.hom N.hom hT
  let g : (arrowsOut N).obj T ⟶ W := Over.homMk (r ≫ φ.left)
    ((Category.assoc _ _ _).trans ((congrArg (r ≫ ·) (Over.w φ)).trans hr))
  refine ⟨ofAdjunct g, Over.OverMorphism.ext ?_⟩
  refine (constTriple_adjunctMap _).symm.trans ?_
  refine (congrArg (constTriple T.hom N.hom ≫ ·)
    (congrArg CommaMorphism.left (adjunct_ofAdjunct g))).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ φ.left) hcr).trans (Category.id_comp _))

end InfinityCat.mappingFibration

end
