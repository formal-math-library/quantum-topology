import Canon.Bridge.Proofs.InfinityCat.EssentiallySmallFull
import Canon.DerivedGeometry.ConnectiveComplexes
import Canon.Lemmas.InfinityCat.SectionsSmall.SmallBases

/-!
# Commutative algebras in connective complexes have few simplices

The family of modules is a coherent nerve with small mapping spaces, and the pointed finite sets
form a small simplicial set, so prescribed vertices leave few simplices of commutative algebras in
connective complexes.

## Main results

* `DerivedGeometry.hasSmallSimplices_algebraObjects`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- Prescribed vertices leave a small set of simplices of commutative algebra objects in the
connective complexes. -/
theorem hasSmallSimplices_algebraObjects :
    HasSmallSimplices.{u} (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1}) := by
  have : ∀ d, Small.{u} (NFin.{u + 1}.obj d) := small_NFin_obj
  have hV : HasSmallSimplices.{u} (connectiveVect k : SSet.{u + 1}) :=
    (hasSmallSimplices_simplicialNerve (moduleTuples k).Obj).of_injective
      ((connectiveVect k).ι ≫ (Mod (algebraVertex (groundSemifree k))).ι) fun n x y h =>
        Subtype.ext (Subtype.ext h)
  exact (hV.ihom NFin.{u + 1}).of_injective
    (operadAlgebras (𝟙 NFin.{u + 1}) (connectiveVectProj k)).ι fun n x y h => Subtype.ext h

end DerivedGeometry
