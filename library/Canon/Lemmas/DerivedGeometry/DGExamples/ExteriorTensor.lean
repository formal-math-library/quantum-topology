import Canon.Lemmas.DerivedGeometry.AffineProduct.TensorModel
import Canon.Lemmas.DerivedGeometry.DGExamples.ExteriorSemifree

/-!
# The exterior algebra of a direct sum

The exterior algebra on `V × W` is the tensor product of those on `V` and `W`, a product of odd
elements of the two factors changing sign with the order.

## Main results

* `DerivedGeometry.DGExamples.isTensorModel_exterior`.
-/

universe u

namespace DerivedGeometry.DGExamples

variable {k : Type u} [CommRing k] {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- The exterior algebra on `V × W` is the tensor product of the exterior algebras on `V` and on
`W`. -/
theorem isTensorModel_exterior [Module.Free k V] [Module.Free k W] :
    IsTensorModel (exteriorVertex (k := k) V) (exteriorVertex W) (exteriorVertex (V × W)) :=
  isTensorModel_iff_existsUnique.2 ⟨exteriorMap (LinearMap.inl k V W),
    exteriorMap (LinearMap.inr k V W), fun _ f g => existsUnique_exteriorMap_comp f g⟩

end DerivedGeometry.DGExamples
