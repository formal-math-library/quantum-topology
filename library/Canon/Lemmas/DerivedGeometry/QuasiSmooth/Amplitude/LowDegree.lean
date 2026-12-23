import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Amplitude.Perfect

/-!
# Generators of degree at most one

If all generators of a semifree algebra have degree at most one, its linear complex vanishes above
degree one, so it is exact there after every tensor product, whatever its homology in degree one
is.

* `DerivedGeometry.Amplitude.isExactAfterTensor_of_degree_le_one`: the statement.
-/

universe u

namespace DerivedGeometry.Amplitude

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} [Algebra ℚ k]

/-- The linear complex of generators of degree at most one is exact above degree one after every
tensor product. -/
theorem isExactAfterTensor_of_degree_le_one (G : FreeGenerators A) (h : ∀ i, G.degree i ≤ 1) :
    IsExactAfterTensor G :=
  isExactAfterTensor G fun _ _ _ _ hd _ hz _ =>
    ⟨0, fun _ _ => rfl, by
      rw [map_zero]
      exact (Finsupp.ext fun i => hz i ((h i).trans_lt hd).ne).symm⟩

end DerivedGeometry.Amplitude
