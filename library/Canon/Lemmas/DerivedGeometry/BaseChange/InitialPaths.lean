import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare

/-!
# Initial points of path replacements

The constant path at an initial point of the source is an initial point of the path replacement.

## Main result

* `DerivedGeometry.Prestack.pathReplacement.isStronglyInitial_incl`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {U V : Prestack k}

/-- **The constant path at an initial point** is initial. -/
theorem pathReplacement.isStronglyInitial_incl (f : U ⟶ V) {x : U.points _⦋0⦌}
    (hx : IsStronglyInitial x) :
    IsStronglyInitial ((Hom.points (pathReplacement.incl f)).app _ x) := by
  refine (isStronglyInitial_app_iff_of_trivialFibration (φ := Hom.points (fibreProduct.snd (𝟙 V) f))
    (pathFibreProduct.trivialFibrations_snd_id f.hom V.property) _).1 ?_
  have h : (Hom.points (pathReplacement.incl f ≫ fibreProduct.snd (𝟙 V) f)).app (op ⦋0⦌) x = x := by
    rw [pathReplacement.incl_snd]
    rfl
  exact h.symm ▸ hx

end DerivedGeometry.Prestack
