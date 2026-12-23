/-
Chain maps that are homogeneous in the quantum degree.
-/
import Canon.ClarkMorrisonWalker.Category
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Homogeneous chain maps

The summands of a complex of formal sums of disoriented smoothings carry shifts in the quantum
degree.  A chain map is homogeneous of degree `n` if each of its entries, the shift of its target
added and that of its source subtracted, has degree `n`.

## Main definitions

* `ClarkMorrisonWalker.IsHomogeneous`: homogeneous chain maps.
-/

open CategoryTheory

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- A chain map between complexes of formal sums of disoriented smoothings whose summands are
shifted by `s` and `s'` is **homogeneous of degree `n`**: the entry from a summand `p` to a
summand `q` is a combination of cobordisms whose Euler characteristic less twice their dots is
`n + s p - s' q`.  A chain map has homological degree zero.

See more: clark-morrison-walker-functoriality p.15 ; clark-morrison-walker-functoriality p.14
Convention: shifts are recorded beside the objects, so the degree of an entry is that of its cobordism plus the shift of the target less that of the source. -/
def IsHomogeneous {C C' : CochainComplex (Mat_ (DisCob R ω)) ℤ} (φ : C ⟶ C')
    (s : ∀ r, (C.X r).ι → ℤ) (s' : ∀ r, (C'.X r).ι → ℤ) (n : ℤ) : Prop :=
  ∀ (r : ℤ) (p : (C.X r).ι) (q : (C'.X r).ι), φ.f r p q ∈
    DisCob.ofDegree R ω (n + s r p - s' r q) (DisCob.smoothing ((C.X r).X p))
      (DisCob.smoothing ((C'.X r).X q))

end ClarkMorrisonWalker
