/-
The complex of a skew-commutative cube.
-/
import Canon.Lemmas.Khovanov.CubeDifferential
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The complex of a skew-commutative cube

A skew-commutative cube is flattened into a cochain complex: the objects at the subsets with `i`
elements are added up in degree `i`, and the structure maps are added up to the differential.
The differential squares to zero because the square faces of the cube anticommute.

## Main definitions

* `KhovanovB.SkewCube.totalComplex V`: the complex `C(V)` of the skew cube `V`.
-/

namespace KhovanovB.SkewCube

universe u v w

open CategoryTheory Limits

variable {I : Type u} [DecidableEq I] [Fintype I] {B : Type v} [Category.{w} B] [Preadditive B]
  [HasFiniteBiproducts B]

/-- The complex `C(V)` of a skew-commutative `I`-cube `V`, for a finite set `I`.  Its object in
degree `i` is the direct sum of the objects `V(L)` over the subsets `L` of `I` with `i` elements,
which is zero for `i < 0` and for `i` above the number of elements of `I`.  Its differential
from degree `i` to degree `i + 1` is the map that, on the summand `V(L)`, is the sum over the
elements `a` outside `L` of the structure maps `ξ_a(L) : V(L) ⟶ V(La)`, the `a`-th term lying in
the summand `V(La)`.  So its component from `V(L)` to `V(L')` is `ξ_a(L)` if `L'` is `La`, and
zero otherwise.

See more: khovanov-functor-valued-tangles p.32
See more: khovanov-functor-valued-tangles p.32
Convention: the category is asked to be preadditive with finite direct sums, which an abelian category is; the direct sums are the chosen biproducts `⨁`; the complex is a cochain complex indexed by the integers, with the subsets counted by `Finset.card` cast to `ℤ`. -/
noncomputable def totalComplex (V : SkewCube I B) : CochainComplex B ℤ :=
  CochainComplex.of (fun i => ⨁ fun L : {L : Finset I // (L.card : ℤ) = i} => V.obj L.1)
    (fun i => biproduct.desc fun L => ∑ a : {a : I // a ∉ L.1}, V.map L.1 a.1 a.2 ≫
      biproduct.ι (fun L : {L : Finset I // (L.card : ℤ) = i + 1} => V.obj L.1)
        ⟨insert a.1 L.1, natCast_card_insert a.2 L.2⟩)
    fun _ => V.comp_eq_zero_of_ι_comp (fun _ _ ha h => natCast_card_insert ha h)
      (fun _ _ ha h => natCast_card_insert ha h) _ _ (fun L => biproduct.ι_desc _ L)
      fun L => biproduct.ι_desc _ L

end KhovanovB.SkewCube
