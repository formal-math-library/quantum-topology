import Canon.Bordism.Higher.BordGamma
import Canon.HigherCat.SymmMonoidalStructure

/-!
# The disjoint union structure on the bordism category

For a natural number `n` the `(∞, n)`-category of bordisms has points as objects, bordisms and
bordisms between bordisms as morphisms up to dimension `n`, and diffeomorphisms, isotopies and
so on above that. Disjoint union of manifolds makes it symmetric monoidal.

A symmetric monoidal structure is `HigherCat.SymmMonoidalStructure`, in Segal's form. The
bordism category comes as `HigherBord.BordGamma n n`: a `Γ`-object in complete `n`-fold Segal
spaces whose value at `⟨m⟩` completes, after a replacement of its levels, the space of
`m`-tuples of disjoint bordisms, and whose maps are induced by the unions over the fibres of maps
of pointed sets. The disjoint union structures are those symmetric monoidal structures whose
`Γ`-object is such a one.

## Main definitions

* `HigherBord.IsDisjointUnionStructure S`: the symmetric monoidal structure `S` is the structure
  of the bordism category given by disjoint union.
-/

open CategoryTheory

namespace HigherBord

open HigherCat

/-- `IsDisjointUnionStructure S` says that the symmetric monoidal structure `S` on the `n`-uple
simplicial space `C` is the **disjoint union structure of the bordism category `Bord_n`**: its
`Γ`-object is isomorphic to that of a bordism category `B` of `n`-dimensional bordisms cut along
`n` directions.

Through `B.incl` a pair of disjoint bordisms with the same intervals, at any multi-index and
over any simplex, so on objects, on morphisms of every level and on families of diffeomorphisms,
has as its product in `S` their union; the empty bordism is the unit and the symmetry exchanges
the members of a pair. As `S` identifies `C` with its value at `⟨1⟩`, the space `C` is then
itself a copy of `Bord_n`. Such structures are as unique as bordism categories are, up to a
zigzag of maps under the bordisms that are equivalences at every level. For `n ≥ 1` that one
exists is a theorem of Calaque and Scheimbauer (their Proposition 7.2).

See more: lurie-classification-tft-cobordism-hypothesis p.23
See more: lurie-classification-tft-cobordism-hypothesis p.23
Convention: Bord_n is BordGamma n n, any completion of a replacement of the spaces of embedded bordisms (Calaque–Scheimbauer's model), fixed up to equivalence only; the structure is therefore given as the predicate which says that a symmetric monoidal structure is that of disjoint union. -/
def IsDisjointUnionStructure {n : ℕ} {C : NUpleSimplicialSpace.{0} n}
    (S : SymmMonoidalStructure C) : Prop :=
  ∃ B : BordGamma n n, Nonempty (B.obj ≅ S.gamma)

end HigherBord
