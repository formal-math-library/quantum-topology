import Canon.Bordism.Higher.Structured
import Canon.HigherCat.Duals
import Canon.HigherCat.DwyerKan

/-!
# The `(∞, n)`-category of structured bordisms

Fix a type of structure: a space `X` with a real vector bundle `E`. A bordism with an
`(X, E)`-structure is an embedded bordism with a continuous map to `X` and an isomorphism from
its tangent bundle along the fibres onto the pullback of `E`. The `d`-uple simplicial spaces of
such bordisms embedded in `ℝ^∞ × ℝ^d`, and the `Γ`-object of tuples of pairwise disjoint ones,
are those of `Canon.Bordism.Higher.Structured`. Calaque and Scheimbauer obtain the
`(∞, n)`-category `Bord_n^{(X, E)}` from them in the way the `(∞, n)`-category of bordisms
arises from the spaces of embedded bordisms: by completion, the `Γ`-object supplying the
symmetric monoidal structure.

The object completed has to be a fold Segal space, so its levels have to be Kan complexes. A
level of the spaces of structured bordisms consists of smooth families and, with two intervals
in some direction, it is not a Kan complex. Hence the `Γ`-object is first replaced by one that
it maps to by a weak homotopy equivalence at every level, and the replacement is completed at
every `⟨m⟩`. Neither the replacement nor the completion is unique, so the structured bordism
category is a structure: a `Γ`-object with a map from the `Γ`-object of structured bordisms
that factors as such a replacement followed by completion maps.

The source describes the symmetric monoidal structure in a second form, as a tower: a sequence of
higher categories with one object, each of them the endomorphisms of that object in the next. Its
terms are the deloopings of the `Γ`-object.

## Main definitions

* `HigherBord.BordStrGamma F E n d`: the `(∞, d)`-category of `n`-dimensional bordisms with an
  `(X, E)`-structure, with the `Γ`-object that carries its symmetric monoidal structure.
* `HigherBord.BordStrGamma.layer B k`: the term number `k` of the tower.
-/

open CategoryTheory HigherCat Bundle

namespace HigherBord

/-- The `(∞, n)`-category `Bord_n^{(X, E)}` of bordisms with an `(X, E)`-structure, together
with its symmetric monoidal structure in the form of a `Γ`-object, for a real vector bundle `E`
with model fibre `F` over a topological space `X`; the number `d` of directions along which the
bordisms are cut is a parameter, and the source's case is `d = n`. A term has a functor `obj`
from Segal's category `Γ` to `d`-uple simplicial spaces and a map `incl` to it from the
`Γ`-object of tuples of pairwise disjoint `n`-dimensional structured bordisms embedded in
`ℝ^∞ × ℝ^d`. The map `incl` is required to factor through some `Γ`-object `P` as a map `j`
followed by a map `c`, where `j` is a weak homotopy equivalence at every level of every `⟨m⟩`
and `c` is, at every `⟨m⟩`, a completion map: the value of `P` is a `d`-fold Segal space, the
value of `obj` is a complete `d`-fold Segal space, and `c` is a Dwyer–Kan equivalence between
them. The structured bordism category itself is the value of `obj` at `⟨1⟩`, the completion of
the space of structured bordisms; the other values and the maps between them carry the
disjoint union. That the Segal maps of `obj` are equivalences, which is what makes a `Γ`-object
a symmetric monoidal structure, is not a field: the source asserts it of the structured
bordisms, and it is a statement about every term.

See more: calaque-scheimbauer-infinity-n-cobordisms p.70
See more: calaque-scheimbauer-infinity-n-cobordisms p.69
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
See more: calaque-scheimbauer-infinity-n-cobordisms p.69
Convention: d is arbitrary (source: d = n) and the rank of E is free (for rank ≠ n only empty bordisms occur); a completion is fixed only up to equivalence, so a term is any value-by-value completion of any levelwise weakly equivalent replacement, with its map; only the Γ-object is given, not the tower, which `BordStrGamma.layer` derives from it. -/
structure BordStrGamma {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    [VectorBundle ℝ F E] (n d : ℕ) where
  /-- The `Γ`-object; its value at `⟨1⟩` is the structured bordism category. -/
  obj : SegalGamma ⥤ NUpleSimplicialSpace.{0} d
  /-- The map from the `Γ`-object of structured bordisms. -/
  incl : PBordStrGamma F E n d ⟶ obj
  /-- The map is a levelwise weak homotopy equivalence followed by a completion map at every
  `⟨m⟩`. -/
  isCompletion : ∃ (P : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (j : PBordStrGamma F E n d ⟶ P)
    (c : P ⟶ obj), j ≫ c = incl ∧ (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧
      ∀ m, IsCompletion (c.app m)

/-- The **tower** of the structured bordism category: its term number `k` is the `k`-fold
delooping of the category by disjoint union. At `(l_k, …, l_1, k_1, …, k_d)` it is the level
`(k_1, …, k_d)` of the value of the `Γ`-object at `⟨l_1 ⋯ l_k⟩`: a product of `l_1 ⋯ l_k`
structured bordisms, up to equivalence. The term number `0` is the structured bordism category
itself.

See more: calaque-scheimbauer-infinity-n-cobordisms p.70
See more: calaque-scheimbauer-infinity-n-cobordisms p.54
Convention: the layers are extracted from the Γ-object, as in Section 7.3 of the source; Section 7.2 builds them from bordisms cut in k new directions, and Proposition 7.9 compares the two. -/
def BordStrGamma.layer {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    [VectorBundle ℝ F E] {n d : ℕ} (B : BordStrGamma F E n d) (k : ℕ) :
    NUpleSimplicialSpace.{0} (d + k) :=
  (iteratedDelooping k B.obj).obj (1 : ℕ)

end HigherBord
