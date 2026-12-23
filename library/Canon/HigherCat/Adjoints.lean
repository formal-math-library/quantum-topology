import Canon.HigherCat.HoArrow
import Canon.HigherCat.NUple

/-!
# Adjoint morphisms in n-uple simplicial spaces

In a 2-category a 1-morphism `l` is left adjoint to `r` when there are a unit `id ⇒ r ∘ l` and a
counit `l ∘ r ⇒ id` satisfying the two triangle identities. For an `(∞, n)`-category the same is
asked in its homotopy 2-category, and then for morphisms of every dimension.

Here the homotopy 2-category is read off from a bisimplicial space `Y`: the first direction
composes 1-morphisms, the 2-morphisms are the arrows of the homotopy category of the simplicial
space `Y_{1,•}`, and the arrows of the homotopy category of `Y_{2,•}` compose 2-morphisms
horizontally. The composites of 1-morphisms that an adjunction needs, and their associativity,
are supplied by one 4-simplex of the first direction.

## Main definitions

* `HigherCat.AdmitsAdjoints j X`: adjoints for the `j`-morphisms of an n-uple simplicial space.
  Its auxiliary notion `HigherCat.AdmitsAdjoints.IsAdjointPair Y l r` says that the 1-morphism
  `l` of a bisimplicial space is left adjoint to `r`, once the ends of `l` and `r` are identified
  along some paths of objects: there are a unit and a counit that satisfy the triangle identities
  (`HigherCat.AdmitsAdjoints.IsAdjunctionCell`).
* `HigherCat.HasAdjoints X`: adjoints for morphisms of all dimensions below `n`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

section Adjunction

variable (Y : SimplicialObject (SimplicialObject SSet.{u}))

/-- Horizontal composition of 2-morphisms of a bisimplicial space `Y`, as a relation.

The first direction of `Y` composes 1-morphisms: a point of `Y_{1,0}` is a 1-morphism and a point
of `Y_{2,0}`, a triangle, is a composable pair `d₂`, `d₀` with a chosen composite `d₁`. The
2-morphisms are the arrows of the homotopy category of the simplicial space `Y_{1,•}`. An arrow
`W` of the homotopy category of `Y_{2,•}` from a triangle `s` to a triangle `t` composes its
faces horizontally: `d₂ W` and `d₀ W` are 2-morphisms between the two 1-morphisms of `s` and
those of `t`, and `d₁ W` is a horizontal composite of the two, between the composites chosen by
`s` and by `t`. So `γ` is a horizontal composite of `α` and `β`, `α` on the 1-morphisms that come
first, when some `W` from `s` to `t` has the faces `d₂ W = α`, `d₀ W = β` and `d₁ W = γ`.

This is a relation and not an operation: `α` and `β` can have several horizontal composites. Here a
2-morphism may move the objects at its ends along paths, and it is only known up to such motions,
while `W` also says how `α` and `β` are glued at the object where they meet. Another gluing differs
by a loop of loops in the space of objects, in a complete 2-fold Segal space a 2-automorphism `ζ` of
the identity of that object, and its composite is `γ` with `ζ` inserted between the two 1-morphisms.
In the homotopy 2-category, where 2-morphisms fix their ends, horizontal composition is an
operation (`NUpleSimplicialSpace.horizontalComp`). The horizontal composites of the classes of two
of its 2-morphisms are exactly the classes of their composites there with such a `ζ` inserted, and
`ζ = 𝟙` gives the composite itself
(`CobordismLurie.HomotopyBicategory.isHorizontalComposite_iff_exists_whisker`).

In `AdmitsAdjoints` the relation only serves to say which morphisms have adjoints, and this does not
depend on the gluing: in a complete n-fold Segal space they are, in each dimension below `n`, those
with adjoints in a homotopy 2-category
(`HigherCat.homotopyBicategory_adjoints_iff_isAdjointPair_cells`). The same holds in k-monoidal
spaces and bar constructions, from the direction in which they are complete, and for the morphisms
of the highest dimension (`HigherCat.admitsAdjoints_iff_hasFixedEndAdjoints`). -/
def AdmitsAdjoints.IsHorizontalComposite (s t : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌)
    (α β γ : HoArrow (Y _⦋1⦌)) : Prop :=
  ∃ W : HoArrow (Y _⦋2⦌), W.src = s ∧ W.tgt = t ∧
    W.map (Y.δ 2) = α ∧ W.map (Y.δ 0) = β ∧ W.map (Y.δ 1) = γ

/-- An adjunction in a bisimplicial space `Y`, presented by a 4-simplex `ω` of the first
direction: a unit `η`, a counit `ε` and the two triangle identities.

Write `ω_{ab}` for the edges of `ω` and `ω_{abc}` for its triangles, so that every `ω_{aa}` is an
identity 1-morphism. Put `l = ω_{12}` and `r = ω_{23}`, with composite `r ∘ l = ω_{13}`. The
triangle identities compose the chains `l, r, l` and `r, l, r`; a simplex with prescribed edges
exists in a Segal space only up to invertible 2-morphisms, so the edges `ω_{34}` and `ω_{01}`
serve as second copies `l'` of `l` and `r'` of `r`. The condition asks for:

* arrows `T` and `T'` of the homotopy category of `Y_{2,•}`, inverse to each other, `T` from
  `ω_{012}` to `ω_{234}`: they identify the pair of copies `r'`, `l` with the pair `r`, `l'`;
* a unit `η` from the identity `ω_{11}` to `r ∘ l = ω_{13}` and a counit `ε` from
  `l ∘ r' = ω_{02}` to the identity `ω_{22}`, both 2-morphisms;
* their copies `η'`, from the identity `ω_{33}` to `ω_{13}`, and `ε'`, from `l' ∘ r = ω_{24}`
  to `ω_{22}`: the composites of `η` and of `ε` with the 2-morphisms that `T'` induces;
* whiskerings, which are horizontal composites with identity 2-morphisms, any of them where there
  are several (`AdmitsAdjoints.IsHorizontalComposite`): `ηr` of `η` with `r'`, from `r'` to
  `r ∘ l ∘ r'`; `rε` of `ε` with `r`, from `r ∘ l ∘ r'` to `r`; `lη` of `η'` with `l'`, from `l'`
  to `l' ∘ r ∘ l`; and `εl` of `ε'` with `l`, from `l' ∘ r ∘ l` to `l`;
* the triangle identities: `lη` followed by `εl`, preceded by the identification `d₀ T` of `l`
  with its copy, is the identity of `l`; and `ηr` followed by `rε`, followed by the
  identification `d₂ T'` of `r` with its copy, is the identity of `r'`.

The ends of the unit and of the counit are fixed up to an identification of objects, which `T`
makes: it moves the objects `ω_0`, `ω_1`, `ω_2` of the first triangle to `ω_2`, `ω_3`, `ω_4`, along
arrows of the homotopy category of `Y_{0,•}`, in a complete Segal space along paths of objects.
The whiskerings force `η` to keep its source `ω_1` and to move its target from `ω_1` to `ω_3` as
`T` does, and `ε` to keep its target `ω_2` and to move its source from `ω_0` to `ω_2` as `T` does.
So the right adjoint of `l` that `ω` presents is `r` with its target moved back from `ω_3` to `ω_1`
along `T`, and not `r` as it stands, even when `ω_3` and `ω_1` are the same object. For example, in
the classifying space of a group, where the 1-morphisms and the paths of objects are the elements
of the group, every 4-simplex satisfies the condition, whether or not `l` and `r` are inverse to
each other.

Which morphisms have adjoints depends neither on this nor on the choice of the whiskerings. Let `X`
be a complete n-fold Segal space, `0 < j < n`, and let `Y` be its bisimplicial space of
`j`-morphisms and `(j + 1)`-morphisms. The source and the target of a `j`-morphism are objects of an
iterated space of morphisms of `X`, for `j = 1` of `X` itself. The `j`-morphism has a left or a
right adjoint here exactly when it has one in the homotopy 2-category of that space, where all ends
are fixed and whiskering is an operation
(`HigherCat.homotopyBicategory_adjoints_iff_isAdjointPair_cells`). The 4-simplices that satisfy the
condition are, up to paths, the chains `g`, `f`, `g`, `f` of the adjunctions `f ⊣ g` of these
homotopy 2-categories (`HigherCat.isAdjunctionCell_cells_iff_exists_isChain`). In k-monoidal spaces
and bar constructions, from the direction in which they are complete, and for the morphisms of the
highest dimension, all morphisms have adjoints here exactly when they have adjoints with fixed ends
(`HigherCat.admitsAdjoints_iff_hasFixedEndAdjoints`). For adjunctions between two given objects see
`CobordismProgram.IsRightAdjointArrow`. -/
def AdmitsAdjoints.IsAdjunctionCell (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌) : Prop :=
  ∃ (T T' : HoArrow (Y _⦋2⦌)) (η ε η' ε' lη εl ηr rε : HoArrow (Y _⦋1⦌)),
    T.src = triangleOf Y ω 0 1 2 ∧ T.tgt = triangleOf Y ω 2 3 4 ∧
    HoArrow.IsComposite T T' (HoArrow.id T.src) ∧ HoArrow.IsComposite T' T (HoArrow.id T.tgt) ∧
    η.src = edgeOf Y ω 1 1 ∧ η.tgt = edgeOf Y ω 1 3 ∧
    ε.src = edgeOf Y ω 0 2 ∧ ε.tgt = edgeOf Y ω 2 2 ∧
    HoArrow.IsComposite (((T'.map (Y.δ 0)).map (Y.δ 1)).map (Y.σ 0)) η η' ∧
    HoArrow.IsComposite (T'.map (Y.δ 1)) ε ε' ∧
    AdmitsAdjoints.IsHorizontalComposite Y (triangleOf Y ω 0 1 1) (triangleOf Y ω 0 1 3)
      (HoArrow.id (edgeOf Y ω 0 1)) η ηr ∧
    AdmitsAdjoints.IsHorizontalComposite Y (triangleOf Y ω 0 2 3) (triangleOf Y ω 2 2 3)
      ε (HoArrow.id (edgeOf Y ω 2 3)) rε ∧
    AdmitsAdjoints.IsHorizontalComposite Y (triangleOf Y ω 3 3 4) (triangleOf Y ω 1 3 4)
      η' (HoArrow.id (edgeOf Y ω 3 4)) lη ∧
    AdmitsAdjoints.IsHorizontalComposite Y (triangleOf Y ω 1 2 4) (triangleOf Y ω 1 2 2)
      (HoArrow.id (edgeOf Y ω 1 2)) ε' εl ∧
    (∃ z : HoArrow (Y _⦋1⦌), HoArrow.IsComposite lη εl z ∧
      HoArrow.IsComposite (T.map (Y.δ 0)) z (HoArrow.id (edgeOf Y ω 1 2))) ∧
    ∃ z : HoArrow (Y _⦋1⦌), HoArrow.IsComposite ηr rε z ∧
      HoArrow.IsComposite z (T'.map (Y.δ 2)) (HoArrow.id (edgeOf Y ω 0 1))

/-- Two 1-morphisms `l` and `r` of a bisimplicial space `Y`, points of `Y_{1,0}`, form an adjoint
pair in the homotopy 2-category of `Y`, with `l` left adjoint to `r` and `r` right adjoint to `l`,
once the target of `l` is identified with the source of `r`, and the source of `l` with the target
of `r`, along some paths of objects: there is a 4-simplex presenting an adjunction
(`AdmitsAdjoints.IsAdjunctionCell`) whose edge from vertex `1` to vertex `2` is isomorphic to `l`
and whose edge from vertex `2` to vertex `3` is isomorphic to `r`, both by invertible 2-morphisms.
These may move the ends of `l` and of `r`, each on its own, and the paths are not part of the
condition, so it serves to say that a 1-morphism has an adjoint, not to tell its adjoints apart: in
the classifying space of a group any two elements form an adjoint pair, inverse to each other or
not. The unit of the adjunction goes from an identity to `l` followed by `r`. Among the
`j`-morphisms of a complete n-fold Segal space, `0 < j < n`, the adjoint pairs are those joined by
paths, one for `l` and one for `r`, to an adjunction of a homotopy 2-category
(`HigherCat.isAdjointPair_cells_iff_exists_adjunction`), and `AdmitsAdjoints` says that there are
adjoints with fixed ends (`HigherCat.admitsAdjoints_iff_hasFixedEndAdjoints`). -/
def AdmitsAdjoints.IsAdjointPair (l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) : Prop :=
  ∃ ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌, AdmitsAdjoints.IsAdjunctionCell Y ω ∧
    (∃ e : HoArrow (Y _⦋1⦌), e.IsIso ∧ e.src = l ∧ e.tgt = edgeOf Y ω 1 2) ∧
    ∃ e : HoArrow (Y _⦋1⦌), e.IsIso ∧ e.src = r ∧ e.tgt = edgeOf Y ω 2 3

end Adjunction

section NUple

variable {N : ℕ}

/-- The functor on indices sending a pair `(a, b)` of simplices to the multi-index
`(1, …, 1, a, b, 0, …, 0)` of length `N`, with `j - 1` entries `1` in front: the entry at
place `i`, counted from `0`, is `1` for `i + 1 < j`, is `a` for `i + 1 = j`, is `b` for `i = j`
and is `0` afterwards. -/
def cellIndexFunctor (j N : ℕ) :
    SimplexCategory × SimplexCategory ⥤ (Fin N → SimplexCategory) :=
  Functor.pi' fun i =>
    if (i : ℕ) + 1 < j then (Functor.const _).obj ⦋1⦌
    else if (i : ℕ) + 1 = j then CategoryTheory.Prod.fst _ _
    else if (i : ℕ) = j then CategoryTheory.Prod.snd _ _
    else (Functor.const _).obj ⦋0⦌

/-- The bisimplicial space of `j`-morphisms and `(j + 1)`-morphisms of an n-uple simplicial
space `X`: its level `(a, b)` is `X_{1, …, 1, a, b, 0, …, 0}` with `j - 1` entries `1`. Its first
direction composes `j`-morphisms and its second direction composes `(j + 1)`-morphisms. -/
def NUpleSimplicialSpace.cells (j : ℕ) (X : NUpleSimplicialSpace.{u} N) :
    SimplicialObject (SimplicialObject SSet.{u}) :=
  Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ (cellIndexFunctor j N).op ⋙ X)

/-- An n-uple simplicial space `X` admits adjoints for `j`-morphisms when every `j`-morphism of `X`,
a point of the level `X_{1, …, 1, 0, …, 0}` with `j` entries `1`, has both a left adjoint and a
right adjoint. The adjoints are taken in the bisimplicial space
`(a, b) ↦ X_{1, …, 1, a, b, 0, …, 0}` of `j`-morphisms and `(j + 1)`-morphisms: a unit and a counit
are `(j + 1)`-morphisms up to paths in their space, which in a complete n-fold Segal space are the
invertible `(j + 2)`-morphisms, and they satisfy the two triangle identities
(`AdmitsAdjoints.IsAdjointPair`). For `0 < j < N` and a complete n-fold Segal space this is the
definition of Lurie, by adjunctions in the homotopy 2-categories of the spaces of morphisms
(`HigherCat.admitsAdjoints_iff_adjoints_homotopyBicategory`, `HigherCat.admitsAdjoints_iff_rec`).
For `j = N` the `(N + 1)`-morphisms are the paths themselves. For `j = 0` and for `j > N` the
bisimplicial space is constant in its first direction and the condition holds for every `X`.

See more: lurie-classification-tft-cobordism-hypothesis p.41
See more: ayala-francis-cobordism-hypothesis p.16
Convention: default outside `0 < j ≤ N`: true for every `X` if `j = 0` or `j > N`; for `j = N` the `(N + 1)`-morphisms are paths; the form is that of Ayala and Francis (a unit, a counit, two triangle identities), not the recursion through categories of morphisms; stated for every n-uple simplicial space. -/
def AdmitsAdjoints (j : ℕ) (X : NUpleSimplicialSpace.{u} N) : Prop :=
  ∀ f : (((X.cells j) _⦋1⦌) _⦋0⦌) _⦋0⦌,
    (∃ l, AdmitsAdjoints.IsAdjointPair (X.cells j) l f) ∧
      ∃ r, AdmitsAdjoints.IsAdjointPair (X.cells j) f r

/-- An n-uple simplicial space `X` with `N` indices has adjoints when it admits adjoints for
`j`-morphisms for every `j` with `0 < j < N`. For `N ≤ 1` there is no such `j`, and every `X` has
adjoints. For a complete n-fold Segal space this is the definition of Lurie
(`HigherCat.hasAdjoints_iff_homotopyBicategory`).

See more: lurie-classification-tft-cobordism-hypothesis p.41
See more: ayala-francis-cobordism-hypothesis p.16
Convention: stated for every n-uple simplicial space; the source's `(∞, n)`-categories, `n ≥ 2`, are the complete n-fold Segal spaces; for `N ≤ 1` no `j` is in range and the condition holds. -/
def HasAdjoints (X : NUpleSimplicialSpace.{u} N) : Prop :=
  ∀ j : ℕ, 0 < j → j < N → AdmitsAdjoints j X

end NUple

end HigherCat
