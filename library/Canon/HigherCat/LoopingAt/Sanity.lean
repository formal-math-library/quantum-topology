import Canon.HigherCat.LoopingAt
import Canon.HigherCat.ArrowSpace.Sanity
import Canon.HigherCat.Looping.Sanity

/-!
# Tests for the looping at an object

* The looping at `x` is the space of arrows from `x` to `x`, it is the first step of the iterated
  looping, and each of its levels is the homotopy fibre product `{x} ×ʰ X_{1, k} ×ʰ {x}` over
  `X_{0, k}`, the space of arrows of the simplicial space `X_{•, k}` from `x` to `x`.
* The looping of the nerve of a category at an object has the endomorphisms of the object as
  objects: two for the group `ℤˣ`, one at each of the objects `0` and `1` of the order `0 < 1`,
  whose nerve has three arrows. In a disjoint union the looping depends on the base object.
* With discrete levels, every level of the looping is the set of the arrows whose source and
  target are the degenerate images of the base object.
* The looping of the (n+1)-fold delooping of a commutative monoid is its n-fold delooping.
* The looping of a Kan complex, as a constant diagram, is its space of loops; on a discrete set
  it is a point.
* The first direction is the one that is looped.
* The looping of an (n+1)-fold Segal space is an n-fold Segal space, and complete if the space
  is; it depends only on the path component of the base object.
-/

namespace HigherCat

namespace LoopingAtSanity

universe v u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

/-! ### The looping is the space of endomorphisms -/

section Link

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj)

/-- The looping of `X` at `x` is the space of arrows `Hom_X(x, x)`. -/
theorem looping_eq_homSpace : X.looping x = X.homSpace x x :=
  rfl

/-- The looping is the one-fold iterated looping. -/
theorem looping_eq_iteratedLooping_one : X.looping x = iteratedLooping 1 X x :=
  rfl

/-- The `(k + 1)`-fold iterated looping is the `k`-fold iterated looping of the looping, at the
identity arrow of the base object. -/
theorem iteratedLooping_succ_eq_iteratedLooping_looping (k : ℕ) {n : ℕ}
    (X : NUpleSimplicialSpace.{u} (n + (k + 1))) (x : X.Obj) :
    iteratedLooping (k + 1) X x = iteratedLooping k (X.looping x) (X.idHom x) :=
  rfl

/-- The level `k` of the looping at `x` is the homotopy fibre product
`{x} ×ʰ X_{1, k} ×ʰ {x}` over `X_{0, k}`: the space of arrows of the simplicial space
`X_{•, k}` from the degenerate image of `x` in `X_{0, k}` to itself. -/
theorem looping_obj_eq_mapSpace (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (X.looping x).obj k =
      mapSpace (X.curry.flip.obj k)
        ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) x)
        ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) x) :=
  homSpace_obj_eq_mapSpace X x x k

end Link

/-! ### The looping of the nerve of a category -/

section Nerve

variable {C : Type u} [Category.{v} C]

/-- The objects of the looping of the nerve of a category at an object `x` are the endomorphisms
of `x`. -/
noncomputable def loopingNerveEquiv (x : C) :
    ((discreteSpace.obj (nerve C)).looping (n := 0) (nerveEquiv.symm x)).Obj ≃ (x ⟶ x) :=
  LoopingSanity.loopingNerveEquiv x

/-- The identity arrow of `x`, an object of the looping at `x`, is the identity of `x`. -/
theorem loopingNerveEquiv_idHom (x : C) :
    loopingNerveEquiv x ((discreteSpace.obj (nerve C)).idHom (n := 0) (nerveEquiv.symm x)) =
      𝟙 x :=
  LoopingSanity.loopingNerveEquiv_iteratedIdHom x

/-- The looping of the nerve of the group `ℤˣ`, a category with one object, has exactly two
objects. -/
theorem card_obj_looping_nerve_units :
    Nat.card ((discreteSpace.obj (nerve (SingleObj ℤˣ))).looping (n := 0)
      (nerveEquiv.symm (SingleObj.star ℤˣ))).Obj = 2 :=
  LoopingSanity.card_obj_looping_nerve_units

/-- In the nerve of the order `0 < 1` the looping at `0` has exactly one object, although the
nerve has three arrows: the arrow from `0` to `1` and the identity of `1` are not arrows from
`0` to `0`. -/
theorem card_obj_looping_nerve_fin_two :
    Nat.card ((discreteSpace.obj (nerve (Fin 2))).looping (n := 0) (nerveEquiv.symm 0)).Obj =
      1 :=
  LoopingSanity.card_obj_looping_nerve_fin_two

/-- In the nerve of the order `0 < 1` the looping at `1` has exactly one object as well: the
arrow from `0` to `1` has target `1`, but its source is not `1`. -/
theorem card_obj_looping_nerve_fin_two_one :
    Nat.card ((discreteSpace.obj (nerve (Fin 2))).looping (n := 0) (nerveEquiv.symm 1)).Obj =
      1 :=
  (LoopingSanity.card_obj_looping_nerve (1 : Fin 2)).trans
    (Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨𝟙 1⟩⟩)

/-- The base object matters: in the disjoint union of the group `ℤˣ` and a point, the looping at
the object of the group has two objects. -/
theorem card_obj_looping_nerve_sum_inl :
    Nat.card ((discreteSpace.obj (nerve (SingleObj ℤˣ ⊕ Discrete PUnit.{1}))).looping (n := 0)
      (nerveEquiv.symm (Sum.inl (SingleObj.star ℤˣ)))).Obj = 2 :=
  LoopingSanity.card_obj_looping_nerve_sum_inl

/-- The base object matters: in the disjoint union of the group `ℤˣ` and a point, the looping at
the point has one object. -/
theorem card_obj_looping_nerve_sum_inr :
    Nat.card ((discreteSpace.obj (nerve (SingleObj ℤˣ ⊕ Discrete PUnit.{1}))).looping (n := 0)
      (nerveEquiv.symm (Sum.inr (Discrete.mk PUnit.unit)))).Obj = 1 :=
  LoopingSanity.card_obj_looping_nerve_sum_inr

end Nerve

/-! ### Discrete levels: arrows with source and target the base object -/

/-- Every level of the looping of an (n+1)-uple simplicial space with discrete levels is a
discrete space: the level `K` of the looping at `x` is the set of the elements of the level
`(1, K)` whose images under the source map and under the target map to the level `(0, K)` are
both the degenerate image of `x`. -/
theorem nonempty_looping_comp_discrete_obj_iso {n : ℕ}
    (S : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ Type u) (x : S.obj (op (zeroIndex (n + 1))))
    (K : Fin n → SimplexCategory) :
    Nonempty ((looping (S ⋙ discrete) x).obj (op K) ≅
      discrete.obj {e : S.obj (op ((consFunctor n).obj (⦋1⦌, K))) //
        S.map ((consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, 𝟙 K) :
            ((⦋0⦌, K) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, K))).op e =
          S.map (toZero ((consFunctor n).obj (⦋0⦌, K))).op x ∧
        S.map ((consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, 𝟙 K) :
            ((⦋0⦌, K) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, K))).op e =
          S.map (toZero ((consFunctor n).obj (⦋0⦌, K))).op x}) :=
  nonempty_homSpace_comp_discrete_obj_iso S x x K

/-- The looping of a simplicial set `N` with discrete levels, viewed as a 1-uple simplicial
space, is the discrete space on the set of edges of `N` from the base vertex to itself. -/
theorem nonempty_looping_discreteSpace_obj_iso (N : SSet.{u}) (x : N _⦋0⦌)
    (K : Fin 0 → SimplexCategory) :
    Nonempty (((discreteSpace.obj N).looping x).obj (op K) ≅ discrete.obj (N.Edge x x)) :=
  nonempty_homSpace_discreteSpace_obj_iso N x x K

/-! ### The looping of a delooping -/

section Bar

variable {n : ℕ} (A : Type u) [AddCommMonoid A]

/-- The looping of the (n+1)-fold bar construction of a commutative monoid `A`, its
(n+1)-fold delooping, is the n-fold bar construction, as n-uple simplicial spaces. -/
theorem nonempty_looping_bar_iso (x : (bar (n + 1) A).Obj) :
    Nonempty ((bar (n + 1) A).looping x ≅ bar n A) :=
  nonempty_homSpace_bar_iso A x x

/-- The looping of the double delooping of the cyclic group of order `3` is its delooping: the
level `(1)` of the looping has exactly three vertices. -/
theorem card_looping_bar_two_zmod_three (x : (bar 2 (ZMod 3)).Obj) :
    Nat.card ((((bar 2 (ZMod 3)).looping x).obj (op fun _ => ⦋1⦌)) _⦋0⦌) = 3 :=
  card_homSpace_bar_two_zmod_three x x

end Bar

/-! ### The looping of a space -/

/-- For a Kan complex `K`, viewed as the constant diagram in `n + 1` directions, the looping at
a vertex `x` is the space of loops of `K` at `x`, the homotopy fibre product of the point `x`
with itself: there is a map from the constant diagram on that space to the looping that is a
weak homotopy equivalence in every level. -/
theorem exists_isWeakEquivalence_loops_to_looping_const (n : ℕ) (K : SSet.{u})
    [SSet.KanComplex K] (x : K _⦋0⦌) :
    ∃ φ : NUpleSimplicialSpace.const n
          (hoPullback (SSet.const x : Δ[0] ⟶ K) (SSet.const x : Δ[0] ⟶ K)) ⟶
        (NUpleSimplicialSpace.const (n + 1) K).looping x,
      ∀ k : Fin n → SimplexCategory, IsWeakEquivalence (φ.app (op k)) :=
  (LoopingSanity.exists_isWeakEquivalence_loops_to_looping_const n K x).imp
    fun _ h k => (h k).1

/-- The looping of a set, regarded as a simplicial space that is constant with discrete levels,
has exactly one object: in a discrete space the only path from a point to itself is the constant
one. -/
theorem card_obj_looping_const_discrete (S : Type u) (x : S) :
    Nat.card ((NUpleSimplicialSpace.const (0 + 1) (discrete.obj S)).looping (n := 0) x).Obj =
      1 :=
  LoopingSanity.card_obj_looping_const_discrete S x

/-! ### The direction that is looped -/

/-- The looping goes in the first direction: for the group `ℤˣ` placed in the first of two
directions, every level of the looping has exactly two vertices. -/
theorem card_looping_extension_nerve_units (K : Fin 1 → SimplexCategory) :
    Nat.card ((((discreteSpace.obj (nerve (SingleObj ℤˣ))).extension.looping (n := 1)
      (nerveEquiv.symm (SingleObj.star ℤˣ))).obj (op K)) _⦋0⦌) = 2 :=
  LoopingSanity.card_looping_extension_nerve_units K

/-- The second direction is not looped: the group `ℤˣ` placed in the second of two directions
has a looping with one object. -/
theorem card_obj_looping_vertical_nerve_units :
    Nat.card ((vertical (nerve (SingleObj ℤˣ) ⋙ discrete)).looping (n := 1)
      (nerveEquiv.symm (SingleObj.star ℤˣ))).Obj = 1 :=
  LoopingSanity.card_obj_looping_vertical_nerve_units

/-! ### The looping of a fold Segal space -/

section Segal

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The looping of an (n+1)-fold Segal space at an object is an n-fold Segal space. -/
theorem isNFoldSegal_looping (hX : IsNFoldSegal X) (x : X.Obj) : IsNFoldSegal (X.looping x) :=
  isNFoldSegal_homSpace hX x x

/-- The looping of a complete (n+1)-fold Segal space at an object is a complete n-fold Segal
space. -/
theorem isCompleteNFoldSegal_looping (hX : IsCompleteNFoldSegal X) (x : X.Obj) :
    IsCompleteNFoldSegal (X.looping x) :=
  isCompleteNFoldSegal_homSpace hX x x

/-- The looping depends only on the path component of the base object: if the levels of `X`
are Kan complexes and two objects `x`, `y` lie in the same path component of the space of
objects, the loopings of `X` at `x` and at `y` are joined by a span of maps that are weak
homotopy equivalences in every level. -/
theorem exists_looping_span_of_π₀_mk_eq (kX : ∀ M, SSet.KanComplex (X.obj M)) {x y : X.Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    ∃ (B : NUpleSimplicialSpace.{u} n) (p : B ⟶ X.looping x) (q : B ⟶ X.looping y),
      (∀ K, IsWeakEquivalence (p.app K)) ∧ ∀ K, IsWeakEquivalence (q.app K) :=
  LoopingSanity.exists_iteratedLooping_span_of_π₀_mk_eq 1 X kX h

end Segal

end LoopingAtSanity

end HigherCat
