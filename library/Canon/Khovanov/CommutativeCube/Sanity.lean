import Canon.Khovanov.CommutativeCube
import Canon.Lemmas.Khovanov.CubeFunctor
import Canon.Topology.Knot.Khovanov.Cube
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.OrderDual

/-!
# Tests for commutative cubes

Examples: the cube of a commuting family of endomorphisms of one object, with the numbers `2` and
`3` acting on the one object of the monoid `ℕ` as a numerical case; the cube of subsets, whose
object at `L` is `L` itself and whose structure maps are the inclusions; the cube of any functor on
the finite subsets.  A cube on a one-element index set is a morphism, a cube on the empty index
set is an object.  Two transpositions that do not commute are not the structure maps of a cube,
and no cube runs against the inclusions of subsets.  The commuting squares make a cube the same
thing as a functor from the finite subsets of the index set, the form
`CategoryTheory.CommCube I B` of the notion; its structure maps are those of
`CategoryTheory.CommCube.structureMap`.
-/

namespace KhovanovB.CommutativeCube.Sanity

universe u v w

open CategoryTheory

variable {I : Type u} [DecidableEq I] {B : Type v} [Category.{w} B]

/-! ### Examples -/

/-- The cube of a commuting family of endomorphisms of an object `X`: every vertex is `X`, and
the structure map in the direction `a` is `f a`, whatever the subset. -/
def endCube (X : B) (f : I → (X ⟶ X)) (hf : ∀ a b, f a ≫ f b = f b ≫ f a) :
    CommutativeCube I B where
  obj _ := X
  map _ a _ := f a
  comm L a b _ _ _ _ := by simp [hf a b]

/-- The square with the one object of the multiplicative monoid `ℕ` at its four vertices, the
number `2` on the two edges in the direction `0` and the number `3` on the two edges in the
direction `1`. -/
def natSquare : CommutativeCube (Fin 2) (SingleObj ℕ) :=
  endCube (SingleObj.star ℕ) (fun a => ((if a = 0 then 2 else 3 : ℕ) : SingleObj.star ℕ ⟶ _))
    fun _ _ => Nat.mul_comm _ _

/-- Around the numerical square both composites from the bottom to the top vertex are `6`. -/
theorem natSquare_comp :
    natSquare.map ∅ 0 (by decide) ≫ natSquare.map {0} 1 (by decide) = (6 : ℕ) ∧
      natSquare.map ∅ 1 (by decide) ≫ natSquare.map {1} 0 (by decide) = (6 : ℕ) :=
  ⟨rfl, rfl⟩

/-- The cube of subsets: there is a cube over the finite subsets of `I`, ordered by inclusion,
whose object at `L` is `L`; its structure maps are then the inclusions of `L` into `La`. -/
theorem exists_cube_obj_eq :
    ∃ V : CommutativeCube (Fin 1) (Finset (Fin 1)), ∀ L, V.obj L = L :=
  ⟨ofFunctor (𝟭 _), fun _ => rfl⟩

/-- A cube on a one-element index set is a morphism: every morphism `f : X ⟶ Y` is the structure
map of such a cube, from its object at the empty subset to its object at the whole set. -/
theorem exists_cube_of_hom {X Y : B} (f : X ⟶ Y) :
    ∃ (V : CommutativeCube Unit B) (hX : V.obj ∅ = X) (hY : V.obj (insert () ∅) = Y),
      V.map ∅ () (Finset.notMem_empty _) = eqToHom hX ≫ f ≫ eqToHom hY.symm := by
  have key : ∀ L : Finset Unit, () ∉ L → L = ∅ := fun L h =>
    Finset.eq_empty_of_forall_notMem fun x => h
  refine ⟨⟨fun L => if L = ∅ then X else Y, fun L a ha =>
    eqToHom (if_pos (key L ha)) ≫ f ≫ eqToHom (if_neg (Finset.insert_ne_empty a L)).symm,
    fun L a b _ _ hab _ => absurd (Finset.mem_insert_self a L) hab⟩,
    (if_pos rfl : (if (∅ : Finset Unit) = ∅ then X else Y) = X),
    (if_neg (Finset.insert_ne_empty () ∅) : (if insert () (∅ : Finset Unit) = ∅ then X else Y) = Y),
    rfl⟩

/-- A cube on the empty index set is an object: two such cubes with the same object at the empty
subset are equal. -/
theorem eq_of_isEmpty [IsEmpty I] (V W : CommutativeCube I B) (h : V.obj ∅ = W.obj ∅) :
    V = W := by
  obtain ⟨objV, mapV, _⟩ := V
  obtain ⟨objW, mapW, _⟩ := W
  obtain rfl : objV = objW := funext fun L => by
    rw [Finset.eq_empty_of_isEmpty L]; exact h
  congr
  funext L a
  exact isEmptyElim a

/-! ### What is not a cube -/

/-- The identifications of the objects of a category with one object are the unit of the
monoid. -/
theorem eqToHom_singleObj {M : Type} [Monoid M] {x y : SingleObj M} (h : x = y) :
    @Eq M (eqToHom h) 1 := by
  subst h; rfl

/-- Two transpositions that do not commute are not the structure maps of a square: no cube over
the symmetric group on three letters, seen as a category with one object, has the transposition
`(0 1)` on its edges in the direction `0` and `(1 2)` on its edges in the direction `1`. -/
theorem not_exists_cube_swap :
    ¬ ∃ V : CommutativeCube (Fin 2) (SingleObj (Equiv.Perm (Fin 3))),
      ∀ (L : Finset (Fin 2)) (a : Fin 2) (ha : a ∉ L), @Eq (Equiv.Perm (Fin 3)) (V.map L a ha)
        (if a = 0 then Equiv.swap 0 1 else Equiv.swap 1 2) := by
  rintro ⟨V, hV⟩
  have h := V.comm ∅ 0 1 (by decide) (by decide) (by decide) (by decide)
  rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul, SingleObj.comp_as_mul, hV, hV, hV, hV,
    eqToHom_singleObj] at h
  have h' : @Eq (Equiv.Perm (Fin 3))
      ((if (1 : Fin 2) = 0 then Equiv.swap 0 1 else Equiv.swap 1 2) *
        (if (0 : Fin 2) = 0 then Equiv.swap 0 1 else Equiv.swap 1 2))
      (1 * (if (0 : Fin 2) = 0 then Equiv.swap 0 1 else Equiv.swap 1 2) *
        (if (1 : Fin 2) = 0 then Equiv.swap 0 1 else Equiv.swap 1 2)) := h
  exact absurd h' (by decide)

/-- No cube runs against the inclusions: over the finite subsets ordered by reverse inclusion
there is no cube whose object at `L` is `L`, since it would have a structure map from `∅` to
`{0}`, that is an inclusion of `{0}` into `∅`. -/
theorem not_exists_cube_obj_eq_toDual :
    ¬ ∃ V : CommutativeCube (Fin 1) (Finset (Fin 1))ᵒᵈ, ∀ L, V.obj L = OrderDual.toDual L := by
  rintro ⟨V, h⟩
  have m := eqToHom (h ∅).symm ≫ V.map ∅ 0 (Finset.notMem_empty _) ≫ eqToHom (h _)
  have hle : (insert 0 ∅ : Finset (Fin 1)) ≤ ∅ := OrderDual.toDual_le_toDual.1 (leOfHom m)
  exact Finset.notMem_empty 0 (hle (Finset.mem_insert_self 0 ∅))

/-! ### Cubes are functors on the subsets -/

/-- A functor from the finite subsets of `I`, which is a cube in the sense of
`CategoryTheory.CommCube`, gives a cube with the same objects whose structure maps are those of
`CategoryTheory.CommCube.structureMap`. -/
theorem ofFunctor_map_eq_structureMap (W : CategoryTheory.CommCube I B) (L : Finset I) (a : I)
    (ha : a ∉ L) : (ofFunctor W).obj = W.obj ∧ (ofFunctor W).map L a ha = W.structureMap L a :=
  ⟨rfl, rfl⟩

/-- Every cube is the cube of exactly one functor: passing from functors on the finite subsets
to cubes is a bijection. -/
theorem bijective_ofFunctor :
    Function.Bijective (ofFunctor : CategoryTheory.CommCube I B → CommutativeCube I B) :=
  (equivFunctor (I := I) (B := B)).symm.bijective

/-- The functor of a cube has the objects of the cube, and its structure maps in the sense of
`CategoryTheory.CommCube.structureMap` are the structure maps of the cube. -/
theorem toFunctor_structureMap (V : CommutativeCube I B) (L : Finset I) (a : I) (ha : a ∉ L) :
    V.toFunctor.obj = V.obj ∧
      CategoryTheory.CommCube.structureMap V.toFunctor L a = V.map L a ha :=
  ⟨rfl, V.toFunctor_map_homOfLE L a ha⟩

/-- The composite of structure maps along a chain of subsets depends only on its two ends: it is
the value of the functor of the cube on the inclusion, whatever the order in which the elements
are added. -/
theorem chain_eq_toFunctor_map (V : CommutativeCube I B) (l : List I) (L L' : Finset I)
    (hn : l.Nodup) (hL : ∀ a ∈ l, a ∉ L) (h : L ∪ l.toFinset = L') :
    V.chain l L L' hn hL h = V.toFunctor.map (homOfLE (h ▸ Finset.subset_union_left)) :=
  V.chain_perm ((List.perm_ext_iff_of_nodup hn (Finset.nodup_toList _)).2 fun a => by
    subst h
    simp only [Finset.mem_toList, Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
    exact ⟨fun ha => ⟨Or.inr ha, hL a ha⟩, fun ha => ha.1.resolve_left ha.2⟩) L L' hn _ hL _ h _

/-- Around a square the composite does not depend on the side: adding `a` then `b` and adding `b`
then `a` give the same map into the object at `L ∪ {a, b}`. -/
theorem chain_pair (V : CommutativeCube I B) (L L' : Finset I) (a b : I)
    (hn : [a, b].Nodup) (hn' : [b, a].Nodup) (hL : ∀ c ∈ [a, b], c ∉ L)
    (hL' : ∀ c ∈ [b, a], c ∉ L) (h : L ∪ [a, b].toFinset = L') (h' : L ∪ [b, a].toFinset = L') :
    V.chain [a, b] L L' hn hL h = V.chain [b, a] L L' hn' hL' h' :=
  V.chain_perm (List.Perm.swap b a []) L L' hn hn' hL hL' h h'

omit [DecidableEq I] in
/-- A cube on a set with `n` elements has `2 ^ n` vertices: the finite subsets of a finite type
are all its subsets. -/
theorem card_vertices [Fintype I] :
    Fintype.card (Finset I) = 2 ^ Fintype.card I ∧
      Function.Bijective ((↑) : Finset I → Set I) :=
  ⟨Fintype.card_finset, Finset.coe_injective,
    fun S => ⟨Set.Finite.toFinset (Set.toFinite S), Set.Finite.coe_toFinset _⟩⟩

end KhovanovB.CommutativeCube.Sanity
