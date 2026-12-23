import Canon.Khovanov.SkewCube
import Canon.Lemmas.Khovanov.CubeSign
import Canon.Lemmas.Khovanov.SkewTwist
import Canon.Topology.Knot.Khovanov.Complex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Preadditive.SingleObj
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic

/-!
# Tests for skew-commutative cubes

Examples: the sign cube, with the ring `ℤ` as a category with one object at every vertex and the
sign `KhovanovB.cubeSign L a` on the edge from `L` to `La`, and its four edges on a square; the
sign twist of any commutative cube, a bijection between commutative and skew cubes on a linearly
ordered index set; the square with `1` on all four edges over the integers modulo `2`.  Over the
integers that square is not a skew cube.  A skew cube on a one-element index set is a morphism
from its object at the empty subset to its object at the whole set, and on the empty index set it
is an object.  The notion has the data and the law of `CategoryTheory.SkewCube`; through this the
orientation modules of the subsets and the cube of resolutions of a plane diagram, twisted by its
orientation signs, are skew cubes.
-/

namespace KhovanovB.SkewCube.Sanity

universe u v w

open CategoryTheory

variable {I : Type u} [DecidableEq I] {B : Type v} [Category.{w} B] [Preadditive B]

/-- The identifications of the objects of a category with one object are the unit of the
ring. -/
theorem eqToHom_singleObj {R : Type} [Ring R] {x y : SingleObj R} (h : x = y) :
    @Eq R (eqToHom h) 1 := by
  subst h; rfl

/-! ### Examples -/

/-- The sign cube on a linearly ordered index set: the one object of the ring `ℤ` at every
vertex, and the sign `cubeSign L a`, which is `-1` to the number of elements of `L` below `a`, on
the edge from `L` to `La`. -/
def signCube (I : Type u) [LinearOrder I] : SkewCube I (SingleObj ℤ) where
  obj _ := SingleObj.star ℤ
  map L a _ := cubeSign L a
  anticomm L a b ha hb hab hba := by
    have hne : a ≠ b := fun e => hab (e ▸ Finset.mem_insert_self _ _)
    rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul, SingleObj.comp_as_mul, eqToHom_singleObj]
    show cubeSign (insert a L) b * cubeSign L a + 1 * cubeSign (insert b L) a * cubeSign L b =
      (0 : ℤ)
    rw [one_mul, mul_comm, cubeSign_mul_insert L hne ha hb, mul_comm (cubeSign L b),
      neg_add_cancel]

/-- The four edges of the sign square: the edge from `{0}` to `{0, 1}` carries `-1`, the other
three carry `1`. -/
theorem signCube_map_fin_two :
    (signCube (Fin 2)).map ∅ 0 (by decide) = (1 : ℤ) ∧
      (signCube (Fin 2)).map ∅ 1 (by decide) = (1 : ℤ) ∧
      (signCube (Fin 2)).map {0} 1 (by decide) = (-1 : ℤ) ∧
      (signCube (Fin 2)).map {1} 0 (by decide) = (1 : ℤ) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- There is a skew square over the integers whose two-step composites are not zero: the faces
anticommute, they do not vanish. -/
theorem exists_skewCube_comp_ne_zero :
    ∃ V : SkewCube (Fin 2) (SingleObj ℤ),
      V.map ∅ 0 (by decide) ≫ V.map (insert 0 ∅) 1 (by decide) ≠ 0 :=
  ⟨signCube (Fin 2), by
    show cubeSign (insert 0 ∅) (1 : Fin 2) * cubeSign ∅ (0 : Fin 2) ≠ (0 : ℤ)
    decide⟩

/-- Over the integers modulo `2` the square with `1` on all four edges is a skew cube: there an
anticommuting square is a commuting square. -/
theorem exists_skewCube_map_eq_one_zmod_two :
    ∃ V : SkewCube (Fin 2) (SingleObj (ZMod 2)),
      ∀ (L : Finset (Fin 2)) (a : Fin 2) (ha : a ∉ L), @Eq (ZMod 2) (V.map L a ha) 1 :=
  ⟨⟨fun _ => SingleObj.star _, fun _ _ _ => (1 : ZMod 2), fun L a b _ _ _ _ => by
    rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul, SingleObj.comp_as_mul, eqToHom_singleObj]
    show (1 * 1 + 1 * 1 * 1 : ZMod 2) = 0
    decide⟩, fun _ _ _ => rfl⟩

/-- The sign twist of a commutative cube on a linearly ordered index set is a skew cube with the
same objects, whose structure maps are those of the commutative cube multiplied by the signs of
the edges; every skew cube is the sign twist of exactly one commutative cube. -/
theorem bijective_toSkew {I : Type u} [LinearOrder I] :
    Function.Bijective (CommutativeCube.toSkew : CommutativeCube I B → SkewCube I B) ∧
      ∀ V : CommutativeCube I B, V.toSkew.obj = V.obj ∧
        ∀ L a ha, V.toSkew.map L a ha = cubeSign L a • V.map L a ha :=
  ⟨CommutativeCube.equivSkew.bijective, fun _ => ⟨rfl, fun _ _ _ => rfl⟩⟩

/-- The skew cube on a one-element index set of a morphism `f : X ⟶ Y`: the object `X` at the
empty subset, the object `Y` at the whole set, and `f` as the structure map between them.  There
is no square face. -/
def ofHom {X Y : B} (f : X ⟶ Y) : SkewCube Unit B where
  obj L := if L = ∅ then X else Y
  map L a ha := eqToHom (if_pos (Finset.eq_empty_of_forall_notMem fun _ => ha)) ≫ f ≫
    eqToHom (if_neg (Finset.insert_ne_empty a L)).symm
  anticomm L a _ _ _ hab _ := absurd (Finset.mem_insert_self a L) hab

/-- The objects of the skew cube of a morphism `f : X ⟶ Y` are `X` at the empty subset and `Y`
at the whole set. -/
theorem ofHom_obj {X Y : B} (f : X ⟶ Y) :
    (ofHom f).obj ∅ = X ∧ (ofHom f).obj (insert () ∅) = Y :=
  ⟨(if_pos rfl : (if (∅ : Finset Unit) = ∅ then X else Y) = X),
    (if_neg (Finset.insert_ne_empty () ∅) : (if insert () (∅ : Finset Unit) = ∅ then X else Y) = Y)⟩

/-- A skew cube on a one-element index set is a morphism: every morphism `f : X ⟶ Y` is the
structure map of such a cube, from its object at the empty subset to its object at the whole
set. -/
theorem exists_skewCube_of_hom {X Y : B} (f : X ⟶ Y) :
    ∃ (V : SkewCube Unit B) (hX : V.obj ∅ = X) (hY : V.obj (insert () ∅) = Y),
      V.map ∅ () (Finset.notMem_empty _) = eqToHom hX ≫ f ≫ eqToHom hY.symm :=
  ⟨ofHom f, (ofHom_obj f).1, (ofHom_obj f).2, rfl⟩

/-- Different morphisms give different skew cubes on a one-element index set. -/
theorem ofHom_injective {X Y : B} : Function.Injective (ofHom : (X ⟶ Y) → SkewCube Unit B) := by
  intro f g h
  have h' := congrFun (congrFun (congrFun (eq_of_heq ((SkewCube.mk.injEq ..).mp h).2) ∅) ())
    (Finset.notMem_empty _)
  simpa only [Iso.cancel_iso_hom_left, Iso.cancel_iso_hom_right, eqToHom_comp_iff,
    comp_eqToHom_iff, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id] using h'

/-- The structure map runs from the smaller subset to the larger one.  Over the abelian groups
there are two different skew cubes on a one-element index set with the same objects, the
integers at the empty subset and the integers modulo `2` at the whole set: the structure map is
the reduction modulo `2` or zero.  In the other direction there would be only one, since every
homomorphism from the integers modulo `2` to the integers is zero. -/
theorem exists_skewCube_ne_of_obj_eq :
    ∃ V W : SkewCube Unit (ModuleCat ℤ), V.obj = W.obj ∧ V.obj ∅ = ModuleCat.of ℤ ℤ ∧
      V.obj (insert () ∅) = ModuleCat.of ℤ (ZMod 2) ∧ V ≠ W := by
  refine ⟨ofHom (ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap :
    ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod 2)), ofHom 0, rfl, (ofHom_obj _).1, (ofHom_obj _).2,
    fun h => ?_⟩
  have h1 := congrArg (fun g => g.hom (1 : ℤ)) (ofHom_injective h)
  exact absurd h1 (by decide)

/-- A skew cube on the empty index set is an object: two such cubes with the same object at the
empty subset are equal. -/
theorem eq_of_isEmpty [IsEmpty I] (V W : SkewCube I B) (h : V.obj ∅ = W.obj ∅) : V = W := by
  obtain ⟨objV, mapV, _⟩ := V
  obtain ⟨objW, mapW, _⟩ := W
  obtain rfl : objV = objW := funext fun L => by
    rw [Finset.eq_empty_of_isEmpty L]; exact h
  congr
  funext L a
  exact isEmptyElim a

/-! ### What is not a skew cube, and what the law gives -/

/-- Over the integers the square with `1` on all four edges is not a skew cube: its two
composites add up to `2`. -/
theorem not_exists_skewCube_map_eq_one :
    ¬ ∃ V : SkewCube (Fin 2) (SingleObj ℤ),
      ∀ (L : Finset (Fin 2)) (a : Fin 2) (ha : a ∉ L), @Eq ℤ (V.map L a ha) 1 := by
  rintro ⟨V, hV⟩
  have h := V.anticomm ∅ 0 1 (by decide) (by decide) (by decide) (by decide)
  rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul, SingleObj.comp_as_mul, hV, hV, hV, hV,
    eqToHom_singleObj] at h
  have h' : (1 * 1 + 1 * 1 * 1 : ℤ) = 0 := h
  exact absurd h' (by decide)

/-- A square face of a skew cube that also commutes has a composite killed by `2`. -/
theorem two_nsmul_comp_eq_zero_of_comm (V : SkewCube I B) (L : Finset I) (a b : I) (ha : a ∉ L)
    (hb : b ∉ L) (hab : b ∉ insert a L) (hba : a ∉ insert b L)
    (h : V.map L a ha ≫ V.map (insert a L) b hab = V.map L b hb ≫ V.map (insert b L) a hba ≫
      eqToHom (congrArg V.obj (Finset.insert_comm a b L))) :
    2 • (V.map L a ha ≫ V.map (insert a L) b hab) = 0 := by
  have h' := V.anticomm L a b ha hb hab hba
  rw [← h] at h'
  rw [two_nsmul]
  exact h'

/-! ### The older form of the notion -/

/-- A skew cube has the data and the law of `CategoryTheory.SkewCube`. -/
def equivSkewCube : SkewCube I B ≃ CategoryTheory.SkewCube I B where
  toFun V := ⟨V.obj, V.map, V.anticomm⟩
  invFun W := ⟨W.obj, W.map, W.anticomm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The correspondence with `CategoryTheory.SkewCube` keeps the objects and the structure
maps. -/
theorem equivSkewCube_apply (V : SkewCube I B) :
    (equivSkewCube V).obj = V.obj ∧ ∀ L a ha, (equivSkewCube V).map L a ha = V.map L a ha :=
  ⟨rfl, fun _ _ _ => rfl⟩

/-- The cube of a link diagram.  For a cube of resolutions `Q` of a plane diagram `D`, the
modules of the resolutions of `D`, with their gradings forgotten, and the maps of `Q` along the
edges, each multiplied by the orientation sign `Khovanov.PlaneDiagram.crossingOrderSign` of its
edge, are the objects and the structure maps of a skew cube on the set of crossings of `D`. -/
theorem exists_skewCube_of_cubeOfResolutions {D : Khovanov.PlaneDiagram}
    (Q : D.CubeOfResolutions) :
    ∃ V : SkewCube D.crossingFinset (ModuleCat.{0} Khovanov.GroundRing),
      ∀ (L : Finset D.crossingFinset) (a : D.crossingFinset) (ha : a ∉ L),
        ∃ (h : V.obj L = Khovanov.GradedModule.toModuleCat.obj (Q.toCommCube.obj L))
          (h' : V.obj (insert a L) =
            Khovanov.GradedModule.toModuleCat.obj (Q.toCommCube.obj (insert a L))),
          V.map L a ha = eqToHom h ≫ (D.crossingOrderSign L a •
            Khovanov.GradedModule.toModuleCat.map (Q.toCommCube.structureMap L a)) ≫
              eqToHom h'.symm :=
  ⟨equivSkewCube.symm Q.signedCube, fun _ _ _ =>
    ⟨rfl, rfl, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩⟩

end KhovanovB.SkewCube.Sanity
