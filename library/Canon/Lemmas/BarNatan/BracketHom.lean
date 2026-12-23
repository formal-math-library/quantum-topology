/-
The chain map between the Khovanov brackets of two oriented tangle diagrams that has given
matrix entries between their smoothings.
-/
import Canon.BarNatan.Bracket
import Canon.Lemmas.BarNatan.BracketCube
import Canon.Lemmas.BarNatan.BracketInvariance
import Canon.Lemmas.BarNatan.CubeHom
import Canon.Lemmas.BarNatan.Cob3Relations
import Canon.Lemmas.BarNatan.CubeReorder
import Canon.Lemmas.BarNatan.BracketOperation
import Mathlib.CategoryTheory.Quotient.Preadditive

/-!
# Chain maps between brackets, by their entries

A chain map between the Khovanov brackets of two oriented tangle diagrams with the same ends
is recorded by its matrix entries: a morphism of `Cob3l` from every smoothing of the first
diagram to every smoothing of the second one.

## Main definitions

* `BarNatan.KomH.instPreadditive`: homotopy classes of chain maps of formal complexes are added
  through representatives.
* `BarNatan.LocalEquiv.grade`: the degree shift of a smoothing of an oriented tangle diagram.
* `BarNatan.IsChainMap`: the entries commute with the differentials of the two brackets.
* `BarNatan.bracketMap`: the chain map between the two brackets, regarded within `Kob`, with
  given entries that commute with the differentials.
* `BarNatan.bracketHom`: the same chain map as a function of arbitrary entries, zero when they
  do not commute with the differentials; `BarNatan.bracketMap_eq_bracketHom` compares the two.
-/

open CategoryTheory

namespace BarNatan

universe v u

/-- The category of formal complexes modulo homotopy is preadditive: homotopy classes of chain
maps are added through representatives. -/
noncomputable instance KomH.instPreadditive (C : Type u) [Category.{v} C] [Preadditive C] :
    Preadditive (KomH C) :=
  letI := Kom.congruence_homotopic (C := C)
  Quotient.preadditive (Kom.homotopic C) (by
    rintro X Y f₁ f₂ g₁ g₂ ⟨h₁⟩ ⟨h₂⟩
    exact ⟨h₁.add h₂⟩)

/-- The degree shift of the smoothing of an oriented tangle diagram in the state `a`: the number
of crossings with their `1`-smoothing, plus the number of positive crossings, minus twice the
number of negative crossings. -/
def LocalEquiv.grade {s : List Bool} (L : OrientedTangleDiagram s) (a : L.State) : ℤ :=
  cubeHeight a + L.numPositive - 2 * L.numNegative

/-- The entries `m`, from the smoothings of `X` to the smoothings of `Y`, commute with the
differentials of the brackets of `X` and `Y`, the crossings being ordered by their numbers: for
a state `a` of `X` and a state `a'` of `Y` one degree higher, the sum over the states `b'` of
`Y` of the entry from `a` to `b'` followed by the signed edge map from `b'` to `a'` is the sum
over the states `b` of `X` of the signed edge map from `a` to `b` followed by the entry from `b`
to `a'`. -/
def IsChainMap {s : List Bool} (X Y : OrientedTangleDiagram s)
    (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')) :
    Prop :=
  ∀ j : ℤ, ∀ a ∈ cubeLayer X.Crossing X.numNegative j,
    ∀ a' ∈ cubeLayer Y.Crossing Y.numNegative (j + 1),
      ∑ b', m a b' ≫ cubeEdge Y.cubeEdgeMap inferInstance b' a' =
        ∑ b, cubeEdge X.cubeEdgeMap inferInstance a b ≫ m b a'

open Classical in
/-- The chain map with the entries `m` between the Khovanov brackets, regarded within `Kob`, of
two oriented tangle diagrams `X` and `Y` with the same ends, the crossings being ordered by
their numbers and the states by `so` and `so'`: in every degree it is the matrix whose entry
from a state of `X` to a state of `Y`, both in that degree, is the entry of `m`.  It is zero
when the entries do not commute with the differentials, or when the square faces of one of the
two cubes of cobordisms do not commute. -/
noncomputable def bracketHom {s : List Bool} (X Y : OrientedTangleDiagram s)
    (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')) :
    (toKob s.length).obj (khovanovBracket X inferInstance so) ⟶
      (toKob s.length).obj (khovanovBracket Y inferInstance so') :=
  if h : IsCommCube X.cubeFreeMap ∧ IsCommCube Y.cubeFreeMap ∧ IsChainMap X Y m then
    eqToHom (toKob_obj_khovanovBracket_of_isCommCube X h.1 inferInstance so) ≫
      ObjectProperty.homMk
        (eqToHom (bracket_obj_of_isCommCube X (h.1.map_functor (Cob3l.quotient s.length))
            inferInstance so) ≫
          cubeComplexHom (h.1.map_functor (Cob3l.quotient s.length))
            (h.2.1.map_functor (Cob3l.quotient s.length)) inferInstance so X.numNegative
            inferInstance so' Y.numNegative m h.2.2 ≫
          eqToHom (bracket_obj_of_isCommCube Y (h.2.1.map_functor (Cob3l.quotient s.length))
            inferInstance so').symm) ≫
      eqToHom (toKob_obj_khovanovBracket_of_isCommCube Y h.2.1 inferInstance so').symm
  else 0

/-- The complex underlying the Khovanov bracket of an oriented tangle diagram, regarded within
`Kob`, is the formal complex of the cube of the classes of its edge cobordisms modulo the local
relations, with the heights lowered by the number of negative crossings. -/
theorem toKob_obj_khovanovBracket_obj {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    ((toKob s.length).obj (khovanovBracket T lo so)).obj =
      cubeComplex T.cubeEdgeMap
        (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable T.toTangleDiagram).1 lo so
        T.numNegative :=
  (congrArg (fun K => K.obj) (toKob_obj_khovanovBracket_of_isCommCube T
    (TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable T.toTangleDiagram) lo so)).trans
    (bracket_obj_of_isCommCube T _ lo so)

/-- The chain map with the entries `m` between the Khovanov brackets, regarded within `Kob`, of
two oriented tangle diagrams `X` and `Y` with the same ends, for entries that commute with the
differentials of the two brackets.  The crossings are ordered by their numbers and the states by
`so` and `so'`.  The complexes underlying the two brackets are the formal complexes of the cubes
of `X` and of `Y`; in every degree the chain map is the matrix whose entry from a state of `X`
to a state of `Y`, both in that degree, is the entry of `m`. -/
noncomputable def bracketMap {s : List Bool} (X Y : OrientedTangleDiagram s)
    (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
    (hm : IsChainMap X Y m) :
    (toKob s.length).obj (khovanovBracket X inferInstance so) ⟶
      (toKob s.length).obj (khovanovBracket Y inferInstance so') :=
  ObjectProperty.homMk
    (eqToHom (toKob_obj_khovanovBracket_obj X inferInstance so) ≫
      cubeComplexHom _ _ inferInstance so X.numNegative inferInstance so' Y.numNegative m hm ≫
      eqToHom (toKob_obj_khovanovBracket_obj Y inferInstance so').symm)

/-- The chain map `bracketHom` when it is not its default: if the cubes of the two diagrams
commute and the entries `m` commute with the differentials, it is the chain map of the two
cube complexes with the entries `m`, between the identifications of the brackets with the cube
complexes. -/
theorem bracketHom_of_isChainMap {s : List Bool} (X Y : OrientedTangleDiagram s)
    (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
    (h : IsCommCube X.cubeFreeMap ∧ IsCommCube Y.cubeFreeMap ∧ IsChainMap X Y m) :
    bracketHom X Y so so' m =
      eqToHom (toKob_obj_khovanovBracket_of_isCommCube X h.1 inferInstance so) ≫
        ObjectProperty.homMk
          (eqToHom (bracket_obj_of_isCommCube X (h.1.map_functor (Cob3l.quotient s.length))
              inferInstance so) ≫
            cubeComplexHom (h.1.map_functor (Cob3l.quotient s.length))
              (h.2.1.map_functor (Cob3l.quotient s.length)) inferInstance so X.numNegative
              inferInstance so' Y.numNegative m h.2.2 ≫
            eqToHom (bracket_obj_of_isCommCube Y (h.2.1.map_functor (Cob3l.quotient s.length))
              inferInstance so').symm) ≫
        eqToHom (toKob_obj_khovanovBracket_of_isCommCube Y h.2.1 inferInstance so').symm :=
  dif_pos h

/-- A chain map between two formal complexes, between two morphisms given by equalities of
objects, is the chain map between the equalities of the underlying complexes. -/
theorem Kom.eqToHom_comp_homMk_comp_eqToHom {C : Type u} [Category.{v} C] [Preadditive C]
    {K K' L L' : Kom C} (h : K = K') (h' : L' = L)
    (f : K'.obj ⟶ L'.obj) :
    eqToHom h ≫ ObjectProperty.homMk f ≫ eqToHom h' =
      ObjectProperty.homMk (eqToHom (congrArg (fun K => K.obj) h) ≫ f ≫
        eqToHom (congrArg (fun K => K.obj) h')) := by
  subst h h'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- A morphism between two morphisms given by equalities of objects, again between two such
morphisms. -/
theorem eqToHom_comp_conj_comp_eqToHom {C : Type u} [Category.{v} C] {A B B' D D' E : C}
    (h₁ : A = B) (h₂ : B = B') (f : B' ⟶ D') (h₃ : D' = D) (h₄ : D = E) :
    eqToHom h₁ ≫ (eqToHom h₂ ≫ f ≫ eqToHom h₃) ≫ eqToHom h₄ =
      eqToHom (h₁.trans h₂) ≫ f ≫ eqToHom (h₃.trans h₄) := by
  subst h₁ h₂ h₃ h₄
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The chain map `bracketMap` with entries that commute with the differentials is the chain map
`bracketHom` with these entries. -/
theorem bracketMap_eq_bracketHom {s : List Bool} (X Y : OrientedTangleDiagram s)
    (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
    (hm : IsChainMap X Y m) : bracketMap X Y so so' m hm = bracketHom X Y so so' m := by
  rw [bracketHom_of_isChainMap X Y so so' m
    ⟨TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable _,
      TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable _, hm⟩,
    Kom.eqToHom_comp_homMk_comp_eqToHom]
  exact congrArg ObjectProperty.homMk (eqToHom_comp_conj_comp_eqToHom _ _ _ _ _).symm

/-- The class modulo homotopy of the chain map `bracketMap` is an isomorphism exactly if the
class of the chain map `bracketHom` with the same entries is one. -/
theorem isIso_quotient_map_bracketMap_iff {s : List Bool} {X Y : OrientedTangleDiagram s}
    (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    {m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')}
    (hm : IsChainMap X Y m) :
    IsIso ((KomH.quotient (Mat_ (Cob3l s.length))).map (bracketMap X Y so so' m hm)) ↔
      IsIso ((KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom X Y so so' m)) := by
  rw [bracketMap_eq_bracketHom]

end BarNatan
