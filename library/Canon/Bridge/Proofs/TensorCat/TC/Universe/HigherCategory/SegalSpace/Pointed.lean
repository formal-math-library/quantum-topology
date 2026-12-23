import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace

/-!
# Pointed maps and endomorphisms of an object

For multi-simplicial spaces with a chosen object, pointed maps are the maps restricting to the
constant map on a part of the source, and the `k`-endomorphisms of the object are the `k`-cells all
whose faces in the first `k` directions are its degeneracies. For injectively fibrant targets these
strict fibres are homotopy fibres.
-/

universe w

open CategoryTheory Opposite Simplicial

namespace Canon

variable {k n : ℕ}

namespace MultiSimplex

/-- The index of `k`-cells among `(k + n)`-uple indices: `1` in the first `k` directions and `0`
in the others. The space of `k`-morphisms of a multi-simplicial space is its value there.

-/
def cellIndex (k n : ℕ) : MultiSimplex (k + n) :=
  fun i ↦ if (i : ℕ) < k then ⦋1⦌ else ⦋0⦌

/-- The index of `k`-cells is `[1]` in the first `k` directions. -/
lemma cellIndex_castAdd (i : Fin k) : cellIndex k n (Fin.castAdd n i) = ⦋1⦌ :=
  if_pos i.isLt

/-- The index of `k`-cells with its `i`-th direction changed to `0`. -/
def cellFaceIndex (i : Fin k) : MultiSimplex (k + n) :=
  fun j ↦ if j = Fin.castAdd n i then ⦋0⦌ else cellIndex k n j

/-- One of the two faces of a `k`-cell in its `i`-th direction. -/
def cellFace (i : Fin k) (e : Fin 2) : cellFaceIndex (n := n) i ⟶ cellIndex k n :=
  fun j ↦ if h : j = Fin.castAdd n i then
      eqToHom (if_pos h) ≫ SimplexCategory.δ e ≫ eqToHom (by rw [h, cellIndex_castAdd])
    else eqToHom (if_neg h)

end MultiSimplex

namespace MultiSimplicialSpace

/-- The `k`-endomorphisms of an object `c` of a `(k + n)`-uple simplicial space: the `k`-cells
whose faces in each of the first `k` directions are degeneracies of `c`. For an injectively fibrant
space, restriction of cells to their boundary is a Kan fibration and this is its fibre over `c`,
hence the homotopy fibre.



-/
def endomorphisms (X : MultiSimplicialSpace.{w} (k + n)) (c : X.Object) :
    (X.obj (op (MultiSimplex.cellIndex k n))).Subcomplex :=
  ⨅ (i : Fin k) (e : Fin 2),
    (SSet.Subcomplex.ofSimplex (degenerate c (MultiSimplex.cellFaceIndex i))).preimage
      (X.map (MultiSimplex.cellFace i e).op)

/-- The map from any multi-simplicial space that is constant at the object `c`. -/
def constMap {m : ℕ} (E : MultiSimplicialSpace.{w} m) {C : MultiSimplicialSpace.{w} m}
    (c : C.Object) :
    E ⟶ C where
  app k := SSet.const (degenerate c k.unop)
  naturality k k' f := by
    rw [SSet.const_comp]
    refine (SSet.comp_const _ _).trans (congrArg SSet.const ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (C.map_comp (MultiSimplex.toZero k.unop).op f) (op ⦋0⦌)) c)

end MultiSimplicialSpace

/-- The space of maps `P ⟶ C` whose restriction along `e : E ⟶ P` is the map `u`, as a
subcomplex of the mapping space. With `u` constant at a base point these are the pointed maps.



-/
def mapSpace.under {J : Type} [SmallCategory J] {E P C : J ⥤ SSet.{w}} (e : E ⟶ P) (u : E ⟶ C) :
    (mapSpace P C).Subcomplex :=
  (SSet.Subcomplex.ofSimplex (mapSpace.ofHom u)).preimage (mapSpace.precomp e C)

end Canon
