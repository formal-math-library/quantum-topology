/-
A lax functor on the cube with values in the Burnside category, as a functor of the other
part of the library.
-/
import Canon.Burnside.Cube
import Canon.Lemmas.Burnside.LaxComp
import Canon.Other.Proofs.LinkHomology.Spectrum.CubeFunctor

/-!
# Functors on the cube: from lax functors to span data

The other part of the library records a functor on the cube as span data: a finite set at each vertex, one
correspondence for each pair of vertices `v < u`, and a bijection for each triple. These data are
read off from the objects, the maps and the composition cells of a lax functor `F` on `Cube n`.

* `Burnside.cubeArrow h`: the arrow of the cube of `h : v ≤ u`.
* `Burnside.toCubeFunctor F`: the functor of the other part of the library.
-/

open CategoryTheory Bicategory
open Canon.LinkHomology (CubeVertex BurnsideCubeFunctor)

namespace Burnside

variable {n : ℕ}

/-- The cube category is thin. -/
instance Cube.isThin (n : ℕ) : Quiver.IsThin (Cube n) := fun _ _ =>
  ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩

/-- The arrow of the cube from the vertex `u` to a smaller vertex `v`. -/
def cubeArrow {u v : CubeVertex n} (h : v ≤ u) : (⟨u⟩ : Cube n) ⟶ ⟨v⟩ := ⟨⟨h⟩⟩

/-- The arrows of three comparable vertices compose. -/
theorem cubeArrow_comp {u v w : CubeVertex n} (h : v ≤ u) (h' : w ≤ v) :
    cubeArrow h ≫ cubeArrow h' = cubeArrow (h'.trans h) :=
  rfl

variable (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0})

/-- The pairs of composable elements, with the two legs of the condition exchanged. -/
def cubePairEquiv {X Y Z : FiniteSet.{0}} (A : X ⟶ Y) (B : Y ⟶ Z) :
    {p : B.carrier × A.carrier // B.source p.1 = A.target p.2} ≃ (A ≫ B).carrier where
  toFun p := ⟨p.1, p.2.symm⟩
  invFun p := ⟨p.1, p.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The composition cell of `F` at three comparable vertices, on elements. -/
def cubeCompEquiv {u v w : CubeVertex n} (huv : v < u) (hvw : w < v) :
    {p : (F.map (cubeArrow hvw.le).toLoc).carrier × (F.map (cubeArrow huv.le).toLoc).carrier //
      (F.map (cubeArrow hvw.le).toLoc).source p.1 = (F.map (cubeArrow huv.le).toLoc).target p.2} ≃
      (F.map (cubeArrow (hvw.trans huv).le).toLoc).carrier :=
  (cubePairEquiv _ _).trans
    (compHom F (cubeArrow huv.le) (cubeArrow hvw.le) (cubeArrow (hvw.trans huv).le)
      (Subsingleton.elim _ _)).toEquiv

/-- **The functor on the cube in the other part of the library's sense** of a lax functor `F` on the cube
with values in the Burnside category. -/
def toCubeFunctor : BurnsideCubeFunctor n where
  obj v := (F.obj ⟨⟨v⟩⟩).carrier
  hom _ _ h := (F.map (cubeArrow h.le).toLoc).carrier
  finite_obj v := (F.obj ⟨⟨v⟩⟩).finite
  finite_hom _ _ h := (F.map (cubeArrow h.le).toLoc).finite
  src {u v h} a := (F.map (cubeArrow h.le).toLoc).source a
  tgt {u v h} a := (F.map (cubeArrow h.le).toLoc).target a
  comp huv hvw := cubeCompEquiv F huv hvw
  src_comp huv hvw p :=
    (compHom F (cubeArrow huv.le) (cubeArrow hvw.le) (cubeArrow (hvw.trans huv).le)
      (Subsingleton.elim _ _)).source_comm ⟨p.1, p.2.symm⟩
  tgt_comp huv hvw p :=
    (compHom F (cubeArrow huv.le) (cubeArrow hvw.le) (cubeArrow (hvw.trans huv).le)
      (Subsingleton.elim _ _)).target_comm ⟨p.1, p.2.symm⟩
  comp_assoc {u v w x} huv hvw hwx a b c hab hbc := by
    have key := compHom_assoc F (cubeArrow huv.le) (cubeArrow hvw.le) (cubeArrow hwx.le)
      (fg := cubeArrow (hvw.trans huv).le) (gh := cubeArrow (hwx.trans hvw).le)
      (fgh := cubeArrow ((hwx.trans hvw).trans huv).le) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    exact (congrArg (fun η => η.toEquiv ⟨(c, ⟨(b, a), hab.symm⟩), hbc.symm⟩) key).symm

end Burnside
