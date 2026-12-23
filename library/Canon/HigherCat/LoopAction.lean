/-
Monodromy of loops of closed cells on the value of a homotopy coherent symmetric monoidal
functor.
-/
import Canon.HigherCat.ClosedCellsValue
import Canon.HigherCat.HoCat
import Canon.HigherCat.LoopComparison
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Monodromy of loops of closed cells

A path of objects of a multi-simplicial space gives a morphism of the homotopy category, so a
loop at an object gives an automorphism of it, the monodromy of the loop. Applied to the space
of closed cells of dimension `k` of a bordism category, where the mapping torus of a
diffeomorphism is a loop, this is how a field theory makes mapping classes act on the value
at a closed manifold. This file has the relations with which the categorified field theories
of Brochier, Jordan and Snyder express that action.

## Main definitions

* `HigherCat.hoCat.homOfPath q`: the morphism of the homotopy category given by a path `q`.
* `HigherCat.hoCat.ConjugatesLoops f u x y loop act`: one isomorphism from the image of
  `x` to the image of `y` carries the monodromy of the loops of each index to an arrow.
* `HigherCat.symmMonoidalFun.SendsLoopsTo k Z p e ℓ loop act`: the same for the value of
  a field theory at a closed `k`-morphism, as a `k`-fold loop of the target.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- The morphism of the homotopy category of an (n+1)-uple simplicial space `X` given by a path
`q` of objects from `x` to `y`, an edge of the space of objects with these two ends: the class
of the arrow from `x` to `y` that is the degenerate arrow at `x` with the constant path at its
source and the path `q` at its target. It is an isomorphism, and constant paths give
identities.

See more: lurie-classification-tft-cobordism-hypothesis p.31
See more: lurie-classification-tft-cobordism-hypothesis p.30
Convention: stated for every (n+1)-uple simplicial space, where the source takes a Segal space; the degenerate arrow is taken at the start of the path, as the image of the path under the degeneracy of the objects. -/
noncomputable def hoCat.homOfPath {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {x y : X.Obj}
    (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
    (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) : hoCat.mk x ⟶ hoCat.mk y :=
  hoCat.homMk (x := x) (y := y) (SSet.yonedaEquiv
    (mapSpace.pathPoint X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero x))
      (SSet.const (X.objZero x)) q
      (by rw [SSet.comp_const, mapSpace.edgeSource_σ])
      (SSet.comp_const _ _)
      (by rw [h₀, mapSpace.edgeTarget_σ]) h₁))

/-- Through the maps `f : X ⟶ R` and `u : Y ⟶ R`, one isomorphism conjugates the monodromy at
`x` of the loops singled out by `loop` to the endomorphisms `act` of `y`: an isomorphism `θ`
from the image of `x` to the image of `y` in the homotopy category of `R`, the same for all
indices, carries the image of the morphism of each loop of index `g` to the image of the class
of `act g`. So diffeomorphisms, as paths of bordisms, act on the values of a field theory.

See more: lurie-classification-tft-cobordism-hypothesis p.20
See more: brochier-jordan-snyder-dualizability p.10
Convention: any index type, two maps to a common space and (n+1)-uple simplicial spaces; in the sources indices are mapping classes, a loop is a diffeomorphism's path of bordisms and `f` a field theory's map; automorphisms are read in the homotopy category, one identification of the value serving all indices. -/
def hoCat.ConjugatesLoops {n : ℕ} {X Y R : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ R)
    (u : Y ⟶ R) (x : X.Obj) (y : Y.Obj) {G : Type v}
    (loop : G → (Δ[1] ⟶ X.zeroSlice _⦋0⦌) → Prop) (act : G → (Y.homSpace y y).Obj) : Prop :=
  ∃ θ : hoCat.mk (objMap f x) ≅ hoCat.mk (objMap u y),
    ∀ (g : G) (q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
      (h₀ : intervalVertex 0 ≫ q = SSet.const (X.objZero x))
      (h₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero x)), loop g q →
      (hoCat.map f).map (hoCat.homOfPath q h₀ h₁) ≫ θ.hom =
        θ.hom ≫ (hoCat.map u).map (hoCat.homMk (act g))

/-- The `k`-morphism `p` of `F` is closed and `Z` sends the loops of closed cells at it to the
endomorphisms `act` of the `k`-fold loop `ℓ` at the image of `e`, up to one isomorphism in the
homotopy category of the closed cells of the resolution of the target. A loop of closed cells
has index `g` when the path of `k`-morphisms under it satisfies `loop g`. So the invariant
`ℓ` of a closed `k`-manifold carries an action of its mapping classes, through their loops.

See more: brochier-jordan-snyder-dualizability p.10
See more: lurie-classification-tft-cobordism-hypothesis p.20
Convention: the relation by which a theory assigns to a closed cell an object with such an action; any index type and loops (in the sources mapping classes and their mapping tori); `e` is a unit; compared in closed cells of the target's resolution, units in `Z` holding up to homotopy only, by one isomorphism. -/
def symmMonoidalFun.SendsLoopsTo (k : ℕ)
    {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)} (Z : (symmMonoidalFun F A).Obj)
    (p : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex 1)))) _⦋0⦌)
    (e : (A.obj (0 : ℕ)).Obj)
    (ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) {G : Type v}
    (loop : G → (Δ[1] ⟶ (F.obj (1 : ℕ)).obj
      (op (loopIndex k ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))) → Prop)
    (act : G → ((iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace ℓ ℓ).Obj) :
    Prop :=
  ∃ h : closedCells.HasUnitFaces k F (zeroIndex 1) p,
    hoCat.ConjugatesLoops (n := 0) (symmMonoidalFun.closedCellsValue k Z)
      (symmMonoidalFun.loopComparison k A e) (closedCells.ofCell k F (zeroIndex 1) p h) ℓ
      (fun g q => loop g (q ≫ closedCells.toCell k F _)) act

end HigherCat
