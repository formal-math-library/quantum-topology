import Canon.Bridge.Proofs.HigherCat.Loops.Iterated
import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidalLoops
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.Level

/-!
# Strict loops and iterated loopings of `Γ`-objects

The strict loops of a diagram on `Γ × (Δ^op)^(k + 1)` at a point at `⟨0⟩` map to the `k`-fold
looping of every `Γ`-object that receives the diagram. The map is natural and, for an injectively
fibrant source, a levelwise weak homotopy equivalence along levelwise weak homotopy equivalences.

## Main definitions and results

* `HigherCat.Bridge.strictLoopGammaTo`: the comparison.
* `HigherCat.Bridge.isWeakEquivalence_strictLoopGammaTo`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon.MultiSimplicialSpace (loops loopsMapTo)

namespace HigherCat.Bridge

open NUpleSimplicialSpace

variable {k : ℕ}

/-- The `Γ`-object of a diagram on `Γ × (Δ^op)^(k + 1)`, with its directions renamed. -/
def ofGammaSpaceCast (A : Canon.GammaSpace.{u} (k + 1)) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k) :=
  ofGammaSpace A ⋙ castIndex (Nat.add_comm k 1)

/-- A point at `⟨0⟩` of a diagram, as an object of its `Γ`-object at `⟨0⟩`. -/
abbrev zeroObj {A : Canon.GammaSpace.{u} (k + 1)}
    (e : (A.obj (Canon.SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) :
    ((ofGammaSpaceCast A).obj (0 : ℕ)).Obj := e

/-- The unit objects are the base objects of the looping. -/
theorem gammaBase_ofGammaSpaceCast {A : Canon.GammaSpace.{u} (k + 1)}
    (e : (A.obj (Canon.SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) (m : SegalGamma) :
    gammaBase (ofGammaSpaceCast A) (zeroObj e) m = A.levelUnit e ⟨m⟩ :=
  congrArg (fun f => ((A.levels.map f).app (op (zeroIndex (k + 1)))).app (op ⦋0⦌) e)
    (Canon.SegalGamma.Hom.ext (funext fun i => i.elim0) :
      toCanonGamma.map (SegalGamma.unitHom m) = ⟨Fin.elim0⟩)

section Comparison

variable {A : Canon.GammaSpace.{u} (k + 1)}
  (e : (A.obj (Canon.SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌)
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)} (Φ : ofGammaSpaceCast A ⟶ B)
  {b : (B.obj (0 : ℕ)).Obj}
  (hb : ((Φ.app (0 : ℕ)).app (op fun _ : Fin (1 + k) => ⦋0⦌)).app (op ⦋0⦌) (zeroObj e) = b)

include hb in
/-- A map of `Γ`-objects carries the unit objects to the base objects. -/
theorem objMap_levelUnit (m : SegalGamma) :
    objMap (Φ.app m) (A.levelUnit e ⟨m⟩) = gammaBase B b m :=
  (congrArg (objMap (Φ.app m)) (gammaBase_ofGammaSpaceCast e m).symm).trans
    (objMap_app_gammaBase_of_eq Φ hb m)

/-- The strict loops of `A` mapped to the looping of a `Γ`-object `B` under it. -/
noncomputable def strictLoopGammaTo :
    ofGammaSpace (Canon.GammaSpace.strictLoops (k := k) (n := 1) A e) ⟶ loopGamma k B b :=
  let w := ((Functor.currying.unitIso).app _).inv
  { app := fun m => w.app (toCanonGamma.obj m) ≫
      loopsToLooping k (A.levels.obj ⟨m⟩) (A.levelUnit e ⟨m⟩) (B.obj m) (Φ.app m)
        (objMap_levelUnit e Φ hb m)
    naturality := fun m m' f => by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) (w.naturality (toCanonGamma.map f))).trans ?_
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (w.app _ ≫ ·) (loopsToLooping_naturality k (Φ.app m) (Φ.app m') _ _
        (Φ.naturality f) (Canon.GammaSpace.levelUnit_map e (toCanonGamma.map f))
        (objMap_levelUnit e Φ hb m) (objMap_levelUnit e Φ hb m')
        (objMap_map_gammaBase B b f)) }

/-- The comparison is a levelwise weak homotopy equivalence when `A` is injectively fibrant, `B`
has Kan levels and the map is a levelwise weak homotopy equivalence. -/
theorem isWeakEquivalence_strictLoopGammaTo
    (hA : Canon.IsInjectivelyFibrant A)
    (hB : ∀ (m : SegalGamma) K, SSet.KanComplex ((B.obj m).obj K))
    (hΦ : ∀ m K, IsWeakEquivalence ((Φ.app m).app K)) (m : SegalGamma)
    (j : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((strictLoopGammaTo e Φ hb).app m).app j) :=
  (isWeakEquivalence_of_isIso
    (((((Functor.currying.unitIso).app _).app (toCanonGamma.obj m)).app j).inv)).comp
      (isWeakEquivalence_loopsToLooping k _ (Φ.app m) (objMap_levelUnit e Φ hb m)
        (hA.gammaLevel ⟨m⟩) (hB m) (hΦ m) j)

end Comparison

end HigherCat.Bridge
