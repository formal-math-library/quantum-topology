/-
Chains of an ordered set continued by a greatest element.
-/
import Canon.Other.Proofs.HigherCategory.Quasicategory.OverVertex
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Order.WithBot

/-!
# Chains continued by a greatest element

A map out of the nerve of an ordered set with a greatest element added gives a map from the nerve
of the ordered set to the slice over the image of the greatest element: a chain goes to the image
of the chain continued by that element.

## Main definitions and results

* `SSet.topChain`
* `SSet.overVertex.ofTopChains`
* `SSet.overVertex.ofTopChains_forget`
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace SSet

variable {T : Type u} [Preorder T]

/-- Chains in an ordered set with the same members are equal. -/
theorem preorderChain_ext {n : ℕ} {c c' : ComposableArrows T n} (h : ∀ i, c.obj i = c'.obj i) :
    c = c' :=
  CategoryTheory.Functor.ext h fun _ _ _ ↦ Subsingleton.elim _ _

/-- The positions of a chain continued by a greatest element. -/
abbrev topPosition {m : ℕ} (t : ComposableArrows T m) (i : Fin (m + 1 + 1)) : WithTop T :=
  Fin.lastCases (motive := fun _ ↦ WithTop T) ⊤ (fun i ↦ (t.obj i : WithTop T)) i

theorem monotone_topPosition {m : ℕ} (t : ComposableArrows T m) : Monotone (topPosition t) :=
  fun i j hij ↦ by
    induction j using Fin.lastCases with
    | last => simp [topPosition]
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
      | cast i =>
        simp only [topPosition, Fin.lastCases_castSucc]
        exact WithTop.coe_le_coe.2
          (leOfHom (t.map (homOfLE (Fin.castSucc_le_castSucc_iff.1 hij))))

/-- A chain continued by a greatest element. -/
def topChain {m : ℕ} (t : ComposableArrows T m) : ComposableArrows (WithTop T) (m + 1) :=
  (monotone_topPosition t).functor

theorem topChain_obj_last {m : ℕ} (t : ComposableArrows T m) :
    (topChain t).obj (Fin.last _) = ⊤ :=
  Fin.lastCases_last (motive := fun _ ↦ WithTop T)

theorem topChain_obj_castSucc {m : ℕ} (t : ComposableArrows T m) (i : Fin (m + 1)) :
    (topChain t).obj i.castSucc = (t.obj i : WithTop T) :=
  Fin.lastCases_castSucc (motive := fun _ ↦ WithTop T) i

namespace overVertex

variable {X : SSet.{u}} (N : nerve (WithTop T) ⟶ X) {x : X _⦋0⦌}
  (hx : N.app (op ⦋0⦌) (ComposableArrows.mk₀ ⊤) = x)

/-- The chains continued by the greatest element, in the slice over its image. -/
def ofTopChains : nerve T ⟶ overVertex x where
  app m := ↾fun t ↦ ⟨N.app (op ⦋m.unop.len + 1⦌) (topChain t), by
    refine (NatTrans.naturality_apply N _ _).symm.trans (Eq.trans ?_ hx)
    exact congrArg (N.app (op ⦋0⦌)) (ComposableArrows.ext₀ (topChain_obj_last t))⟩
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext (by
    refine Eq.trans (congrArg (N.app _) ?_) (NatTrans.naturality_apply N _ _)
    refine preorderChain_ext fun i ↦ ?_
    induction i using Fin.lastCases with
    | last =>
      exact (topChain_obj_last _).trans (((congrArg (topChain t).obj
        (extendLast_last g.unop)).trans (topChain_obj_last t)).symm)
    | cast i =>
      exact (topChain_obj_castSucc _ i).trans (((congrArg (topChain t).obj
        (extendLast_castSucc g.unop i)).trans (topChain_obj_castSucc t _)).symm))

/-- Forgetting the slice leaves the image of the chain. -/
theorem ofTopChains_forget :
    ofTopChains N hx ≫ forget x =
      nerveMap (WithTop.coe_mono (α := T)).functor ≫ N := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
  refine (NatTrans.naturality_apply N _ _).symm.trans (congrArg (N.app m) ?_)
  exact preorderChain_ext fun i ↦ topChain_obj_castSucc t i

end overVertex

end SSet
