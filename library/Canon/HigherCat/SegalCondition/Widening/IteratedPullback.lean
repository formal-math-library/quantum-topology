import Canon.HigherCat.SegalCondition
import Canon.AlgebraicTopology.HomotopyLimit.Pullback

/-!
# The spaces of chains as iterated homotopy fibre products

Support for the tests of the Segal condition.  The space of chains of `m + 2` arrows of a
simplicial space `X` is the homotopy fibre product, in the sense of
`ContinuousMap.HomotopyPullback`, of the space of chains of `m + 1` arrows and the space of
arrows `X_1` over the space of objects `X_0`, along the target of the last arrow of a chain and
the source of an arrow.  So the spaces of chains are the homotopy fibre products
`(⋯ (X_1 ×ʰ_{X_0} X_1) ×ʰ_{X_0} ⋯) ×ʰ_{X_0} X_1`, formed one factor at a time.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite
open scoped unitInterval

variable (X : SimplicialObject TopCat.{u})

/-- The target of the last arrow of a chain, a map from the space of chains of `m + 1` arrows
to the space of objects. -/
def lastTarget (m : ℕ) : C(SatisfiesSegalCondition.ChainSpace X m, X _⦋0⦌) :=
  (SatisfiesSegalCondition.target X).comp
    ⟨fun c => c.1.1 (Fin.last m),
      (continuous_apply (Fin.last m)).comp (continuous_fst.comp continuous_subtype_val)⟩

/-- A chain of `m + 2` arrows with its last arrow and its last path dropped. -/
def chainInit (m : ℕ) :
    C(SatisfiesSegalCondition.ChainSpace X (m + 1), SatisfiesSegalCondition.ChainSpace X m) where
  toFun c := ⟨(Fin.init (α := fun _ => X _⦋1⦌) c.1.1, Fin.init (α := fun _ => C(I, X _⦋0⦌)) c.1.2),
    fun i => ⟨(c.2 i.castSucc).1, (c.2 i.castSucc).2.trans
      (congrArg (fun j => SatisfiesSegalCondition.source X (c.1.1 j)) (Fin.succ_castSucc i))⟩⟩
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.prodMk
      (Continuous.finInit (A := fun _ => X _⦋1⦌) (continuous_fst.comp continuous_subtype_val))
      (Continuous.finInit (A := fun _ => C(I, X _⦋0⦌))
        (continuous_snd.comp continuous_subtype_val))) _

theorem chainSnoc_aux {m : ℕ}
    (p : ContinuousMap.HomotopyPullback (lastTarget X m) (SatisfiesSegalCondition.source X))
    (i : Fin (m + 1)) :
    (Fin.snoc (α := fun _ => C(I, X _⦋0⦌)) p.1.2.1.1.2 p.1.1 : Fin (m + 1) → C(I, X _⦋0⦌)) i 0 =
      SatisfiesSegalCondition.target X
        ((Fin.snoc (α := fun _ => X _⦋1⦌) p.1.2.1.1.1 p.1.2.2 : Fin (m + 2) → X _⦋1⦌)
          i.castSucc) ∧
    (Fin.snoc (α := fun _ => C(I, X _⦋0⦌)) p.1.2.1.1.2 p.1.1 : Fin (m + 1) → C(I, X _⦋0⦌)) i 1 =
      SatisfiesSegalCondition.source X
        ((Fin.snoc (α := fun _ => X _⦋1⦌) p.1.2.1.1.1 p.1.2.2 : Fin (m + 2) → X _⦋1⦌)
          i.succ) := by
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
    exact p.2
  | cast i =>
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
    exact p.1.2.1.2 i

/-- The space of chains of `m + 2` arrows is the homotopy fibre product of the space of chains
of `m + 1` arrows and the space of arrows over the space of objects: a chain of `m + 2` arrows
is a chain of `m + 1` arrows, one more arrow, and a path in the space of objects from the
target of the last arrow of the chain to the source of the new arrow. -/
def chainSpaceSuccHomeomorph (m : ℕ) :
    SatisfiesSegalCondition.ChainSpace X (m + 1) ≃ₜ
      ContinuousMap.HomotopyPullback (lastTarget X m) (SatisfiesSegalCondition.source X) where
  toFun c := ⟨(c.1.2 (Fin.last m), chainInit X m c, c.1.1 (Fin.last (m + 1))),
    (c.2 (Fin.last m)).1, (c.2 (Fin.last m)).2⟩
  invFun p := ⟨(Fin.snoc (α := fun _ => X _⦋1⦌) p.1.2.1.1.1 p.1.2.2,
    Fin.snoc (α := fun _ => C(I, X _⦋0⦌)) p.1.2.1.1.2 p.1.1), chainSnoc_aux X p⟩
  left_inv c := Subtype.ext (Prod.ext (Fin.snoc_init_self (α := fun _ => X _⦋1⦌) c.1.1)
    (Fin.snoc_init_self (α := fun _ => C(I, X _⦋0⦌)) c.1.2))
  right_inv p := Subtype.ext (Prod.ext (Fin.snoc_last (α := fun _ => C(I, X _⦋0⦌)) _ _)
    (Prod.ext (Subtype.ext (Prod.ext (Fin.init_snoc (α := fun _ => X _⦋1⦌) _ _)
      (Fin.init_snoc (α := fun _ => C(I, X _⦋0⦌)) _ _)))
      (Fin.snoc_last (α := fun _ => X _⦋1⦌) _ _)))
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.prodMk
      ((continuous_apply (Fin.last m)).comp (continuous_snd.comp continuous_subtype_val))
      (Continuous.prodMk (chainInit X m).continuous
        ((continuous_apply (Fin.last (m + 1))).comp
          (continuous_fst.comp continuous_subtype_val)))) _
  continuous_invFun := by
    have h : Continuous fun p : ContinuousMap.HomotopyPullback (lastTarget X m)
        (SatisfiesSegalCondition.source X) => p.1.2.1.1 :=
      continuous_subtype_val.comp (continuous_fst.comp
        (continuous_snd.comp continuous_subtype_val))
    exact Continuous.subtype_mk (Continuous.prodMk
      (Continuous.finSnoc (A := fun _ => X _⦋1⦌) (continuous_fst.comp h)
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
      (Continuous.finSnoc (A := fun _ => C(I, X _⦋0⦌)) (continuous_snd.comp h)
        (continuous_fst.comp continuous_subtype_val))) _

end HigherCat
