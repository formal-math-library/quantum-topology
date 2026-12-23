import Canon.LanglandsStatement.HeckeActionOperad.ModuleObject
import Canon.LanglandsStatement.HeckeActionOperad.Slots
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the module colour alone

Its only position is the module, and these are the only objects with one position.  An operation
between two of them is no more than a map of the labels, along which bundles with points are pulled
back: so there are `m ^ n` from `n` labels to `m`, bundles without points have no operation but the
identity, and labels are never lost.
-/

namespace LanglandsStatement.HeckeActionOperad.ModuleObjectSanity

universe w

open CategoryTheory InfinityCat

/-- The only position is the module. -/
theorem slot_eq_module (n : ℕ) (p : Fin (moduleObject.{w} n).positions) :
    (moduleObject.{w} n).slot p = .module := by
  rcases h : (moduleObject.{w} n).slot p with a | i | _
  · exact a.elim0
  · exact i.elim0
  · rfl

/-- An operation between module colours is determined by the map of labels. -/
theorem hom_ext {n m : ℕ} (f g : moduleObject.{w} n ⟶ moduleObject m)
    (h : f.label = g.label) : f = g := by
  refine Hom.ext_of ?_ (funext fun i => i.elim0) (fun a => a.elim0) h fun a => a.elim0
  exact FactorisationOperad.Hom.ext_of (funext fun a => a.elim0) (fun a => a.elim0) fun b => b.elim0

/-- Bundles without points have only the identity. -/
theorem hom_zero_eq_id (f : moduleObject.{w} 0 ⟶ moduleObject 0) : f = 𝟙 _ :=
  hom_ext f _ (funext fun i => i.elim0)

/-- Labels are never lost: there is no operation to bundles without points from those with one.
The object without labels is not the empty tuple, to which every tuple would map: it still has the
module. -/
theorem isEmpty_hom_succ (n : ℕ) : IsEmpty (moduleObject.{w} (n + 1) ⟶ moduleObject 0) :=
  ⟨fun f => (f.label (0 : Fin (n + 1))).elim0⟩

/-- Pullback of bundles with `n` points along a map of labels. -/
noncomputable def pullback {n m : ℕ} (l : Fin n → Fin m) : moduleObject.{w} n ⟶ moduleObject m where
  points := 𝟙 (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{w})
  scalars := 𝟙 (MarkedFin.of 0)
  act a := a.elim0
  index_of_act a := a.elim0
  cluster_of_act a := a.elim0
  label := l
  before a := a.elim0
  acting_of_before a := a.elim0
  before_irrefl a := a.elim0
  before_trans a := a.elim0
  before_total a := a.elim0

/-- The operations from bundles with `n` points to bundles with `m` points are the maps from `n`
labels to `m`: there are `m ^ n`. -/
theorem card_hom (n m : ℕ) : Nat.card (moduleObject.{w} n ⟶ moduleObject m) = m ^ n := by
  have h : Function.Bijective fun f : moduleObject.{w} n ⟶ moduleObject m => f.label :=
    ⟨fun _ _ h => hom_ext _ _ h, fun l => ⟨pullback l, rfl⟩⟩
  exact (Nat.card_eq_of_bijective _ h).trans
    (Nat.card_fun.trans (congrArg₂ _ (Nat.card_fin m) (Nat.card_fin n)))

/-- The module colours are the objects with one position. -/
theorem card_positions_eq_one_iff (X : HeckeActionOperad.{w}) :
    (toFinPtd.obj X).card = 1 ↔ ∃ n, X = moduleObject n := by
  constructor
  · obtain ⟨⟨⟨i⟩, c⟩, ⟨s⟩, n⟩ := X
    intro (h : i + (s + 1) = 1)
    obtain rfl : i = 0 := by omega
    obtain rfl : s = 0 := by omega
    obtain rfl : c = Fin.elim0 := funext fun a => a.elim0
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    rfl

end LanglandsStatement.HeckeActionOperad.ModuleObjectSanity
