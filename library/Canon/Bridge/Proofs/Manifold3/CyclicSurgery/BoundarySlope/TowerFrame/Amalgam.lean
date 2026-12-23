/-
Two injections of one group complete to a square of injections.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.TowerFrame.Filling
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.GroupTheory.PushoutI

/-!
# Amalgams of two injections

Two injective homomorphisms out of one group are completed by injective homomorphisms to their
amalgam, which the tower uses to join the groups of the two sides of a split.

## Main results

* `CyclicSurgery.exists_amalgam`: two injections of one group are completed to a square of four.
-/

open Set
open Manifold3.CyclicSurgery (Tower.strandWord)

noncomputable section

namespace CyclicSurgery

universe u v

/-- Two injective homomorphisms out of a group are completed by two injective homomorphisms to a
common group. -/
theorem exists_amalgam {I : Type v} [Group I] {G W : Type u} [Group G] [Group W] (h : I →* G)
    (ψ : I →* W) (hh : Function.Injective h) (hψ : Function.Injective ψ) :
    ∃ (Y : Type (max u v)) (_ : Group Y) (f : G →* Y) (g : W →* Y),
      Function.Injective f ∧ Function.Injective g ∧ ∀ i, f (h i) = g (ψ i) := by
  let F : Bool → GrpCat.{u} := fun i => bif i then GrpCat.of G else GrpCat.of W
  let φ : ∀ i, I →* F i := fun i => match i with
    | true => h
    | false => ψ
  have hφ : ∀ i, Function.Injective (φ i) := fun i => by cases i; exacts [hψ, hh]
  exact ⟨Monoid.PushoutI φ, inferInstance, Monoid.PushoutI.of (φ := φ) true,
    Monoid.PushoutI.of (φ := φ) false, Monoid.PushoutI.of_injective hφ true,
    Monoid.PushoutI.of_injective hφ false, fun i =>
      (Monoid.PushoutI.of_apply_eq_base φ true i).trans
        (Monoid.PushoutI.of_apply_eq_base φ false i).symm⟩

end CyclicSurgery

end
