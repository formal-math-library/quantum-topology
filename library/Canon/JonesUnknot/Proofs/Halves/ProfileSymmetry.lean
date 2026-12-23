/-
The profiles of mirror images of discs, and of discs seen from the other side.
-/
import Canon.JonesUnknot.Proofs.Halves.Profiles
import Canon.JonesUnknot.Proofs.Halves.Symmetry

/-!
# Profiles of pictures of discs

A strand that passes above some crossings of a disc passes below those of its mirror image and of
the disc seen from the other side.  So the gains of these discs are known from those of the disc
itself.

* `RefinedNotions.JonesUnknot.Disc.Gains.mirror`: the mirror image.
* `RefinedNotions.JonesUnknot.Disc.IsGrown.gains_turnOver`: the disc seen from the other side.
-/

open Diagram

namespace RefinedNotions.JonesUnknot

/-- A strand that passes above some crossings passes below them when all crossings are changed. -/
theorem Passes.map {P Q : PD} {b : Bool} {x y : P.Dart} {l : ℕ} {δ : P.Dart → Q.Dart}
    (hδ : ∀ x, δ (P.edge x) = Q.edge (δ x) ∧ δ (P.opp x) = Q.opp (δ x) ∧
      Q.isOver (δ x) = !P.isOver x) (h : Passes P b x l y) : Passes Q (!b) (δ x) l (δ y) := by
  induction h with
  | nil => exact .nil
  | concat _ hb ih =>
    rw [(hδ _).2.1, (hδ _).1]
    exact ih.concat (by rw [← (hδ _).1, (hδ _).2.2, hb])

namespace Disc

variable {A : Disc} {o : Bool} {e g m : ℕ} {t : ℤ}

/-- **The gains of the mirror image.** -/
theorem Gains.mirror (h : A.Gains o e t g) : A.mirror.Gains (!o) e t g := fun P φ h' => by
  have h1 := h'.mirror
  rw [mirror_mirror] at h1
  obtain ⟨l, z, s, hp, hs, h⟩ := h h1
  refine ⟨l, z, s, Passes.map (P := P.mirror) (Q := P) (δ := id) (fun x => ⟨rfl, rfl, ?_⟩) hp, hs,
    fun f hf => h f ⟨hf.nextCorner, hf.edge_le⟩⟩
  exact (Bool.not_not _).symm

/-- The ends of a disc seen from the other side. -/
theorem dart_turnOver (he : e < A.rim.length) :
    A.turnOver.dart (A.rim.length - 1 - e) = turnedDart (A.dart e) := by
  rw [dart, length_rim_turnOver, Nat.mod_eq_of_lt (by omega), dart, Nat.mod_eq_of_lt he,
    List.getD_eq_getElem _ _ (by rw [length_rim_turnOver]; omega), List.getD_eq_getElem _ _ he]
  simp [turnOver, show A.rim.length - 1 - (A.rim.length - 1 - e) = e by omega]

/-- **The gains of the disc seen from the other side.** -/
theorem IsGrown.gains_turnOver (hA : A.IsGrown m) (h : A.Gains o e t g) (he : e < A.rim.length)
    (hg : 0 < g) (hg' : g ≤ A.rim.length) :
    A.turnOver.Gains (!o) (A.rim.length - 1 - e) t (A.rim.length - g) := fun P φ h' => by
  have h1 := h'.turnOver
  rw [turnOver_turnOver] at h1
  have hφ : ∀ d, P.turnOverDart.symm (turnedPlace φ d) = φ (turnedDart d) := fun d =>
    Prod.ext rfl (neg_neg _)
  have hedge : ∀ x, P.turnOverDart.symm (P.turnOver.edge x) = P.edge (P.turnOverDart.symm x) :=
    fun x => Prod.ext rfl (neg_neg _)
  obtain ⟨l, z, s, hp, hs, h⟩ := h h1
  rw [dart_turnOver he, ← hφ, ← hedge]
  refine ⟨l, _, P.edge (P.turnOverDart.symm s), hp.map fun x => ⟨hedge x, ?_, ?_⟩, ?_,
    fun f hf => ?_⟩
  · have key : ∀ i : ZMod 4, -(i + 2) = -i + 2 := by decide
    exact Prod.ext rfl (key x.2)
  · exact (Bool.not_not _).symm
  · rcases hs with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (by rw [hedge, P.edge_edge])
  · have hf' : IsHeight P.turnOver fun x => f (P.edge (P.turnOverDart.symm x)) := by
      refine ⟨fun x => ?_, fun x => ?_⟩
      · rw [hf.edge_eq, ← hedge]
        have key : ∀ i : ZMod 4, -(i + 1) + 1 = -i := by decide
        exact congrArg f (Prod.ext rfl (key _))
      · rw [hedge]
        exact hf.edge_le _
    have h2 := h _ hf'
    have h3 := hA.height_edge h1 hf' (g - 1)
    rw [Nat.sub_add_cancel hg] at h3
    rw [← h3, hedge, P.edge_edge, hφ, ← dart_turnOver (by omega)] at h2
    rwa [show A.rim.length - g = A.rim.length - 1 - (g - 1) by omega]

end Disc

end RefinedNotions.JonesUnknot
