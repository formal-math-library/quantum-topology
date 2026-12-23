/-
The crossings and slots of a bigon placed into a diagram, on the code of the composite.
-/
import Canon.Bridge.Proofs.BarNatan.CompositeSlots
import Canon.Other.Proofs.Knot.Diagram.Reidemeister

/-!
# A bigon on the code of a composite

The crossings of a composite keep the directions and heights that they have in their pieces, so
a slot of the code is read from the piece.  The two crossings of a bigon in the hole `0` come
first, and they are the corners of a removable bigon of the code.

## Main results

* `BarNatan.OrientedPlanarArcCode.isBigon_composite`: the bigon of the code.
-/

namespace BarNatan

open ArcDiagram

/-- The numbers of a family, the first member first: a member `0`. -/
theorem finSigmaFinEquiv_zero_val {d : ℕ} {n : Fin (d + 1) → ℕ} (c : Fin (n 0)) :
    (finSigmaFinEquiv (⟨0, c⟩ : Σ i, Fin (n i)) : ℕ) = c := by
  simp [finSigmaFinEquiv_apply]

namespace OrientedPlanarArcCode

section Active

variable {d : ℕ} {ss : Fin d → List Bool} {a c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (OrientedTangleDiagram.bigon a c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.bigon a c) T))) ≃
    D.SeamLoop (withActive (OrientedTangleDiagram.bigon a c) T))
  (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.bigon a c) T) J)

/-- The corner `k` of the bigon among the crossings of the composite. -/
def bigonCorner (k : Fin 2) :
    Fin (D.composite (withActive (OrientedTangleDiagram.bigon a c) T) J ν hJ).numCrossings :=
  finSigmaFinEquiv (⟨0, k⟩ : Σ i,
    Fin (withActive (OrientedTangleDiagram.bigon a c) T i).numCrossings)

/-- The slot at the first corner at which the side of the bigon under both crossings starts. -/
def bigonSlotA (c : Bool) : Fin 4 := if c then 2 else 0

/-- The slot at the second corner at which that side ends. -/
def bigonSlotB (c : Bool) : Fin 4 := if c then 0 else 2

/-- The slots of the darts at the corners of the bigon. -/
theorem dartSlot_bigonCorner (p : Fin 4) :
    (D.composite (withActive (OrientedTangleDiagram.bigon a c) T) J ν hJ).dartSlot
        (D.bigonCorner T J ν hJ 0) p = (D.bigonCorner T J ν hJ 0, bigonSlotA c + (p - 3)) ∧
      (D.composite (withActive (OrientedTangleDiagram.bigon a c) T) J ν hJ).dartSlot
        (D.bigonCorner T J ν hJ 1) p = (D.bigonCorner T J ν hJ 1, bigonSlotB c + p) := by
  have key : ∀ (a c : Bool) (p : Fin 4),
      p - inPosition
        ((OrientedTangleDiagram.bigon a c).oddOver (0 : Fin 2))
        ((OrientedTangleDiagram.bigon a c).start (Sum.inr ⟨(0 : Fin 2), 0⟩))
        ((OrientedTangleDiagram.bigon a c).start (Sum.inr ⟨(0 : Fin 2), 1⟩)) =
          bigonSlotA c + (p - 3) ∧
      p - inPosition
        ((OrientedTangleDiagram.bigon a c).oddOver (1 : Fin 2))
        ((OrientedTangleDiagram.bigon a c).start (Sum.inr ⟨(1 : Fin 2), 0⟩))
        ((OrientedTangleDiagram.bigon a c).start (Sum.inr ⟨(1 : Fin 2), 1⟩)) =
          bigonSlotB c + p := by
    decide +kernel
  constructor
  · refine (D.dartSlot_composite _ J ν hJ 0 (0 : Fin 2) p).trans ?_
    exact congrArg (Prod.mk _) (key a c p).1
  · refine (D.dartSlot_composite _ J ν hJ 0 (1 : Fin 2) p).trans ?_
    exact congrArg (Prod.mk _) (key a c p).2

/-- The two crossings of the bigon are the corners of a bigon of the code, whose side from
`bigonSlotA` is under at both. -/
theorem isBigon_composite :
    (D.composite (withActive (OrientedTangleDiagram.bigon a c) T) J ν hJ).linkCode.IsBigon
      (D.bigonCorner T J ν hJ 0) (D.bigonCorner T J ν hJ 1) (bigonSlotA c) (bigonSlotB c) ∧
        (bigonSlotA c : ℕ) % 2 = 0 := by
  have hedge : ∀ p p' : Fin 4, (OrientedTangleDiagram.bigon a c).arcs.pair
      (Sum.inr ⟨(0 : Fin 2), p⟩) = Sum.inr ⟨(1 : Fin 2), p'⟩ →
      (D.composite (withActive (OrientedTangleDiagram.bigon a c) T) J ν hJ).linkCode.edge
        (D.bigonCorner T J ν hJ 0, bigonSlotA c + (p - 3)) =
          (D.bigonCorner T J ν hJ 1, bigonSlotB c + p') := by
    intro p p' h
    erw [← (D.dartSlot_bigonCorner T J ν hJ p).1, ← (D.dartSlot_bigonCorner T J ν hJ p').2]
    have he := D.subst_pair_of_pair (withActive (OrientedTangleDiagram.bigon a c) T) 0
      (0 : Fin 2) (1 : Fin 2) p p' h
    exact D.edge_dartSlot_subst (withActive (OrientedTangleDiagram.bigon a c) T) J ν hJ he
  have hpar : ∀ c : Bool, (bigonSlotA c : ℕ) % 2 = (bigonSlotB c : ℕ) % 2 ∧
      (bigonSlotA c : ℕ) % 2 = 0 ∧
      bigonSlotA c + ((3 : Fin 4) - 3) = bigonSlotA c ∧ bigonSlotB c + 0 = bigonSlotB c ∧
      bigonSlotA c + ((2 : Fin 4) - 3) = bigonSlotA c + 3 := by decide
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hpar c
  refine ⟨⟨?_, ?_, ?_, h₁⟩, h₂⟩
  · intro h
    have := eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective h)).2
    exact absurd this (show ¬(0 : Fin 2) = 1 by decide)
  · have := hedge 3 0 ((show ∀ a c : Bool, (OrientedTangleDiagram.bigon a c).arcs.pair
      (Sum.inr ⟨(0 : Fin 2), 3⟩) = Sum.inr ⟨(1 : Fin 2), 0⟩ by decide +kernel) a c)
    rwa [h₃, h₄] at this
  · have := hedge 2 1 ((show ∀ a c : Bool, (OrientedTangleDiagram.bigon a c).arcs.pair
      (Sum.inr ⟨(0 : Fin 2), 2⟩) = Sum.inr ⟨(1 : Fin 2), 1⟩ by decide +kernel) a c)
    rwa [h₅] at this

end Active

end OrientedPlanarArcCode

end BarNatan
