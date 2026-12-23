/-
The circles of the Heegaard diagram of bridge data in strips.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.UpperSheets
import Canon.Lemmas.FloerAnalysis.BDC.CubeDiagram.StripLoops
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripLayout

/-!
# The circles over a layout in strips

Over bridge data in strips the circles are the preimages of the lower arcs which carry no loop and
of the long upper arcs, one of each left out, of the short upper arc before each crossing on the
under strand, and one lift of each loop.  The lifts are named by the two sheets off the upper
arcs.  Going down a strip from infinity on sheet zero the sheet changes at each level; each loop
is lifted to the sheet which this descent does not take where it leaves the loop.  The two loops
next to the crossing, which the descent does not meet, take different sheets.

## Main definitions

* `FloerAnalysis.BDC.StripLayout.IsStripCircles`: the circles in the strips.
* `FloerAnalysis.BDC.StripLayout.upperSheet`, `FloerAnalysis.BDC.StripLayout.gapSheet`: the
  sheets of the lifts.
-/

open Set Manifold BranchedCover.BridgeModel

noncomputable section

namespace FloerAnalysis.BDC.StripLayout

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X)

/-- The point of the equator with given coordinates in a strip. -/
def stripPoint (x : X) (z : ℂ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  equatorPoint (L.place x z)

/-- The point of the equator opposite the middle of the plane. -/
def pole : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ClosedBall.hemisphere 1 (ClosedBall.mk (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (by simp))

theorem equatorPoint_ne_pole (z : ℂ) : equatorPoint z ≠ pole := fun h => by
  have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2)
    (congrArg ClosedBall.val (ClosedBall.hemisphere_injective 1 h))
  simp only [ClosedBall.val_mk, PiLp.single_apply, if_true] at this
  linarith [dir_two_neg z]

theorem pole_mem_upperOff : pole ∈ L.data.upperOff :=
  ⟨mem_equator_iff.2 ⟨_, by rw [ClosedBall.val_mk]; simp, rfl⟩,
    fun ⟨z, _, e⟩ => equatorPoint_ne_pole z e⟩

/-- A sheet by the parity of a number. -/
def parity (k : ℕ) : Fin 2 :=
  ⟨k % 2, Nat.mod_lt k two_pos⟩

/-- The sheet of the lift of the loop of a short upper arc, in a strip with `n` levels. -/
def upperSheet {n : ℕ} : UpperRole n → Fin 2
  | .west => parity (n + 1)
  | .east => parity n
  | .south => parity n
  | .north => parity (n + 1)
  | .mid j => parity (n - (j : ℕ))

/-- The sheet of the lift of the loop of the short lower arc before the crossing, in the quadrant
of a point. -/
def gapSheet (e : ℤˣ) (n : ℕ) (z : ℂ) : Fin 2 :=
  parity (n + 1 + (if 0 < ((e : ℤ) : ℝ) * z.im then 0 else 1) + if 0 < z.re then 1 else 0)

/-- The lower arc left out: the leg before the root crossing on its under strand. -/
def rootLower (root : X) : Fin (g + 1) :=
  L.lowerIdx ⟨root, .leg 3⟩

/-- The upper arc left out, beyond that leg. -/
def rootUpper (root : X) : Fin (g + 1) :=
  L.outerIdx ⟨root, .leg 3⟩

variable {Y : Type*} [TopologicalSpace Y] (π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  (root : X) (s : Fin 2 → C(L.data.upperOff, Y))

/-- The circles of a layout in strips, as sets over the strips. -/
structure IsStripCircles (α β : Fin g → Circle → Y) : Prop where
  alpha_arc : ∀ i, i ≠ L.rootLower root → (∀ x, i ≠ L.lowerIdx ⟨x, .gap⟩) → ∀ y,
    π y ∈ equatorPoint '' L.data.lower i → y ∈ ⋃ a, range (α a)
  alpha_over : ∀ y ∈ ⋃ a, range (α a), ∃ x z, π y = L.stripPoint x z ∧
    (z ∈ gapRim ∨ ∃ r, r ≠ LowerRole.gap ∧ L.lowerIdx ⟨x, r⟩ ≠ L.rootLower root ∧
      z ∈ lowerArc (L.turn x) (n := L.num x) r)
  alpha_rim : ∀ x, ∀ z ∈ gapRim, ∀ hz : L.stripPoint x z ∈ L.data.upperOff,
    ∀ y, π y = L.stripPoint x z →
      (y ∈ ⋃ a, range (α a) ↔ y = s (gapSheet (L.turn x) (L.num x) z) ⟨_, hz⟩)
  beta_arc : ∀ i, i ≠ L.rootUpper root →
    (∀ x r, r ≠ UpperRole.south → i ≠ L.upperIdx ⟨x, r⟩) → ∀ y,
    π y ∈ equatorPoint '' L.data.upper i → y ∈ ⋃ a, range (β a)
  beta_over : ∀ y ∈ ⋃ a, range (β a),
    (∃ i, i ≠ L.rootUpper root ∧ (∀ x r, r ≠ UpperRole.south → i ≠ L.upperIdx ⟨x, r⟩) ∧
      π y ∈ equatorPoint '' L.data.upper i) ∨
    ∃ x r z, r ≠ UpperRole.south ∧ z ∈ upperRim (L.turn x) (n := L.num x) r ∧
      π y = L.stripPoint x z
  beta_rim : ∀ x r, r ≠ UpperRole.south → ∀ z ∈ upperRim (L.turn x) (n := L.num x) r,
    ∀ hz : L.stripPoint x z ∈ L.data.upperOff, ∀ y, π y = L.stripPoint x z →
      (y ∈ ⋃ a, range (β a) ↔ y = s (upperSheet r) ⟨_, hz⟩)

end FloerAnalysis.BDC.StripLayout
