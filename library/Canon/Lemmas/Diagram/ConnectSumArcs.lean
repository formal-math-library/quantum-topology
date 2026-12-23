/-
The arcs of the connected sum of two diagram codes along two arcs.
-/
import Canon.Diagram.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The arcs of a connected sum of diagram codes

Two diagram codes `D₁`, `D₂` with a chosen dart `a` of `D₁` and `b` of `D₂` are put side by side,
the arc of `D₁` through `a` and the arc of `D₂` through `b` are cut, and the four loose ends are
joined crosswise, `a` to the far end of the arc of `b` and `b` to the far end of the arc of `a`.
This file holds the darts and the arcs of the result; the code `Diagram.PD.connectSum` itself is
in `Canon.Lemmas.Diagram.ConnectSum`.

## Main definitions

* `Diagram.PD.sumDart`: the darts of the two codes side by side.
* `Diagram.PD.connectSumEdge`: the arcs of the connected sum, on the darts of the two codes.
* `Diagram.PD.connectSumArcs`: the same arcs, on the darts at the crossings of the sum.
-/

namespace Diagram

namespace PD

variable (D₁ D₂ : PD)

/-- The darts of two codes, as the darts at the crossings of the two codes put side by side: the
crossings of the first code come first. -/
def sumDart : D₁.Dart ⊕ D₂.Dart ≃ Fin (D₁.numCrossings + D₂.numCrossings) × ZMod 4 :=
  (Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl _))

/-- A dart of the first code, among the darts of the two codes side by side. -/
theorem sumDart_inl (d : D₁.Dart) :
    sumDart D₁ D₂ (Sum.inl d) = (Fin.castAdd D₂.numCrossings d.1, d.2) := rfl

/-- A dart of the second code, among the darts of the two codes side by side. -/
theorem sumDart_inr (d : D₂.Dart) :
    sumDart D₁ D₂ (Sum.inr d) = (Fin.natAdd D₁.numCrossings d.1, d.2) := rfl

/-- A dart at one of the first crossings is a dart of the first code. -/
theorem sumDart_symm_castAdd (c : D₁.Crossing) (i : ZMod 4) :
    (sumDart D₁ D₂).symm (Fin.castAdd D₂.numCrossings c, i) = Sum.inl (c, i) := by
  rw [Equiv.symm_apply_eq]
  rfl

/-- A dart at one of the last crossings is a dart of the second code. -/
theorem sumDart_symm_natAdd (c : D₂.Crossing) (i : ZMod 4) :
    (sumDart D₁ D₂).symm (Fin.natAdd D₁.numCrossings c, i) = Sum.inr (c, i) := by
  rw [Equiv.symm_apply_eq]
  rfl

/-- Turning to the next dart around a crossing, among the darts of the two codes side by side. -/
theorem sumDart_symm_add (c : Fin (D₁.numCrossings + D₂.numCrossings)) (i j : ZMod 4) :
    (sumDart D₁ D₂).symm (c, i + j) =
      Sum.map (fun d : D₁.Dart => (d.1, d.2 + j)) (fun d : D₂.Dart => (d.1, d.2 + j))
        ((sumDart D₁ D₂).symm (c, i)) := by
  induction c using Fin.addCases with
  | left c => rw [sumDart_symm_castAdd, sumDart_symm_castAdd]; rfl
  | right c => rw [sumDart_symm_natAdd, sumDart_symm_natAdd]; rfl

variable {D₁ D₂}

/-- The arcs of the connected sum, on the darts of the two codes side by side: the arc through
`a` and the arc through `b` are cut and joined crosswise; the other arcs are kept. -/
def connectSumEdge (a : D₁.Dart) (b : D₂.Dart) : D₁.Dart ⊕ D₂.Dart → D₁.Dart ⊕ D₂.Dart
  | Sum.inl d => if d = a then Sum.inr (D₂.edge b) else if d = D₁.edge a then Sum.inr b
      else Sum.inl (D₁.edge d)
  | Sum.inr d => if d = b then Sum.inl (D₁.edge a) else if d = D₂.edge b then Sum.inl a
      else Sum.inr (D₂.edge d)

/-- Following an arc of the connected sum from its second end returns to its first end. -/
theorem connectSumEdge_involutive (a : D₁.Dart) (b : D₂.Dart) :
    Function.Involutive (connectSumEdge a b) := by
  rintro (d | d)
  · by_cases h1 : d = a
    · subst h1
      simp [connectSumEdge, D₂.edge_ne]
    · by_cases h2 : d = D₁.edge a
      · subst h2
        simp [connectSumEdge, D₁.edge_ne]
      · have h3 : D₁.edge d ≠ a := fun h => h2 (by rw [← h, D₁.edge_edge])
        have h4 : D₁.edge d ≠ D₁.edge a := fun h => h1 (by
          rw [← D₁.edge_edge d, h, D₁.edge_edge])
        simp [connectSumEdge, h1, h2, h3, h4, D₁.edge_edge]
  · by_cases h1 : d = b
    · subst h1
      simp [connectSumEdge, D₁.edge_ne]
    · by_cases h2 : d = D₂.edge b
      · subst h2
        simp [connectSumEdge, D₂.edge_ne]
      · have h3 : D₂.edge d ≠ b := fun h => h2 (by rw [← h, D₂.edge_edge])
        have h4 : D₂.edge d ≠ D₂.edge b := fun h => h1 (by
          rw [← D₂.edge_edge d, h, D₂.edge_edge])
        simp [connectSumEdge, h1, h2, h3, h4, D₂.edge_edge]

/-- The two ends of an arc of the connected sum are different darts. -/
theorem connectSumEdge_ne (a : D₁.Dart) (b : D₂.Dart) (x : D₁.Dart ⊕ D₂.Dart) :
    connectSumEdge a b x ≠ x := by
  rcases x with d | d
  · by_cases h1 : d = a
    · simp [connectSumEdge, h1]
    · by_cases h2 : d = D₁.edge a
      · simp [connectSumEdge, h2, D₁.edge_ne]
      · simp [connectSumEdge, h1, h2, D₁.edge_ne]
  · by_cases h1 : d = b
    · simp [connectSumEdge, h1]
    · by_cases h2 : d = D₂.edge b
      · simp [connectSumEdge, h2, D₂.edge_ne]
      · simp [connectSumEdge, h1, h2, D₂.edge_ne]

/-- The arcs of the connected sum, on the darts at the crossings of the two codes side by side:
these are the arcs of the code `Diagram.PD.connectSum`. -/
def connectSumArcs (a : D₁.Dart) (b : D₂.Dart)
    (d : Fin (D₁.numCrossings + D₂.numCrossings) × ZMod 4) :
    Fin (D₁.numCrossings + D₂.numCrossings) × ZMod 4 :=
  sumDart D₁ D₂ (connectSumEdge a b ((sumDart D₁ D₂).symm d))

/-- The arcs of the connected sum, through the darts of the two codes side by side. -/
theorem connectSumArcs_sumDart (a : D₁.Dart) (b : D₂.Dart) (x : D₁.Dart ⊕ D₂.Dart) :
    connectSumArcs a b (sumDart D₁ D₂ x) = sumDart D₁ D₂ (connectSumEdge a b x) := by
  rw [connectSumArcs, Equiv.symm_apply_apply]

/-- Following an arc of the connected sum from its second end returns to its first end. -/
theorem connectSumArcs_connectSumArcs (a : D₁.Dart) (b : D₂.Dart)
    (d : Fin (D₁.numCrossings + D₂.numCrossings) × ZMod 4) :
    connectSumArcs a b (connectSumArcs a b d) = d := by
  rw [connectSumArcs, connectSumArcs, Equiv.symm_apply_apply, connectSumEdge_involutive a b,
    Equiv.apply_symm_apply]

/-- The two ends of an arc of the connected sum are different darts. -/
theorem connectSumArcs_ne (a : D₁.Dart) (b : D₂.Dart)
    (d : Fin (D₁.numCrossings + D₂.numCrossings) × ZMod 4) : connectSumArcs a b d ≠ d := by
  intro h
  rw [connectSumArcs, ← Equiv.eq_symm_apply] at h
  exact connectSumEdge_ne a b _ h

/-- The arc that leaves the first code at `a` ends in the second code, where the arc through `b`
ended. -/
theorem connectSumEdge_inl_self (a : D₁.Dart) (b : D₂.Dart) :
    connectSumEdge a b (Sum.inl a) = Sum.inr (D₂.edge b) := by
  simp [connectSumEdge]

/-- The far end of the arc through `a` is joined to `b`. -/
theorem connectSumEdge_inl_edge (a : D₁.Dart) (b : D₂.Dart) :
    connectSumEdge a b (Sum.inl (D₁.edge a)) = Sum.inr b := by
  simp [connectSumEdge, D₁.edge_ne]

/-- The arcs of the first code other than the arc through `a` are kept. -/
theorem connectSumEdge_inl_of_ne (a : D₁.Dart) (b : D₂.Dart) {d : D₁.Dart} (h1 : d ≠ a)
    (h2 : d ≠ D₁.edge a) : connectSumEdge a b (Sum.inl d) = Sum.inl (D₁.edge d) := by
  simp [connectSumEdge, h1, h2]

/-- The arc that leaves the second code at `b` ends in the first code, where the arc through `a`
ended. -/
theorem connectSumEdge_inr_self (a : D₁.Dart) (b : D₂.Dart) :
    connectSumEdge a b (Sum.inr b) = Sum.inl (D₁.edge a) := by
  simp [connectSumEdge]

/-- The far end of the arc through `b` is joined to `a`. -/
theorem connectSumEdge_inr_edge (a : D₁.Dart) (b : D₂.Dart) :
    connectSumEdge a b (Sum.inr (D₂.edge b)) = Sum.inl a := by
  simp [connectSumEdge, D₂.edge_ne]

/-- The arcs of the second code other than the arc through `b` are kept. -/
theorem connectSumEdge_inr_of_ne (a : D₁.Dart) (b : D₂.Dart) {d : D₂.Dart} (h1 : d ≠ b)
    (h2 : d ≠ D₂.edge b) : connectSumEdge a b (Sum.inr d) = Sum.inr (D₂.edge d) := by
  simp [connectSumEdge, h1, h2]

end PD

end Diagram
