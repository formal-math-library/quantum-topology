/-
The surface between two states depends on its joins through the classes that they generate.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.PlaceJoined
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.BoundaryCurves

/-!
# Joins that generate one equivalence give one surface

The regions of a surface between two states are the classes that the intervals and the joins
generate.  A join between two points may therefore be replaced by a chain of joins and of steps
along the strands of the states, in particular by a chain through the places of the points.

## Main results

* `Canon.ClarkMorrisonWalker.stateSurface_congr_regionPoints`: joins within the classes of each
  other;
* `Canon.ClarkMorrisonWalker.stateSurface_congr_placeJoined`: relations that connect the same
  points through places.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open LinkHomology Sum Relation

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)}
  {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
  (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate)
  {join join' : EndPoint D D' → EndPoint D D' → Prop}

/-- The atoms at points of one class are in one region. -/
theorem eqvGen_endAtom_of_regionPoints {z z' : EndPoint D D'}
    (hzz : regionPoints B B' join z z') : ∀ {c c'}, EndLiesOn B B' z c → EndLiesOn B B' z' c' →
      EqvGen (fun u v => IntervalStep h.seamOf u v ∨ ∃ p q a b, join p q ∧ EndLiesOn B B' p a ∧
        EndLiesOn B B' q b ∧ endAtom B B' h.seamOf a = u ∧ endAtom B B' h.seamOf b = v)
        (endAtom B B' h.seamOf c) (endAtom B B' h.seamOf c') := by
  have hcurve : ∀ {z z' : EndPoint D D'} {c c'}, curvePoints B B' mate z z' →
      EndLiesOn B B' z c → EndLiesOn B B' z' c' →
      EqvGen (fun u v => IntervalStep h.seamOf u v ∨ ∃ p q a b, join p q ∧ EndLiesOn B B' p a ∧
        EndLiesOn B B' q b ∧ endAtom B B' h.seamOf a = u ∧ endAtom B B' h.seamOf b = v)
        (endAtom B B' h.seamOf c) (endAtom B B' h.seamOf c') := fun hc hz hz' =>
    EqvGen.mono (fun _ _ => Or.inl) _ _ ((curvePoints_iff h hz hz').1 hc)
  induction hzz with
  | rel z z' e =>
    intro c c' hz hz'
    rcases e with ⟨P, P', hP, hP', hc⟩ | ⟨P, P', hP, hP', hc⟩ | ⟨w, w', hw, hw', hj⟩
    · obtain rfl : z = inl P := by rcases z with x | x <;> simp [lowerEnd] at hP ⊢; exact hP
      obtain rfl : z' = inl P' := by rcases z' with x | x <;> simp [lowerEnd] at hP' ⊢; exact hP'
      exact hcurve (.rel _ _ (show CurveLink B B' mate (inl P) (inl P') from .inl hc)) hz hz'
    · obtain rfl : z = inr P := by rcases z with x | x <;> simp [upperEnd] at hP ⊢; exact hP
      obtain rfl : z' = inr P' := by rcases z' with x | x <;> simp [upperEnd] at hP' ⊢; exact hP'
      exact hcurve (.rel _ _ (show CurveLink B B' mate (inr P) (inr P') from .inl hc)) hz hz'
    · obtain rfl := isEndAt_iff.1 hw
      obtain rfl := isEndAt_iff.1 hw'
      exact .rel _ _ (.inr ⟨_, _, c, c', hj, hz, hz', rfl, rfl⟩)
  | refl z => exact fun hz hz' => hcurve (Setoid.refl' _ _) hz hz'
  | symm _ _ _ ih => exact fun hz hz' => .symm _ _ (ih hz' hz)
  | trans z₁ z₂ z₃ _ _ ih ih' =>
    intro c c' hz hz'
    obtain ⟨c₂, h₂⟩ : ∃ c₂, EndLiesOn B B' z₂ c₂ := by
      rcases z₂ with P | P
      · obtain ⟨a, ha⟩ := exists_liesOn B P
        exact ⟨inl a, ha⟩
      · obtain ⟨a, ha⟩ := exists_liesOn B' P
        exact ⟨inr a, ha⟩
    exact .trans _ _ _ (ih hz h₂) (ih' h₂ hz')

/-- Joins within the classes of each other give one surface. -/
theorem stateSurface_congr_regionPoints
    (h₁ : ∀ p q, join p q → regionPoints B B' join' p q)
    (h₂ : ∀ p q, join' p q → regionPoints B B' join p q) :
    stateSurface h join = stateSurface h join' := by
  unfold stateSurface DisorientedSurface.ofLinks
  congr 1
  funext u
  ext v
  simp only [DisorientedSurface.linkPiece, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> intro huv <;> induction huv with
  | rel u v huv =>
    rcases huv with huv | ⟨p, q, a, b, hpq, ha, hb, rfl, rfl⟩
    · exact .rel _ _ (.inl huv)
    · first
        | exact eqvGen_endAtom_of_regionPoints h (h₁ p q hpq) ha hb
        | exact eqvGen_endAtom_of_regionPoints h (h₂ p q hpq) ha hb
  | refl u => exact .refl u
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The joins of a relation between the points of two codes. -/
abbrev relationJoin
    (r : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)
    (z z' : EndPoint D D') : Prop :=
  ∃ p q, z = inl p ∧ z' = inr q ∧ r p q

/-- Points connected through places and links are in one class. -/
theorem regionPoints_of_placeJoined
    {r : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
    {z z' : EndPoint D D'} (hz : _root_.ClarkMorrisonWalker.PlaceJoined r z z') :
    regionPoints B B' (relationJoin r) z z' := by
  induction hz with
  | rel z z' e =>
    rcases e with e | e
    · rcases e with ⟨e⟩ | ⟨e⟩
      · rcases e with rfl | ⟨x, rfl, rfl⟩
        · exact Setoid.refl' _ _
        · exact .rel _ _ (.inl ⟨_, _, rfl, rfl, Setoid.symm' _ (cutSetoid_edge x)⟩)
      · rcases e with rfl | ⟨x, rfl, rfl⟩
        · exact Setoid.refl' _ _
        · exact .rel _ _ (.inr (.inl ⟨_, _, rfl, rfl, Setoid.symm' _ (cutSetoid_edge x)⟩))
    · exact .rel _ _ (.inr (.inr ⟨z, z', isEndAt_iff.2 rfl, isEndAt_iff.2 rfl, e⟩))
  | refl z => exact Setoid.refl' _ _
  | symm _ _ _ ih => exact Setoid.symm' _ ih
  | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- Relations that connect the same points through places give one surface. -/
theorem stateSurface_congr_placeJoined
    {r r' : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop}
    (hr : ∀ u v, _root_.ClarkMorrisonWalker.PlaceJoined r u v ↔
      _root_.ClarkMorrisonWalker.PlaceJoined r' u v) :
    stateSurface h (relationJoin r) = stateSurface h (relationJoin r') :=
  stateSurface_congr_regionPoints h
    (fun _ _ hj => regionPoints_of_placeJoined ((hr _ _).1 (.rel _ _ (.inr hj))))
    fun _ _ hj => regionPoints_of_placeJoined ((hr _ _).2 (.rel _ _ (.inr hj)))

end Canon.ClarkMorrisonWalker
