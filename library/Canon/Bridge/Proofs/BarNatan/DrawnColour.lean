import Canon.Bridge.Proofs.BarNatan.StepData
import Canon.Bridge.Proofs.Knot.Movie.Frame
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.StepColour

/-!
# The left colouring of a drawn diagram

The winding colour of a drawn diagram is a left colouring of its code, a change of drawing keeps
it, and a step that a movie sweeps out keeps it away from the change.

## Main results

* `Canon.LinkHomology.isLeftColouring_windingColour`;
* `Canon.LinkHomology.MovieStep.IsSweptOut.compat_windingColour`;
* `Knot.Frame.leftColour`: the colouring of a frame.
-/

noncomputable section

open Set

namespace Canon

open LinkHomology

namespace LinkHomology

open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram}

/-- A canonical colouring at the oriented resolution is a left colouring. -/
theorem IsCanonicalColour.isLeftColouring {c : PointColouring D}
    (h : IsCanonicalColour D (ofLinkDiagram D).orientedLayer.1 c) : D.IsLeftColouring c where
  edge := h.edge
  turn := by
    rintro ⟨k, s⟩
    suffices key : ∀ B : Finset (Fin D.numCrossings), IsCanonicalColour D B c →
        (k ∈ B ↔ D.isPositive k = false) →
        ∀ s, c (.inl (k, s + 1)) = !((c (.inl (k, s)) ^^ D.isOutgoing (k, s)) ^^
          D.isOutgoing (k, s + 1)) from
      key _ h (Finset.mem_filter_univ (p := fun i => D.isPositive i = false) k) s
    intro B hB hmem s
    have h₀ := hB.smoothPartner (k, 0)
    have h₂ := hB.smoothPartner (k, 2)
    have hne := hB.ne k
    cases hp : D.isPositive k <;> simp [UnorientedDiagram.smoothPartner, hmem, hp] at h₀ h₂ <;>
      fin_cases s <;> simp [LinkDiagram.isOutgoing, hp] <;> revert h₀ h₂ hne <;>
      cases c (.inl (k, 0)) <;> cases c (.inl (k, 1)) <;> cases c (.inl (k, 2)) <;>
      cases c (.inl (k, 3)) <;> simp

/-- The winding colour of a drawn diagram is a left colouring. -/
theorem isLeftColouring_windingColour (X : DrawnDiagram) :
    X.diagram.IsLeftColouring (windingColour X) :=
  (isCanonicalColour_windingColour X).isLeftColouring

namespace ReidemeisterThreeData

variable (M : ReidemeisterThreeData D D')

/-- A side point of the triangle is one of the listed sides or the other end of one. -/
theorem mem_oldSides_of_isSidePoint {x : Fin D.numCrossings × Fin 4} (h : M.IsSidePoint (.inl x)) :
    x ∈ (ReidemeisterMove.three M).oldSides ∨ D.edge x ∈ (ReidemeisterMove.three M).oldSides := by
  obtain ⟨l, hl, he⟩ := h
  obtain rfl := Sum.inl_injective he
  have hs := M.side_localSlot l hl
  obtain ⟨e00, e01, -, -, -, e11, e12, -, e20, e21, -, -⟩ := M.localSlot_eq
  have hmem : ∀ m : Fin 3 × Fin 4, m = (0, 1) ∨ m = (1, 2) ∨ m = (2, 1) →
      M.localSlot m ∈ (ReidemeisterMove.three M).oldSides := by
    rintro m (rfl | rfl | rfl) <;>
      simp [ReidemeisterMove.oldSides, e01, e12, e21]
  rw [hs]
  have key : ∀ m : Fin 3 × Fin 4, Triangle.side m ≠ m →
      (m = (0, 1) ∨ m = (1, 2) ∨ m = (2, 1)) ∨
        Triangle.side m = (0, 1) ∨ Triangle.side m = (1, 2) ∨ Triangle.side m = (2, 1) := by
    decide
  exact (key l hl).imp (hmem l) (hmem _)

variable {M}

/-- Colours that agree off the triangle agree as the comparison of steps asks. -/
theorem AgreesOffTriangle.compatThree {c : PointColouring D} {c' : PointColouring D'}
    (h : M.AgreesOffTriangle c c') : ReidemeisterMove.CompatThree M c c' :=
  ⟨fun _ hx hx' => h _ fun hs => (M.mem_oldSides_of_isSidePoint hs).elim hx hx',
    fun _ => h _ fun ⟨_, _, he⟩ => Sum.inr_ne_inl he⟩

end ReidemeisterThreeData

/-- Colours kept by a Reidemeister move agree away from it. -/
theorem ReidemeisterMove.KeepsColours.compat {m : ReidemeisterMove D D'} {c : PointColouring D}
    {c' : PointColouring D'} {S : Finset (Fin D.numCrossings)} (hc : IsColoured D S c)
    (h : m.KeepsColours c c') : m.Compat c c' := by
  cases m with
  | one M => exact h
  | two M =>
    refine ⟨fun x => ReidemeisterTwoData.AgreesOffBigon.hold h hc x, fun k q hq hout => ?_⟩
    refine h S hc (.inr k) q ?_ ?_
    · rintro ⟨y, rfl, hy⟩
      have hA : (M.crossingA, M.s) ∈ (ReidemeisterMove.two M).newSides := by
        simp [ReidemeisterMove.newSides]
      have hB : (M.crossingA, M.s + 3) ∈ (ReidemeisterMove.two M).newSides := by
        simp [ReidemeisterMove.newSides]
      rcases hy with rfl | rfl | rfl | rfl
      · exact (hout _ hA).1 rfl
      · exact (hout _ hB).1 rfl
      · exact (hout _ hA).2 (by rw [M.edge_s])
      · exact (hout _ hB).2 (by rw [M.edge_s_add_three])
    · have hA := M.crossingA_not_mem_liftState S
      have hB := M.crossingB_mem_liftState S
      have hA₀ : M.crossingA ∉ ({M.crossingB} : Finset (Fin D'.numCrossings)) := by
        simp [M.crossingA_ne_crossingB]
      show markedCircle (M.freeCircle k) (M.liftState S) = markedCircle q (M.liftState S)
      rcases hf : M.freeCircle k with y | i <;> rw [hf] at hq
      · rcases q with z | j
        · have hl := M.isLost_freeCircle hf
          rw [markedCircle_inl_eq_iff] at hq ⊢
          exact (M.stateSetoid_of_isLost hA hB hl).2
            ((M.stateSetoid_of_isLost hA₀ (Finset.mem_singleton_self _) hl).1 hq.symm)
        · exact absurd hq (markedCircle_inr_ne_inl _ _ _)
      · obtain rfl := (markedCircle_inr_eq_iff _).1 hq.symm
        rfl
  | three M => exact ReidemeisterThreeData.AgreesOffTriangle.compatThree h
  | mirrorThree M => exact ReidemeisterThreeData.AgreesOffTriangle.compatThree h

/-- Colours kept by a step agree away from the change. -/
theorem MovieStep.KeepsColours.compat {step : MovieStep D D'} {c : PointColouring D}
    {c' : PointColouring D'} {S : Finset (Fin D.numCrossings)}
    {S' : Finset (Fin D'.numCrossings)} (hc : IsColoured D S c) (hc' : IsColoured D' S' c')
    (h : step.KeepsColours c c') : step.Compat c c' := by
  cases step with
  | relabel M => exact h
  | move m => exact ReidemeisterMove.KeepsColours.compat hc h
  | unmove m => exact ReidemeisterMove.KeepsColours.compat hc' h
  | birth D => exact h
  | death D => exact h
  | saddle _ b =>
    exact ⟨fun p => h p _ (.inl rfl),
      (h _ _ (.inr ⟨.inl rfl, .inl rfl⟩)).symm.trans (h _ _ (.inr ⟨.inr rfl, .inl rfl⟩)),
      (h _ _ (.inr ⟨.inl rfl, .inl rfl⟩)).trans (h _ _ (.inr ⟨.inl rfl, .inr rfl⟩)).symm⟩

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {V : D.Drawing L}
  {V' : D'.Drawing L'} {step : MovieStep D D'}

/-- The winding colours at the two ends of a swept out step agree away from the change. -/
theorem MovieStep.IsSweptOut.compat_windingColour (h : step.IsSweptOut T a b V V') (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L') :
    step.Compat (windingColour ⟨L, D, V⟩) (windingColour ⟨L', D', V'⟩) :=
  (h.keepsColours_windingColour hab hsub hL hL').compat
    (isCanonicalColour_windingColour ⟨L, D, V⟩).toIsColoured
    (isCanonicalColour_windingColour ⟨L', D', V'⟩).toIsColoured

end LinkHomology

end Canon

namespace Knot.Frame

open Canon.LinkHomology

variable {X : Σ P : Diagram.PD, P.Orientation} (F : Frame X)

/-- The drawn diagram of a frame. -/
abbrev drawnDiagram : Canon.DrawnDiagram :=
  ⟨F.link.toPeriodOne, X.1.toLinkDiagram X.2, F.toDrawing⟩

/-- The parity of the winding of the diagram just left of each slot and free circle of a frame. -/
def leftColour : MarkedPoint (X.1.toLinkDiagram X.2).toUnorientedDiagram → Bool :=
  windingColour F.drawnDiagram

/-- The colours on the left in a frame form a left colouring of the translated code. -/
theorem isLeftColouring_leftColour : (X.1.toLinkDiagram X.2).IsLeftColouring F.leftColour :=
  isLeftColouring_windingColour F.drawnDiagram

end Knot.Frame

end
