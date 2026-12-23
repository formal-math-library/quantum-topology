/-
Left colourings as canonical colourings.
-/
import Canon.Bridge.Proofs.BarNatan.StepValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.MovieSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SaddleStep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SwitchedThirdMoveDrawn
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleJoins

/-!
# Left colourings are canonical at the oriented resolution

The colour on the left is constant on the circles of the oriented resolution and changes at every
crossing.  Left colourings that agree away from a step, with the free circles of a second move
marked off the bigon, are kept by the step.

## Main results

* `Canon.LinkDiagram.IsLeftColouring.isCanonicalColour`;
* `Canon.LinkHomology.MovieStep.Compat.keepsColours`.
-/

noncomputable section

namespace Canon

open LinkHomology
open VirtualTangleDiagram (ofLinkDiagram)

variable {D D' : LinkDiagram}

/-- A left colouring is canonical at the oriented resolution. -/
theorem LinkDiagram.IsLeftColouring.isCanonicalColour
    {c : MarkedPoint D.toUnorientedDiagram → Bool} (h : D.IsLeftColouring c) :
    IsCanonicalColour D (ofLinkDiagram D).orientedLayer.1 c where
  edge := h.edge
  smoothPartner := by
    rintro ⟨x, s⟩
    suffices key : ∀ B : Finset (Fin D.numCrossings), (x ∈ B ↔ D.isPositive x = false) →
        c (.inl (D.smoothPartner B (x, s))) = c (.inl (x, s)) from
      key _ (Finset.mem_filter_univ (p := fun i => D.isPositive i = false) x)
    intro B hmem
    have t : ∀ u : Fin 4, c (.inl (x, u + 1)) =
        !((c (.inl (x, u)) ^^ D.isOutgoing (x, u)) ^^ D.isOutgoing (x, u + 1)) :=
      fun u => h.turn (x, u)
    have t₀ := t 0
    have t₁ := t 1
    have t₂ := t 2
    have t₃ := t 3
    cases hp : D.isPositive x <;> fin_cases s <;>
      simp [UnorientedDiagram.smoothPartner, hmem, hp, LinkDiagram.isOutgoing] at t₀ t₁ t₂ t₃ ⊢ <;>
      revert t₀ t₁ t₂ t₃ <;> cases c (.inl (x, 0)) <;> cases c (.inl (x, 1)) <;>
        cases c (.inl (x, 2)) <;> cases c (.inl (x, 3)) <;> simp
  ne x := by
    have := h.opposite (x, 0)
    simp only [UnorientedDiagram.opposite] at this
    rw [show (0 : Fin 4) + 2 = 2 from rfl] at this
    rw [this]
    cases c (.inl (x, 0)) <;> simp

namespace LinkHomology

variable {c : MarkedPoint D.toUnorientedDiagram → Bool}
  {c' : MarkedPoint D'.toUnorientedDiagram → Bool}

/-- Colours that agree off the triangle as the comparison of steps asks do so at all points off
its sides. -/
theorem ReidemeisterMove.CompatThree.agreesOffTriangle {M : ReidemeisterThreeData D D'}
    (h : ReidemeisterMove.CompatThree M c c') : M.AgreesOffTriangle c c' := by
  rintro (x | k) hp
  · have hx := mt (M.isSidePoint_iff_mem_oldSides x).2 hp
    exact h.1 x (fun e => hx (.inl e)) fun e => hx (.inr e)
  · exact h.2 k

/-- Left colourings that agree away from a Reidemeister move are kept by it, if in a second move
the points that follow the free circles are off the bigon. -/
theorem ReidemeisterMove.Compat.keepsColours {m : ReidemeisterMove D D'}
    (h : m.Compat c c') (hc : D.IsLeftColouring c) (hc' : D'.IsLeftColouring c')
    (hout : ∀ M, m = .two M → ∀ k x, M.freeCircle k = .inl x → ¬ m.IsNewSide x) :
    m.KeepsColours c c' := by
  cases m with
  | one M => exact h
  | three M => exact ReidemeisterMove.CompatThree.agreesOffTriangle h
  | mirrorThree M => exact ReidemeisterMove.CompatThree.agreesOffTriangle h
  | two M =>
    intro S hS p q hq hpq
    obtain ⟨hold, hfree⟩ := h
    have hB := hc.isCanonicalColour.eq_of_isColoured hS
    obtain ⟨l, hl, hlq⟩ := M.exists_straight_colouring hc'.isCanonicalColour
    have hlift : ∀ (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)),
        IsCanonicalColour D B c → IsCanonicalColour D' B' c' →
          insert M.crossingB (B'.erase M.crossingA) = M.liftState B := fun B B' hk hk' => by
      have hab := M.mem_crossingA_iff hk'
      have hmem : ∀ d, M.old d ∈ B' ↔ d ∈ B := fun d => hk.mem_iff_mem hk' fun s => hold (d, s)
      ext d
      by_cases ha : d = M.crossingA
      · subst ha; simp [M.crossingA_not_mem_liftState, M.crossingA_ne_crossingB]
      by_cases hb : d = M.crossingB
      · subst hb; simp [M.liftState_eq]
      obtain ⟨d, rfl⟩ := M.exists_old_of_ne ha hb
      simp [M.old_mem_liftState, ha, hb, hmem]
    have hl' : IsColoured D' (M.liftState S) l := (congrArg (IsColoured D' · l)
      ((hlift _ _ hc.isCanonicalColour hc'.isCanonicalColour).trans
        (congrArg M.liftState hB).symm)).mp hl
    have hφ : ∀ p, l (M.identify p) = c p := by
      rintro (x | i)
      · refine (hlq _ ?_).trans (hold x)
        rintro ⟨y, hy, hy'⟩
        exact M.not_isInner_old x.1 x.2 (Sum.inl_injective hy ▸ hy')
      · have hside : ∀ y ∈ (ReidemeisterMove.two M).newSides,
            M.freeCircle i ≠ .inl y ∧ M.freeCircle i ≠ .inl (D'.edge y) := fun y hy =>
          ⟨fun e => hout M rfl i y e (.inl hy),
            fun e => hout M rfl i _ e (.inr (by rwa [D'.edge_edge]))⟩
        refine (hlq _ ?_).trans (hfree i _ rfl hside)
        rintro ⟨y, hy, hy'⟩
        have hA : (M.crossingA, M.s) ∈ (ReidemeisterMove.two M).newSides := by
          simp [ReidemeisterMove.newSides]
        have hA' : (M.crossingA, M.s + 3) ∈ (ReidemeisterMove.two M).newSides := by
          simp [ReidemeisterMove.newSides]
        rcases hy' with rfl | rfl | rfl | rfl
        · exact (hside _ hA).1 hy
        · exact (hside _ hA').1 hy
        · exact (hside _ hA).2 (by rw [M.edge_s]; exact hy)
        · exact (hside _ hA').2 (by rw [M.edge_s_add_three]; exact hy)
    refine (hlq q hq).symm.trans (Eq.trans ?_ (hφ p))
    exact ClarkMorrisonWalker.eq_of_markedCircle_eq l hl'.edge hl'.smoothPartner hpq.symm

/-- Left colourings that agree away from a step are kept by it, if in a second move the points
that follow the free circles are off the bigon. -/
theorem MovieStep.Compat.keepsColours {s : MovieStep D D'} (h : s.Compat c c')
    (hc : D.IsLeftColouring c) (hc' : D'.IsLeftColouring c')
    (hout : match s with
      | .move (.two M) | .unmove (.two M) =>
        ∀ k x, M.freeCircle k = .inl x → ¬ (ReidemeisterMove.two M).IsNewSide x
      | _ => True) : s.KeepsColours c c' := by
  cases s with
  | relabel M => exact h
  | move m =>
    exact ReidemeisterMove.Compat.keepsColours h hc hc' fun M e => by subst e; exact hout
  | unmove m =>
    exact ReidemeisterMove.Compat.keepsColours h hc' hc fun M e => by subst e; exact hout
  | birth => exact h
  | death => exact h
  | saddle _ b =>
    rintro p q (rfl | ⟨hp, hq⟩)
    · exact h.1 p
    · refine Eq.trans ?_ (h.1 p)
      rcases hq with rfl | rfl <;> rcases b.point_ends hp with e | e <;> rw [e]
      · exact h.2.2
      · exact h.2.2.symm

end LinkHomology

end Canon

end
