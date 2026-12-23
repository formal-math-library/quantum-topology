/-
Two rings side by side, one of which is pushed over the other one, as frames of a movie.
-/
import Canon.Lemmas.Diagram.WitnessMoves
import Canon.Lemmas.Knot.Cobordism.BigonRegular
import Canon.Lemmas.Knot.Cobordism.StepReverse
import Canon.Lemmas.Knot.FrameRename

/-!
# A ring is pushed over a ring beside it

Two rings lie side by side, the second one higher than the first one, and a finger of the second
ring is pushed over the first one.  This shows every second Reidemeister move from a code of two
circles without crossings that moves the right circle over the other one.

## Main definitions and results

* `AdditionalLemmas.Rings.apartFrame`, `AdditionalLemmas.Rings.fingerFrame`: the two frames.
* `AdditionalLemmas.Rings.isShownBy_finger`, `AdditionalLemmas.Rings.isShownBy_finger_reverse`: the second
  Reidemeister move there and back.
-/

open Diagram Diagram.Witness Knot
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas.Rings

variable {X Y : Σ P : PD, P.Orientation}

/-- Two rings side by side as a frame of a code without crossings. -/
def apartFrame (hX : X.1.numCrossings = 0) (p : Fin X.1.loops ≃ Fin 2) : Frame X where
  n := 2
  link := bigonFamily 0
  diagram := bigonDiagram false true true
  isProjectionOf := by
    rw [bigonFamily_of_le (by norm_num)]
    exact isProjectionOf_bigonLink false le_rfl bigonMix_zero
  comp d := (Fin.cast hX d.1).elim0
  par d := (Fin.cast hX d.1).elim0
  isMarking := by
    refine ⟨fun d => (Fin.cast hX d.1).elim0, fun c => (Fin.cast hX c).elim0,
      fun c => (Fin.cast hX c).elim0, fun c => (Fin.cast hX c).elim0, ?_,
      fun d => (Fin.cast hX d.1).elim0, ?_⟩
    · rw [crossings_bigonDiagram_false]
      exact ⟨fun c _ => (Fin.cast hX c).elim0, fun c _ => (Fin.cast hX c).elim0,
        fun p hp => hp.elim⟩
    · simpa [crossings_bigonDiagram_false] using Fintype.card_congr p
  loop := p.trans (Equiv.subtypeUnivEquiv fun i θ => by
    rw [crossings_bigonDiagram_false]
    exact Set.notMem_empty _).symm

variable (c : Y.1.Dart → Fin 2) (a : Y.1.Dart → ℝ)
  (hm : Y.1.IsMarking Y.2 (bigonDiagram true true true) c a)
  (l : Fin Y.1.loops ≃
    {i : Fin 2 // ∀ θ, bigonDiagram true true true i θ ∉ (bigonDiagram true true true).crossings})

/-- A ring with a finger of another ring over it, as a frame of a code. -/
def fingerFrame : Frame Y where
  n := 2
  link := bigonFamily 1
  diagram := bigonDiagram true true true
  isProjectionOf := by
    rw [bigonFamily_of_ge (by norm_num)]
    exact isProjectionOf_bigonLink true zero_le_one bigonMix_one
  comp := c
  par := a
  isMarking := hm
  loop := l

/-- The diagrams of the two frames differ by a strand that is pushed over another one. -/
theorem addsBigon_finger : (bigonDiagram false true true).AddsBigon (bigonDiagram true true true)
    bigonCentre (5 / 3) 1 0 (Real.pi / 2) (3 * Real.pi / 2) (-(Real.pi / 2)) (Real.pi / 2)
    (2 * Real.pi / 3, Real.pi / 3) (4 * Real.pi / 3, -(Real.pi / 3)) := by
  have hp := Real.pi_pos
  have h1 : 3 * Real.pi / 2 - Real.pi / 2 < 2 * Real.pi := by linarith
  have h2 : Real.pi / 2 - -(Real.pi / 2) < 2 * Real.pi := by linarith
  exact ⟨bigonDiagram_changed _ _ _ _ _ _, bigonDiagram_doublePoints _ _ _ _ h1,
    bigonDiagram_doublePoints _ _ _ _ h2, bigonDiagram_meetingPoints _ _ _,
    bigonDiagram_doublePoints _ _ _ _ h1, bigonDiagram_doublePoints _ _ _ _ h2,
    bigonDiagram_meetingPoints _ _ _, by show 2 * Real.pi / 3 < 4 * Real.pi / 3; linarith,
    (bigonDiagram_isOver_one_upper true true).2 rfl,
    (bigonDiagram_isOver_one_lower true true).2 rfl⟩

variable {c a hm l} {hX : X.1.numCrossings = 0} {p : Fin X.1.loops ≃ Fin 2}

/-- **A ring is pushed over a ring beside it.** -/
theorem isRealizedBy_finger (hY : Y.1.loops = 0) {s : MovieStep X Y} (hk : s.kind = .reidemeister)
    (h : ∀ j d, s.loopDart j d ↔ c d = p j) :
    s.IsRealizedBy (apartFrame hX p) (fingerFrame c a hm l) bigonTrace := by
  obtain ⟨t₀, ht₀, ht₁, hreg⟩ := exists_isProjectionOf_bigonFamily_iff
  unfold MovieStep.IsRealizedBy
  rw [hk]
  refine ⟨bigonFamily, Equiv.refl _, bigonDiagram true true true, bigonCentre, 5 / 3, t₀,
    ⟨contDiff_bigonFamily, rfl, fun i θ => rfl, fun t _ x => Iff.rfl⟩,
    (fingerFrame c a hm l).isProjectionOf, ht₀, ht₁, fun t _ => hreg t, fun t ht i θ => ?_,
    .inr (.inl ⟨_, _, _, _, _, _, _, _, .inl addsBigon_finger⟩),
    fun d => (Fin.cast hX d.1).elim0, fun j j' => (Fin.cast hY j').elim0, h,
    fun d => (Fin.cast hX d.1).elim0⟩
  show (bigonFamily 0 i θ ∉ vertCylinder _ → bigonFamily t i θ = bigonFamily 0 i θ) ∧
    (bigonFamily 0 i θ ∈ vertCylinder _ → bigonFamily t i θ ∈ vertCylinder _)
  rw [bigonFamily_of_le (t := 0) (by norm_num)]
  exact bigonLink_disc (smoothStep_nonneg (1 / 3) (2 / 3) t) (smoothStep_le_one (1 / 3) (2 / 3) t)
    i θ

/-- A cobordism that is the elementary cobordism of a step shows the step. -/
theorem isShownBy_of_isRealizedBy {s : MovieStep X Y} {F : Frame X} {G : Frame Y}
    {E : LinkCobordism F.link G.link} (h : s.IsRealizedBy F G E) : s.IsShownBy F G E :=
  ⟨F, G, .cylinder _, E, .cylinder _, F.isPlanarIsotopy_cylinder, h, G.isPlanarIsotopy_cylinder,
    FurtherTheory.isotopicB_compose (LinkCobordism.isotopic_cylinder_stack _)
      (LinkCobordism.isotopic_stack_cylinder _)⟩

theorem isShownBy_finger (hY : Y.1.loops = 0) {s : MovieStep X Y} (hk : s.kind = .reidemeister)
    (h : ∀ j d, s.loopDart j d ↔ c d = p j) :
    s.IsShownBy (apartFrame hX p) (fingerFrame c a hm l) bigonTrace :=
  isShownBy_of_isRealizedBy (isRealizedBy_finger hY hk h)

/-- The finger is pulled back. -/
theorem isShownBy_finger_reverse (hY : Y.1.loops = 0) {s : MovieStep Y X}
    (hk : s.kind = .reidemeister) (h : ∀ d j, s.dartLoop d j ↔ c d = p j) :
    s.IsShownBy (fingerFrame c a hm l) (apartFrame hX p) bigonTrace.reverse := by
  have hs : s.reverse.IsRealizedBy (apartFrame hX p) (fingerFrame c a hm l) bigonTrace :=
    isRealizedBy_finger hY (by rw [s.kind_reverse, hk]; rfl) fun j d => h d j
  exact isShownBy_of_isRealizedBy (s.reverse_reverse ▸ hs.reverse)

end AdditionalLemmas.Rings

end
