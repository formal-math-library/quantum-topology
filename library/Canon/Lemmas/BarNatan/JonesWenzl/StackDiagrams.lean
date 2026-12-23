/-
Stacked shifted smoothings, read as Temperley–Lieb diagrams with circles.
-/
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector
import Canon.Lemmas.BarNatan.JonesWenzl.SummandBound
import Canon.Lemmas.TemperleyLieb.ComposeLaws
import Canon.Lemmas.TemperleyLieb.Turnback

/-!
# Stacking on diagrams and circles

A shifted smoothing of a square is known, up to isomorphism, by its diagram without circles, its
number of circles and its shift.  Stacking composes the diagrams and adds the numbers of circles
and the circles closed on the seam.

## Main results

* `BarNatan.ShiftedDotted.isoOfDiagram`: equal diagrams, circles and shifts give isomorphic
  objects.
* `BarNatan.toDiagram_stackObj`, `BarNatan.loopCount_stackObj`: the diagram and the circles of a
  stack.
* `BarNatan.exists_iso_stack_capDiagram`, `BarNatan.exists_iso_stack_cupDiagram`: a shifted
  smoothing that turns back is a stack with a cap or a cup.
-/

open CategoryTheory

namespace BarNatan

open TemperleyLiebB (Diagram)

variable {R : Type} [CommRing R] {m n a b c : ℕ}

/-- The diagram of the smoothing of a diagram is the diagram. -/
theorem Smoothing.toDiagram_ofDiagram (D : Diagram m n) :
    (Smoothing.ofDiagram D).toDiagram = D := by
  apply Subtype.ext
  funext x
  change (boundaryEquiv m n).symm
    (boundaryEquiv m n (D.1 ((boundaryEquiv m n).symm (boundaryEquiv m n x)))) = D.1 x
  simp

/-- The smoothing of a diagram has no loop. -/
theorem Smoothing.loopCount_ofDiagram (D : Diagram m n) :
    (Smoothing.ofDiagram D).loopCount = 0 :=
  Fintype.card_fin 0

/-- Two smoothings with the same diagram and as many loops agree up to renaming loops. -/
theorem Smoothing.nonempty_iso {O O' : Smoothing (m + n)} (h : O.toDiagram = O'.toDiagram)
    (hl : O.loopCount = O'.loopCount) : Nonempty (O.Iso O') := by
  refine ⟨{ pair_eq := fun q => ?_, loop := Fintype.equivOfCardEq hl }⟩
  have h' := congrFun (congrArg Subtype.val h) ((boundaryEquiv m n).symm q)
  change (boundaryEquiv m n).symm (O.pair (boundaryEquiv m n ((boundaryEquiv m n).symm q))) =
    (boundaryEquiv m n).symm (O'.pair (boundaryEquiv m n ((boundaryEquiv m n).symm q))) at h'
  simpa using h'

namespace ShiftedDotted

/-- **Shifted smoothings with the same diagram, circles and shift are isomorphic.** -/
noncomputable def isoOfDiagram (X Y : ShiftedDotted R (m + n))
    (h : X.smoothing.toDiagram = Y.smoothing.toDiagram)
    (hl : X.smoothing.loopCount = Y.smoothing.loopCount) (hs : X.shift = Y.shift) : X ≅ Y :=
  isoOfIso R (O := X.smoothing) (O' := Y.smoothing) (Smoothing.nonempty_iso h hl).some
    (m := X.shift) (m' := Y.shift) hs

/-- The smoothing of `O{s}` is `O`. -/
theorem smoothing_of {k : ℕ} (O : Smoothing k) (s : ℤ) : (of R O s).smoothing = O := rfl

/-- The shift of `O{s}` is `s`. -/
theorem shift_of {k : ℕ} (O : Smoothing k) (s : ℤ) : (of R O s).shift = s := rfl

end ShiftedDotted

/-- The shift of a stack is the sum of the shifts. -/
theorem shift_stackObj (X : ShiftedDotted R (b + c)) (Y : ShiftedDotted R (a + b)) :
    (stackObj X Y).shift = X.shift + Y.shift :=
  Fin.sum_univ_two fun i => (stackSlots X Y i).obj.shift

/-- The pairing and the closed seams of two smoothings in the stacking diagram. -/
theorem stackArcs_smoothing (O : ∀ i, Smoothing (stackSizes a b c i)) :
    ((stackArcs a b c).smoothing O).toDiagram =
        (Smoothing.toDiagram (m := a) (n := b) (O 1)).comp
          (Smoothing.toDiagram (m := b) (n := c) (O 0)) ∧
      ((stackArcs a b c).smoothing O).loopCount = (O 0).loopCount + (O 1).loopCount +
        (Smoothing.toDiagram (m := a) (n := b) (O 1)).loops
          (Smoothing.toDiagram (m := b) (n := c) (O 0)) := by
  obtain ⟨h₁, h₂⟩ := ArcDiagram.stacking_smoothing (stackArcs a b c) O
    (isPairing_toDiagram (a := a) (b := b) (O 1)) (isPairing_toDiagram (a := b) (b := c) (O 0))
    (boundaryEquiv b c) (boundaryEquiv a b) (boundaryEquiv a c)
    (stackArcs_pair_outer_bottom a b c) (stackArcs_pair_outer_top a b c)
    (stackArcs_pair_lower_top a b c)
    (fun x => ((boundaryEquiv b c).apply_symm_apply _).symm)
    (fun x => ((boundaryEquiv a b).apply_symm_apply _).symm)
  refine ⟨?_, ?_⟩
  · apply Subtype.ext
    funext x
    change (boundaryEquiv a c).symm (((stackArcs a b c).smoothing O).pair (boundaryEquiv a c x)) = _
    rw [(isDrawable_stackArcs a b c).smoothing_pair, h₂, Equiv.symm_apply_apply]
    rfl
  · simp only [Smoothing.loopCount, ← Nat.card_eq_fintype_card] at h₁ ⊢
    change Nat.card (Fin 0 ⊕ (Σ i, (O i).Loop) ⊕
      (stackArcs a b c).SubstLoop fun i => (O i).toArcDiagram) = _
    rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_sigma, Fin.sum_univ_two, h₁]
    simp only [TemperleyLiebB.Diagram.loops]
    omega

/-- **The diagram of a stack** is the composite of the diagrams. -/
theorem toDiagram_stackObj (X : ShiftedDotted R (b + c)) (Y : ShiftedDotted R (a + b)) :
    (stackObj X Y).smoothing.toDiagram =
      (Smoothing.toDiagram (m := a) (n := b) Y.smoothing).comp X.smoothing.toDiagram :=
  (stackArcs_smoothing fun i => Cob3Dotl.smoothing R (stackSlots X Y i).obj.obj).1

/-- **The circles of a stack**: those of the factors and those closed on the seam. -/
theorem loopCount_stackObj (X : ShiftedDotted R (b + c)) (Y : ShiftedDotted R (a + b)) :
    (stackObj X Y).smoothing.loopCount = X.smoothing.loopCount + Y.smoothing.loopCount +
      (Smoothing.toDiagram (m := a) (n := b) Y.smoothing).loops X.smoothing.toDiagram :=
  (stackArcs_smoothing fun i => Cob3Dotl.smoothing R (stackSlots X Y i).obj.obj).2

/-- A smoothing with a given diagram and number of loops. -/
theorem Smoothing.exists_toDiagram (D : Diagram m n) (l : ℕ) :
    ∃ O : Smoothing (m + n), O.toDiagram = D ∧ O.loopCount = l := by
  refine ⟨(Smoothing.ofDiagram D).addLoops l, Eq.trans ?_ (toDiagram_ofDiagram D), ?_⟩
  · rfl
  · change Fintype.card (Fin 0 ⊕ Fin l) = l
    simp

/-- A diagram that turns back is not the identity. -/
theorem HasTurnback.ne_id {E : Diagram n n} (h : HasTurnback E) : E ≠ Diagram.id n := by
  rintro rfl
  rcases h with ⟨i, j, h⟩ | ⟨i, j, h⟩ <;> cases h

/-- A diagram on equally many bottom and top points turns back on both edges. -/
theorem HasTurnback.both {D : Diagram n n} (h : HasTurnback D) :
    (∃ i j, D.1 (Sum.inl i) = Sum.inl j) ∧ ∃ i j, D.1 (Sum.inr i) = Sum.inr j := by
  have key : ∀ f : Fin n ⊕ Fin n → Fin n ⊕ Fin n, (∀ x, f (f x) = x) →
      (∃ i j, f (Sum.inl i) = Sum.inl j) → ∃ i j, f (Sum.inr i) = Sum.inr j := by
    intro f hf ⟨i₀, j₀, h₀⟩
    by_contra hno
    push Not at hno
    have hg : ∀ i, ∃ j, f (Sum.inr i) = Sum.inl j := fun i => by
      rcases hfi : f (Sum.inr i) with j | j
      · exact ⟨j, rfl⟩
      · exact absurd hfi (hno i j)
    choose g hg' using hg
    have hinj : Function.Injective g := fun i i' e => by
      have : f (f (Sum.inr i)) = f (f (Sum.inr i')) := by rw [hg', hg', e]
      rwa [hf, hf, Sum.inr.injEq] at this
    obtain ⟨k, hk⟩ := Finite.injective_iff_surjective.1 hinj i₀
    have : f (f (Sum.inr k)) = Sum.inl j₀ := by rw [hg', hk, h₀]
    rw [hf] at this
    exact Sum.inr_ne_inl this
  rcases h with h | h
  · exact ⟨h, key D.1 D.2.1 h⟩
  · refine ⟨?_, h⟩
    obtain ⟨i, j, hij⟩ := h
    obtain ⟨i', j', hij'⟩ := key (TemperleyLiebB.flipPartner D.1)
      (fun x => by simp [TemperleyLiebB.flipPartner, D.2.1])
      ⟨i, j, by simp [TemperleyLiebB.flipPartner, hij]⟩
    refine ⟨i', j', ?_⟩
    have := congrArg Sum.swap hij'
    simpa [TemperleyLiebB.flipPartner] using this

/-- An arc between top points survives stacking below. -/
theorem hasTurnback_stackObj_of_left (X : ShiftedDotted R (n + n)) (Y : ShiftedDotted R (a + n))
    (h : HasTurnback (Smoothing.toDiagram (m := n) (n := n) X.smoothing)) :
    HasTurnback (stackObj X Y).smoothing.toDiagram := by
  obtain ⟨i, j, hij⟩ := h.both.2
  rw [toDiagram_stackObj]
  exact Or.inr ⟨i, j, TemperleyLiebB.stack_inr_of_inr _ _ hij⟩

/-- An arc between bottom points survives stacking above. -/
theorem hasTurnback_stackObj_of_right (X : ShiftedDotted R (n + c)) (Y : ShiftedDotted R (n + n))
    (h : HasTurnback (Smoothing.toDiagram (m := n) (n := n) Y.smoothing)) :
    HasTurnback (stackObj X Y).smoothing.toDiagram := by
  obtain ⟨i, j, hij⟩ := h.both.1
  rw [toDiagram_stackObj]
  exact Or.inl ⟨i, j, TemperleyLiebB.stack_inl_of_inl _ _ hij⟩

/-- A diagram with an arc between two bottom points is a diagram stacked on a cap, with no
circle. -/
theorem exists_comp_capDiagram {D : Diagram n m} (h : ∃ i j, D.1 (Sum.inl i) = Sum.inl j) :
    ∃ (i : ℕ) (hi : i + 1 < n) (E : Diagram (n - 2) m),
      (capDiagram n i hi).comp E = D ∧ (capDiagram n i hi).loops E = 0 := by
  obtain ⟨a₀, b₀, hab⟩ := h
  obtain ⟨i, hi, hfi⟩ := D.2.exists_inl_succ hab
  obtain ⟨n, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by omega⟩
  have hj : i ≤ n := by omega
  refine ⟨i, hi, (TemperleyLiebB.Diagram.cupAt i hj).comp D, ?_, ?_⟩
  · change (TemperleyLiebB.Diagram.capAt i hj).comp _ = D
    rw [← TemperleyLiebB.Diagram.comp_assoc, (TemperleyLiebB.Diagram.capAt_comp_cupAt i hj).1]
    exact TemperleyLiebB.Diagram.cupCap_comp_of_bottom_arc i hi D hfi
  · exact (TemperleyLiebB.capAtPartner_stack_spec hj
      (g := ((TemperleyLiebB.Diagram.cupAt i hj).comp D).1)
      ⟨((TemperleyLiebB.Diagram.cupAt i hj).comp D).2.1, fun w =>
        ⟨fun h => absurd h (((TemperleyLiebB.Diagram.cupAt i hj).comp D).2.2.1 w),
          fun h => h.elim⟩⟩).2.2

/-- **A shifted smoothing with an arc between two bottom points is a stack on a cap**, with the
same shift and circles. -/
theorem exists_iso_stack_capDiagram (X : ShiftedDotted R (n + m))
    (h : ∃ i j, X.smoothing.toDiagram.1 (Sum.inl i) = Sum.inl j) :
    ∃ (i : ℕ) (hi : i + 1 < n) (Z : ShiftedDotted R (n - 2 + m)),
      Z.shift = X.shift ∧ Z.smoothing.loopCount = X.smoothing.loopCount ∧
        Nonempty (stackObj Z (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram n i hi)) 0)
          ≅ X) := by
  obtain ⟨i, hi, E, hE, hl⟩ := exists_comp_capDiagram h
  obtain ⟨O, hO, hOl⟩ := Smoothing.exists_toDiagram E X.smoothing.loopCount
  refine ⟨i, hi, ShiftedDotted.of R O X.shift, rfl, hOl, ⟨ShiftedDotted.isoOfDiagram _ _ ?_ ?_ ?_⟩⟩
  · rw [toDiagram_stackObj, ShiftedDotted.smoothing_of, ShiftedDotted.smoothing_of,
      Smoothing.toDiagram_ofDiagram, hO, hE]
  · rw [loopCount_stackObj, ShiftedDotted.smoothing_of, ShiftedDotted.smoothing_of,
      Smoothing.toDiagram_ofDiagram, Smoothing.loopCount_ofDiagram, hO, hl, hOl, add_zero,
      add_zero]
  · rw [shift_stackObj, ShiftedDotted.shift_of, ShiftedDotted.shift_of, add_zero]

/-- A diagram with an arc between two top points is a cup stacked on a diagram, with no
circle. -/
theorem exists_comp_cupDiagram {D : Diagram m n} (h : ∃ i j, D.1 (Sum.inr i) = Sum.inr j) :
    ∃ (i : ℕ) (hi : i + 1 < n) (E : Diagram m (n - 2)),
      E.comp (cupDiagram n i hi) = D ∧ E.loops (cupDiagram n i hi) = 0 := by
  obtain ⟨a₀, b₀, hab⟩ := h
  obtain ⟨i, hi, E, hE, hl⟩ := exists_comp_capDiagram (D := D.flip)
    ⟨a₀, b₀, by simp [TemperleyLiebB.Diagram.flip, TemperleyLiebB.flipPartner, hab]⟩
  refine ⟨i, hi, E.flip, ?_, ?_⟩
  · rw [cupDiagram, ← TemperleyLiebB.Diagram.flip_comp, hE, TemperleyLiebB.Diagram.flip_flip]
  · rw [cupDiagram, ← hl, TemperleyLiebB.Diagram.loops_flip]

/-- **A shifted smoothing with an arc between two top points is a cup stacked on a smoothing**,
with the same shift and circles. -/
theorem exists_iso_stack_cupDiagram (X : ShiftedDotted R (m + n))
    (h : ∃ i j, X.smoothing.toDiagram.1 (Sum.inr i) = Sum.inr j) :
    ∃ (i : ℕ) (hi : i + 1 < n) (Z : ShiftedDotted R (m + (n - 2))),
      Z.shift = X.shift ∧ Z.smoothing.loopCount = X.smoothing.loopCount ∧
        Nonempty (stackObj (ShiftedDotted.of R (Smoothing.ofDiagram (cupDiagram n i hi)) 0) Z
          ≅ X) := by
  obtain ⟨i, hi, E, hE, hl⟩ := exists_comp_cupDiagram h
  obtain ⟨O, hO, hOl⟩ := Smoothing.exists_toDiagram E X.smoothing.loopCount
  refine ⟨i, hi, ShiftedDotted.of R O X.shift, rfl, hOl, ⟨ShiftedDotted.isoOfDiagram _ _ ?_ ?_ ?_⟩⟩
  · rw [toDiagram_stackObj, ShiftedDotted.smoothing_of, ShiftedDotted.smoothing_of,
      Smoothing.toDiagram_ofDiagram, hO, hE]
  · rw [loopCount_stackObj, ShiftedDotted.smoothing_of, ShiftedDotted.smoothing_of,
      Smoothing.toDiagram_ofDiagram, Smoothing.loopCount_ofDiagram, hO, hl, hOl, zero_add,
      add_zero]
  · rw [shift_stackObj, ShiftedDotted.shift_of, ShiftedDotted.shift_of, zero_add]

end BarNatan
