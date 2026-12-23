import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Diagrams
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Hexagon
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Threads
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Zigzag

/-!
# The values of the diagrams of the relations

Sorted into threads, the diagrams with crossings only have equal products on both sides, a strand
that passes a maximum or a minimum leaves the element `R` of the strand with the two strands of
the extremum, which dies there, and a curl leaves the zigzag times the element `R` of its strand.

## Main results

* `FiniteTypeFoundations.Relations.compositeValue_doubleCrossing`, `compositeValue_braid`.
* `FiniteTypeFoundations.Relations.compositeValue_cupSlideOver` and its relatives.
* `FiniteTypeFoundations.Relations.compositeValue_zig`, `compositeValue_zag`.
* `FiniteTypeFoundations.Relations.compositeValue_curlRight`, `compositeValue_curlLeft`.
-/

noncomputable section

namespace FiniteTypeFoundations.Relations

open StrandChord
open StrandChord.CompletedChordAlgebra (pull glue rMatrix)
open QTangleDecomposition (IsThreading)

/-- The thread at the point number `i` of the cut `j`, from a table. -/
def thread {n : ℕ} [NeZero n] (l : List (List (Fin n))) (s : ℕ × ℕ) : Fin n :=
  (l.getD s.1 []).getD s.2 0

variable {R : Type*} [CommRing R] [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3))

/-- A diagram whose levels all have the value `1` has the composite value `1`. -/
theorem compositeValue_eq_one {X : Type} [DecidableEq X] (D : QTangleDecomposition X)
    (h : ∀ j : Fin D.levels.length, Kontsevich.Level.Shape.value Φ D.levels[j].shape = 1) :
    D.compositeValue Φ = 1 := by
  unfold QTangleDecomposition.compositeValue
  rw [show (List.ofFn (D.levelValue Φ)).prod = 1 from List.prod_eq_one (by
    intro y hy
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hy
    unfold QTangleDecomposition.levelValue
    rw [h j, map_one])]
  exact CompletedChordAlgebra.glue_one (QTangleDecomposition.piece_injective D) _

variable {Φ}

omit [Algebra ℚ R] in
/-- A move read on threads, with an associator already in its places. -/
theorem pull_three {Ψ : CompletedChordAlgebra R (Fin 3)} {f : Fin 3 → Option (Fin 3)}
    (hf : ∀ c, f c = some c) : pull R f Ψ = Ψ := by
  rw [funext hf, CompletedChordAlgebra.pull_some]

/-- The two factors of a crossing and the opposite one. -/
theorem compositeValue_doubleCrossing (p a b : Bool) :
    (doubleCrossing p a b).compositeValue Φ = 1 := by
  obtain ⟨D, hD⟩ : ∃ D, D = doubleCrossing p a b := ⟨_, rfl⟩
  rw [← hD]
  have ht : D.IsThreading (thread [[(0 : Fin 2), 1], [1, 0], [0, 1]]) (fun i => (i, 0))
      ![!a, !b] := by
    subst hD
    cases p <;> cases a <;> cases b <;> exact ⟨by decide, by decide, by decide, by decide⟩
  rw [ht.compositeValue_eq (fun i j h => (Prod.mk.inj h).1) Φ]
  have e : (List.ofFn fun j => pull R (D.threadPlace (thread [[(0 : Fin 2), 1], [1, 0], [0, 1]]) j)
      (D.levels[j].shape.value Φ)).prod = 1 := by
    subst hD
    refine (show _ = pull R _ _ * (pull R _ _ * 1) from rfl).trans ?_
    rw [mul_one]
    refine (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := !p) (show 0 + 1 < 2 by decide) _
      (a := 0) (b := 1) ?_ ?_) (pull_value_crossing Φ (pos := p) (show 0 + 1 < 2 by decide) _
      (a := 1) (b := 0) ?_ ?_)).trans ?_
    rotate_right
    · rw [rMatrix_comm R (i := (1 : Fin 2)) (j := 0) (by decide), ← Units.val_mul]
      cases p <;> simp
    all_goals cases p <;> cases a <;> cases b <;> decide
  rw [e, CompletedChordAlgebra.glue_one fun i j h => (Prod.mk.inj h).1]

/-- The element `R` of two strands commutes with the twist of the third with this pair. -/
theorem commute_pairTwist :
    Commute (rMatrix R (1 : Fin 3) 2).val (pairTwist R true) := by
  have e : pullU R ![none, some 0, some 1] (rMatrix R (0 : Fin 2) 1) = rMatrix R (1 : Fin 3) 2 :=
    pullU_rMatrix_of_filter R _ (by decide) (by decide) (by decide)
  have h := commute_pullU_pullU_of_fibre R ![some 0, some 1, some 1] ![none, some 0, some 1] 1
    (by decide) (rMatrix R (0 : Fin 2) 1) (rMatrix R (0 : Fin 2) 1)
  rw [e] at h
  exact (h.map (Units.coeHom _)).symm

/-- The products of the levels of the two sides of the braid relation. -/
theorem braid_levels (h : IsAssociator R Φ) :
    (rMatrix R (1 : Fin 3) 2).val * (pull R ![some 2, some 0, some 1] (Ring.inverse Φ) *
        ((rMatrix R (0 : Fin 3) 2).val * (pull R ![some 1, some 0, some 2] Φ *
          (rMatrix R (0 : Fin 3) 1).val))) =
      Φ * ((rMatrix R (0 : Fin 3) 1).val * (pull R ![some 1, some 2, some 0] Φ *
        ((rMatrix R (0 : Fin 3) 2).val * (pull R ![some 0, some 2, some 1] (Ring.inverse Φ) *
          ((rMatrix R (1 : Fin 3) 2).val * Φ))))) := by
  have hskew : ∀ f g : Fin 3 → Option (Fin 3),
      (∀ c, (f c).bind ![some 2, some 1, some 0] = g c) →
      pull R f (Ring.inverse Φ) = pull R g Φ := fun f g hfg => by
    rw [inverse_eq_unit h, ← pullU_skew h]
    exact congrArg Units.val (pullU_pullU_eq R _ f g hfg h.unit)
  have hskew' : ∀ f g : Fin 3 → Option (Fin 3),
      (∀ c, (f c).bind ![some 2, some 1, some 0] = g c) →
      pull R f Φ = pull R g (Ring.inverse Φ) := fun f g hfg => by
    rw [hskew g f]
    intro c
    have key : ∀ v w : Option (Fin 3), v.bind ![some 2, some 1, some 0] = w →
        w.bind ![some 2, some 1, some 0] = v := by decide
    exact key _ _ (hfg c)
  have hinv : Ring.inverse Φ * Φ = 1 := by
    rw [inverse_eq_unit h]; exact h.unit.inv_mul
  have e1 := slide_over h
  have e2 := slide_under h
  have h1 := congrArg (· * Φ) e1
  simp only [mul_assoc, hinv, mul_one] at h1
  rw [h1, hskew' ![some 1, some 2, some 0] ![some 1, some 0, some 2] (by decide),
    hskew ![some 0, some 2, some 1] ![some 2, some 0, some 1] (by decide)]
  have h2 := congrArg (· * ((rMatrix R (1 : Fin 3) 2).val * Φ)) e2
  simp only [mul_assoc] at h2
  rw [h2, ← mul_assoc, ← mul_assoc, commute_pairTwist.eq]

/-- The two sides of the braid relation. -/
theorem compositeValue_braid (h : IsAssociator R Φ) (a b c : Bool) :
    (braidLeft a b c).compositeValue Φ = (braidRight a b c).compositeValue Φ := by
  obtain ⟨tl, htl⟩ : ∃ tl, tl =
      thread ([[2, 1, 0], [1, 2, 0], [1, 2, 0], [1, 0, 2], [1, 0, 2], [0, 1, 2]] :
    List (List (Fin 3))) := ⟨_, rfl⟩
  obtain ⟨tr, htr⟩ : ∃ tr, tr =
      thread ([[2, 1, 0], [2, 1, 0], [2, 0, 1], [2, 0, 1], [0, 2, 1], [0, 2, 1], [0, 1, 2],
    [0, 1, 2]] : List (List (Fin 3))) := ⟨_, rfl⟩
  have hl : (braidLeft a b c).IsThreading tl (fun i => (i, 0)) ![!a, !b, !c] := by
    subst htl
    cases a <;> cases b <;> cases c <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have hr : (braidRight a b c).IsThreading tr (fun i => (i, 0)) ![!a, !b, !c] := by
    subst htr
    cases a <;> cases b <;> cases c <;> exact ⟨by decide, by decide, by decide, by decide⟩
  rw [hl.compositeValue_eq (fun i j h => (Prod.mk.inj h).1) Φ,
    hr.compositeValue_eq (fun i j h => (Prod.mk.inj h).1) Φ]
  refine congrArg _ ?_
  have el : (List.ofFn fun j => pull R ((braidLeft a b c).threadPlace tl j)
      ((braidLeft a b c).levels[j].shape.value Φ)).prod =
      (rMatrix R (1 : Fin 3) 2).val * (pull R ![some 2, some 0, some 1] (Ring.inverse Φ) *
        ((rMatrix R (0 : Fin 3) 2).val * (pull R ![some 1, some 0, some 2] Φ *
          (rMatrix R (0 : Fin 3) 1).val))) := by
    subst htl
    refine (show _ = pull R _ _ * (pull R _ _ * (pull R _ _ * (pull R _ _ * (pull R _ _ * 1))))
      from rfl).trans ?_
    rw [mul_one, rMatrix_comm R (i := (1 : Fin 3)) (j := 2) (by decide),
      rMatrix_comm R (i := (0 : Fin 3)) (j := 2) (by decide),
      rMatrix_comm R (i := (0 : Fin 3)) (j := 1) (by decide)]
    refine congrArg₂ (· * ·) (pull_value_crossing Φ (pos := true) (show 0 + 1 < 3 by decide) _
        ?_ ?_) (congrArg₂ (· * ·) (pull_value_move Φ _ ![some 2, some 0, some 1] ?_)
      (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := true) (show 1 + 1 < 3 by decide) _ ?_ ?_)
      (congrArg₂ (· * ·) (pull_value_move Φ _ ![some 1, some 0, some 2] ?_)
      (pull_value_crossing Φ (pos := true) (show 0 + 1 < 3 by decide) _ ?_ ?_))))
    all_goals cases a <;> cases b <;> cases c <;> decide
  have er : (List.ofFn fun j => pull R ((braidRight a b c).threadPlace tr j)
      ((braidRight a b c).levels[j].shape.value Φ)).prod =
      pull R ![some 2, some 1, some 0] (Ring.inverse Φ) *
        ((rMatrix R (0 : Fin 3) 1).val * (pull R ![some 1, some 2, some 0] Φ *
        ((rMatrix R (0 : Fin 3) 2).val * (pull R ![some 0, some 2, some 1] (Ring.inverse Φ) *
          ((rMatrix R (1 : Fin 3) 2).val * pull R ![some 0, some 1, some 2] Φ))))) := by
    subst htr
    refine (show _ = pull R _ _ * (pull R _ _ * (pull R _ _ * (pull R _ _ * (pull R _ _ *
      (pull R _ _ * (pull R _ _ * 1)))))) from rfl).trans ?_
    rw [mul_one, rMatrix_comm R (i := (1 : Fin 3)) (j := 2) (by decide),
      rMatrix_comm R (i := (0 : Fin 3)) (j := 1) (by decide),
      rMatrix_comm R (i := (0 : Fin 3)) (j := 2) (by decide)]
    refine congrArg₂ (· * ·) (pull_value_move Φ _ ![some 2, some 1, some 0] ?_)
      (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := true) (show 1 + 1 < 3 by decide) _ ?_ ?_)
      (congrArg₂ (· * ·) (pull_value_move Φ _ ![some 1, some 2, some 0] ?_)
      (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := true) (show 0 + 1 < 3 by decide) _ ?_ ?_)
      (congrArg₂ (· * ·) (pull_value_move Φ _ ![some 0, some 2, some 1] ?_)
      (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := true) (show 1 + 1 < 3 by decide) _ ?_ ?_)
      (pull_value_move Φ _ ![some 0, some 1, some 2] ?_))))))
    all_goals cases a <;> cases b <;> cases c <;> decide
  have hflip : pull R ![some 2, some 1, some 0] (Ring.inverse Φ) = Φ := by
    rw [inverse_eq_unit h, ← pullU_skew h]
    refine (congrArg Units.val (pullU_pullU_eq R _ _ ![some 0, some 1, some 2] (by decide)
      h.unit)).trans ?_
    exact pull_three (by decide)
  rw [el, er, hflip, pull_three (f := ![some 0, some 1, some 2]) (by decide)]
  exact braid_levels h

/-- The pieces of a strand and of an extremum; the second holds the place of the left leg. -/
abbrev slidePlace (first : Bool) : Fin 3 → Fin 2 × ℕ :=
  ![(0, 0), (1, if first then 0 else 1), (1, if first then 1 else 0)]

/-- The twist with a pair joined by a minimum is glued to `1`. -/
theorem glue_pairTwist_of_isCup {κ : Type} [DecidableEq κ] {P : Fin 3 → κ × ℕ}
    (hP : Function.Injective P) {r : Fin 3 → Bool} {u y : Fin 3}
    (hc : Diagram.IsCup P r u y) (hu : u ≠ 0) (hy : y ≠ 0) (huy : u ≠ y) (pos : Bool) :
    glue R P r (pairTwist R pos) = 1 := by
  have hf : (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) u =
      (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) y :=
    (by decide : ∀ u y : Fin 3, u ≠ 0 → y ≠ 0 →
      (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) u =
        (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) y) u y hu hy
  rw [pairTwist, ← one_mul (pull R _ _), CompletedChordAlgebra.glue_mul_pull_of_isCup R hP hc hf,
    pull_rMatrix_delete, mul_one, CompletedChordAlgebra.glue_one hP]
  exact (by decide : ∀ u y : Fin 3, u ≠ 0 → y ≠ 0 → u ≠ y → ∀ c : Fin 3,
    (if c = u ∨ c = y then none
      else (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) c) ≠ some 1) u y hu hy huy

/-- The twist with a pair joined by a maximum dies there. -/
theorem glue_pairTwist_mul_of_isCap {κ : Type} [DecidableEq κ] {P : Fin 3 → κ × ℕ}
    (hP : Function.Injective P) {r : Fin 3 → Bool} {u y : Fin 3}
    (hc : Diagram.IsCap P r u y) (hu : u ≠ 0) (hy : y ≠ 0) (huy : u ≠ y) (pos : Bool)
    (x : CompletedChordAlgebra R (Fin 3)) :
    glue R P r (pairTwist R pos * x) = glue R P r x := by
  have hf : (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) u =
      (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) y :=
    (by decide : ∀ u y : Fin 3, u ≠ 0 → y ≠ 0 →
      (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) u =
        (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) y) u y hu hy
  rw [pairTwist, CompletedChordAlgebra.glue_pull_mul_of_isCap R hP hc hf, pull_rMatrix_delete,
    one_mul]
  exact (by decide : ∀ u y : Fin 3, u ≠ 0 → y ≠ 0 → u ≠ y → ∀ c : Fin 3,
    (if c = u ∨ c = y then none
      else (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) c) ≠ some 1) u y hu hy huy

/-- A strand passes over a minimum. -/
theorem compositeValue_cupSlideOver (h : IsAssociator R Φ) (a c : Bool) :
    (cupSlideOver a c).compositeValue Φ = 1 := by
  obtain ⟨t, ht0⟩ : ∃ t, t =
      thread ([[1, 2, 0], [1, 2, 0], [1, 0, 2], [1, 0, 2], [0, 1, 2], [0, 1, 2], [0]] :
    List (List (Fin 3))) := ⟨_, rfl⟩
  have ht : (cupSlideOver a c).IsThreading t (slidePlace !a) ![!c, !a, a] := by
    subst ht0
    cases a <;> cases c <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have hP : Function.Injective (slidePlace !a) := by cases a <;> decide
  rw [ht.compositeValue_eq hP Φ]
  have e : (List.ofFn fun j => pull R ((cupSlideOver a c).threadPlace t j)
      ((cupSlideOver a c).levels[j].shape.value Φ)).prod = pairTwist R true := by
    subst ht0
    refine (show _ = pull R _ _ * (pull R _ _ * (pull R _ _ * (pull R _ _ * (pull R _ _ *
      (pull R _ 1 * 1))))) from rfl).trans ?_
    rw [map_one, mul_one, mul_one, ← slide_over h,
      rMatrix_comm R (i := (0 : Fin 3)) (j := 2) (by decide),
      rMatrix_comm R (i := (0 : Fin 3)) (j := 1) (by decide)]
    refine congrArg₂ (· * ·) (pull_value_move Φ _ ![some 2, some 0, some 1] ?_)
      (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := true) (show 1 + 1 < 3 by decide) _ ?_ ?_)
      (congrArg₂ (· * ·) (pull_value_move Φ _ ![some 1, some 0, some 2] ?_)
      (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := true) (show 0 + 1 < 3 by decide) _ ?_ ?_)
      ((pull_value_move Φ _ ![some 0, some 1, some 2] ?_).trans (pull_three ?_)))))
    all_goals cases a <;> cases c <;> decide
  rw [e]
  cases a
  · exact glue_pairTwist_of_isCup hP (u := 2) (y := 1)
      ⟨rfl, by decide, rfl, rfl, by decide⟩ (by decide) (by decide) (by decide) true
  · exact glue_pairTwist_of_isCup hP (u := 1) (y := 2)
      ⟨rfl, by decide, rfl, rfl, by decide⟩ (by decide) (by decide) (by decide) true

/-- A strand passes under a minimum. -/
theorem compositeValue_cupSlideUnder (h : IsAssociator R Φ) (a c : Bool) :
    (cupSlideUnder a c).compositeValue Φ = 1 := by
  obtain ⟨t, ht0⟩ : ∃ t, t =
      thread ([[0, 1, 2], [0, 1, 2], [1, 0, 2], [1, 0, 2], [1, 2, 0], [1, 2, 0], [0]] :
    List (List (Fin 3))) := ⟨_, rfl⟩
  have ht : (cupSlideUnder a c).IsThreading t (slidePlace !a) ![!c, !a, a] := by
    subst ht0
    cases a <;> cases c <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have hP : Function.Injective (slidePlace !a) := by cases a <;> decide
  rw [ht.compositeValue_eq hP Φ]
  have e : (List.ofFn fun j => pull R ((cupSlideUnder a c).threadPlace t j)
      ((cupSlideUnder a c).levels[j].shape.value Φ)).prod = pairTwist R true := by
    subst ht0
    refine (show _ = pull R _ _ * (pull R _ _ * (pull R _ _ * (pull R _ _ * (pull R _ _ *
      (pull R _ 1 * 1))))) from rfl).trans ?_
    rw [map_one, mul_one, mul_one, ← slide_under h]
    refine congrArg₂ (· * ·) ((pull_value_move Φ _ ![some 0, some 1, some 2] ?_).trans
        (pull_three ?_))
      (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := true) (show 0 + 1 < 3 by decide) _ ?_ ?_)
      (congrArg₂ (· * ·) (pull_value_move Φ _ ![some 1, some 0, some 2] ?_)
      (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := true) (show 1 + 1 < 3 by decide) _ ?_ ?_)
      (pull_value_move Φ _ ![some 2, some 0, some 1] ?_))))
    all_goals cases a <;> cases c <;> decide
  rw [e]
  cases a
  · exact glue_pairTwist_of_isCup hP (u := 2) (y := 1)
      ⟨rfl, by decide, rfl, rfl, by decide⟩ (by decide) (by decide) (by decide) true
  · exact glue_pairTwist_of_isCup hP (u := 1) (y := 2)
      ⟨rfl, by decide, rfl, rfl, by decide⟩ (by decide) (by decide) (by decide) true

/-- A strand passes over a maximum. -/
theorem compositeValue_capSlideOver (h : IsAssociator R Φ) (a c : Bool) :
    (capSlideOver a c).compositeValue Φ = 1 := by
  obtain ⟨t, ht0⟩ : ∃ t, t =
      thread ([[0], [1, 2, 0], [1, 2, 0], [1, 0, 2], [1, 0, 2], [0, 1, 2], [0, 1, 2]] :
    List (List (Fin 3))) := ⟨_, rfl⟩
  have ht : (capSlideOver a c).IsThreading t (slidePlace a) ![!c, !a, a] := by
    subst ht0
    cases a <;> cases c <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have hP : Function.Injective (slidePlace a) := by cases a <;> decide
  rw [ht.compositeValue_eq hP Φ]
  have e : (List.ofFn fun j => pull R ((capSlideOver a c).threadPlace t j)
      ((capSlideOver a c).levels[j].shape.value Φ)).prod = pairTwist R true * 1 := by
    subst ht0
    refine (show _ = pull R _ 1 * (pull R _ _ * (pull R _ _ * (pull R _ _ * (pull R _ _ *
      (pull R _ _ * 1))))) from rfl).trans ?_
    rw [map_one, one_mul, mul_one, mul_one, ← slide_over h,
      rMatrix_comm R (i := (0 : Fin 3)) (j := 2) (by decide),
      rMatrix_comm R (i := (0 : Fin 3)) (j := 1) (by decide)]
    refine congrArg₂ (· * ·) (pull_value_move Φ _ ![some 2, some 0, some 1] ?_)
      (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := true) (show 1 + 1 < 3 by decide) _ ?_ ?_)
      (congrArg₂ (· * ·) (pull_value_move Φ _ ![some 1, some 0, some 2] ?_)
      (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := true) (show 0 + 1 < 3 by decide) _ ?_ ?_)
      ((pull_value_move Φ _ ![some 0, some 1, some 2] ?_).trans (pull_three ?_)))))
    all_goals cases a <;> cases c <;> decide
  rw [e]
  cases a
  · exact (glue_pairTwist_mul_of_isCap hP (u := 2) (y := 1) ⟨rfl, by decide, rfl, rfl, by decide⟩
      (by decide) (by decide) (by decide) true 1).trans (CompletedChordAlgebra.glue_one hP _)
  · exact (glue_pairTwist_mul_of_isCap hP (u := 1) (y := 2) ⟨rfl, by decide, rfl, rfl, by decide⟩
      (by decide) (by decide) (by decide) true 1).trans (CompletedChordAlgebra.glue_one hP _)

/-- A strand passes under a maximum. -/
theorem compositeValue_capSlideUnder (h : IsAssociator R Φ) (a c : Bool) :
    (capSlideUnder a c).compositeValue Φ = 1 := by
  obtain ⟨t, ht0⟩ : ∃ t, t =
      thread ([[0], [0, 1, 2], [0, 1, 2], [1, 0, 2], [1, 0, 2], [1, 2, 0], [1, 2, 0]] :
    List (List (Fin 3))) := ⟨_, rfl⟩
  have ht : (capSlideUnder a c).IsThreading t (slidePlace a) ![!c, !a, a] := by
    subst ht0
    cases a <;> cases c <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have hP : Function.Injective (slidePlace a) := by cases a <;> decide
  rw [ht.compositeValue_eq hP Φ]
  have e : (List.ofFn fun j => pull R ((capSlideUnder a c).threadPlace t j)
      ((capSlideUnder a c).levels[j].shape.value Φ)).prod = pairTwist R true * 1 := by
    subst ht0
    refine (show _ = pull R _ 1 * (pull R _ _ * (pull R _ _ * (pull R _ _ * (pull R _ _ *
      (pull R _ _ * 1))))) from rfl).trans ?_
    rw [map_one, one_mul, mul_one, mul_one, ← slide_under h]
    refine congrArg₂ (· * ·) ((pull_value_move Φ _ ![some 0, some 1, some 2] ?_).trans
        (pull_three ?_))
      (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := true) (show 0 + 1 < 3 by decide) _ ?_ ?_)
      (congrArg₂ (· * ·) (pull_value_move Φ _ ![some 1, some 0, some 2] ?_)
      (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := true) (show 1 + 1 < 3 by decide) _ ?_ ?_)
      (pull_value_move Φ _ ![some 2, some 0, some 1] ?_))))
    all_goals cases a <;> cases c <;> decide
  rw [e]
  cases a
  · exact (glue_pairTwist_mul_of_isCap hP (u := 2) (y := 1) ⟨rfl, by decide, rfl, rfl, by decide⟩
      (by decide) (by decide) (by decide) true 1).trans (CompletedChordAlgebra.glue_one hP _)
  · exact (glue_pairTwist_mul_of_isCap hP (u := 1) (y := 2) ⟨rfl, by decide, rfl, rfl, by decide⟩
      (by decide) (by decide) (by decide) true 1).trans (CompletedChordAlgebra.glue_one hP _)

end FiniteTypeFoundations.Relations

end
