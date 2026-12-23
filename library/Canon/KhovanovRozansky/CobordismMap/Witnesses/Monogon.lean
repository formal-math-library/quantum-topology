import Canon.KhovanovRozansky.CobordismMap.Witnesses.Circles
import Canon.KhovanovRozansky.CobordismMap.Witnesses.Kink
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.WitnessKink

/-!
# The step that makes a kink

The first Reidemeister move from the circle to the kink, its frames and its matching, for the tests
of the maps assigned to movies.
-/

noncomputable section

namespace KhovanovRozansky.Test

open CategoryTheory MatrixFactorization MvPolynomial

open scoped DirectSum

attribute [local instance] isEmpty_position uniquePosition isEmpty_markVar isEmpty_minimalVar
    isEmpty_dart_circles

variable (n : ℕ)

/-- The kink with two marks on the segment outside the disc and one on the loop inside. -/
def monogonMarking : LinkMarking kink where
  marks := Sum.elim (fun x => if x.2 = 2 ∨ x.2 = 3 then 2 else 1) fun _ => 0
  marks_edge := by decide +kernel
  marks_pos := by decide +kernel
  loopMarks l := l.elim0

/-- The marks at the start and at the end of the segment outside. -/
def outerMark (r : Fin 2) : monogonMarking.MarkVar :=
  monogonMarking.arcMark _ ⟨.inl ((⟨0, by decide⟩ : Fin 1), 3), by decide +kernel⟩ r

/-- The mark on the loop of the kink. -/
def loopOfKink : monogonMarking.MarkVar :=
  monogonMarking.arcMark _ ⟨.inl ((⟨0, by decide⟩ : Fin 1), 0), by decide +kernel⟩ (0 : Fin 1)

/-- The marks of the kink are these three. -/
theorem monogon_marks : ∀ x : monogonMarking.MarkVar,
    (∃ r, x = outerMark r) ∨ x = loopOfKink := by
  rintro (p | ⟨⟨d | p, hd⟩, r⟩ | ⟨l, r⟩)
  · exact isEmptyElim p
  · obtain ⟨c, j⟩ := d
    obtain rfl : c = (⟨0, by decide⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hj : j = 0 ∨ j = 3 := by
      revert hd; revert j; decide +kernel
    rcases hj with rfl | rfl
    · obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact .inr rfl
    · exact .inl ⟨r, rfl⟩
  · exact isEmptyElim p
  · exact l.elim0

/-- The circle has those two marks. -/
theorem circle_marks (x : (circleMarking 1 2).MarkVar) : ∃ r, x = circleMark r := by
  rcases x with p | e | ⟨l, r⟩
  · exact isEmptyElim p
  · exact e.1.1.elim (fun d => d.1.elim0) isEmptyElim
  · obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨r, rfl⟩

/-- The first Reidemeister move that makes a kink: the circle comes to lie along both strands of
the kink. -/
abbrev kinkStep : Knot.MovieStep (circles 1) kink :=
  (Knot.MoveKind.reidemeister, fun _ _ => False, fun _ _ => False,
    fun _ _ => True, fun _ _ => False)

/-- The same relations but those of the circle with the loop of the kink. -/
abbrev partialKinkStep : Knot.MovieStep (circles 1) kink :=
  (Knot.MoveKind.reidemeister, fun _ _ => False, fun _ _ => False,
    fun _ d => d.2 = 2 ∨ d.2 = 3, fun _ _ => False)

section KinkFrames

open Diagram.Witness

/-- The darts `0`, `2` of the kink sit at `5π/6` on the kinked circle, `1`, `3` at `π/6`. -/
def kinkDartPar (d : kink.1.Dart) : ℝ :=
  ![5 * Real.pi / 6, Real.pi / 6, 5 * Real.pi / 6, Real.pi / 6] d.2

theorem kinkDartPar_opp : ∀ d : kink.1.Dart, kinkDartPar (kink.1.opp d) = kinkDartPar d := by
  rintro ⟨c, i⟩
  rcases Diagram.zmod_four_cases' i with rfl | rfl | rfl | rfl <;> rfl

/-- The kink is the code of the round circle with a kink at its top. -/
theorem isMarking_kink :
    kink.1.IsMarking kink.2 (kinkDiagram true false true true) (fun _ => 0) kinkDartPar := by
  have p0 : ∀ c, kinkDartPar (c, 0) = 5 * Real.pi / 6 := fun c => rfl
  have p1 : ∀ c, kinkDartPar (c, 1) = Real.pi / 6 := fun c => rfl
  have hcr := crossings_kinkDiagram_true_false true true
  refine ⟨fun d => ⟨rfl, kinkDartPar_opp d⟩, fun c => ?_, fun c => ?_, fun c => ?_, ?_, ?_, ?_⟩
  · rw [p0, p1]
    refine ⟨(kinkDiagram_five_pi_div_six ..).trans (kinkDiagram_pi_div_six ..).symm, ?_⟩
    rintro ⟨-, m, hm⟩
    have h3 : (3 * m : ℤ) = -1 ∨ (3 * m : ℤ) = 1 := by
      have hm' : (3 * m : ℝ) = -1 ∨ (3 * m : ℝ) = 1 := by
        have := Real.pi_pos
        rcases lt_or_gt_of_ne (show (m : ℝ) ≠ 0 by intro h; rw [h] at hm; nlinarith) with h | h
        · left; nlinarith
        · right; nlinarith
      rcases hm' with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    omega
  · rw [p1]
    exact iff_of_true rfl ((kinkDiagram_isOver_pi_div_six ..).2 rfl)
  · rw [p0, p1]
    refine iff_of_false (by fin_cases c; decide) ?_
    have h := planeDet_deriv_kinkDiagram_top false true true (0 : Fin 1)
    rw [deriv_kinkDiagram_pi_div_six, deriv_kinkDiagram_five_pi_div_six] at h ⊢
    simp only [planeDet_mk] at h ⊢
    nlinarith [sqrt_three_pos]
  · rw [hcr]
    refine ⟨fun c _ => ?_, fun c _ c' _ _ => Subsingleton.elim (α := Fin 1) c c', fun p hp => ?_⟩
    · exact kinkDiagram_five_pi_div_six ..
    · exact ⟨⟨0, by decide⟩, Set.mem_univ _, (kinkDiagram_five_pi_div_six ..).trans hp.symm⟩
  · rintro ⟨c, i⟩ hd
    rw [hcr]
    have hne : ∀ t, Real.sin t ≠ 1 / 2 →
        kinkDiagram true false true true 0 t ∉
          ({!₂[0, 1 / 2]} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro t ht he
      rw [kinkDiagram_apply, Set.mem_singleton_iff] at he
      exact ht (by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) he)
    rcases Diagram.zmod_four_cases' i with rfl | rfl | rfl | rfl
    · refine ⟨4 * Real.pi / 3, by positivity, ⟨rfl, -1, ?_⟩, fun θ hθ => hne _ (ne_of_lt ?_)⟩
      · show Real.pi / 6 - (5 * Real.pi / 6 + 4 * Real.pi / 3) = ((-1 : ℤ) : ℝ) * (2 * Real.pi)
        push_cast
        ring
      · show Real.sin (5 * Real.pi / 6 + θ) < 1 / 2
        rw [show 5 * Real.pi / 6 + θ = (Real.pi / 3 + θ) + Real.pi / 2 by ring,
          Real.sin_add_pi_div_two, ← Real.cos_pi_div_three]
        rcases le_or_gt (Real.pi / 3 + θ) Real.pi with h | h
        · exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) h
            (by linarith [hθ.1])
        · rw [← Real.cos_two_pi_sub (Real.pi / 3 + θ)]
          exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith)
            (by linarith [hθ.2])
    · exact absurd hd (by fin_cases c; decide)
    · exact absurd hd (by fin_cases c; decide)
    · refine ⟨2 * Real.pi / 3, by positivity, ⟨rfl, 0, ?_⟩, fun θ hθ => hne _ (ne_of_gt ?_)⟩
      · show 5 * Real.pi / 6 - (Real.pi / 6 + 2 * Real.pi / 3) = ((0 : ℤ) : ℝ) * (2 * Real.pi)
        push_cast
        ring
      · show 1 / 2 < Real.sin (Real.pi / 6 + θ)
        rw [show Real.pi / 6 + θ = (θ - Real.pi / 3) + Real.pi / 2 by ring,
          Real.sin_add_pi_div_two, ← Real.cos_abs (θ - Real.pi / 3), ← Real.cos_pi_div_three]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
          (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  · symm
    have : IsEmpty {i : Fin 1 // ∀ t, kinkDiagram true false true true i t ∉
        (kinkDiagram true false true true).crossings} :=
      ⟨fun i => i.2 (Real.pi / 6)
        ((congrArg (kinkDiagram true false true true i.1 (Real.pi / 6) ∈ ·) hcr).mpr
          (kinkDiagram_pi_div_six ..))⟩
    exact Nat.card_of_isEmpty

end KinkFrames

/-- The number of a mark on its circle. -/
def circleMarkNumber : (circleMarking 1 2).MarkVar → ℕ
  | .inr (.inr ⟨_, r⟩) => r
  | _ => 0

/-- The dart at which the segment of a mark of the kink starts, and the number of the mark. -/
def kinkMarkNumber : monogonMarking.MarkVar → ℕ × ℕ
  | .inr (.inl ⟨⟨.inl d, _⟩, r⟩) => (d.2.val, r)
  | _ => (0, 0)

/-- The marks outside and on the boundary, matched. -/
def monogonMarks : (circleMarking 1 2).MarkVar ≃. monogonMarking.MarkVar where
  toFun x := Sum.elim (fun _ => none) (Sum.elim (fun _ => none) fun y => some (outerMark y.2)) x
  invFun
    | .inr (.inl ⟨⟨.inl d, _⟩, r⟩) =>
      if d.2 = 3 then some (circleMark ⟨(r : ℕ) % 2, Nat.mod_lt _ two_pos⟩) else none
    | _ => none
  inv a b := by
    obtain ⟨i, rfl⟩ := circle_marks a
    rcases monogon_marks b with ⟨j, rfl⟩ | rfl
    · constructor
      · intro h
        have h' := Option.some.inj h
        obtain rfl : (⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = i :=
          Fin.ext (congrArg circleMarkNumber h')
        exact congrArg (fun r => some (outerMark r)) (Fin.ext (Nat.mod_eq_of_lt j.isLt))
      · intro h
        obtain rfl : i = j := by
          have h' := Option.some.inj h
          exact Fin.ext (congrArg Prod.snd (congrArg kinkMarkNumber h') :)
        exact congrArg (fun r => some (circleMark r)) (Fin.ext (Nat.mod_eq_of_lt i.isLt))
    · constructor
      · intro h
        have h2 : (none : Option (circleMarking 1 2).MarkVar) = some (circleMark i) := h
        simp at h2
      · intro h
        exact absurd (congrArg Prod.fst (congrArg kinkMarkNumber (Option.some.inj h)) :)
          (show ¬ (3 : ℕ) = 0 by decide)

/-- The arc outside. -/
def monogonPositions : (circleMarking 1 2).Position ≃. monogonMarking.Position :=
  PEquiv.single (.inr (.inl ⟨0, by decide +kernel⟩)) (.inr (.inl ⟨0, by decide +kernel⟩))

/-- The circle and the kink with their matching. -/
abbrev monogonMatching : DiscMatching (circles 1) kink :=
  ⟨circleMarking 1 2, monogonMarking, monogonPositions, monogonMarks⟩

/-- The matching of the kink is that of every Reidemeister step that relates the circle to the
dart at which the strand outside starts. -/
theorem isMadeBy_monogon {s : Knot.MovieStep (circles 1) kink} (hk : s.kind = .reidemeister)
    (hl : ∀ j (d : kink.1.Dart), d.2 = 3 → s.loopDart j d) : monogonMatching.IsMadeBy s := by
  have hlen : (circleMarking 1 2).linkArcs.length = 2 ∧ monogonMarking.linkArcs.length = 1 := by
    decide +kernel
  have g : (circleMarking 1 2).linkArcs.get ⟨0, by omega⟩ = (circleMark 0, circleMark 1) ∧
      (circleMarking 1 2).linkArcs.get ⟨1, by omega⟩ = (circleMark 1, circleMark 0) ∧
      monogonMarking.linkArcs.get ⟨0, by omega⟩ = (outerMark 0, outerMark 1) := ⟨rfl, rfl, rfl⟩
  have hpos : ∀ r : (circleMarking 1 2).Position,
      r = .inr (.inl ⟨0, by omega⟩) ∨ r = .inr (.inl ⟨1, by omega⟩) := by
    rintro (c | a | q)
    · exact c.elim0
    · rcases Nat.lt_or_ge (a : ℕ) 1 with h | h
      · exact .inl (congrArg (fun a => Sum.inr (Sum.inl a)) (Fin.ext (by simp only; omega)))
      · exact .inr (congrArg (fun a => Sum.inr (Sum.inl a)) (Fin.ext (by
          have := a.isLt; simp only; omega)))
    · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) q)
  have hpos' : ∀ r : monogonMarking.Position,
      r = .inl (⟨0, by decide⟩ : Fin 1) ∨ r = .inr (.inl ⟨0, by omega⟩) := by
    rintro (c | a | q)
    · exact .inl (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _))
    · exact .inr (congrArg (fun a => Sum.inr (Sum.inl a)) (Fin.ext (by
        have := a.isLt; simp only; omega)))
    · exact q.elim0
  have hcm : ∀ i, monogonMarks (circleMark i) = some (outerMark i) := fun i => rfl
  refine ⟨fun l => Nat.succ_pos _, fun l => l.elim0, fun r r' h => ?_, fun x hx u v hu hv a
    b ha hb => ?_,
    fun x hx u v hu hv a b ha hb => ?_, fun x x' h => ?_, fun d => d.1.elim0, ?_⟩
  · replace h : monogonPositions r = some r' := h
    rw [monogonPositions, PEquiv.single, PEquiv.coe_mk] at h
    split_ifs at h with hr
    subst hr
    obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_, fun c => c.elim0⟩
    change List.Forall₂ _ [((circleMarking 1 2).linkArcs.get ⟨0, by omega⟩).1,
      ((circleMarking 1 2).linkArcs.get ⟨0, by omega⟩).2]
      [(monogonMarking.linkArcs.get ⟨0, by omega⟩).1, (monogonMarking.linkArcs.get ⟨0, by omega⟩).2]
    rw [g.1, g.2.2]
    exact .cons rfl (.cons rfl .nil)
  · have hin : ∀ w, monogonPositions w = none → w = .inr (.inl ⟨1, by omega⟩) := fun w hw => by
      rcases hpos w with rfl | rfl
      · simp [monogonPositions, PEquiv.single] at hw
      · rfl
    obtain rfl := hin u hu
    obtain rfl := hin v hv
    change ([((circleMarking 1 2).linkArcs.get ⟨1, by omega⟩).1,
      ((circleMarking 1 2).linkArcs.get ⟨1, by omega⟩).2] : List _)[a]? = some x at ha
    change ([((circleMarking 1 2).linkArcs.get ⟨1, by omega⟩).1,
      ((circleMarking 1 2).linkArcs.get ⟨1, by omega⟩).2] : List _)[b]? = some x at hb
    rw [g.2.1] at ha hb
    replace ha := congrArg (Option.map circleMarkNumber) ha
    replace hb := congrArg (Option.map circleMarkNumber) hb
    rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
      simp [circleMark, circleMarkNumber] at ha hb ⊢ <;> omega
  · have hin : ∀ w, monogonPositions.symm w = none → w =
      .inl (⟨0, by decide⟩ : Fin 1) := fun w hw => by
      rcases hpos' w with rfl | rfl
      · rfl
      · simp [monogonPositions, PEquiv.single, PEquiv.symm] at hw
    obtain rfl := hin u hu
    obtain rfl := hin v hv
    have hne : kinkMarkNumber x ≠ (0, 0) := fun e => hx (by
      rcases monogon_marks x with ⟨r, rfl⟩ | rfl
      · exact absurd (congrArg Prod.fst e) (show ¬ (3 : ℕ) = 0 by decide)
      · rfl)
    have key : ∀ a b : Fin 4, ((monogonMarking.ends (.inl (⟨0, by decide⟩ : Fin 1))).map
        kinkMarkNumber)[(a : ℕ)]? = ((monogonMarking.ends (.inl (⟨0, by decide⟩ : Fin 1))).map
        kinkMarkNumber)[(b : ℕ)]? →
        ((monogonMarking.ends (.inl (⟨0, by decide⟩ : Fin 1))).map kinkMarkNumber)[(a : ℕ)]? ≠
          some (0, 0) → a = b := by decide +kernel
    have h4 : ∀ e, (monogonMarking.ends (.inl (⟨0, by decide⟩ : Fin 1)))[e]? = some x → e < 4 :=
      fun e he => (List.getElem?_eq_some_iff.1 he).1
    replace ha : (monogonMarking.ends (.inl (⟨0, by decide⟩ : Fin 1)))[a]? = some x := ha
    replace hb : (monogonMarking.ends (.inl (⟨0, by decide⟩ : Fin 1)))[b]? = some x := hb
    refine ⟨rfl, congrArg Fin.val (key ⟨a, h4 a ha⟩ ⟨b, h4 b hb⟩ ?_ ?_)⟩
    · rw [List.getElem?_map, List.getElem?_map, ha, hb]
    · rw [List.getElem?_map, ha]
      exact fun e => hne (Option.some.inj e)
  · obtain ⟨i, rfl⟩ := circle_marks x
    obtain rfl : outerMark i = x' := Option.some.inj h
    exact Or.inl (hl _ _ rfl)
  · have hcard : ∀ {α : Type} (P : α → Prop) (a : α), P a → (∀ b, P b → b = a) →
        Nat.card {x // P x} = 1 := fun P a ha h => Nat.card_eq_one_iff_unique.2
      ⟨⟨fun u v => Subtype.ext ((h _ u.2).trans (h _ v.2).symm)⟩, ⟨⟨a, ha⟩⟩⟩
    unfold DiscMatching.HasShape
    simp only [hk]
    refine .inr ⟨1, by simp, .inl ⟨⟨Nat.card_eq_zero.2 (.inl ⟨fun x => x.1.elim0⟩),
      hcard _ ⟨1, (by omega : 1 < (circleMarking 1 2).linkArcs.length)⟩ ?_ ?_, Nat.card_eq_zero.2
        (.inl ⟨fun x => ?_⟩)⟩,
      ⟨hcard _ ⟨0, by decide⟩ ?_ (fun b _ => Subsingleton.elim (α := Fin 1) _ _),
        Nat.card_eq_zero.2 (.inl ⟨fun x => ?_⟩), hcard _ loopOfKink rfl fun b hb => ?_⟩,
      ((⟨0, by decide⟩ : Fin 1), 1), by decide +kernel, fun i hi => ?_, fun p hp q hq _ => ?_⟩⟩
    · show monogonPositions _ = none
      simp [monogonPositions, PEquiv.single]
    · intro b hb
      rcases hpos (.inr (.inl b)) with e | e
      · replace hb : monogonPositions (.inr (.inl b)) = none := hb
        rw [e] at hb
        simp [monogonPositions, PEquiv.single] at hb
      · exact Sum.inl_injective (Sum.inr_injective e)
    · obtain ⟨x, hx⟩ := x
      obtain ⟨i, rfl⟩ := circle_marks x
      exact absurd hx (Option.some_ne_none _)
    · show monogonPositions.symm _ = none
      simp [monogonPositions, PEquiv.single, PEquiv.symm]
    · obtain ⟨x, hx⟩ := x
      replace hx : monogonPositions.symm (.inr (.inl x)) = none := hx
      obtain rfl : x = (⟨0, by omega⟩ : Fin monogonMarking.linkArcs.length) :=
        Fin.ext (Nat.lt_one_iff.1 (x.isLt.trans_le hlen.2.le))
      simp [monogonPositions, PEquiv.single, PEquiv.symm] at hx
    · rcases monogon_marks b with ⟨r, rfl⟩ | rfl
      · exact absurd hb (Option.some_ne_none _)
      · rfl
    · obtain rfl : i = 0 := by omega
      refine ⟨?_, rfl⟩
      show monogonPositions.symm _ = none
      simp [monogonPositions, PEquiv.single, PEquiv.symm]
    · simp only [Set.mem_Iio] at hp hq
      omega

end KhovanovRozansky.Test

end
