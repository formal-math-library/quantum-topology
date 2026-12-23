/-
The signs of exchanges of tangle diagrams in a small disk.
-/
import Canon.Lemmas.BarNatan.Assembly.Unique.Agree
import Canon.Lemmas.BarNatan.Ends.Signs
import Canon.Lemmas.BarNatan.Union.StepRelabel

/-!
# The signs of exchanges

The crossings of a record that is put together up to a relabelling are numbered in two ways: by the
record, and hole by hole.  The sign of an exchange compares the two numberings, before and after it.
Only crossings outside the small disk contribute to the difference of two exchanges that agree on
the crossings, and their contributions before and after cancel.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.Presentation.order`: the crossings, numbered hole by hole.
* `BarNatan.Exchange.sign`: the sign of an exchange.
* `BarNatan.Exchange.SameCrossings.sign_eq`: exchanges that agree on the crossings.
-/

namespace BarNatan

variable {s₀ s : List Bool}

/-- The lexicographic order of all pairs but those with the first index. -/
theorem lex_succ_iff {d : ℕ} {n : Fin (d + 1) → ℕ} (w z : Σ j : Fin d, Fin (n j.succ)) :
    Sigma.Lex (· < ·) (fun _ => (· < ·)) (⟨w.1.succ, w.2⟩ : Σ i, Fin (n i)) ⟨z.1.succ, z.2⟩ ↔
      Sigma.Lex (· < ·) (fun _ => (· < ·)) w z := by
  obtain ⟨j, c⟩ := w
  obtain ⟨j', c'⟩ := z
  constructor
  · intro h
    rcases lt_trichotomy j j' with h1 | rfl | h1
    · exact .left _ _ h1
    · obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ := h
      · exact absurd h (lt_irrefl _)
      · exact .right _ _ h
    · rcases Sigma.lex_iff.1 h with h | ⟨h, -⟩
      · exact absurd (Fin.succ_lt_succ_iff.1 h) (lt_asymm h1)
      · exact absurd (Fin.succ_injective _ h).symm h1.ne
  · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact .left _ _ (Fin.succ_lt_succ_iff.2 h)
    · exact .right _ _ h

namespace OrientedPlanarArcCode

variable {d : ℕ} {ss : Fin d → List Bool} {D : OrientedPlanarArcCode (Fin d) ss s}
  {V : ∀ i, OrientedTangleDiagram (ss i)} {X : OrientedTangleDiagram s}

/-- The crossings of a record put together are numbered lexicographically. -/
theorem Assembly.IsOrdered.cross_lt_iff {A : D.Assembly V X} (hA : A.IsOrdered) {x y} :
    A.cross x < A.cross y ↔ Sigma.Lex (· < ·) (fun _ => (· < ·)) x y := by
  have key : ∀ {x y}, Sigma.Lex (· < ·) (fun _ => (· < ·)) x y → A.cross x < A.cross y := by
    rintro _ _ (⟨c, c', h⟩ | ⟨c, c', h⟩)
    · exact hA.fst _ _ h
    · exact hA.snd _ h
  refine ⟨fun h => ?_, key⟩
  rcases trichotomous_of (Sigma.Lex (· < ·) (fun _ => (· < ·))) x y with h1 | rfl | h1
  · exact h1
  · exact absurd h (lt_irrefl _)
  · exact absurd h (lt_asymm (key h1))

/-- The crossings of a record that is put together up to a relabelling, numbered as in the record
put together. -/
abbrev Presentation.order (P : D.Presentation V X) : LinearOrder (Fin X.numCrossings) :=
  LinearOrder.lift' P.relabelling.cross.symm P.relabelling.cross.symm.injective

theorem Presentation.order_lt_iff {P : D.Presentation V X} (hP : P.assembly.IsOrdered) {x y} :
    P.order.lt (P.cross x) (P.cross y) ↔ Sigma.Lex (· < ·) (fun _ => (· < ·)) x y := by
  have h : ∀ x, P.relabelling.cross.symm (P.cross x) = P.assembly.cross x := fun x =>
    P.relabelling.cross.symm_apply_apply _
  change P.relabelling.cross.symm (P.cross x) < P.relabelling.cross.symm (P.cross y) ↔ _
  rw [h, h, hP.cross_lt_iff]

end OrientedPlanarArcCode

namespace Exchange

variable {L L' : OrientedTangleDiagram s₀} {X Y : OrientedTangleDiagram s} (E : Exchange L L' X Y)
  {F : Exchange L L' X Y}

/-- The **sign of an exchange** compares the numberings of the crossings, before and after it. -/
noncomputable def sign (a : X.State) (a' : Y.State) : ℤ :=
  cubeInvSign inferInstance E.before.order a * cubeInvSign E.after.order inferInstance a'

variable {E} in
/-- Pairs of crossings that two exchanges put in opposite order lie outside the small disk. -/
theorem SameCrossings.exists_eq_rest (h : ∀ c, E.before.cross ⟨0, c⟩ = F.before.cross ⟨0, c⟩)
    {x y : Fin X.numCrossings} (h1 : E.before.order.lt x y) (h2 : F.before.order.lt y x) :
    ∃ w z : E.context.Crossing,
      E.before.cross ⟨w.1.succ, w.2⟩ = x ∧ E.before.cross ⟨z.1.succ, z.2⟩ = y := by
  obtain ⟨⟨i, c⟩, rfl⟩ := E.before.cross.surjective x
  obtain ⟨⟨i', c'⟩, rfl⟩ := E.before.cross.surjective y
  rw [OrientedPlanarArcCode.Presentation.order_lt_iff E.isOrdered_before] at h1
  cases i using Fin.cases with
  | zero =>
    exfalso
    obtain ⟨y, hy⟩ := F.before.cross.surjective (E.before.cross ⟨i', c'⟩)
    rw [h, ← hy, OrientedPlanarArcCode.Presentation.order_lt_iff F.isOrdered_before] at h2
    obtain ⟨c', _, h2⟩ | ⟨c', _, h2⟩ := h2
    · exact absurd h2 (Fin.not_lt_zero _)
    · obtain ⟨rfl, h3⟩ := Sigma.mk.inj (E.before.cross.injective ((h c').trans hy))
      obtain rfl := eq_of_heq h3
      obtain ⟨_, _, h1⟩ | ⟨_, _, h1⟩ := h1
      · exact lt_irrefl _ h1
      · exact lt_asymm h1 h2
  | succ j =>
    cases i' using Fin.cases with
    | zero =>
      exfalso
      obtain ⟨_, _, h1⟩ | _ := h1
      exact absurd h1 (Fin.not_lt_zero _)
    | succ j' => exact ⟨⟨j, c⟩, ⟨j', c'⟩, rfl, rfl⟩

/-- The orders of the crossings outside the small disk before and after an exchange agree. -/
theorem order_lt_iff (w z : E.context.Crossing) :
    E.before.order.lt (E.before.cross ⟨w.1.succ, w.2⟩) (E.before.cross ⟨z.1.succ, z.2⟩) ↔
      E.after.order.lt (E.after.cross ⟨w.1.succ, w.2⟩) (E.after.cross ⟨z.1.succ, z.2⟩) := by
  rw [OrientedPlanarArcCode.Presentation.order_lt_iff E.isOrdered_before,
    OrientedPlanarArcCode.Presentation.order_lt_iff E.isOrdered_after]
  exact (lex_succ_iff (n := fun i => (withActive L E.context.piece i).numCrossings) w z).trans
    (lex_succ_iff (n := fun i => (withActive L' E.context.piece i).numCrossings) w z).symm

variable {E}

/-- The crossings outside the small disk are different. -/
theorem injective_cross_succ : Function.Injective fun w : E.context.Crossing =>
    E.before.cross ⟨w.1.succ, w.2⟩ := by
  rintro ⟨j, c⟩ ⟨j', c'⟩ h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj (E.before.cross.injective h)
  obtain rfl := Fin.succ_injective _ h1
  exact congrArg _ (eq_of_heq h2)

/-- The pairs of crossings that two exchanges put in opposite order, outside the small disk. -/
theorem cubeInv_eq_ncard (h : ∀ c, E.before.cross ⟨0, c⟩ = F.before.cross ⟨0, c⟩) (a : X.State) :
    cubeInv E.before.order F.before.order a =
      Set.ncard {p : E.context.Crossing × E.context.Crossing |
        a (E.before.cross ⟨p.1.1.succ, p.1.2⟩) = true ∧
        a (E.before.cross ⟨p.2.1.succ, p.2.2⟩) = true ∧
        E.before.order.lt (E.before.cross ⟨p.1.1.succ, p.1.2⟩)
          (E.before.cross ⟨p.2.1.succ, p.2.2⟩) ∧
        F.before.order.lt (E.before.cross ⟨p.2.1.succ, p.2.2⟩)
          (E.before.cross ⟨p.1.1.succ, p.1.2⟩)} := by
  refine Eq.trans (congrArg Set.ncard ?_) (Set.ncard_image_of_injective _
    ((injective_cross_succ (E := E)).prodMap injective_cross_succ))
  ext ⟨x, y⟩
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨w, z, rfl, rfl⟩ := SameCrossings.exists_eq_rest h h3 h4
    exact ⟨(w, z), ⟨h1, h2, h3, h4⟩, rfl⟩
  · rintro ⟨⟨w, z⟩, h, h'⟩
    cases h'
    exact h

/-- **The signs of exchanges** that agree on the crossings agree, if the states before and after
them agree outside the small disk. -/
theorem SameCrossings.sign_eq (h : E.SameCrossings F) {a : X.State} {a' : Y.State}
    (ha : ∀ w : E.context.Crossing,
      a (E.before.cross ⟨w.1.succ, w.2⟩) = a' (E.after.cross ⟨w.1.succ, w.2⟩)) :
    E.sign a a' = F.sign a a' := by
  have key : cubeInvSign E.before.order F.before.order a =
      cubeInvSign E.after.order F.after.order a' := by
    refine congrArg ((-1 : ℤ) ^ ·) ((cubeInv_eq_ncard h.before a).trans (Eq.trans
      (congrArg Set.ncard ?_) (cubeInv_eq_ncard (E := E.symm) (F := F.symm) h.after a').symm))
    ext ⟨w, z⟩
    obtain ⟨w', h1, h1'⟩ := h.rest w
    obtain ⟨z', h2, h2'⟩ := h.rest z
    have h3 := E.order_lt_iff w z
    have h4 := F.order_lt_iff z' w'
    rw [← h1, ← h2, ← h1', ← h2'] at h4
    exact and_congr (iff_of_eq (congrArg (· = true) (ha w))) (and_congr
      (iff_of_eq (congrArg (· = true) (ha z))) (and_congr h3 h4))
  unfold sign
  rw [← cubeInvSign_mul_cubeInvSign inferInstance E.before.order F.before.order a, key, mul_assoc,
    cubeInvSign_mul_cubeInvSign]

end Exchange

end BarNatan
