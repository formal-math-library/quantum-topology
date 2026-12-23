/-
The bracket of a rotational Gauss code is the evaluation of a sliced diagram of the link turned
over.
-/
import Canon.Bridge.Proofs.Hennings.CodeReading
import Canon.Bridge.Proofs.Hennings.HeightExists
import Canon.Bridge.Proofs.Hennings.HeightTraced
import Canon.Bridge.Proofs.Hennings.SweepBracket
import Canon.Bridge.Proofs.Hennings.TurnedLink
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouringSumEvaluation

/-!
# The bracket of a diagram of a link

A plane diagram with a rotational Gauss code is rotated until its height is in general position,
turned over and reversed. The sweep of the turned link is a sliced diagram of it, and the
evaluation of this diagram with the reverse structure and `λ ∘ S` is the bracket of the code.

## Main results

* `Hennings.exists_diagram_eq_bracket`: the bracket as the evaluation of a sliced diagram.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open Real Set

namespace Hennings

open Canon Canon.BeadCalculus.Sweep

variable {n m : ℕ} {D : Diagram.PlaneDiagram n} {b : Fin n → ℝ} {pos : Fin m → Bool}
  {W : Fin n → ℤ} {code : Fin n → List (Fin m × Bool × ℤ)}

/-- A parameter of the window over a crossing is one of its two passages. -/
theorem CodeReading.eq_branch (C : CodeReading D b pos W code) {i : Fin n} {u : ℝ}
    (hl : b i ≤ u) (hr : u < b i + 2 * π) {c : Fin m} (h : D i u = C.pt c) {o : Bool}
    (ho : D.IsOver i u ↔ o = true) : C.branch c o = (i, u) := by
  by_cases hs : Diagram.SameParam i (C.branch c o).1 u (C.branch c o).2
  · exact (eq_of_sameParam_of_window hs ⟨hl, hr⟩ (C.branch_mem c o)).symm
  · have hx := D.isOver_xor (h.trans (C.apply_branch c o).symm) hs
    rw [ho, C.isOver_branch c o] at hx
    cases o <;> simp at hx

/-- The position before a position of a cycle. -/
theorem finRotate_symm_of_succ_eq {N : ℕ} {x y : Fin N}
    (h : x.val + 1 = y.val ∨ y.val = 0 ∧ x.val + 1 = N) : (finRotate N).symm y = x := by
  rw [Equiv.symm_apply_eq]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := y.pos; omega⟩
  refine Fin.ext ?_
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rcases h with h | ⟨h0, h1⟩
  · rw [h, Nat.mod_eq_of_lt y.isLt]
  · rw [h1, Nat.mod_self, h0]

variable {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf K)
  (C : CodeReading D b pos W code) (α : ℝ)

/-- The angle of the rotated diagram, in half turns, along the parameters of the turned link. -/
def CodeReading.turns (i : Fin n) (t : ℝ) : ℝ := (C.θ i (-(2 * π * t)) + α) / π

theorem CodeReading.sin_turns (i : Fin n) (t : ℝ) (z : ℤ) (h : C.turns α i t = z) :
    sin (C.θ i (-(2 * π * t)) + α) = 0 := by
  rw [CodeReading.turns, div_eq_iff pi_ne_zero] at h
  rw [h]
  exact sin_int_mul_pi z

include hD

/-- The velocities of the turned link in terms of the angle of the diagram. -/
theorem CodeReading.deriv_turned (i : Fin n) (t : ℝ) :
    deriv ((K.turned α).abscissa i) t =
        2 * π * ‖deriv (D i) (-(2 * π * t))‖ * cos (C.θ i (-(2 * π * t)) + α) ∧
      deriv ((K.turned α).ordinate i) t =
        -(2 * π * ‖deriv (D i) (-(2 * π * t))‖ * sin (C.θ i (-(2 * π * t)) + α)) := by
  rw [K.deriv_turned_abscissa α hD, K.deriv_turned_ordinate α hD, cos_add, sin_add]
  set u := -(2 * π * t)
  have h0 : deriv (D i) u 0 = ‖deriv (D i) u‖ * cos (C.θ i u) := by
    conv_lhs => rw [C.deriv_eq i u]
    simp
  have h1 : deriv (D i) u 1 = ‖deriv (D i) u‖ * sin (C.θ i u) := by
    conv_lhs => rw [C.deriv_eq i u]
    simp
  rw [h0, h1]
  constructor <;> ring

theorem CodeReading.ordinate_eq_zero_iff (i : Fin n) (t : ℝ) :
    deriv ((K.turned α).ordinate i) t = 0 ↔ sin (C.θ i (-(2 * π * t)) + α) = 0 := by
  rw [(C.deriv_turned hD α i t).2, neg_eq_zero, mul_eq_zero,
    or_iff_right (mul_ne_zero two_pi_pos.ne' (norm_ne_zero_iff.2 (D.deriv_ne_zero _ _)))]

theorem CodeReading.ordinate_pos_iff (i : Fin n) (t : ℝ)
    (h : sin (C.θ i (-(2 * π * t)) + α) ≠ 0) :
    0 < deriv ((K.turned α).ordinate i) t ↔ ⌊C.turns α i t⌋ % 2 = 1 := by
  have hpos : 0 < 2 * π * ‖deriv (D i) (-(2 * π * t))‖ :=
    mul_pos two_pi_pos (norm_pos_iff.2 (D.deriv_ne_zero _ _))
  rw [(C.deriv_turned hD α i t).2, neg_pos, CodeReading.turns, ← Int.not_even_iff,
    ← sin_pos_iff_even h]
  constructor
  · intro h1 h2
    exact absurd (mul_pos hpos h2) (not_lt.2 h1.le)
  · intro h1
    exact mul_neg_of_pos_of_neg hpos (lt_of_le_of_ne (not_lt.1 h1) h)

include C in
/-- The events of the turned link in the windows of the code. -/
theorem CodeReading.exists_events (hM : (K.turned α).IsHeightGeneric) :
    ∃ (N : Fin n → ℕ) (E : (K.turned α).HeightEvents N), (∀ i, 0 < N i) ∧
      (∀ i, StrictMono fun q => E.time ⟨i, q⟩) ∧
      ∀ e : Ev N, E.time e ∈ Ioc (-b e.1 / (2 * π) - 1) (-b e.1 / (2 * π) - 1 + 1) := by
  refine Canon.Link.exists_heightEvents hM (fun i => -b i / (2 * π) - 1) fun i => ?_
  refine (Set.finite_range fun p : Fin m × Bool =>
    -(C.branch p.1 p.2).2 / (2 * π)).subset fun u ⟨hu, hd⟩ => ?_
  obtain ⟨c, hcu⟩ : D i (-(2 * π * u)) ∈ Set.range C.pt := by
    rw [C.range_pt]
    exact (K.isDoublePoint_turned_iff α hD i u).1 hd
  simp only [mem_Ioc, sub_add_cancel, sub_lt_iff_lt_add, div_lt_iff₀ two_pi_pos,
    le_div_iff₀ two_pi_pos] at hu
  classical
  have := C.eq_branch (i := i) (u := -(2 * π * u)) (by linarith [hu.2]) (by linarith [hu.1])
    hcu.symm (o := decide (D.IsOver i (-(2 * π * u)))) decide_eq_true_iff.symm
  exact ⟨(c, decide (D.IsOver i (-(2 * π * u)))), by simp only [this]; field_simp⟩

omit hD

section Events

variable {α : ℝ} {N : Fin n → ℕ} (E : (K.turned α).HeightEvents N)

/-- The parameter in the diagram of an event of the turned link. -/
def eventParam (e : Ev N) : ℝ := -(2 * π * E.time e)

/-- The points of the crossings in the projection of the turned link. -/
def CodeReading.crossPoint (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (α : ℝ) (c : Fin m) :
    ℝ × ℝ :=
  (K.turned α).shadow (C.branch c true).1 (-(C.branch c true).2 / (2 * π))

/-- The half-turns of the rotated diagram on an edge. -/
def CodeReading.edgeTurns (e : Ev N) : ℤ := ⌊C.turns α e.1 (E.middle e)⌋

theorem neg_two_pi_mul_neg_div (x : ℝ) : -(2 * π * (-x / (2 * π))) = x := by field_simp

variable (hwin : ∀ e : Ev N,
  E.time e ∈ Ioc (-b e.1 / (2 * π) - 1) (-b e.1 / (2 * π) - 1 + 1))

include hwin in
theorem eventParam_mem (e : Ev N) :
    b e.1 ≤ eventParam E e ∧ eventParam E e < b e.1 + 2 * π := by
  have h := hwin e
  simp only [mem_Ioc, sub_add_cancel, sub_lt_iff_lt_add, div_lt_iff₀ two_pi_pos,
    le_div_iff₀ two_pi_pos] at h
  constructor <;> simp only [eventParam] <;> linarith

include hD

theorem CodeReading.crossPoint_eq_iff (e : Ev N) (c : Fin m) :
    C.crossPoint K α c = E.point e ↔ D e.1 (eventParam E e) = C.pt c := by
  show (K.turned α).shadow _ _ = (K.turned α).shadow e.1 (E.time e) ↔ _
  rw [K.shadow_turned_eq_iff α hD, neg_two_pi_mul_neg_div, C.apply_branch]
  exact eq_comm

theorem CodeReading.crossPoint_injective : Function.Injective (C.crossPoint K α) := fun c c' h =>
  C.pt_injective <| by
    rw [← C.apply_branch c true, ← C.apply_branch c' true]
    have := (K.shadow_turned_eq_iff α hD).1 h
    rwa [neg_two_pi_mul_neg_div, neg_two_pi_mul_neg_div] at this

theorem CodeReading.isDoublePoint_event_iff (e : Ev N) :
    (K.turned α).IsDoublePoint (e.1, E.time e) ↔ ∃ c, D e.1 (eventParam E e) = C.pt c := by
  rw [K.isDoublePoint_turned_iff α hD, ← C.range_pt]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

include hwin in
theorem CodeReading.exists_event (c : Fin m) (o : Bool) :
    ∃ e : Ev N, e.1 = (C.branch c o).1 ∧ eventParam E e = (C.branch c o).2 := by
  set x := (C.branch c o).2
  have hd : (K.turned α).IsDoublePoint ((C.branch c o).1, -x / (2 * π)) := by
    rw [K.isDoublePoint_turned_iff α hD, neg_two_pi_mul_neg_div, C.apply_branch, ← C.range_pt]
    exact mem_range_self c
  obtain ⟨e, he, z, hz⟩ := E.exists_time _ _ (.inl hd)
  have hs : Diagram.SameParam e.1 (C.branch c o).1 (eventParam E e) x := by
    refine ⟨he, z, ?_⟩
    have hx : x = -(2 * π * (E.time e + z)) := by rw [← hz, neg_two_pi_mul_neg_div]
    rw [hx, eventParam]
    ring
  exact ⟨e, he, congrArg Prod.snd
    (eq_of_sameParam_of_window hs (eventParam_mem E hwin e) (C.branch_mem c o))⟩

include hwin in
theorem CodeReading.exists_crossPoint_iff (p : ℝ × ℝ) :
    (∃ c, C.crossPoint K α c = p) ↔
      ∃ e, E.point e = p ∧ (K.turned α).IsDoublePoint (e.1, E.time e) := by
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨e, he, hue⟩ := C.exists_event hD E hwin c true
    have hpe : D e.1 (eventParam E e) = C.pt c := by rw [he, hue, C.apply_branch]
    exact ⟨e, ((C.crossPoint_eq_iff hD E e c).2 hpe).symm,
      (C.isDoublePoint_event_iff hD E e).2 ⟨c, hpe⟩⟩
  · rintro ⟨e, rfl, hd⟩
    obtain ⟨c, hc'⟩ := (C.isDoublePoint_event_iff hD E e).1 hd
    exact ⟨c, (C.crossPoint_eq_iff hD E e c).2 hc'⟩

variable (hM : (K.turned α).IsHeightGeneric)

include hM hwin in
/-- An event at a crossing is a passage of the diagram with over and under exchanged. -/
theorem CodeReading.branch_of_kind {e : Ev N} {c : Fin m} {o : Bool}
    (hk : (E.picture (C.crossPoint K α)).kind e = some (c, o)) :
    C.branch c (!o) = (e.1, eventParam E e) ∧ D e.1 (eventParam E e) = C.pt c ∧
      (K.turned α).IsDoublePoint (e.1, E.time e) := by
  obtain ⟨hce, rfl⟩ := E.point_of_kind hk
  have hpe := (C.crossPoint_eq_iff hD E e c).1 hce
  have hd := (C.isDoublePoint_event_iff hD E e).2 ⟨c, hpe⟩
  refine ⟨?_, hpe, hd⟩
  obtain ⟨e', hne, he'⟩ := (E.isDoublePoint_iff e).1 hd
  have hD' : D e'.1 (eventParam E e') = D e.1 (eventParam E e) :=
    (K.shadow_turned_eq_iff α hD).1 he'
  have hns : ¬ Diagram.SameParam e.1 e'.1 (eventParam E e) (eventParam E e') := fun h =>
    E.not_congr_of_ne hne (Knot.Link.congr_iff_sameParam.2 h)
  have hov := (E.over_eq hM hne he').1
  refine C.eq_branch (eventParam_mem E hwin e).1 (eventParam_mem E hwin e).2 hpe ?_
  have h2 := hD.2 e'.1 e.1 (eventParam E e') (eventParam E e) hD' fun h => hns h.symm
  rw [K.turned_height, K.turned_height, neg_lt_neg_iff] at hov
  rw [D.isOver_xor hD'.symm hns, h2]
  exact (not_congr hov.symm).trans (by simp)

theorem CodeReading.sin_ne_zero_of_mem_Ioo (e : Ev N) {x : ℝ}
    (hx : x ∈ Ioo (E.time e) (E.next e)) : sin (C.θ e.1 (-(2 * π * x)) + α) ≠ 0 := fun h =>
  E.not_isEvent e x hx (.inr ((C.ordinate_eq_zero_iff hD α e.1 x).2 h))

theorem CodeReading.up_eq (e : Ev N) : E.up e = decide (C.edgeTurns E e % 2 = 1) := by
  have hm := E.middle_mem e
  have h0 := C.sin_ne_zero_of_mem_Ioo hD E e hm
  rw [Bool.eq_iff_iff, decide_eq_true_iff, E.sign_deriv e (Ioo_subset_Icc_self hm)
    fun h => h0 ((C.ordinate_eq_zero_iff hD α e.1 _).1 h)]
  exact C.ordinate_pos_iff hD α e.1 _ h0

theorem CodeReading.edgeTurns_le (e : Ev N) {x : ℝ} (hx : x ∈ Icc (E.time e) (E.next e)) :
    (C.edgeTurns E e : ℝ) ≤ C.turns α e.1 x ∧ C.turns α e.1 x ≤ C.edgeTurns E e + 1 :=
  mem_Icc_floor_of_forall_ne_int
    ((((C.continuous_θ e.1).comp (continuous_const.mul continuous_id).neg).add
      continuous_const).div_const π).continuousOn
    (fun y hy z hz => C.sin_ne_zero_of_mem_Ioo hD E e hy (C.sin_turns α e.1 y z hz))
    (E.middle_mem e) hx

variable (hmono : ∀ i, StrictMono fun q => E.time ⟨i, q⟩)

include hwin hmono in
/-- The half-turns on the edge before an event, continued to the event. -/
theorem CodeReading.edgeTurns_pred_le (i : Fin n) (e : Fin (N i)) :
    ((C.edgeTurns E ⟨i, (finRotate _).symm e⟩ + 2 * (if e.val = 0 then W i else 0) : ℤ) : ℝ) ≤
        C.turns α i (E.time ⟨i, e⟩) ∧
      C.turns α i (E.time ⟨i, e⟩) ≤
        ((C.edgeTurns E ⟨i, (finRotate _).symm e⟩ + 2 * (if e.val = 0 then W i else 0) : ℤ) : ℝ) +
          1 := by
  obtain ⟨h1, h2⟩ :=
    C.edgeTurns_le hD E _ (right_mem_Icc.2 (E.lt_next ⟨i, (finRotate _).symm e⟩).le)
  rw [E.next_predEv_eq (r := fun j => -b j / (2 * π) - 1) hmono hwin i e] at h1 h2
  split at h1
  next h0 =>
    rw [if_pos h0] at h2
    have hs : C.turns α i (E.time ⟨i, e⟩ + 1) = C.turns α i (E.time ⟨i, e⟩) - 2 * W i := by
      have hper := C.θ_add_period i (-(2 * π * (E.time ⟨i, e⟩ + 1)))
      rw [show -(2 * π * (E.time ⟨i, e⟩ + 1)) + 2 * π = -(2 * π * E.time ⟨i, e⟩) by ring] at hper
      simp only [CodeReading.turns, hper]
      field_simp
      ring
    rw [hs] at h1 h2
    rw [if_pos h0]
    push_cast
    constructor <;> linarith
  next h0 =>
    rw [if_neg h0, add_zero] at h2
    rw [add_zero] at h1
    rw [if_neg h0]
    push_cast
    constructor <;> linarith

include hM hwin hmono in
/-- The passages of the picture are those of the code. -/
theorem CodeReading.passages_eq (i : Fin n) :
    passages (E.picture (C.crossPoint K α)) i = (code i).map fun p => (p.1, p.2.1) := by
  classical
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [List.eq_nil_iff_forall_not_mem.2
        fun p (_ : p ∈ passages (E.picture (C.crossPoint K α)) i) => p.1.elim0 (α := False),
      List.eq_nil_iff_forall_not_mem.2
        fun p (_ : p ∈ (code i).map fun p => (p.1, p.2.1)) => p.1.elim0 (α := False)]
  have hcr := C.exists_crossPoint_iff hD E hwin
  let u : Fin (N i) → ℝ := fun q => eventParam E ⟨i, q.rev⟩
  let φ : ℝ → Fin m × Bool := fun x =>
    if h : ∃ p : Fin m × Bool, C.branch p.1 p.2 = (i, x) then h.choose else (⟨0, hm⟩, false)
  have hφ : ∀ x c o, C.branch c o = (i, x) → φ x = (c, o) := by
    intro x c o h
    have hex : ∃ p : Fin m × Bool, C.branch p.1 p.2 = (i, x) := ⟨(c, o), h⟩
    simp only [φ, dif_pos hex]
    have hp := hex.choose_spec
    have e1 : hex.choose.1 = c := C.pt_injective (by
      rw [← C.apply_branch c o, ← C.apply_branch hex.choose.1 hex.choose.2, hp, h])
    refine Prod.ext e1 (Bool.eq_iff_iff.2 ?_)
    rw [← C.isOver_branch c o, ← C.isOver_branch hex.choose.1 hex.choose.2, hp, h]
  let isD : Fin (N i) → Bool := fun q =>
    decide ((K.turned α).IsDoublePoint (i, E.time ⟨i, q.rev⟩))
  have hF : ∀ q : Fin (N i),
      ((E.picture (C.crossPoint K α)).kind ⟨i, q.rev⟩).map (fun co => (co.1, !co.2)) =
        if isD q then some (φ (u q)) else none := by
    intro q
    cases hk : (E.picture (C.crossPoint K α)).kind ⟨i, q.rev⟩ with
    | none =>
      rw [if_neg]
      · rfl
      · simpa [isD] using (E.kind_eq_none_iff hcr _).1 hk
    | some co =>
      obtain ⟨h1, -, h3⟩ := C.branch_of_kind hD E hwin hM (c := co.1) (o := co.2) hk
      rw [if_pos (by simpa [isD] using h3), hφ _ _ _ h1]
      rfl
  have hfm : ∀ l : List (Fin (N i)),
      (l.filterMap fun q =>
          ((E.picture (C.crossPoint K α)).kind ⟨i, q.rev⟩).map fun co => (co.1, !co.2)) =
        ((l.filter isD).map u).map φ := by
    intro l
    induction l with
    | nil => rfl
    | cons q l ih => cases hq : isD q <;> simp [hF q, hq, ih]
  rw [passages, hfm, C.map_code i (((List.finRange (N i)).filter isD).map u) ?_ ?_ φ ?_]
  · refine List.Pairwise.map _ (fun q q' (h : q < q') => ?_)
      ((List.pairwise_lt_finRange (N i)).sublist List.filter_sublist)
    exact neg_lt_neg (mul_lt_mul_of_pos_left (hmono i (Fin.rev_lt_rev.2 h)) two_pi_pos)
  · intro x
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, isD,
      decide_eq_true_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(eventParam_mem E hwin ⟨i, q.rev⟩).1, (eventParam_mem E hwin ⟨i, q.rev⟩).2,
        (K.isDoublePoint_turned_iff α hD i _).1 hq⟩
    · rintro ⟨h1, h2, h3⟩
      rw [← C.range_pt] at h3
      obtain ⟨c, hc'⟩ := h3
      have hb := C.eq_branch h1 h2 hc'.symm (o := decide (D.IsOver i x)) decide_eq_true_iff.symm
      obtain ⟨⟨i', q⟩, he, hue⟩ := C.exists_event hD E hwin c (decide (D.IsOver i x))
      rw [hb] at he hue
      obtain rfl : i' = i := he
      refine ⟨q.rev, ?_, ?_⟩
      · rw [Fin.rev_rev]
        exact (C.isDoublePoint_event_iff hD E ⟨i', q⟩).2 ⟨c, by rw [hue, hc']⟩
      · show eventParam E ⟨i', q.rev.rev⟩ = x
        rw [Fin.rev_rev]
        exact hue
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    have hq' := (List.mem_filter.1 hq).2
    obtain ⟨c, hc'⟩ :=
      (C.isDoublePoint_event_iff hD E ⟨i, q.rev⟩).1 (by simpa [isD] using hq')
    have hb := C.eq_branch (eventParam_mem E hwin ⟨i, q.rev⟩).1
      (eventParam_mem E hwin ⟨i, q.rev⟩).2 hc'
      (o := decide (D.IsOver i (u q))) decide_eq_true_iff.symm
    rw [hφ _ _ _ hb]
    exact ⟨hc', decide_eq_true_iff⟩

include hM hwin in
/-- A passage through a crossing is regular for the height. -/
theorem CodeReading.sin_ne_zero_of_kind {e : Ev N} {c : Fin m} {o : Bool}
    (hk : (E.picture (C.crossPoint K α)).kind e = some (c, o)) :
    sin (C.θ e.1 (eventParam E e) + α) ≠ 0 := fun h =>
  hM.not_double e.1 (E.time e) ((C.ordinate_eq_zero_iff hD α e.1 _).2 h)
    (C.branch_of_kind hD E hwin hM hk).2.2

omit hD in
theorem CodeReading.sin_add_sub_ne_zero (α : ℝ) (c : Fin m) :
    sin ((C.θ (C.branch c false).1 (C.branch c false).2 + α) -
      (C.θ (C.branch c true).1 (C.branch c true).2 + α)) ≠ 0 := by
  rw [add_sub_add_right_eq_sub]
  exact C.sin_ne_zero c

include hM hwin in
/-- The turned crossing has its strand from the lower left on top exactly if the rotated one,
with both branches directed upwards, has the smaller angle on top. -/
theorem CodeReading.leftOver_iff (c : Fin m) :
    (E.picture (C.crossPoint K α)).leftOver c = true ↔
      Int.fract ((C.θ (C.branch c true).1 (C.branch c true).2 + α) / π) <
        Int.fract ((C.θ (C.branch c false).1 (C.branch c false).2 + α) / π) := by
  obtain ⟨eo, heo, hueo⟩ := C.exists_event hD E hwin c false
  obtain ⟨eu, heu, hueu⟩ := C.exists_event hD E hwin c true
  have hinj := C.crossPoint_injective (α := α) hD
  have hpo : C.crossPoint K α c = E.point eo :=
    (C.crossPoint_eq_iff hD E eo c).2 (by rw [heo, hueo, C.apply_branch])
  have hpu : C.crossPoint K α c = E.point eu :=
    (C.crossPoint_eq_iff hD E eu c).2 (by rw [heu, hueu, C.apply_branch])
  have hko := E.kind_eq hinj hpo
  have hku := E.kind_eq hinj hpu
  have hne : eu ≠ eo := fun h => by
    have h1 := C.isOver_branch c true
    rw [← heu, ← hueu, h, heo, hueo, C.isOver_branch] at h1
    simp at h1
  have hoo : E.over eo = true := by
    have h := (C.branch_of_kind hD E hwin hM hko).1
    rw [heo, hueo] at h
    have h' := C.isOver_branch c (!E.over eo)
    rw [h, C.isOver_branch] at h'
    cases hh : E.over eo
    · simp [hh] at h'
    · rfl
  have hpq : E.point eu = E.point eo := hpu.symm.trans hpo
  have hou : E.over eu = false := by rw [(E.over_eq hM hne hpq).2, hoo]; rfl
  have hslope : ∀ e : Ev N, (K.turned α).slopeAt e.1 (E.time e) =
      -(cos (C.θ e.1 (eventParam E e) + α) / sin (C.θ e.1 (eventParam E e) + α)) := by
    intro e
    rw [Canon.Link.slopeAt, (C.deriv_turned hD α e.1 _).1, (C.deriv_turned hD α e.1 _).2,
      div_neg, mul_div_mul_left _ _
        (mul_ne_zero two_pi_pos.ne' (norm_ne_zero_iff.2 (D.deriv_ne_zero _ _)))]
    rfl
  have hso := C.sin_ne_zero_of_kind hD E hwin hM hko
  have hsu := C.sin_ne_zero_of_kind hD E hwin hM hku
  rw [heo, hueo] at hso
  rw [heu, hueu] at hsu
  rw [← cot_lt_cot_iff hso hsu (C.sin_add_sub_ne_zero α c), ← neg_lt_neg_iff, ← hueo, ← heo,
    ← hueu, ← heu, ← hslope, ← hslope]
  rcases lt_or_gt_of_ne (E.slope_ne hM hne hpq) with h | h
  · rw [E.leftOver_eq hM hpo hne hpq h, hoo]
    exact iff_of_true rfl h
  · rw [E.leftOver_eq hM hpu hne.symm hpq.symm h, hou]
    exact iff_of_false Bool.false_ne_true h.asymm

omit hD in
/-- The full turns at the gaps between the events, against the direction of the turned link. -/
def CodeReading.gapTurns (hN : ∀ i, 0 < N i) (i : Fin n) (j : Fin (N i + 1)) : ℤ :=
  if h : j.val < N i then C.edgeTurns E ⟨i, Fin.rev ⟨j.val, h⟩⟩ / 2
  else C.edgeTurns E ⟨i, Fin.rev ⟨0, hN i⟩⟩ / 2 + W i

omit hD in
theorem CodeReading.gapTurns_castSucc_succ (hN : ∀ i, 0 < N i) (i : Fin n) (q : Fin (N i)) :
    C.gapTurns E hN i q.castSucc = C.edgeTurns E ⟨i, q.rev⟩ / 2 ∧
      C.gapTurns E hN i q.succ = C.edgeTurns E ⟨i, (finRotate _).symm q.rev⟩ / 2 +
        if q.rev.val = 0 then W i else 0 := by
  refine ⟨by simp [CodeReading.gapTurns], ?_⟩
  by_cases h : q.val + 1 < N i
  · have e : (finRotate _).symm q.rev = Fin.rev ⟨q.val + 1, h⟩ :=
      finRotate_symm_of_succ_eq (.inl (by simp only [Fin.val_rev]; omega))
    rw [e, if_neg (by simp only [Fin.val_rev]; omega), add_zero]
    simp [CodeReading.gapTurns, h]
  · have e : (finRotate _).symm q.rev = Fin.rev ⟨0, hN i⟩ :=
      finRotate_symm_of_succ_eq
        (.inr ⟨by simp only [Fin.val_rev]; omega, by simp only [Fin.val_rev]; omega⟩)
    rw [e, if_pos (by simp only [Fin.val_rev]; omega)]
    simp [CodeReading.gapTurns, h]

include hM hwin hmono in
/-- At a crossing the gaps have the turns of the passage, and the edge its direction. -/
theorem CodeReading.crossing_turns (hN : ∀ i, 0 < N i) (i : Fin n) (q : Fin (N i)) (c : Fin m)
    (o : Bool) (hk : (E.picture (C.crossPoint K α)).kind ⟨i, q.rev⟩ = some (c, o)) :
    (E.picture (C.crossPoint K α)).up ⟨i, q.rev⟩ =
        decide ((if o then ⌊(C.θ (C.branch c false).1 (C.branch c false).2 + α) / π⌋
          else ⌊(C.θ (C.branch c true).1 (C.branch c true).2 + α) / π⌋) % 2 = 1) ∧
      C.gapTurns E hN i q.castSucc =
        (if o then ⌊(C.θ (C.branch c false).1 (C.branch c false).2 + α) / π⌋
          else ⌊(C.θ (C.branch c true).1 (C.branch c true).2 + α) / π⌋) / 2 ∧
      C.gapTurns E hN i q.succ = C.gapTurns E hN i q.castSucc := by
  obtain ⟨hb, -, -⟩ := C.branch_of_kind hD E hwin hM hk
  have hs0 := C.sin_ne_zero_of_kind hD E hwin hM hk
  set f := C.turns α i (E.time ⟨i, q.rev⟩) with hf
  have hfl : (if o then ⌊(C.θ (C.branch c false).1 (C.branch c false).2 + α) / π⌋
      else ⌊(C.θ (C.branch c true).1 (C.branch c true).2 + α) / π⌋) = ⌊f⌋ := by
    have hf' : (C.θ (C.branch c (!o)).1 (C.branch c (!o)).2 + α) / π = f := by rw [hb]; rfl
    rw [← hf']
    cases o <;> rfl
  have hni : ∀ z : ℤ, f ≠ z := fun z hz => hs0 (C.sin_turns α i _ z hz)
  have hkey : ∀ z : ℤ, (z : ℝ) ≤ f → f ≤ z + 1 → z = ⌊f⌋ := fun z h1 h2 =>
    (Int.floor_eq_iff.2 ⟨h1, lt_of_le_of_ne h2 (by exact_mod_cast hni (z + 1))⟩).symm
  have h1 := C.edgeTurns_le hD E ⟨i, q.rev⟩ (left_mem_Icc.2 (E.lt_next _).le)
  have h2 := C.edgeTurns_pred_le hD E hwin hmono i q.rev
  have e1 := hkey _ h1.1 h1.2
  have e2 := hkey _ h2.1 h2.2
  obtain ⟨ha1, ha2⟩ := C.gapTurns_castSucc_succ E hN i q
  rw [hfl, Canon.Link.HeightEvents.picture_up]
  refine ⟨by rw [C.up_eq hD E, e1], by rw [ha1, e1], ?_⟩
  rw [ha1, ha2, e1, ← e2]
  split <;> omega

include hM hwin hmono in
/-- At an extremum the gaps differ by the turn. -/
theorem CodeReading.critical_turns (hN : ∀ i, 0 < N i) (i : Fin n) (q : Fin (N i))
    (hk : (E.picture (C.crossPoint K α)).kind ⟨i, q.rev⟩ = none) :
    ((E.picture (C.crossPoint K α)).turn ⟨i, q.rev⟩ = 1 ∨
        (E.picture (C.crossPoint K α)).turn ⟨i, q.rev⟩ = -1 ∨
        (E.picture (C.crossPoint K α)).turn ⟨i, q.rev⟩ = 0) ∧
      C.gapTurns E hN i q.succ =
        C.gapTurns E hN i q.castSucc + (E.picture (C.crossPoint K α)).turn ⟨i, q.rev⟩ := by
  have hnd := (E.kind_eq_none_iff (C.exists_crossPoint_iff hD E hwin) _).1 hk
  have h0 : deriv ((K.turned α).ordinate i) (E.time ⟨i, q.rev⟩) = 0 :=
    (E.isEvent ⟨i, q.rev⟩).resolve_left hnd
  have hs0 := (C.ordinate_eq_zero_iff hD α i _).1 h0
  obtain ⟨z, hz⟩ := sin_eq_zero_iff.1 hs0
  have hf : C.turns α i (E.time ⟨i, q.rev⟩) = z := by
    rw [CodeReading.turns, div_eq_iff pi_ne_zero, hz]
  have hcos : 0 < deriv ((K.turned α).abscissa i) (E.time ⟨i, q.rev⟩) ↔ z % 2 = 0 := by
    rw [(C.deriv_turned hD α i _).1, ← hz,
      mul_pos_iff_of_pos_left (mul_pos two_pi_pos (norm_pos_iff.2 (D.deriv_ne_zero _ _))),
      cos_int_mul_pi]
    rcases Int.even_or_odd z with he | hod
    · simp [he.neg_one_zpow, Int.even_iff.1 he]
    · simp [hod.neg_one_zpow, Int.odd_iff.1 hod]
  obtain ⟨hupw, hupp⟩ := E.up_critical hM (p := (⟨i, q.rev⟩ : Ev N)) h0
  have h1 := C.edgeTurns_le hD E ⟨i, q.rev⟩ (left_mem_Icc.2 (E.lt_next _).le)
  have h2 := C.edgeTurns_pred_le hD E hwin hmono i q.rev
  rw [hf] at h1 h2
  norm_cast at h1 h2
  obtain ⟨ha1, ha2⟩ := C.gapTurns_castSucc_succ E hN i q
  have hpar1 := C.up_eq hD E ⟨i, q.rev⟩
  have hpar2 := C.up_eq hD E (Canon.Link.HeightEvents.predEv (K := K.turned α) ⟨i, q.rev⟩)
  rw [hupp, hpar1] at hpar2
  have hpar : C.edgeTurns E ⟨i, (finRotate _).symm q.rev⟩ % 2 = 1 ↔
      ¬ C.edgeTurns E ⟨i, q.rev⟩ % 2 = 1 := by
    rw [← decide_eq_true_iff (p := C.edgeTurns E ⟨i, (finRotate _).symm q.rev⟩ % 2 = 1)]
    show decide (C.edgeTurns E (Canon.Link.HeightEvents.predEv (K := K.turned α) ⟨i, q.rev⟩) % 2
      = 1) = true ↔ _
    rw [← hpar2]
    simp
  have hw : 0 < deriv (deriv ((K.turned α).ordinate i)) (E.time ⟨i, q.rev⟩) ↔
      C.edgeTurns E ⟨i, q.rev⟩ % 2 = 1 := by
    rw [← hupw, hpar1, decide_eq_true_iff]
  have ht : (E.picture (C.crossPoint K α)).turn ⟨i, q.rev⟩ =
      if z % 2 = 0 then (if C.edgeTurns E ⟨i, q.rev⟩ % 2 = 1 then 1 else -1) else 0 := by
    show (if 0 < deriv ((K.turned α).abscissa i) (E.time ⟨i, q.rev⟩) then
      (if 0 < deriv (deriv ((K.turned α).ordinate i)) (E.time ⟨i, q.rev⟩) then (1 : ℤ) else -1)
      else 0) = _
    simp only [hcos, hw]
  rw [ht, ha1, ha2]
  by_cases hq0 : q.rev.val = 0 <;> simp only [hq0, if_true, if_false] at h2 ⊢ <;>
    split_ifs <;> refine ⟨by simp, ?_⟩ <;> omega

end Events

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  {ι : Type*} [Fintype ι]

/-- The bracket of a rotational Gauss code of a projection of a link is the evaluation, with the
reverse structure and `λ ∘ S`, of a sliced diagram of the link turned over and reversed. -/
theorem exists_diagram_eq_bracket {G : Hˣ} (hG : Hopf.IsPivotalElem k (G : H))
    (hv : Canon.IsRibbonElement R v) (hg : Canon.balancedElement hv = (G : H)) (lam : H →ₗ[k] k)
    (hχ : Canon.IsAdInvariant (lam ∘ₗ HopfAlgebra.antipode k)) (s t : ι → H)
    (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf K)
    (hc : IsRotationalGaussCode D b pos W code) :
    ∃ (α : ℝ) (d : SlicedTangle Unit (SlicedTangle.NoCoupon Unit) [] []),
      d.linkDiagram.IsProjectionOf (K.turned α) ∧
        adInvariantEvaluation hv.reverse (lam ∘ₗ HopfAlgebra.antipode k) hχ d =
          bracket lam G s t pos W code := by
  obtain ⟨C⟩ := hc.nonempty_codeReading
  obtain ⟨α, hM⟩ := K.exists_isHeightGeneric_turned hD
  obtain ⟨N, E, hN, hmono, hwin⟩ := C.exists_events hD α hM
  have hinj := C.crossPoint_injective (α := α) hD
  have hcr := C.exists_crossPoint_iff hD E hwin
  obtain ⟨w, hsteps⟩ := E.exists_steps hM hinj hcr
  obtain ⟨d, hdw, hval⟩ := exists_sliced_eq_bracket hG hv hg lam hχ s t hR pos W code
    (fun c => ⌊C.θ (C.branch c true).1 (C.branch c true).2 / π⌋)
    (fun c => ⌊C.θ (C.branch c false).1 (C.branch c false).2 / π⌋)
    (fun i p hp => by
      have h := C.mem_code i p hp
      obtain ⟨c, o, h'⟩ := p
      cases o <;> simpa using h)
    hsteps hN (C.passages_eq hD E hwin hM hmono) C.countP_code
    (fun c => ⌊(C.θ (C.branch c true).1 (C.branch c true).2 + α) / π⌋)
    (fun c => ⌊(C.θ (C.branch c false).1 (C.branch c false).2 + α) / π⌋)
    (fun c => by
      rw [floor_div_pi_add_ite (C.sin_ne_zero c) (C.pos_iff c)]
      have := floor_div_pi_add_ite (C.sin_add_sub_ne_zero α c) (C.leftOver_iff hD E hwin hM c)
      rw [add_sub_add_right_eq_sub] at this
      exact this.symm)
    (C.gapTurns E hN)
    (fun i => by simp [CodeReading.gapTurns, hN i])
    (C.crossing_turns hD E hwin hM hmono hN)
    (C.critical_turns hD E hwin hM hmono hN)
  refine ⟨α, d.colourStrands (fun _ => ()), ?_, ?_⟩
  · obtain ⟨sl, hp⟩ := d
    subst hdw
    exact E.exists_isProjectionOf hM hinj hcr hN hsteps
  · exact (adInvariantEvaluation_colourStrands hv.reverse hχ _ d).trans hval

end Hennings

end
