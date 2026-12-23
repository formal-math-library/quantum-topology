/-
Runs of events along the curves of a sweep, and the lines that a sweep reaches.
-/
import Canon.Bridge.Proofs.Hennings.SweepDefs

/-!
# Runs of events and lines of a sweep

* `Canon.BeadCalculus.Sweep.runProd_add`: a run made of two runs.
* `Canon.BeadCalculus.Sweep.map_runProd_full`: a cyclic form gives one value on all full runs of
  a curve.
* `Canon.BeadCalculus.Sweep.Steps.mem_line_iff`: the line of a sweep holds the edges whose lower
  event is below it and whose upper event is not.
-/

noncomputable section

namespace Canon.BeadCalculus.Sweep

open SlicedTangle

variable {n : ℕ} {N : Fin n → ℕ}

/-- The next event lies on the same curve. -/
theorem succEv_fst (e : Ev N) : (succEv e).1 = e.1 := rfl

/-- Two different events have different successors. -/
theorem succEv_injective : Function.Injective (succEv (N := N)) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  obtain rfl : i = j := congrArg Sigma.fst h
  have := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  exact congrArg (Sigma.mk i) ((finRotate _).injective this)

/-- The `m`-th successor, read on the positions of the curve. -/
theorem iterate_succEv (e : Ev N) (m : ℕ) :
    succEv^[m] e = ⟨e.1, ⟨(e.2.val + m) % N e.1, Nat.mod_lt _ e.2.pos⟩⟩ := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt e.2.isLt]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, succEv]
    refine congrArg (Sigma.mk e.1) (Fin.ext ?_)
    obtain ⟨i, x⟩ := e
    obtain ⟨M, hM⟩ : ∃ M, N i = M + 1 := ⟨N i - 1, by have := x.pos; omega⟩
    simp only
    have key : ∀ {K : ℕ} (hK : K = M + 1) (y : Fin K), (finRotate K y).val = (y.val + 1) % K := by
      rintro K rfl y
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    rw [key hM, Nat.mod_add_mod, Nat.add_assoc]

/-- All successors lie on the same curve. -/
theorem iterate_succEv_fst (e : Ev N) (m : ℕ) : (succEv^[m] e).1 = e.1 := by
  rw [iterate_succEv]

/-- The successors of an event come back after one turn and not earlier. -/
theorem iterate_succEv_eq_self_iff (e : Ev N) (m : ℕ) :
    succEv^[m] e = e ↔ N e.1 ∣ m := by
  rw [iterate_succEv]
  constructor
  · intro h
    have h' := congrArg (fun x : Ev N => (x.2 : ℕ)) h
    simp only at h'
    rw [Nat.dvd_iff_mod_eq_zero]
    have h2 := e.2.isLt
    have h3 := Nat.mod_lt m e.2.pos
    rw [Nat.add_mod, Nat.mod_eq_of_lt h2] at h'
    rcases lt_or_ge (e.2.val + m % N e.1) (N e.1) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h'
      omega
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h'
      omega
  · rintro ⟨q, rfl⟩
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    simp [Nat.mod_eq_of_lt e.2.isLt]

/-- After one turn the successor is the event itself. -/
theorem iterate_succEv_turn (e : Ev N) : succEv^[N e.1] e = e :=
  (iterate_succEv_eq_self_iff e _).2 dvd_rfl

/-- Every event of a curve is among the first turn of successors of any other. -/
theorem exists_iterate_succEv (a : Ev N) {e : Ev N} (h : e.1 = a.1) :
    ∃ j, 1 ≤ j ∧ j ≤ N a.1 ∧ succEv^[j] a = e := by
  obtain ⟨i, x⟩ := a
  obtain ⟨i', y⟩ := e
  obtain rfl : i' = i := h
  rcases lt_or_ge x.val y.val with hlt | hge
  · refine ⟨y.val - x.val, by omega, (Nat.sub_le _ _).trans y.isLt.le, ?_⟩
    rw [iterate_succEv]
    refine congrArg (Sigma.mk i') (Fin.ext ?_)
    simp only
    rw [show x.val + (y.val - x.val) = y.val by omega, Nat.mod_eq_of_lt y.isLt]
  · refine ⟨N i' - x.val + y.val, by have := x.isLt; omega,
      by change _ ≤ N i'; have := x.isLt; omega, ?_⟩
    rw [iterate_succEv]
    refine congrArg (Sigma.mk i') (Fin.ext ?_)
    simp only
    rw [show x.val + (N i' - x.val + y.val) = y.val + N i' by have := x.isLt; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]

section Products

variable {H : Type*} [Ring H] (g : Ev N → H)

/-- A run made of two runs is the product, the later one to the left. -/
theorem runProd_add (a : Ev N) (p q : ℕ) :
    runProd g a (p + q) = runProd g (succEv^[p] a) q * runProd g a p := by
  induction q with
  | zero => simp [runProd]
  | succ q ih =>
    rw [← Nat.add_assoc, runProd, ih, runProd, ← mul_assoc]
    congr 2
    rw [← Function.iterate_add_apply, Nat.add_assoc, Nat.add_comm p]

/-- A run of one event. -/
theorem runProd_one (a : Ev N) : runProd g a 1 = g (succEv a) := by simp [runProd]

/-- A run lengthened at its start. -/
theorem runProd_succ_start (a : Ev N) (m : ℕ) :
    runProd g a (m + 1) = runProd g (succEv a) m * g (succEv a) := by
  rw [Nat.add_comm, runProd_add, runProd_one]
  rfl

variable {k : Type*} [CommRing k] [Algebra k H] (μ : H →ₗ[k] k)

/-- A cyclic form has one value on all full runs along a curve. -/
theorem map_runProd_full (hμ : ∀ x y : H, μ (x * y) = μ (y * x)) (a : Ev N) :
    μ (runProd g a (N a.1)) = curveValue μ g a.1 := by
  have hN : 0 < N a.1 := a.2.pos
  rw [curveValue, dif_pos hN]
  generalize hb : (⟨a.1, ⟨N a.1 - 1, by omega⟩⟩ : Ev N) = b
  have h1 : a.1 = b.1 := by rw [← hb]
  obtain ⟨j, -, hj, hja⟩ := exists_iterate_succEv b (e := a) h1
  have hN' : N b.1 = N a.1 := by rw [h1]
  have hj' : succEv^[N b.1 - j] a = b := by
    rw [← hja, ← Function.iterate_add_apply, Nat.sub_add_cancel hj, iterate_succEv_turn]
  rw [show N a.1 = (N b.1 - j) + j by omega, runProd_add, hj', hμ]
  conv_rhs => rw [Nat.add_comm, runProd_add, hja]

end Products

variable {C : Type} {P : Picture N C}

namespace Picture

/-- Of the two edges at an event, one starts and one ends there. -/
theorem eq_or_succEv_eq_of_upper {P : Picture N C} {e p : Ev N} (h : P.upper e = p) :
    (P.up e = true ∧ succEv e = p) ∨ (P.up e = false ∧ e = p) := by
  cases hu : P.up e <;> simp [Picture.upper, hu] at h ⊢ <;> exact h

/-- Of the two edges at an event, one starts and one ends there. -/
theorem eq_or_succEv_eq_of_lower {P : Picture N C} {e p : Ev N} (h : P.lower e = p) :
    (P.up e = true ∧ e = p) ∨ (P.up e = false ∧ succEv e = p) := by
  cases hu : P.up e <;> simp [Picture.lower, hu] at h ⊢ <;> exact h

/-- Only two edges meet at an event, the one that ends and the one that starts there. -/
theorem eq_or_eq_of_ends {P : Picture N C} {e a b p : Ev N} (hab : a ≠ b)
    (he : P.upper e = p ∨ P.lower e = p) (ha : P.upper a = p ∨ P.lower a = p)
    (hb : P.upper b = p ∨ P.lower b = p) : e = a ∨ e = b := by
  have key : ∀ {x : Ev N}, (P.upper x = p ∨ P.lower x = p) → succEv x = p ∨ x = p := by
    intro x hx
    rcases hx with hx | hx
    · exact (eq_or_succEv_eq_of_upper hx).imp And.right And.right
    · exact ((eq_or_succEv_eq_of_lower hx).imp And.right And.right).symm
  rcases key he with he | he <;> rcases key ha with ha | ha <;> rcases key hb with hb | hb
  all_goals first
    | exact absurd (succEv_injective (ha.trans hb.symm)) hab
    | exact absurd (ha.trans hb.symm) hab
    | exact Or.inl (succEv_injective (he.trans ha.symm))
    | exact Or.inl (he.trans ha.symm)
    | exact Or.inr (succEv_injective (he.trans hb.symm))
    | exact Or.inr (he.trans hb.symm)

/-- The edge below a crossing that ends where another edge starts. -/
theorem eq_of_upper_eq_lower {P : Picture N C} {e a a' : Ev N} (ha' : P.lower a' = P.upper a)
    (hl : P.lower a ≠ P.upper a) (he : P.upper e = P.upper a)
    (hne : P.upper a' ≠ P.upper a) : e = a := by
  refine (eq_or_eq_of_ends (b := a') ?_ (.inl he) (.inl rfl) (.inr ha')).resolve_right ?_
  · rintro rfl; exact hl ha'
  · rintro rfl; exact hne he

/-- The edge above a crossing that starts where another edge ends. -/
theorem eq_of_lower_eq_upper {P : Picture N C} {e a a' : Ev N} (ha' : P.lower a' = P.upper a)
    (hl : P.lower a ≠ P.upper a) (he : P.lower e = P.upper a) : e = a' := by
  refine (eq_or_eq_of_ends (b := a') ?_ (.inr he) (.inl rfl) (.inr ha')).resolve_left ?_
  · rintro rfl; exact hl ha'
  · rintro rfl; exact hl he

end Picture

namespace Steps

variable [DecidableEq C] {w : List (Slice (Fin n) (NoCoupon (Fin n)))} {L : List (Ev N)}
  {B : Finset (Ev N)} {D : Finset C}

/-- The line of a sweep holds, once each, the edges whose lower event is below it and whose upper
event is not. -/
theorem nodup_and_mem_line_iff (h : Steps P w L B D) :
    L.Nodup ∧ ∀ e, e ∈ L ↔ P.lower e ∈ B ∧ P.upper e ∉ B := by
  induction h with
  | nil => simp
  | @cross w A R B D a b a' b' c _ hpB hqB hpq _ _ _ ha hb hua hub hA hB ih =>
    obtain ⟨hnd, hiff⟩ := ih
    have hna : a ≠ b := fun e => hpq (by rw [e])
    have la := (hiff a).1 (by simp)
    have lb := (hiff b).1 (by simp)
    have hne_a : P.lower a ≠ P.upper a := fun e => hpB (e ▸ la.1)
    have hne_b : P.lower b ≠ P.upper b := fun e => hqB (e ▸ lb.1)
    simp only [Finset.mem_insert, not_or] at hA hB
    have ha'L : a' ∉ A ++ a :: b :: R := fun hm => hpB (ha ▸ ((hiff a').1 hm).1)
    have hb'L : b' ∉ A ++ a :: b :: R := fun hm => hqB (hb ▸ ((hiff b').1 hm).1)
    have hab' : b' ≠ a' := fun e => hpq (by rw [← ha, ← hb, e])
    refine ⟨?_, fun e => ?_⟩
    · simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append]
        at hnd ha'L hb'L ⊢
      grind
    · constructor
      · intro he
        simp only [List.mem_append, List.mem_cons] at he
        rcases he with he | rfl | rfl | he
        · have := (hiff e).1 (by simp [he])
          refine ⟨by simp [this.1], ?_⟩
          simp only [Finset.mem_insert, not_or]
          refine ⟨fun e' => ?_, fun e' => ?_, this.2⟩
          · obtain rfl := Picture.eq_of_upper_eq_lower ha hne_a e' hA.1
            simp [List.nodup_append] at hnd
            grind
          · obtain rfl := Picture.eq_of_upper_eq_lower hb hne_b e' hB.2.1
            simp [List.nodup_append] at hnd
            grind
        · simp [hb, hB]
        · simp [ha, hA]
        · have := (hiff e).1 (by simp [he])
          refine ⟨by simp [this.1], ?_⟩
          simp only [Finset.mem_insert, not_or]
          refine ⟨fun e' => ?_, fun e' => ?_, this.2⟩
          · obtain rfl := Picture.eq_of_upper_eq_lower ha hne_a e' hA.1
            simp [List.nodup_append] at hnd
            grind
          · obtain rfl := Picture.eq_of_upper_eq_lower hb hne_b e' hB.2.1
            simp [List.nodup_append] at hnd
            grind
      · rintro ⟨hl, hu⟩
        simp only [Finset.mem_insert, not_or] at hl hu
        rcases hl with hl | hl | hl
        · rw [Picture.eq_of_lower_eq_upper ha hne_a hl]; simp
        · rw [Picture.eq_of_lower_eq_upper hb hne_b hl]; simp
        · have := (hiff e).2 ⟨hl, hu.2.2⟩
          simp only [List.mem_append, List.mem_cons] at this ⊢
          rcases this with h | rfl | rfl | h
          · exact .inl h
          · exact absurd rfl hu.1
          · exact absurd rfl hu.2.1
          · exact .inr (.inr (.inr h))
  | @cup w A R B D a b _ hpB hb hu _ _ hA hB ih =>
    obtain ⟨hnd, hiff⟩ := ih
    simp only [Finset.mem_insert, not_or] at hA hB
    have hab : a ≠ b := fun e => by rw [e] at hu; cases hq : P.up b <;> simp [hq] at hu
    have haL : a ∉ A ++ R := fun hm => hpB ((hiff a).1 hm).1
    have hbL : b ∉ A ++ R := fun hm => hpB (hb ▸ ((hiff b).1 hm).1)
    refine ⟨?_, fun e => ?_⟩
    · simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append]
        at hnd haL hbL ⊢
      grind
    · constructor
      · intro he
        simp only [List.mem_append, List.mem_cons] at he
        have old : e ∈ A ++ R → P.lower e ∈ insert (P.lower a) B ∧
            P.upper e ∉ insert (P.lower a) B := fun hm => by
          have := (hiff e).1 hm
          refine ⟨by simp [this.1], ?_⟩
          simp only [Finset.mem_insert, not_or]
          refine ⟨fun e' => ?_, this.2⟩
          rcases Picture.eq_or_eq_of_ends hab (.inl e') (.inr rfl) (.inr hb) with rfl | rfl
          exacts [haL hm, hbL hm]
        rcases he with he | rfl | rfl | he
        · exact old (by simp [he])
        · simp [hA]
        · simp [hb, hB]
        · exact old (by simp [he])
      · rintro ⟨hl, hu'⟩
        simp only [Finset.mem_insert, not_or] at hl hu'
        rcases hl with hl | hl
        · rcases Picture.eq_or_eq_of_ends hab (.inr hl) (.inr rfl) (.inr hb) with rfl | rfl <;> simp
        · have := (hiff e).2 ⟨hl, hu'.2⟩
          simp only [List.mem_append, List.mem_cons] at this ⊢
          rcases this with h | h
          exacts [.inl h, .inr (.inr (.inr h))]
  | @cap w A R B D a b _ hpB hb hu _ _ ih =>
    obtain ⟨hnd, hiff⟩ := ih
    have hab : a ≠ b := fun e => by rw [e] at hu; cases hq : P.up b <;> simp [hq] at hu
    have la := (hiff a).1 (by simp)
    have lb := (hiff b).1 (by simp)
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnd
    refine ⟨?_, fun e => ?_⟩
    · simp only [List.nodup_append]
      grind
    · constructor
      · intro he
        have := (hiff e).1 (by simp at he ⊢; tauto)
        refine ⟨by simp [this.1], ?_⟩
        simp only [Finset.mem_insert, not_or]
        refine ⟨fun e' => ?_, this.2⟩
        rcases Picture.eq_or_eq_of_ends hab (.inl e') (.inl rfl) (.inl hb) with rfl | rfl <;>
          simp only [List.mem_append] at he <;> grind
      · rintro ⟨hl, hu'⟩
        simp only [Finset.mem_insert, not_or] at hl hu'
        rcases hl with hl | hl
        · exfalso
          rcases Picture.eq_or_eq_of_ends hab (.inr hl) (.inl rfl) (.inl hb) with rfl | rfl
          exacts [hpB (hl ▸ la.1), hpB (hl ▸ lb.1)]
        · have := (hiff e).2 ⟨hl, hu'.2⟩
          simp only [List.mem_append, List.mem_cons] at this ⊢
          rcases this with h | rfl | rfl | h
          · exact .inl h
          · exact absurd rfl hu'.1
          · exact absurd hb hu'.1
          · exact .inr h

/-- The crossings of the swept events are swept. -/
theorem mem_of_kind (h : Steps P w L B D) {p : Ev N} (hp : p ∈ B) {c : C} {o : Bool}
    (hk : P.kind p = some (c, o)) : c ∈ D := by
  induction h generalizing p with
  | nil => simp at hp
  | cross _ _ _ _ _ hka hkb _ _ _ _ _ _ ih =>
    rcases Finset.mem_insert.1 hp with rfl | hp
    · rw [hka] at hk; simp at hk; simp [hk.1]
    rcases Finset.mem_insert.1 hp with rfl | hp
    · rw [hkb] at hk; simp at hk; simp [hk.1]
    exact Finset.mem_insert_of_mem (ih hp hk)
  | cup _ _ _ _ hk0 _ _ _ ih =>
    rcases Finset.mem_insert.1 hp with rfl | hp
    · rw [hk0] at hk; cases hk
    exact ih hp hk
  | cap _ _ _ _ hk0 _ ih =>
    rcases Finset.mem_insert.1 hp with rfl | hp
    · rw [hk0] at hk; cases hk
    exact ih hp hk

end Steps

end Canon.BeadCalculus.Sweep

end
