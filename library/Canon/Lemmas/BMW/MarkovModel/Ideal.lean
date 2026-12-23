import Canon.Lemmas.BMW.MarkovModel.Expectation
import Canon.Lemmas.BMW.MarkovModel.Murphy
import Canon.Lemmas.BMW.MarkovModel.Opposite

/-!
# The ideal of the new cup over a cap

In the level of `m + 2` strands the span of the products `u * e m * v`, with `u` and `v` from the
level of `m + 1` strands, is a two-sided ideal: the ideal of the basic construction.
-/

namespace BMW

namespace MarkovModel

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B]
  (M : MarkovModel r q B)

/-- The span of the products `u * e m * v` with `u`, `v` in the level of `m + 1` strands. -/
def sandwich (m : ℕ) : Submodule ℂ B :=
  Submodule.span ℂ {X | ∃ u ∈ M.level (m + 1), ∃ v ∈ M.level (m + 1), X = u * M.E m * v}

/-- The generators of the sandwich. -/
theorem mul_E_mul_mem_sandwich {m : ℕ} {u v : B} (hu : u ∈ M.level (m + 1))
    (hv : v ∈ M.level (m + 1)) : u * M.E m * v ∈ M.sandwich m :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

/-- The sandwich lies in the level of `m + 2` strands. -/
theorem sandwich_le (m : ℕ) : M.sandwich m ≤ Subalgebra.toSubmodule (M.level (m + 2)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u, hu, v, hv, rfl⟩
  show u * M.E m * v ∈ M.level (m + 2)
  exact mul_mem (mul_mem (M.mem_level_of_le (Nat.le_succ _) hu) (M.E_mem (by omega)))
    (M.mem_level_of_le (Nat.le_succ _) hv)

/-- `g m * u * e m` is in the sandwich. -/
theorem G_mul_mul_E_mem_sandwich {m : ℕ} {u : B} (hu : u ∈ M.level (m + 1)) :
    (M.G m : B) * u * M.E m ∈ M.sandwich m := by
  have h1 : ∀ a b : B, a ∈ M.level (m + 1) → b ∈ M.level (m + 1) → ∀ c : ℂ,
      c • (a * M.E m * b) ∈ M.sandwich m := fun a b ha hb c =>
    Submodule.smul_mem _ c (M.mul_E_mul_mem_sandwich ha hb)
  obtain _ | k := m
  · obtain ⟨c, rfl⟩ := M.exists_eq_smul_one le_rfl hu
    rw [mul_smul_comm, mul_one, smul_mul_assoc, M.G_mul_E, smul_smul, ← mul_one (M.E 0),
      ← one_mul (M.E 0)]
    exact h1 _ _ (one_mem _) (one_mem _) _
  · have hup : ∀ a ∈ M.level (k + 1), a ∈ M.level (k + 1 + 1) := fun a ha =>
      M.mem_level_of_le (by omega) ha
    have key : ∀ χ : B, (M.G (k + 1) : B) * χ * M.E (k + 1) ∈ M.sandwich (k + 1) →
        ∀ a ∈ M.level (k + 1), ∀ b ∈ M.level (k + 1),
        (M.G (k + 1) : B) * (a * χ * b) * M.E (k + 1) ∈ M.sandwich (k + 1) := by
      intro χ hχ a ha b hb
      have e1 : (M.G (k + 1) : B) * (a * χ * b) * M.E (k + 1) =
          a * ((M.G (k + 1) : B) * χ * M.E (k + 1)) * b := by
        rw [mul_assoc ((M.G (k + 1) : B)), mul_assoc (a * χ),
          (M.commute_E_of_mem le_rfl hb).eq]
        simp only [← mul_assoc]
        rw [← (M.commute_G_of_mem le_rfl ha).eq]
      rw [e1]
      generalize hY : (M.G (k + 1) : B) * χ * M.E (k + 1) = Y at hχ
      clear hY e1
      induction hχ using Submodule.span_induction with
      | mem X hX =>
        obtain ⟨u', hu', v', hv', rfl⟩ := hX
        have e2 : a * (u' * M.E (k + 1) * v') * b = a * u' * M.E (k + 1) * (v' * b) := by
          simp only [mul_assoc]
        rw [e2]
        exact M.mul_E_mul_mem_sandwich (mul_mem (hup a ha) hu') (mul_mem hv' (hup b hb))
      | zero => rw [mul_zero, zero_mul]; exact zero_mem _
      | add X X' _ _ hX hX' => rw [mul_add, add_mul]; exact add_mem hX hX'
      | smul c X _ hX => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c hX
    refine M.level_induction_last
      (p := fun u => (M.G (k + 1) : B) * u * M.E (k + 1) ∈ M.sandwich (k + 1))
      ?_ ?_ ?_ ?_ ?_ hu
    · intro a ha b hb
      have h := key 1 ?_ a ha b hb
      · rwa [mul_one] at h
      rw [mul_one, M.G_mul_E, ← mul_one (M.E (k + 1)), ← one_mul (M.E (k + 1))]
      exact h1 _ _ (one_mem _) (one_mem _) _
    · refine key _ ?_
      rw [M.G_succ_mul_G_mul_E, ← mul_one (M.E k * M.E (k + 1))]
      exact M.mul_E_mul_mem_sandwich (M.E_mem (by omega)) (one_mem _)
    · refine key _ ?_
      have e1 : (M.G (k + 1) : B) * M.E k * M.E (k + 1) =
          (M.G (k + 1) : B) * M.G (k + 1) * ((M.G k : B) * M.E (k + 1)) := by
        rw [mul_assoc (M.G (k + 1) : B), ← M.G_succ_mul_G_mul_E, mul_assoc, mul_assoc]
      have e2 : (M.G k : B) * M.E (k + 1) + eta q • (M.E k * M.E (k + 1)) -
          eta q • M.E (k + 1) = (M.G (k + 1) : B) * M.E k * M.E (k + 1) := by
        rw [e1, M.G_mul_self, sub_mul, add_mul, one_mul, smul_mul_assoc, smul_mul_assoc,
          ← mul_assoc, M.G_succ_mul_G_mul_E, ← mul_assoc (M.E (k + 1)) (M.G k : B),
          M.E_succ_mul_G_mul_E, smul_smul, mul_assoc, inv_mul_cancel₀ r.ne_zero, mul_one]
      rw [← e2]
      have hGk := M.mul_E_mul_mem_sandwich (m := k + 1) (M.G_mem (i := k) (by omega)) (one_mem _)
      have hEk := M.mul_E_mul_mem_sandwich (m := k + 1) (M.E_mem (i := k) (by omega)) (one_mem _)
      have hE1 := M.mul_E_mul_mem_sandwich (m := k + 1) (one_mem _) (one_mem _)
      rw [mul_one] at hGk hEk
      rw [one_mul, mul_one] at hE1
      exact sub_mem (add_mem hGk (Submodule.smul_mem _ _ hEk)) (Submodule.smul_mem _ _ hE1)
    · exact fun a b ha hb => by rw [mul_add, add_mul]; exact add_mem ha hb
    · exact fun c a ha => by
        rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-- The sandwich is a left ideal of the level of `m + 2` strands. -/
theorem mul_mem_sandwich (hx : loop r q ≠ 0) {m : ℕ} {a X : B}
    (ha : a ∈ M.level (m + 2)) (hX : X ∈ M.sandwich m) : a * X ∈ M.sandwich m := by
  have step : ∀ a : B, (∀ u ∈ M.level (m + 1), ∀ v ∈ M.level (m + 1),
      a * (u * M.E m * v) ∈ M.sandwich m) → ∀ X ∈ M.sandwich m, a * X ∈ M.sandwich m := by
    intro a h X hX
    induction hX using Submodule.span_induction with
    | mem X hX => obtain ⟨u, hu, v, hv, rfl⟩ := hX; exact h u hu v hv
    | zero => rw [mul_zero]; exact zero_mem _
    | add X X' _ _ hX hX' => rw [mul_add]; exact add_mem hX hX'
    | smul c X _ hX => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hX
  have right : ∀ v ∈ M.level (m + 1), ∀ Y ∈ M.sandwich m, Y * v ∈ M.sandwich m := by
    intro v hv Y hY
    induction hY using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨u, hu, w, hw, rfl⟩ := hY
      rw [mul_assoc]
      exact M.mul_E_mul_mem_sandwich hu (mul_mem hw hv)
    | zero => rw [zero_mul]; exact zero_mem _
    | add Y Y' _ _ hY hY' => rw [add_mul]; exact add_mem hY hY'
    | smul c Y _ hY => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hY
  revert X hX
  refine M.level_induction (p := fun a => ∀ {X}, X ∈ M.sandwich m → a * X ∈ M.sandwich m)
    ?_ ?_ ?_ ?_ ?_ ha
  · intro c X hX
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ c hX
  · intro i hi X hX
    rcases Nat.lt_or_ge i m with h | h
    · refine step _ (fun u hu v hv => ?_) X hX
      rw [← mul_assoc, ← mul_assoc]
      exact M.mul_E_mul_mem_sandwich (mul_mem (M.G_mem (by omega)) hu) hv
    · obtain rfl : i = m := by omega
      refine step _ (fun u hu v hv => ?_) X hX
      rw [← mul_assoc, ← mul_assoc]
      exact right v hv _ (M.G_mul_mul_E_mem_sandwich hu)
  · intro i hi X hX
    rcases Nat.lt_or_ge i m with h | h
    · refine step _ (fun u hu v hv => ?_) X hX
      rw [← mul_assoc, ← mul_assoc]
      exact M.mul_E_mul_mem_sandwich (mul_mem (M.E_mem (by omega)) hu) hv
    · obtain rfl : i = m := by omega
      refine step _ (fun u hu v hv => ?_) X hX
      rw [← mul_assoc, ← mul_assoc, M.E_mul_mul_E hx hu]
      exact M.mul_E_mul_mem_sandwich (M.mem_level_of_le (by omega) (M.cond_mem _ _)) hv
  · intro a b ha hb X hX
    rw [add_mul]
    exact add_mem (ha hX) (hb hX)
  · intro a b ha hb X hX
    rw [mul_assoc]
    exact ha (hb hX)

/-- The sandwich of the opposite model is the opposite of the sandwich. -/
theorem op_mem_sandwich {m : ℕ} {X : B} (hX : X ∈ M.sandwich m) :
    MulOpposite.op X ∈ M.op.sandwich m := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hX
    rw [MulOpposite.op_mul, MulOpposite.op_mul, ← mul_assoc]
    exact M.op.mul_E_mul_mem_sandwich (M.mem_op_level.2 hv) (M.mem_op_level.2 hu)
  | zero => exact zero_mem _
  | add X X' _ _ hX hX' => exact add_mem hX hX'
  | smul c X _ hX => exact Submodule.smul_mem _ c hX

/-- What lies in the sandwich of the opposite model comes from the sandwich. -/
theorem unop_mem_sandwich {m : ℕ} {X : Bᵐᵒᵖ} (hX : X ∈ M.op.sandwich m) :
    X.unop ∈ M.sandwich m := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hX
    rw [MulOpposite.unop_mul, MulOpposite.unop_mul, ← mul_assoc]
    exact M.mul_E_mul_mem_sandwich (M.mem_op_level.1 hv) (M.mem_op_level.1 hu)
  | zero => exact zero_mem _
  | add X X' _ _ hX hX' => exact add_mem hX hX'
  | smul c X _ hX => exact Submodule.smul_mem _ c hX

/-- The sandwich is a right ideal of the level of `m + 2` strands. -/
theorem mem_sandwich_mul (hx : loop r q ≠ 0) {m : ℕ} {a X : B}
    (ha : a ∈ M.level (m + 2)) (hX : X ∈ M.sandwich m) : X * a ∈ M.sandwich m :=
  M.unop_mem_sandwich (M.op.mul_mem_sandwich hx (a := MulOpposite.op a)
    (M.mem_op_level.2 ha) (M.op_mem_sandwich hX))

/-- The new cup over a cap is in the sandwich. -/
theorem E_mem_sandwich (m : ℕ) : M.E m ∈ M.sandwich m := by
  rw [← mul_one (M.E m), ← one_mul (M.E m)]
  exact M.mul_E_mul_mem_sandwich (one_mem _) (one_mem _)

end MarkovModel

end BMW
