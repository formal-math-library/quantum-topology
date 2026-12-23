import Canon.Lemmas.BMW.MarkovModel.Level

/-!
# The Jucys–Murphy elements of a model

`L k` belongs to the level of `k + 1` strands and commutes with the level of `k` strands. With `y = L k`, `y' = L (k + 1)`, `g = g k`, `e = e k` one has `y y' = y' y`,
`g y y' = y y' g`, `y' e = e y' = r⁻² y⁻¹ e`, and the two exchange relations
`y g = g y' - η y' + η r⁻² e y⁻¹` and `g y = y' g - η y' + η r⁻² y⁻¹ e`, where `η = q - q⁻¹`.
-/

namespace BMW

namespace MarkovModel

variable {r q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B]
  (M : MarkovModel r q B)

/-- The element `L (k + 1)` as a product. -/
theorem L_succ_val (k : ℕ) : (M.L (k + 1) : B) = (M.G k : B) * M.L k * M.G k := by
  rw [L_succ, Units.val_mul, Units.val_mul]

/-- `L k` and its inverse belong to the level of `k + 1` strands. -/
theorem L_mem (k : ℕ) :
    (M.L k : B) ∈ M.level (k + 1) ∧ (((M.L k)⁻¹ : Bˣ) : B) ∈ M.level (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hG := M.G_mem (i := k) (n := k + 1 + 1) (by omega)
    have hG' := M.G_inv_mem (i := k) (n := k + 1 + 1) (by omega)
    simp only [L_succ, mul_inv_rev, Units.val_mul]
    exact ⟨mul_mem (mul_mem hG (M.mem_level_of_le (by omega) ih.1)) hG,
      mul_mem hG' (mul_mem (M.mem_level_of_le (by omega) ih.2) hG')⟩

/-- `L k⁻¹` belongs to every level of more than `k` strands. -/
theorem L_inv_mem_of_lt {k n : ℕ} (h : k < n) : (((M.L k)⁻¹ : Bˣ) : B) ∈ M.level n :=
  M.mem_level_of_le h (M.L_mem k).2

/-- `L k` commutes with the crossings of index below `k - 1`. -/
theorem commute_L_G : ∀ {k i : ℕ}, i + 1 < k → Commute (M.L k : B) (M.G i)
  | 0, i, h => absurd h (by omega)
  | 1, i, h => absurd h (by omega)
  | k + 2, i, h => by
    rcases Nat.lt_or_ge i k with hi | hi
    · rw [L_succ_val]
      have h1 : Commute (M.G (k + 1) : B) (M.G i) := (M.G_comm (by omega)).symm
      exact (h1.mul_left (commute_L_G (by omega))).mul_left h1
    · obtain rfl : i = k := by omega
      have hc : Commute (M.L i : B) (M.G (i + 1)) := M.commute_G_of_mem le_rfl (M.L_mem i).1
      show (M.L (i + 2) : B) * M.G i = M.G i * M.L (i + 2)
      rw [L_succ_val, L_succ_val]
      simp only [← mul_assoc]
      calc (M.G (i + 1) : B) * M.G i * M.L i * M.G i * M.G (i + 1) * M.G i
          = (M.G (i + 1) : B) * M.G i * M.L i *
              ((M.G i : B) * M.G (i + 1) * M.G i) := by simp only [mul_assoc]
        _ = (M.G (i + 1) : B) * M.G i * ((M.L i : B) * M.G (i + 1)) *
              ((M.G i : B) * M.G (i + 1)) := by rw [M.braid]; simp only [mul_assoc]
        _ = ((M.G (i + 1) : B) * M.G i * M.G (i + 1)) * M.L i *
              ((M.G i : B) * M.G (i + 1)) := by rw [hc.eq]; simp only [mul_assoc]
        _ = _ := by rw [← M.braid]; simp only [mul_assoc]

/-- `L k` commutes with the level of `k` strands. -/
theorem commute_L (hη : eta q ≠ 0) {k : ℕ} {a : B} (ha : a ∈ M.level k) :
    Commute (M.L k : B) a := by
  refine M.level_induction (p := fun a => Commute (M.L k : B) a) ?_ ?_ ?_ ?_ ?_ ha
  · exact fun c => Algebra.commute_algebraMap_right c _
  · exact fun i hi => M.commute_L_G hi
  · exact fun i hi => M.commute_E_of_commute_G hη (M.commute_L_G hi)
  · exact fun a b ha hb => ha.add_right hb
  · exact fun a b ha hb => ha.mul_right hb

/-- Two successive Jucys–Murphy elements commute. -/
theorem commute_L_L_succ (hη : eta q ≠ 0) (k : ℕ) :
    Commute (M.L k : B) (M.L (k + 1)) :=
  (M.commute_L hη (M.L_mem k).1).symm

/-- The product of two successive Jucys–Murphy elements commutes with the crossing between
them. -/
theorem commute_L_mul_L_succ (hη : eta q ≠ 0) (k : ℕ) :
    Commute ((M.L k : B) * M.L (k + 1)) (M.G k) := by
  have h := (M.commute_L_L_succ hη k).eq
  rw [L_succ_val] at h ⊢
  simp only [← mul_assoc] at h
  show (M.L k : B) * ((M.G k : B) * M.L k * M.G k) * M.G k =
    (M.G k : B) * ((M.L k : B) * ((M.G k : B) * M.L k * M.G k))
  simp only [← mul_assoc]
  rw [h]

/-- `e k * L k * L (k + 1) = r⁻² e k`. -/
theorem E_mul_L_mul_L_succ : ∀ k : ℕ,
    M.E k * (M.L k : B) * M.L (k + 1) = ((r : ℂ) ^ 2)⁻¹ • M.E k
  | 0 => by
    rw [L_succ_val, L_zero, Units.val_one, mul_one, mul_one, ← mul_assoc, E_mul_G,
      smul_mul_assoc, E_mul_G, smul_smul, pow_two, mul_inv]
  | k + 1 => by
    have ih := E_mul_L_mul_L_succ k
    have hc : Commute (M.L k : B) (M.G (k + 1)) := M.commute_G_of_mem le_rfl (M.L_mem k).1
    rw [M.L_succ_val (k + 1), M.L_succ_val k]
    rw [M.L_succ_val k] at ih
    set g : B := ((M.G k : Bˣ) : B)
    set g' : B := ((M.G (k + 1) : Bˣ) : B)
    set l : B := ((M.L k : Bˣ) : B)
    have hb : g * g' * g = g' * g * g' := M.braid k
    calc M.E (k + 1) * (g * l * g) * (g' * (g * l * g) * g')
        = M.E (k + 1) * g * l * (g * g' * g) * l * g * g' := by simp only [mul_assoc]
      _ = M.E (k + 1) * g * (l * g') * g * (g' * l) * g * g' := by
          rw [hb]; simp only [mul_assoc]
      _ = (M.E (k + 1) * g * (g' * l) * g) * (g' * l) * g * g' := by rw [hc.eq]
      _ = (M.E (k + 1) * g * (g' * l) * g) * (l * g') * g * g' :=
          congrArg (fun t => M.E (k + 1) * g * (g' * l) * g * t * g * g') hc.eq.symm
      _ = M.E (k + 1) * g * g' * l * g * l * (g' * g * g') := by simp only [mul_assoc]
      _ = (M.E (k + 1) * g * g') * l * g * l * g * g' * g := by
          rw [← hb]; simp only [mul_assoc]
      _ = M.E (k + 1) * (M.E k * l * (g * l * g)) * g' * g := by
          rw [M.E_succ_mul_G_mul_G]; simp only [mul_assoc]
      _ = ((r : ℂ) ^ 2)⁻¹ • (M.E (k + 1) * (M.E k * g' * g)) := by
          rw [ih]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = ((r : ℂ) ^ 2)⁻¹ • M.E (k + 1) := by
          rw [M.E_mul_G_succ_mul_G, ← mul_assoc, M.E_succ_mul_E_mul]

/-- `e k * L (k + 1) = r⁻² e k * (L k)⁻¹`. -/
theorem E_mul_L_succ (hη : eta q ≠ 0) (k : ℕ) :
    M.E k * (M.L (k + 1) : B) = ((r : ℂ) ^ 2)⁻¹ • (M.E k * (((M.L k)⁻¹ : Bˣ) : B)) := by
  have h := congrArg (fun t => t * (((M.L k)⁻¹ : Bˣ) : B)) (M.E_mul_L_mul_L_succ k)
  rwa [mul_assoc (M.E k), (M.commute_L_L_succ hη k).eq, ← mul_assoc, Units.mul_inv_cancel_right,
    smul_mul_assoc] at h

/-- `L (k + 1) * e k = r⁻² (L k)⁻¹ * e k`. -/
theorem L_succ_mul_E (hη : eta q ≠ 0) (k : ℕ) :
    (M.L (k + 1) : B) * M.E k = ((r : ℂ) ^ 2)⁻¹ • ((((M.L k)⁻¹ : Bˣ) : B) * M.E k) := by
  have h1 : (M.L k : B) * M.L (k + 1) * M.E k = ((r : ℂ) ^ 2)⁻¹ • M.E k := by
    rw [(M.commute_E_of_commute_G hη (M.commute_L_mul_L_succ hη k)).eq, ← mul_assoc,
      E_mul_L_mul_L_succ]
  have h := congrArg (fun t => (((M.L k)⁻¹ : Bˣ) : B) * t) h1
  rwa [mul_assoc, Units.inv_mul_cancel_left, mul_smul_comm] at h

/-- `y g = g y' - η y' + η r⁻² e y⁻¹`. -/
theorem L_mul_G (hη : eta q ≠ 0) (k : ℕ) :
    (M.L k : B) * M.G k = (M.G k : B) * M.L (k + 1) - eta q • (M.L (k + 1) : B) +
      (eta q * ((r : ℂ) ^ 2)⁻¹) • (M.E k * (((M.L k)⁻¹ : Bˣ) : B)) := by
  have h : (((M.G k)⁻¹ : Bˣ) : B) * M.L (k + 1) = (M.L k : B) * M.G k := by
    rw [L_succ_val, mul_assoc, Units.inv_mul_cancel_left]
  rw [← h, G_inv_eq, add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul,
    E_mul_L_succ M hη, smul_smul]

/-- `g y = y' g - η y' + η r⁻² y⁻¹ e`. -/
theorem G_mul_L (hη : eta q ≠ 0) (k : ℕ) :
    (M.G k : B) * M.L k = (M.L (k + 1) : B) * M.G k - eta q • (M.L (k + 1) : B) +
      (eta q * ((r : ℂ) ^ 2)⁻¹) • ((((M.L k)⁻¹ : Bˣ) : B) * M.E k) := by
  have h : (M.L (k + 1) : B) * (((M.G k)⁻¹ : Bˣ) : B) = (M.G k : B) * M.L k := by
    rw [L_succ_val, Units.mul_inv_cancel_right]
  rw [← h, G_inv_eq, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_one,
    L_succ_mul_E M hη, smul_smul]

end MarkovModel

end BMW
