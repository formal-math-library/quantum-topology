import Canon.Lemmas.ComparisonTheorems.QuantumAffine.Centre
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.HalfLoop
import Canon.Lemmas.QuantumAffine.TensorCoproduct

/-!
# The two halves of a quantum affine algebra

For a sign `u` the modes of degrees `u r`, `r ≥ 0`, of the quantum affine algebra, changed by
powers of the central element, satisfy the relations of `HalfLoop`.

## Main definitions

* `ComparisonTheorems.QuantumAffine.halfX`, `halfH`: the modes.

## Main statements

* `ComparisonTheorems.QuantumAffine.halfLoop`: their relations.
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace ComparisonTheorems.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- `φ^s_{i,2s} = k_i^s (s (q_i - q_i⁻¹) h_{i,2s} + (q_i - q_i⁻¹)² h_{i,s}² / 2)`. -/
theorem phi_two (s : ℤˣ) (i : I) : phi C q s i ((s : ℤ) * 2) = k C q s i *
    ((((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) •
        h C q i ⟨(s : ℤ) * 2, mul_ne_zero s.ne_zero two_ne_zero⟩ +
      (((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) ^ 2 / 2) •
        (h C q i ⟨(s : ℤ), s.ne_zero⟩ * h C q i ⟨(s : ℤ), s.ne_zero⟩)) := by
  have hs : (s : ℤ) * ((s : ℤ) * 2) = 2 := by
    rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  have hc : ((s : ℤ) : ℂ) * ((s : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  simp [phi, k, h, freePhi, hs, expCoeff, Finset.sum_range_succ, pow_two, PowerSeries.coeff_mul,
    Finset.antidiagonal]
  rw [smul_smul, smul_smul]
  congr 3
  linear_combination (((qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹) ^ 2 / 2) * hc

variable (C q)

/-- The currents of the half of sign `u`. -/
noncomputable def halfX (u s : ℤˣ) (i : I) (r : ℕ) : QuantumAffine C q :=
  ((cUnit C q ^ (-((1 + (s : ℤ)) * (u * r))) : (QuantumAffine C q)ˣ) : QuantumAffine C q) *
    x C q (s * u) i (u * r)

/-- The Cartan modes of the half of sign `u`. -/
noncomputable def halfH (u : ℤˣ) (i : I) (r : ℕ) : QuantumAffine C q :=
  if hr : r = 0 then 0 else ((u : ℤ) : ℂ) •
    (((cUnit C q ^ (-((u : ℤ) * r)) : (QuantumAffine C q)ˣ) : QuantumAffine C q) *
      h C q i ⟨u * r, mul_ne_zero u.ne_zero (Nat.cast_ne_zero.2 hr)⟩)

variable {C q} [Fintype I] [DecidableEq I]

/-- The monomials past the currents. -/
theorem kWeight_mul_current (μ : I → ℤ) (s : ℤˣ) (i : I) (r : ℤ) :
    (kWeight C q μ : QuantumAffine C q) * x C q s i r =
      ((qPow C q i ^ ((s : ℤ) * C.toWeight μ i) : ℂˣ) : ℂ) •
        (x C q s i r * (kWeight C q μ : QuantumAffine C q)) := by
  induction μ using Pi.single_induction with
  | zero => simp [kWeight_zero, C.toWeight_zero]
  | add f g hf hg =>
    rw [kWeight_add, Units.val_mul, mul_assoc, hg, mul_smul_comm, ← mul_assoc, hf, smul_mul_assoc,
      smul_smul, mul_assoc, C.toWeight_add, Pi.add_apply, mul_add, zpow_add, Units.val_mul,
      mul_comm]
  | single a n =>
    have h : (kUnit C q a : QuantumAffine C q) * x C q s i r =
        ((qPow C q a ^ ((s : ℤ) * C.cartan a i) : ℂˣ) : ℂ) •
          (x C q s i r * (kUnit C q a : QuantumAffine C q)) := k_mul_x s a i r
    have hsingle : C.toWeight (Pi.single a n) i = n * C.cartan i a := by
      rw [C.toWeight_apply]; simp [Pi.single_apply, Finset.sum_ite_eq']
    rw [kWeight_single, units_zpow_mul h n, hsingle, mul_comm (s : ℤ) (C.cartan a i),
      mul_comm n (C.cartan i a), ← mul_assoc (s : ℤ), mul_comm (s : ℤ) (C.cartan i a), zpow_mul,
      qPow_zpow_cartan a i, ← zpow_mul, ← zpow_mul, ← mul_assoc]

/-- The monomials commute with the Cartan modes. -/
theorem commute_kWeight_h (μ : I → ℤ) (i : I) (r : {r : ℤ // r ≠ 0}) :
    Commute (kWeight C q μ : QuantumAffine C q) (h C q i r) := by
  induction μ using Pi.single_induction with
  | zero => rw [kWeight_zero]; exact Commute.one_left _
  | add f g hf hg => rw [kWeight_add, Units.val_mul]; exact hf.mul_left hg
  | single a n =>
    rw [kWeight_single]
    exact Commute.units_zpow_left (u := kUnit C q a) (k_mul_h_comm a i r) n

/-- The `k_i^{±1}` are monomials. -/
theorem k_eq_kWeight (s : ℤˣ) (i : I) :
    k C q s i = (kWeight C q ((s : ℤ) • Pi.single i 1) : QuantumAffine C q) := by
  rw [← Pi.single_smul, smul_eq_mul, mul_one, kWeight_single]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp <;> rfl

omit [Fintype I] [DecidableEq I] in
/-- Central factors leave a twisted commutator. -/
theorem cUnit_mul_sub (m n : ℤ) (a b : QuantumAffine C q) (t : ℂ) :
    ((cUnit C q ^ m : (QuantumAffine C q)ˣ) : QuantumAffine C q) * a *
          (((cUnit C q ^ n : (QuantumAffine C q)ˣ) : QuantumAffine C q) * b) -
        t • (((cUnit C q ^ n : (QuantumAffine C q)ˣ) : QuantumAffine C q) * b *
          (((cUnit C q ^ m : (QuantumAffine C q)ˣ) : QuantumAffine C q) * a)) =
      ((cUnit C q ^ (m + n) : (QuantumAffine C q)ˣ) : QuantumAffine C q) *
        (a * b - t • (b * a)) := by
  rw [mul_assoc, ← mul_assoc a, ← (commute_cUnit_zpow n a).eq, mul_assoc _ b, ← mul_assoc b,
    ← (commute_cUnit_zpow m b).eq, mul_assoc _ a, mul_assoc _ b, ← mul_assoc,
    ← mul_assoc _ _ (b * a), ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
    add_comm n m, mul_sub, mul_smul_comm]

omit [Fintype I] [DecidableEq I] in
/-- The commutator of a mode and an opposite mode of positive total degree. -/
theorem halfX_commutator (u : ℤˣ) (i : I) {r l : ℕ} (hrl : r + l ≠ 0) :
    halfX C q u 1 i r * halfX C q u (-1) i l - halfX C q u (-1) i l * halfX C q u 1 i r =
      ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
        (((cUnit C q ^ (-((u : ℤ) * (r + l : ℕ))) : (QuantumAffine C q)ˣ) : QuantumAffine C q) *
          phi C q u i (u * (r + l : ℕ))) := by
  have hpos : (0 : ℤ) < r + l := by exact_mod_cast Nat.pos_of_ne_zero hrl
  have key := cUnit_mul_sub (-((1 + ((1 : ℤˣ) : ℤ)) * (u * r))) (-((1 + ((-1 : ℤˣ) : ℤ)) * (u * l)))
    (x C q (1 * u) i (u * r)) (x C q (-1 * u) i (u * l)) 1
  rw [one_smul, one_smul] at key
  refine key.trans ?_
  rcases Int.units_eq_one_or u with rfl | rfl
  · have hx := x_commutator (C := C) (q := q) i r l
    rw [phi_eq_zero (s := -1) i (n := (r : ℤ) + l) (by
      rw [Units.val_neg, Units.val_one]; linarith), mul_zero, sub_zero] at hx
    simp only [one_mul, mul_one, Units.val_one, Nat.cast_add]
    rw [hx, mul_smul_comm, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    congr 4
    push_cast
    ring
  · have hx := x_commutator (C := C) (q := q) i (-(l : ℤ)) (-(r : ℤ))
    rw [phi_eq_zero (s := 1) i (n := -(l : ℤ) + -(r : ℤ)) (by rw [Units.val_one]; linarith),
      mul_zero, zero_sub, smul_neg, ← neg_sub, neg_inj] at hx
    simp only [one_mul, mul_neg, neg_neg, Units.val_neg, Units.val_one, neg_mul, mul_one,
      Nat.cast_add] at hx ⊢
    rw [hx, mul_smul_comm, ← mul_assoc, ← Units.val_mul, ← zpow_add,
      show -(l : ℤ) + -(r : ℤ) = -((r : ℤ) + l) by ring]
    congr 4
    push_cast
    ring

/-- **The relations of the two halves.** -/
theorem halfLoop (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (u : ℤˣ) :
    HalfLoop C q (fun μ => kWeight C q ((u : ℤ) • μ)) (halfX C q u) (halfH C q u) where
  K_add μ ν := by rw [smul_add, kWeight_add]
  K_x μ s i r := by
    have hu : ((s * u : ℤˣ) : ℤ) * ((u : ℤ) * C.toWeight μ i) = (s : ℤ) * C.toWeight μ i := by
      rw [← mul_assoc, ← Units.val_mul, mul_assoc s, Int.units_mul_self, mul_one]
    rw [halfX, ← mul_assoc, ← (commute_cUnit_zpow _ _).eq, mul_assoc, kWeight_mul_current,
      C.toWeight_smul, Pi.smul_apply, smul_eq_mul, hu, mul_smul_comm, mul_assoc]
  K_h μ i r := by
    unfold halfH
    split_ifs with hr
    · exact Commute.zero_right _
    · exact ((commute_cUnit_zpow _ _).symm.mul_right (commute_kWeight_h _ _ _)).smul_right _
  h_x s i j r l hr := by
    have hr' : |(u : ℤ) * r| = r := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    have key := cUnit_mul_sub (-((u : ℤ) * r)) (-((1 + (s : ℤ)) * (u * l)))
      (h C q i ⟨u * r, mul_ne_zero u.ne_zero (Nat.cast_ne_zero.2 hr)⟩) (x C q (s * u) j (u * l)) 1
    rw [one_smul, one_smul, h_commutator_x, Subtype.coe_mk, hr'] at key
    rw [halfH, dif_neg hr, halfX, halfX, smul_mul_assoc, mul_smul_comm, ← smul_sub, key,
      mul_smul_comm, ← mul_assoc, ← Units.val_mul, ← zpow_add, smul_smul, ← mul_add, Nat.cast_add]
    congr 1
    · rcases Int.units_eq_one_or u with rfl | rfl
      · simp
      · simp [qInt_neg, inv_neg]
    · congr 4
      push_cast
      ring
  exchange s i r l := by
    have hexp : ∀ a b : ℕ, -((1 + (s : ℤ)) * (u * (a : ℕ))) + -((1 + (s : ℤ)) * (u * (b : ℕ))) =
      -((1 + (s : ℤ)) * (u * ((a + b : ℕ) : ℤ))) := fun a b => by push_cast; ring
    have h1 := cUnit_mul_sub (-((1 + (s : ℤ)) * (u * ((r + 1 : ℕ) : ℤ))))
      (-((1 + (s : ℤ)) * (u * (l : ℤ)))) (x C q (s * u) i (u * ((r + 1 : ℕ) : ℤ)))
      (x C q (s * u) i (u * l)) ((qPow C q i ^ ((s : ℤ) * 2) : ℂˣ) : ℂ)
    have h2 := cUnit_mul_sub (-((1 + (s : ℤ)) * (u * ((l + 1 : ℕ) : ℤ))))
      (-((1 + (s : ℤ)) * (u * (r : ℤ)))) (x C q (s * u) i (u * ((l + 1 : ℕ) : ℤ)))
      (x C q (s * u) i (u * r)) ((qPow C q i ^ ((s : ℤ) * 2) : ℂˣ) : ℂ)
    rw [hexp] at h1 h2
    refine h1.trans (Eq.trans ?_ ((congrArg Neg.neg h2.symm).trans (neg_sub _ _)))
    rw [← mul_neg (α := QuantumAffine C q), show l + 1 + r = r + 1 + l by ring]
    congr 1
    rcases Int.units_eq_one_or u with rfl | rfl
    · have hx := x_exchange (C := C) (q := q) s i i r l
      rw [C.cartan_diag] at hx
      simpa using hx
    · have hx := x_exchange (C := C) (q := q) (-s) i i (-((r : ℤ) + 1)) (-((l : ℤ) + 1))
      rw [C.cartan_diag] at hx
      have hx' := congrArg (((qPow C q i ^ ((s : ℤ) * 2) : ℂˣ) : ℂ) • ·) hx
      simp only [smul_sub, smul_smul, ← Units.val_mul, ← zpow_add, Units.val_neg, neg_mul,
        add_neg_cancel, zpow_zero, Units.val_one, one_smul, neg_add_rev, neg_add_cancel_comm] at hx'
      simp
      linear_combination (norm := module) -hx'
  x_ne i j hij r l := by
    have hne : Commute (x C q (1 * u) i (u * r)) (x C q (-1 * u) j (u * l)) := by
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact x_mul_x_of_ne hij _ _
      · exact (x_mul_x_of_ne (Ne.symm hij) _ _).symm
    exact (commute_cUnit_zpow _ _).mul_left ((commute_cUnit_zpow _ _).symm.mul_right hne)
  x_zero i := by
    have hk : ((kUnit C q i : (QuantumAffine C q)ˣ) : QuantumAffine C q) = k C q 1 i := rfl
    have hk' : ((kUnit C q i)⁻¹ : (QuantumAffine C q)ˣ) = k C q (-1) i := rfl
    have hx := x_commutator (C := C) (q := q) i 0 0
    rw [sub_self, zpow_zero, Units.val_one, one_mul, one_mul, add_zero, phi_zero, phi_zero, ← hk,
      ← hk'] at hx
    rcases Int.units_eq_one_or u with rfl | rfl
    · simpa [halfX, kWeight_single] using hx
    · rw [← neg_inj, neg_sub, ← smul_neg, neg_sub] at hx
      simpa [halfX, kWeight_single, ← Pi.single_neg] using hx
  x_one i := by
    have hd : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
      simpa using _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
    have hX := halfX_commutator (C := C) (q := q) u i (r := 0) (l := 1) (by simp)
    rw [zero_add, Nat.cast_one, mul_one, phi_units, k_eq_kWeight] at hX
    rw [hX, halfH, dif_neg one_ne_zero, (commute_cUnit_zpow _ _).left_comm, mul_smul_comm,
      mul_smul_comm, smul_smul, mul_left_comm, inv_mul_cancel₀ hd, mul_one, mul_smul_comm]
    simp
  x_two i := by
    have hd : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
      simpa using _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
    have hX := halfX_commutator (C := C) (q := q) u i (r := 1) (l := 1) (by simp)
    rw [show ((1 + 1 : ℕ) : ℤ) = 2 from rfl, phi_two, k_eq_kWeight] at hX
    have h1 : halfH C q u i 1 = ((u : ℤ) : ℂ) •
        (((cUnit C q ^ (-(u : ℤ)) : (QuantumAffine C q)ˣ) : QuantumAffine C q) *
          h C q i ⟨u, u.ne_zero⟩) := by
      rw [halfH, dif_neg one_ne_zero]
      simp
    have h2 : halfH C q u i 2 = ((u : ℤ) : ℂ) •
        (((cUnit C q ^ (-((u : ℤ) * 2)) : (QuantumAffine C q)ˣ) : QuantumAffine C q) *
          h C q i ⟨u * 2, mul_ne_zero u.ne_zero two_ne_zero⟩) := by
      rw [halfH, dif_neg two_ne_zero]
      rfl
    have hu : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have hc : halfH C q u i 1 * halfH C q u i 1 =
        ((cUnit C q ^ (-((u : ℤ) * 2)) : (QuantumAffine C q)ˣ) : QuantumAffine C q) *
          (h C q i ⟨u, u.ne_zero⟩ * h C q i ⟨u, u.ne_zero⟩) := by
      rw [h1, smul_mul_smul_comm, hu, one_smul, (commute_cUnit_zpow _ _).symm.mul_mul_mul_comm,
        ← Units.val_mul, ← zpow_add]
      congr 4
      ring
    rw [hX, hc, h2, (commute_cUnit_zpow _ _).left_comm, ← mul_smul_comm, ← mul_smul_comm]
    congr 1
    rw [smul_add, mul_add, smul_smul, smul_smul, mul_smul_comm, mul_smul_comm]
    congr 2
    · rw [mul_left_comm, inv_mul_cancel₀ hd, mul_one]
    · rw [pow_two, mul_div_assoc, inv_mul_cancel_left₀ hd]
  serre s i j hij := by
    simpa [halfX] using qSerre_x (C := C) (q := q) (s * u) hij 0 0
  serre_one i j hij := by
    simpa [halfX] using qSerre_x (C := C) (q := q) (-1 * u) hij 0 u

end ComparisonTheorems.QuantumAffine
