/-
The relations of the modes in the image of the Borel algebra.
-/
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.Charged.Basic
import Canon.Lemmas.GarsideBaxter.Borel.DrinfeldModes

/-!
# The half of the relations that a map of the Borel algebra gives

The Borel algebra of a quantum loop algebra contains the modes `x^+_{i,r}` with `r ≥ 0`, `x^-_{i,r}`
and `h_{i,r}` with `r ≥ 1`.  Their images in an algebra, changed by powers of a central element,
satisfy the relations of one half of a quantum affine algebra.

## Main statements

* `ComparisonTheorems.QuantumAffine.ChargedHalf.of_borelHom`.
-/

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComparisonTheorems.QuantumAffine

/-- The exponential coefficients depend on the terms of positive degree. -/
theorem expCoeff_congr {A : Type*} [Ring A] [Algebra ℂ A] {a b : ℕ → A}
    (h : ∀ m, m ≠ 0 → a m = b m) (n : ℕ) : expCoeff a n = expCoeff b n := by
  have : (fun m => if m = 0 then 0 else a m) = fun m => if m = 0 then 0 else b m := by
    funext m
    split_ifs with hm
    exacts [rfl, h m hm]
  rw [expCoeff, expCoeff, this]

/-- Powers of a scalar leave the exponential coefficients. -/
theorem expCoeff_smul {R A : Type*} [CommRing R] [Ring A] [Algebra ℂ A] [Algebra R A]
    (c : R) (f : ℕ → A) (n : ℕ) :
    expCoeff (fun m => c ^ m • f m) n = c ^ n • expCoeff f n := by
  unfold expCoeff
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hcomm : ∀ (a : ℂ) (r : R) (y : A), a • r • y = r • a • y := fun a r y => by
    rw [Algebra.smul_def r, Algebra.smul_def r, mul_smul_comm]
  rw [← hcomm]
  refine congrArg _ ?_
  clear ‹l ∈ _›
  induction l generalizing n with
  | zero =>
    rw [pow_zero, pow_zero, PowerSeries.coeff_one]
    split_ifs with h <;> simp [h]
  | succ l ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ih p.1, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← Finset.mem_antidiagonal.1 hp]
    split_ifs
    · simp
    · rw [mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add, add_comm]

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- The Borel algebra contains the currents of its half. -/
theorem xgen_mem_borel {s : ℤˣ} (i : I) {r : ℤ} (hr : 0 < 2 * r + s) :
    xgen C q s i r ∈ borel C q := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact GarsideBaxter.Borel.xPlus_mem_borel hC hind hq i (by rw [Units.val_one] at hr; omega)
  · exact GarsideBaxter.Borel.xMinus_mem_borel hC hind hq i
      (by rw [Units.val_neg, Units.val_one] at hr; omega)

/-- The Borel algebra contains the Cartan modes of its half. -/
theorem hgen_mem_borel (i : I) {r : ℤ} (hr : 0 < r) : hgen C q i r ∈ borel C q := by
  rw [hgen_of_ne i hr.ne']
  exact GarsideBaxter.Borel.h_mem_borel hC hind hq i ⟨r, hr.ne'⟩ hr

variable {R A : Type*} [CommRing R] [Ring A] [Algebra ℂ A] [Algebra R A]

/-- **The relations of one half** hold in the image of the Borel algebra. -/
theorem ChargedHalf.of_borelHom (f : borel C q →ₐ[ℂ] A) {G : ℤ → R} (hG0 : G 0 = 1)
    (hG : ∀ m n, G (m + n) = G m * G n) {k : I → Aˣ} {x : ℤˣ → I → ℤ → A} {H : I → ℤ → A}
    (hk : ∀ i, (k i : A) = f (Borel.k C q 1 i))
    (hx : ∀ (s : ℤˣ) i r (h : xgen C q s i r ∈ borel C q), 0 < 2 * r + s →
      x s i r = G ((1 + s) * r) • f ⟨_, h⟩)
    (hH : ∀ i r (h : hgen C q i r ∈ borel C q), 0 < r → H i r = G r • f ⟨_, h⟩) :
    ChargedHalf C q G k x H := by
  have hcomm : ∀ (a : ℂ) (r : R) (y : A), a • r • y = r • a • y := fun a r y => by
    rw [Algebra.smul_def r, Algebra.smul_def r, mul_smul_comm]
  have hkv : ∀ i, (Borel.k C q 1 i : QuantumLoop C q) = kgen C q i := fun i => by
    rw [kgen, kImage_val]
    rfl
  have mx : ∀ {s : ℤˣ} (i : I) {r : ℤ}, 0 < 2 * r + s → xgen C q s i r ∈ borel C q :=
    xgen_mem_borel hC hind hq
  have mh : ∀ (i : I) {r : ℤ}, 0 < r → hgen C q i r ∈ borel C q := hgen_mem_borel hC hind hq
  refine ⟨fun i j => Units.ext ?_, fun s i j r hr => ?_, fun i j r hr => ?_,
    fun i j r t hr ht => ?_, fun s i j r l hr hl => ?_, fun i n hn => ?_, fun i j => ?_,
    fun i j hij => ?_⟩
  · rw [Units.val_mul, Units.val_mul, hk, hk, ← map_mul, ← map_mul]
    refine congrArg f (Subtype.ext ?_)
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, hkv, hkv]
    exact congrArg Units.val (kgen_comm i j).eq
  · have h : Borel.k C q 1 i * ⟨_, mx j hr⟩ =
        ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (⟨_, mx j hr⟩ * Borel.k C q 1 i) :=
      Subtype.ext (by
        rw [MulMemClass.coe_mul, SetLike.val_smul, MulMemClass.coe_mul, hkv]
        exact kgen_mul_xgen s i j r)
    rw [hk, hx s j r (mx j hr) hr, mul_smul_comm, ← map_mul, h, map_smul, map_mul, smul_mul_assoc,
      hcomm]
  · have h : Commute (Borel.k C q 1 i) ⟨_, mh j hr⟩ := Subtype.ext (by
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, hkv]
      exact kgen_comm_hgen i j r)
    rw [hk, hH j r (mh j hr) hr]
    exact (h.map f).smul_right _
  · have h : Commute (⟨_, mh i hr⟩ : borel C q) ⟨_, mh j ht⟩ := Subtype.ext (hgen_comm i j r t)
    rw [hH i r (mh i hr) hr, hH j t (mh j ht) ht]
    exact ((h.map f).smul_right _).smul_left _
  · have hrl : 0 < 2 * (r + l) + s := by omega
    have h : (⟨_, mh i hr⟩ : borel C q) * ⟨_, mx j hl⟩ - ⟨_, mx j hl⟩ * ⟨_, mh i hr⟩ =
        (((s : ℤ) : ℂ) * hCoeff C q i j r) • ⟨_, mx j hrl⟩ :=
      Subtype.ext (hgen_commutator_xgen s i j r l)
    rw [hH i r (mh i hr) hr, hx s j l (mx j hl) hl, hx s j (r + l) (mx j hrl) hrl, Ring.lie_def,
      smul_mul_smul_comm, smul_mul_smul_comm, ← map_mul, ← map_mul, mul_comm (G ((1 + s) * l)),
      ← smul_sub, ← map_sub, h, map_smul, smul_smul (G (-(s * r))), hcomm, ← hG, ← hG]
    exact congrArg (fun a => G a • _) (by ring)
  · have hphi : phiGen C q 1 i n ∈ borel C q := GarsideBaxter.Borel.phi_mem_borel hC hind hq i n
    have h0 : 0 < 2 * (0 : ℤ) + ((1 : ℤˣ) : ℤ) := by simp
    have hn' : 0 < 2 * n + ((-1 : ℤˣ) : ℤ) := by rw [Units.val_neg, Units.val_one]; omega
    have h : (⟨_, mx i h0⟩ : borel C q) * ⟨_, mx i hn'⟩ - ⟨_, mx i hn'⟩ * ⟨_, mx i h0⟩ =
        ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • ⟨_, hphi⟩ := Subtype.ext (by
      refine (xgen_commutator i 0 n).trans ?_
      rw [zero_add, phiGen_eq_zero (s := -1) i (by simpa using hn), sub_zero]
      rfl)
    rw [hx 1 i 0 (mx i h0) h0, hx (-1) i n (mx i hn') hn', Ring.lie_def]
    simp only [mul_zero, Units.val_neg, Units.val_one, add_neg_cancel, zero_mul, hG0, one_smul]
    rw [← map_mul, ← map_mul, ← map_sub, h, map_smul]
    refine congrArg _ ?_
    set δ : ℂ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)
    let a : ℕ → borel C q := fun m => if hm : m = 0 then 0 else
      ⟨hgen C q i m, mh i (Nat.cast_pos.2 (Nat.pos_of_ne_zero hm))⟩
    have hpos : 0 ≤ ((1 : ℤˣ) : ℤ) * n := by rw [Units.val_one, one_mul]; exact hn.le
    have hphi' : (⟨_, hphi⟩ : borel C q) =
        Borel.k C q 1 i * expCoeff (fun m => δ • a m) n.toNat := Subtype.ext (by
      have hval : ((expCoeff (fun m => δ • a m) n.toNat : borel C q) : QuantumLoop C q) =
        expCoeff (fun m => δ • (a m : QuantumLoop C q)) n.toNat :=
          map_expCoeff (borel C q).val _ _
      rw [MulMemClass.coe_mul, hkv, hval]
      refine (phiGen_eq_expCoeff 1 i hpos).trans ?_
      simp only [Units.val_one, zpow_one, one_mul, Int.cast_one]
      exact congrArg _ (expCoeff_congr (fun m hm => by simp [a, hm, δ]) _))
    have hG1 : ∀ m : ℕ, G m = G 1 ^ m := fun m => by
      induction m with
      | zero => simpa using hG0
      | succ m ih => rw [Nat.cast_succ, hG, ih, pow_succ]
    have hGn : G (-n) * G 1 ^ n.toNat = 1 := by
      rw [← hG1, ← hG, Int.toNat_of_nonneg hn.le, neg_add_cancel, hG0]
    have hexp : expCoeff (fun m : ℕ => δ • H i m) n.toNat =
        G 1 ^ n.toNat • expCoeff (fun m => f (δ • a m)) n.toNat := by
      rw [← expCoeff_smul]
      refine expCoeff_congr (fun m hm => ?_) _
      have hm' : (0 : ℤ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
      rw [hH i m (mh i hm') hm', hcomm, ← hG1, map_smul]
      simp only [a, dif_neg hm]
    rw [hphi', map_mul, map_expCoeff, realPhi, if_pos hpos]
    simp only [Units.val_one, zpow_one, one_mul, Int.cast_one]
    rw [hexp, mul_smul_comm, smul_smul, hGn, one_smul, hk]
  · have h0 : 0 < 2 * (0 : ℤ) + ((1 : ℤˣ) : ℤ) := by simp
    have h1 : 0 < 2 * (0 + 1 : ℤ) + ((1 : ℤˣ) : ℤ) := by simp
    have h : (⟨_, mx i h1⟩ : borel C q) * ⟨_, mx j h0⟩ -
        ((qPow C q i ^ C.cartan i j : ℂˣ) : ℂ) • (⟨_, mx j h0⟩ * ⟨_, mx i h1⟩) =
        ((qPow C q i ^ C.cartan i j : ℂˣ) : ℂ) • (⟨_, mx i h0⟩ * ⟨_, mx j h1⟩) -
          ⟨_, mx j h1⟩ * ⟨_, mx i h0⟩ := Subtype.ext (by
      have := xgen_exchange (C := C) (q := q) 1 i j 0 0
      rw [Units.val_one, one_mul] at this
      exact this)
    have h' := congrArg (fun z => G ((1 + ((1 : ℤˣ) : ℤ)) * (0 + 1)) • f z) (sub_eq_zero.2 h)
    rw [exchangeDefect, hx 1 i 0 (mx i h0) h0, hx 1 j 0 (mx j h0) h0, hx 1 i _ (mx i h1) h1,
      hx 1 j _ (mx j h1) h1]
    simp only [map_sub, map_smul, map_mul, map_zero, smul_zero, smul_sub] at h'
    simp only [mul_zero, hG0, one_smul, smul_mul_assoc, mul_smul_comm, hcomm]
    exact h'
  · have h0 : 0 < 2 * (0 : ℤ) + ((1 : ℤˣ) : ℤ) := by simp
    have h : qSerre ℂ (qPow C q i) (C.serreExp i j) (⟨_, mx i h0⟩ : borel C q) ⟨_, mx j h0⟩ = 0 :=
      Subtype.ext (by
        have h := congrArg (toLoop C q) (qSerre_x (C := C) (q := q) 1 hij 0 0)
        rw [map_qSerre, map_zero] at h
        exact (map_qSerre (borel C q).val _ _ _ _).trans h)
    rw [hx 1 i 0 (mx i h0) h0, hx 1 j 0 (mx j h0) h0, mul_zero, hG0, one_smul, one_smul,
      ← map_qSerre, h, map_zero]

end ComparisonTheorems.QuantumAffine
