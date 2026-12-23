import Canon.NumberTheory.LocalField.RamificationFiltration
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The upper numbering of a finite group acting on a ring

Laws of the ramification groups `G_u` and `G^v` of a finite group `G` acting on a commutative ring
`B` with an ideal `P`: both filtrations decrease, `φ` and `ψ` are inverse to each other on
`[-1, ∞)`, `G^v` is left continuous, the groups are normal if `P` is stable, they have trivial
intersection if `⋂ P^n = 0` and `G` acts faithfully, and every element of `G^v`, `v > 0`, has order
a power of `p` if moreover `p ∈ P`.
-/

open Set MeasureTheory Ideal

namespace ComplementaryLemmas.LocalGalois

variable {B : Type*} [CommRing B] {G : Type*} [Group G] [MulSemiringAction G B] (P : Ideal B)

/-- `σ ∈ G_i` iff `σ b - b ∈ P^(i+1)` for every `b`. -/
theorem mem_ramificationGroup {i : ℤ} {σ : G} :
    σ ∈ ramificationGroup G P i ↔ ∀ b : B, σ • b - b ∈ P ^ (i + 1).toNat := Iff.rfl

/-- The ramification groups decrease. -/
theorem antitone_ramificationGroup : Antitone (ramificationGroup G P) := fun _ _ hij _ hσ b =>
  Ideal.pow_le_pow_right (Int.toNat_le_toNat (by omega)) (hσ b)

/-- The lower numbering decreases. -/
theorem antitone_lowerRamificationGroup : Antitone (lowerRamificationGroup G P) := fun _ _ huv =>
  antitone_ramificationGroup P (Int.ceil_mono huv)

/-- The ramification groups of a `G`-stable ideal are normal. -/
theorem normal_ramificationGroup (hP : ∀ (σ : G), ∀ b ∈ P, σ • b ∈ P) (i : ℤ) :
    (ramificationGroup G P i).Normal where
  conj_mem σ hσ τ b := by
    have hn : ∀ n : ℕ, ∀ b ∈ P ^ n, τ • b ∈ P ^ n := by
      intro n b hb
      have h1 : P.map (MulSemiringAction.toRingHom G B τ) ≤ P :=
        Ideal.map_le_iff_le_comap.2 fun b hb => hP τ b hb
      have h2 := Ideal.mem_map_of_mem (MulSemiringAction.toRingHom G B τ) hb
      rw [Ideal.map_pow] at h2
      exact Ideal.pow_right_mono h1 n h2
    have h := hn _ _ (hσ (τ⁻¹ • b))
    rwa [smul_sub, smul_inv_smul, smul_smul, smul_smul] at h

section Finite

variable [Finite G]

/-- The slope of `φ` decreases. -/
theorem antitone_herbrandSlope : Antitone fun t : ℝ =>
    (Nat.card (lowerRamificationGroup G P t) : ℝ) / Nat.card (ramificationGroup G P 0) :=
  fun _ _ hst => div_le_div_of_nonneg_right
    (by exact_mod_cast Subgroup.card_le_of_le (antitone_lowerRamificationGroup P hst))
    (Nat.cast_nonneg _)

/-- The slope of `φ` is integrable on every interval. -/
theorem intervalIntegrable_herbrandSlope (a b : ℝ) : IntervalIntegrable (fun t : ℝ =>
    (Nat.card (lowerRamificationGroup G P t) : ℝ) / Nat.card (ramificationGroup G P 0))
    volume a b := (antitone_herbrandSlope P).intervalIntegrable

/-- Between `a ≤ b` the function `φ` grows by at least `(b - a) / |G_0|`. -/
theorem herbrandFun_sub_ge {a b : ℝ} (hab : a ≤ b) :
    (b - a) / Nat.card (ramificationGroup G P 0) ≤ herbrandFun G P b - herbrandFun G P a := by
  have hi := intervalIntegrable_herbrandSlope (G := G) P
  rw [herbrandFun, herbrandFun, intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)]
  have h := intervalIntegral.integral_mono_on hab
    (f := fun _ : ℝ => 1 / (Nat.card (ramificationGroup G P 0) : ℝ)) (by simp) (hi a b)
    (fun t _ => div_le_div_of_nonneg_right
      (by exact_mod_cast (Nat.card_pos (α := lowerRamificationGroup G P t))) (Nat.cast_nonneg _))
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_one_div] at h

/-- `φ` is strictly increasing. -/
theorem strictMono_herbrandFun : StrictMono (herbrandFun G P) := fun a b hab => by
  have h := herbrandFun_sub_ge (G := G) P hab.le
  have hc : (0 : ℝ) < Nat.card (ramificationGroup G P 0) :=
    Nat.cast_pos.2 (Nat.card_pos (α := ramificationGroup G P 0))
  have : 0 < (b - a) / Nat.card (ramificationGroup G P 0) := div_pos (by linarith) hc
  linarith

/-- `φ` is continuous. -/
theorem continuous_herbrandFun : Continuous (herbrandFun G P) :=
  intervalIntegral.continuous_primitive (intervalIntegrable_herbrandSlope P) 0

omit [Finite G] in
/-- `φ(0) = 0`. -/
theorem herbrandFun_zero : herbrandFun G P 0 = 0 := intervalIntegral.integral_same

/-- `φ(-1) = -1`. -/
theorem herbrandFun_neg_one : herbrandFun G P (-1) = -1 := by
  have hc : (Nat.card (ramificationGroup G P 0) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.card_pos (α := ramificationGroup G P 0)).ne'
  rw [herbrandFun, intervalIntegral.integral_symm, intervalIntegral.integral_of_le (by norm_num),
    setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (1 : ℝ)) fun t ht => ?_]
  · simp
  · have h : ⌈t⌉ = 0 := Int.ceil_eq_iff.2 ⟨by simpa using ht.1, by simpa using ht.2⟩
    simp only [lowerRamificationGroup, h, div_self hc]

/-- `φ` takes every value `v ≥ -1` on `[-1, ∞)`. -/
theorem exists_herbrandFun_eq {v : ℝ} (hv : -1 ≤ v) : ∃ u, -1 ≤ u ∧ herbrandFun G P u = v := by
  have hc : (0 : ℝ) < Nat.card (ramificationGroup G P 0) :=
    Nat.cast_pos.2 (Nat.card_pos (α := ramificationGroup G P 0))
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = -1 + (v + 1) * Nat.card (ramificationGroup G P 0) := ⟨_, rfl⟩
  have hb1 : -1 ≤ b := by nlinarith
  have h := herbrandFun_sub_ge (G := G) P hb1
  rw [herbrandFun_neg_one, show b - -1 = (v + 1) * Nat.card (ramificationGroup G P 0) by
    rw [hb]; ring, mul_div_cancel_right₀ _ hc.ne'] at h
  obtain ⟨u, hu, huv⟩ := intermediate_value_Icc hb1 (continuous_herbrandFun (G := G) P).continuousOn
    (show v ∈ Icc (herbrandFun G P (-1)) (herbrandFun G P b) from
      ⟨by rwa [herbrandFun_neg_one], by linarith⟩)
  exact ⟨u, hu.1, huv⟩

/-- `ψ(φ(u)) = u` for `u ≥ -1`. -/
theorem herbrandInv_herbrandFun {u : ℝ} (hu : -1 ≤ u) : herbrandInv G P (herbrandFun G P u) = u :=
  IsLeast.csInf_eq ⟨⟨hu, le_rfl⟩, fun _ hx => (strictMono_herbrandFun P).le_iff_le.1 hx.2⟩

/-- `φ(ψ(v)) = v` for `v ≥ -1`. -/
theorem herbrandFun_herbrandInv {v : ℝ} (hv : -1 ≤ v) :
    herbrandFun G P (herbrandInv G P v) = v := by
  obtain ⟨u, hu, rfl⟩ := exists_herbrandFun_eq (G := G) P hv
  rw [herbrandInv_herbrandFun P hu]

/-- `ψ` increases. -/
theorem monotone_herbrandInv : Monotone (herbrandInv G P) := fun v w hvw => by
  obtain ⟨u, hu, huw⟩ := exists_herbrandFun_eq (G := G) P (le_max_right w (-1))
  exact csInf_le_csInf ⟨-1, fun _ h => h.1⟩ ⟨u, hu, huw ▸ le_max_left _ _⟩
    fun _ h => ⟨h.1, hvw.trans h.2⟩

/-- `ψ(v) > 0` for `v > 0`. -/
theorem herbrandInv_pos {v : ℝ} (hv : 0 < v) : 0 < herbrandInv G P v := by
  rw [← (strictMono_herbrandFun (G := G) P).lt_iff_lt, herbrandFun_zero,
    herbrandFun_herbrandInv P (by linarith)]
  exact hv

/-- The upper numbering decreases. -/
theorem antitone_upperRamificationGroup : Antitone (upperRamificationGroup G P) := fun _ _ hvw =>
  antitone_lowerRamificationGroup P (monotone_herbrandInv P hvw)

/-- `G^{φ(u)} = G_u` for `u ≥ -1`. -/
theorem upperRamificationGroup_herbrandFun {u : ℝ} (hu : -1 ≤ u) :
    upperRamificationGroup G P (herbrandFun G P u) = lowerRamificationGroup G P u := by
  rw [upperRamificationGroup, herbrandInv_herbrandFun P hu]

/-- The upper numbering is left continuous: an element of all the `G^w`, `w < v`, lies in `G^v`
(for `v > -1`). -/
theorem mem_upperRamificationGroup_of_forall_lt {v : ℝ} (hv : -1 < v) {σ : G}
    (h : ∀ w < v, σ ∈ upperRamificationGroup G P w) : σ ∈ upperRamificationGroup G P v := by
  obtain ⟨u, hu, rfl⟩ := exists_herbrandFun_eq (G := G) P hv.le
  have hu' : -1 < u := hu.lt_of_ne (by rintro rfl; rw [herbrandFun_neg_one] at hv; linarith)
  have hceil : (⌈u⌉ : ℝ) - 1 < u := by linarith [Int.ceil_lt_add_one u]
  obtain ⟨t, ht, htu⟩ := exists_between (max_lt hceil hu')
  have ht1 : ⌈t⌉ = ⌈u⌉ := Int.ceil_eq_iff.2
    ⟨(le_max_left _ _).trans_lt ht, htu.le.trans (Int.le_ceil u)⟩
  have ht2 := h _ (strictMono_herbrandFun P htu)
  rw [upperRamificationGroup_herbrandFun P ((le_max_right _ _).trans ht.le)] at ht2
  rwa [upperRamificationGroup_herbrandFun P hu, lowerRamificationGroup, ← ht1]

/-- An element of all the `G^v` lies in every ramification group `G_i`. -/
theorem mem_ramificationGroup_of_forall {σ : G} (h : ∀ v, σ ∈ upperRamificationGroup G P v)
    (i : ℕ) : σ ∈ ramificationGroup G P i := by
  have h1 := h (herbrandFun G P i)
  rw [upperRamificationGroup_herbrandFun P (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])] at h1
  simpa [lowerRamificationGroup] using h1

/-- `G^v ⊆ G_1` for `v > 0`. -/
theorem upperRamificationGroup_le_one {v : ℝ} (hv : 0 < v) :
    upperRamificationGroup G P v ≤ ramificationGroup G P 1 :=
  antitone_ramificationGroup P (Int.one_le_ceil_iff.2 (herbrandInv_pos P hv))

end Finite

/-- `σ - 1` maps `P^j` to `P^(i+j)`, `j ≥ 1`, for `σ ∈ G_i`. -/
theorem smul_sub_mem_pow {i : ℕ} {σ : G} (hσ : σ ∈ ramificationGroup G P i) :
    ∀ j : ℕ, ∀ b ∈ P ^ j, σ • b - b ∈ P ^ (i + j) := by
  have hσ' : ∀ b : B, σ • b - b ∈ P ^ (i + 1) := fun b => by
    simpa [show ((i : ℤ) + 1).toNat = i + 1 by omega] using hσ b
  intro j
  induction j with
  | zero =>
    intro b _
    exact Ideal.pow_le_pow_right (by omega) (hσ' b)
  | succ j ih =>
    intro b hb
    rw [pow_succ] at hb
    refine Submodule.mul_induction_on hb (fun x hx y hy => ?_) fun x y hx hy => ?_
    · have h1 : σ • (x * y) - x * y = (σ • x - x) * (σ • y - y) + (σ • x - x) * y +
          x * (σ • y - y) := by
        rw [smul_mul']; ring
      have e1 : (σ • x - x) * y ∈ P ^ (i + (j + 1)) := by
        rw [← add_assoc, pow_succ]; exact Ideal.mul_mem_mul (ih x hx) hy
      have e2 : x * (σ • y - y) ∈ P ^ (i + (j + 1)) := by
        rw [show i + (j + 1) = j + (i + 1) by ring, pow_add P j]
        exact Ideal.mul_mem_mul hx (hσ' y)
      have e3 : (σ • x - x) * (σ • y - y) ∈ P ^ (i + (j + 1)) := by
        refine Ideal.pow_le_pow_right (show i + (j + 1) ≤ (i + j) + (i + 1) by omega) ?_
        rw [pow_add P (i + j)]
        exact Ideal.mul_mem_mul (ih x hx) (hσ' y)
      rw [h1]
      exact Ideal.add_mem _ (Ideal.add_mem _ e3 e1) e2
    · rw [smul_add, add_sub_add_comm]
      exact Ideal.add_mem _ hx hy

/-- If `p ∈ P` then `σ^p ∈ G_{i+1}` for `σ ∈ G_i`, `i ≥ 1`. -/
theorem pow_mem_ramificationGroup_succ {p : ℕ} (hp : (p : B) ∈ P) {i : ℕ} (hi : 1 ≤ i) {σ : G}
    (hσ : σ ∈ ramificationGroup G P i) : σ ^ p ∈ ramificationGroup G P (i + 1 : ℕ) := by
  have hσ' : ∀ b : B, σ • b - b ∈ P ^ (i + 1) := fun b => by
    simpa [show ((i : ℤ) + 1).toNat = i + 1 by omega] using hσ b
  -- `σ^n b - b - n (σ b - b) ∈ P^(i+2)`
  have key : ∀ (n : ℕ) (b : B), σ ^ n • b - b - n * (σ • b - b) ∈ P ^ (i + 2) := by
    intro n b
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : σ ^ (n + 1) • b - b - (n + 1 : ℕ) * (σ • b - b) =
          (σ ^ n • b - b - n * (σ • b - b)) +
            (σ ^ n • (σ • b - b) - (σ • b - b)) := by
        rw [pow_succ, mul_smul, smul_sub]; push_cast; ring
      rw [h1]
      refine Ideal.add_mem _ ih ?_
      have h2 : σ ^ n ∈ ramificationGroup G P i := pow_mem hσ n
      exact Ideal.pow_le_pow_right (by omega) (smul_sub_mem_pow P h2 (i + 1) _ (hσ' b))
  intro b
  have h3 : ((↑(i + 1 : ℕ) : ℤ) + 1).toNat = i + 2 := by omega
  rw [h3]
  have h4 : σ ^ p • b - b = (σ ^ p • b - b - p * (σ • b - b)) + p * (σ • b - b) := by ring
  show σ ^ p • b - b ∈ P ^ (i + 2)
  rw [h4]
  refine Ideal.add_mem _ (key p b) ?_
  rw [show i + 2 = 1 + (i + 1) by ring, pow_add, pow_one]
  exact Ideal.mul_mem_mul hp (hσ' b)

/-- If `p ∈ P` then `σ^(p^n) ∈ G_{n+1}` for `σ ∈ G_1`. -/
theorem pow_pow_mem_ramificationGroup {p : ℕ} (hp : (p : B) ∈ P) {σ : G}
    (hσ : σ ∈ ramificationGroup G P 1) (n : ℕ) :
    σ ^ p ^ n ∈ ramificationGroup G P (n + 1 : ℕ) := by
  induction n with
  | zero => simpa using hσ
  | succ n ih =>
    rw [pow_succ, pow_mul]
    exact pow_mem_ramificationGroup_succ P hp (by omega) ih

/-- If `G` acts faithfully and `⋂ P^n = 0`, an element of every `G_i` is the identity. -/
theorem eq_one_of_forall_mem_ramificationGroup [FaithfulSMul G B] (hP : ⨅ n : ℕ, P ^ n = ⊥)
    {σ : G} (h : ∀ i : ℕ, σ ∈ ramificationGroup G P i) : σ = 1 := by
  refine FaithfulSMul.eq_of_smul_eq_smul (α := B) fun b => ?_
  have h1 : σ • b - b ∈ ⨅ n : ℕ, P ^ n := by
    refine (Submodule.mem_iInf _).2 fun n => ?_
    exact Ideal.pow_le_pow_right (by omega) (h n b)
  rw [hP, Submodule.mem_bot, sub_eq_zero] at h1
  rw [h1, one_smul]

/-- If `G` is finite and acts faithfully, `⋂ P^n = 0` and `p ∈ P`, then every element of `G_1` has
order a power of `p`. -/
theorem exists_pow_pow_eq_one [Finite G] [FaithfulSMul G B] (hP : ⨅ n : ℕ, P ^ n = ⊥) {p : ℕ}
    (hp : (p : B) ∈ P) {σ : G} (hσ : σ ∈ ramificationGroup G P 1) : ∃ n : ℕ, σ ^ p ^ n = 1 := by
  -- the groups `G_n` stabilise at the trivial group
  have h1 : ∃ n : ℕ, ramificationGroup G P n = ⊥ := by
    by_contra hne
    push Not at hne
    have h2 : ∀ n : ℕ, ∃ τ : G, τ ≠ 1 ∧ τ ∈ ramificationGroup G P n := fun n => by
      obtain ⟨τ, hτ⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 (hne n)
      exact ⟨τ, fun e => hτ (Subtype.ext e), τ.2⟩
    choose f hf1 hf2 using h2
    obtain ⟨τ, hτ⟩ := Finite.exists_infinite_fiber f
    refine hf1 (Set.infinite_coe_iff.1 hτ).nonempty.some
      ((Set.infinite_coe_iff.1 hτ).nonempty.some_mem.trans
        (eq_one_of_forall_mem_ramificationGroup P hP fun i => ?_))
    obtain ⟨n, hn, hin⟩ := (Set.infinite_coe_iff.1 hτ).exists_gt i
    have := hf2 n
    rw [show f n = τ from hn] at this
    exact antitone_ramificationGroup P (by exact_mod_cast hin.le) this
  obtain ⟨n, hn⟩ := h1
  refine ⟨n, ?_⟩
  have h3 := pow_pow_mem_ramificationGroup P hp hσ n
  have h4 := antitone_ramificationGroup (G := G) P
    (show ((n : ℕ) : ℤ) ≤ ((n + 1 : ℕ) : ℤ) by push_cast; omega) h3
  rwa [hn, Subgroup.mem_bot] at h4

end ComplementaryLemmas.LocalGalois
