import Canon.RingTheory.FormalGroup.FunctionalEquation.Integrality
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.IdealCongruence
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.ModEqDegree
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.MultiIndex

/-!
# The functional equation lemma in several variables

Hazewinkel's functional equation lemma (§2.2 in one variable, §10.2 in several): over functional
equation ingredients `D` and matrices `S₁, S₂, …` with `Sᵢ 𝔞 ⊂ A`, let the `ι`-tuple `f` satisfy
`f(X) - Σ_{i ≥ 1} Sᵢ σⁱ_* f(X^{qⁱ}) ∈ A[[X]]` (`IsOfType`).

* `IsOfType.subst`: `f(G(Y))` is of the same type for every `G` over `A` without constant term.
* `IsOfType.coeff_mem_of_subst`: if `f(X) ≡ X` modulo degree `2` and `f(φ(Y))` is of the same type,
  then `φ` has its coefficients in `A`.
-/

noncomputable section

open Finset MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] (D : FunctionalEquationData A K)
variable {ι κ τ : Type*}

/-- `q ≠ 0`. -/
theorem q_ne_zero : D.q ≠ 0 := by
  obtain ⟨r, -, hq⟩ := D.exists_q_eq
  exact hq ▸ pow_ne_zero _ D.p_prime.ne_zero

/-- `q > 1`. -/
theorem one_lt_q : 1 < D.q := by
  obtain ⟨r, hr, hq⟩ := D.exists_q_eq
  exact hq ▸ one_lt_pow₀ D.p_prime.one_lt hr.ne'

/-- The endomorphism `σ` restricted to `A`. -/
def restrict : A →+* A :=
  have h (a : A) : algebraMap A K (a ^ D.q + (D.frobenius a).choose) = D.σ (algebraMap A K a) :=
    (D.frobenius a).choose_spec.2.symm
  { toFun := fun a ↦ a ^ D.q + (D.frobenius a).choose
    map_one' := D.injective <| by rw [h, map_one, map_one]
    map_zero' := D.injective <| by rw [h, map_zero, map_zero]
    map_mul' := fun a b ↦ D.injective <| (h _).trans <| by
      rw [map_mul, map_mul]
      exact ((map_mul _ _ _).trans (congrArg₂ _ (h a) (h b))).symm
    map_add' := fun a b ↦ D.injective <| (h _).trans <| by
      rw [map_add, map_add]
      exact ((map_add _ _ _).trans (congrArg₂ _ (h a) (h b))).symm }

/-- `restrict D` is the restriction of `σ`. -/
theorem algebraMap_restrict (a : A) : algebraMap A K (restrict D a) = D.σ (algebraMap A K a) :=
  (D.frobenius a).choose_spec.2.symm

/-- The iterates of `restrict D` are the restrictions of the iterates of `σ`. -/
theorem algebraMap_restrict_pow (i : ℕ) (a : A) :
    algebraMap A K ((restrict D ^ i) a) = (D.σ ^ i) (algebraMap A K a) := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, pow_succ, RingHom.coe_mul, RingHom.coe_mul, Function.comp_apply,
      Function.comp_apply, ih, algebraMap_restrict]

/-- `σⁱ(a) ≡ a ^ (qⁱ)` modulo `𝔞` for `a ∈ A`. -/
theorem restrict_pow_sub_mem (i : ℕ) (a : A) : (restrict D ^ i) a - a ^ D.q ^ i ∈ D.𝔞 := by
  induction i generalizing a with
  | zero => simp
  | succ i ih =>
    have h1 : restrict D ((restrict D ^ i) a) - ((restrict D ^ i) a) ^ D.q ∈ D.𝔞 := by
      have : restrict D ((restrict D ^ i) a) =
        ((restrict D ^ i) a) ^ D.q + (D.frobenius ((restrict D ^ i) a)).choose := rfl
      rw [this, add_sub_cancel_left]
      exact (D.frobenius _).choose_spec.1
    have h2 : ((restrict D ^ i) a) ^ D.q - (a ^ D.q ^ i) ^ D.q ∈ D.𝔞 := by
      rw [← Ideal.Quotient.eq, map_pow, map_pow, Ideal.Quotient.eq.2 (ih a)]
    have := add_mem h1 h2
    rwa [sub_add_sub_cancel, ← pow_mul, ← pow_succ, ← Function.comp_apply (f := restrict D),
      ← RingHom.coe_mul, ← pow_succ'] at this

/-- The ring endomorphism `f(X) ↦ σⁱ_* f(X^{qⁱ})` of the power series over `K`. -/
def twist (τ : Type*) (i : ℕ) : MvPowerSeries τ K →+* MvPowerSeries τ K :=
  (MvPowerSeries.map (D.σ ^ i)).comp
    (expand (σ := τ) (R := K) (D.q ^ i) (pow_ne_zero i (q_ne_zero D))).toRingHom

/-- The formula `σⁱ_* f(X^{qⁱ})` for `twist`. -/
theorem twist_apply (i : ℕ) (f : MvPowerSeries τ K) : twist D τ i f =
    MvPowerSeries.map (D.σ ^ i) (expand (D.q ^ i) (pow_ne_zero i (q_ne_zero D)) f) := rfl

/-- The coefficient of `X^{qⁱ m}` in `σⁱ_* f(X^{qⁱ})` is `σⁱ` of that of `X^m` in `f`. -/
theorem coeff_twist_smul (i : ℕ) (f : MvPowerSeries τ K) (m : τ →₀ ℕ) :
    coeff (D.q ^ i • m) (twist D τ i f) = (D.σ ^ i) (coeff m f) := by
  rw [twist_apply, coeff_map, coeff_expand_smul]

/-- The coefficient of `X^n` in `σⁱ_* f(X^{qⁱ})` is `0` unless `qⁱ` divides `n`. -/
theorem coeff_twist_of_not_dvd (i : ℕ) (f : MvPowerSeries τ K) {n : τ →₀ ℕ}
    (h : ¬ ∀ j, D.q ^ i ∣ n j) : coeff n (twist D τ i f) = 0 := by
  obtain ⟨j, hj⟩ := not_forall.1 h
  rw [twist_apply, coeff_map, coeff_expand_of_not_dvd _ _ _ hj, map_zero]

/-- The coefficients of `σⁱ_* f(X^{qⁱ})` in degree at most `i` vanish, if `f(0) = 0`. -/
theorem coeff_twist_eq_zero_of_degree_le {i : ℕ} {f : MvPowerSeries τ K}
    (hf : constantCoeff f = 0) {n : τ →₀ ℕ} (hn : n.degree ≤ i) :
    coeff n (twist D τ i f) = 0 := by
  by_cases h : ∀ j, D.q ^ i ∣ n j
  · obtain ⟨m, rfl⟩ := exists_smul_eq h
    rw [coeff_twist_smul]
    rw [map_nsmul, smul_eq_mul] at hn
    have hlt : i < D.q ^ i := Nat.lt_pow_self (one_lt_q D)
    have hm : m.degree = 0 := by
      by_contra hm
      have := Nat.le_mul_of_pos_right (D.q ^ i) (Nat.pos_of_ne_zero hm)
      omega
    rw [(Finsupp.degree_eq_zero_iff m).1 hm, coeff_zero_eq_constantCoeff_apply, hf, map_zero]
  · exact coeff_twist_of_not_dvd D i f h

/-- Substituting into `σⁱ_* f(X^{qⁱ})` is substituting `qⁱ`-th powers into `σⁱ_* f`. -/
theorem twist_subst (i : ℕ) (φ : MvPowerSeries κ K)
    {W : κ → MvPowerSeries τ K} (hW : HasSubst W) :
    (twist D κ i φ).subst W =
      (MvPowerSeries.map (D.σ ^ i) φ).subst fun j ↦ W j ^ D.q ^ i := by
  have hq : D.q ^ i ≠ 0 := pow_ne_zero i (q_ne_zero D)
  rw [twist_apply, map_expand, expand, substAlgHom_apply, subst_comp_subst_apply
    (HasSubst.X_pow hq) hW]
  congr 1
  funext j
  rw [subst_pow hW, subst_X hW]

/-- The twist of `φ(W)` is `σⁱ_* φ` at the twists of `W`. -/
theorem subst_twist (i : ℕ) (φ : MvPowerSeries κ K)
    {W : κ → MvPowerSeries τ K} (hW : HasSubst W) :
    twist D τ i (φ.subst W) =
      (MvPowerSeries.map (D.σ ^ i) φ).subst fun j ↦ twist D τ i (W j) := by
  have hq : D.q ^ i ≠ 0 := pow_ne_zero i (q_ne_zero D)
  rw [twist_apply, expand_subst _ hq hW, map_subst (HasSubst.expand _ hq hW)]
  rfl

/-- The twist of a series over `A` has coefficients in `A`. -/
theorem twist_map (i : ℕ) (G : MvPowerSeries τ A) :
    twist D τ i (MvPowerSeries.map (algebraMap A K) G) = MvPowerSeries.map (algebraMap A K)
      (MvPowerSeries.map (restrict D ^ i) (expand (D.q ^ i) (pow_ne_zero i (q_ne_zero D)) G)) := by
  rw [twist_apply, ← map_expand, MvPowerSeries.map_map, MvPowerSeries.map_map]
  congr 2
  ext a
  rw [RingHom.comp_apply, RingHom.comp_apply, algebraMap_restrict_pow]

section Matrix

variable [Fintype ι] [Fintype κ]

/-- The partial remainder `f_j - Σ_{i ≤ N} Σ_k Sᵢ(j, k) σⁱ_* f_k(X^{qⁱ})` of the functional
equation. -/
def remainder (S : ℕ+ → Matrix ι ι K) (f : ι → MvPowerSeries τ K) (N : ℕ) (j : ι) :
    MvPowerSeries τ K :=
  f j - ∑ i ∈ range N, ∑ k, C (S i.succPNat j k) * twist D τ (i + 1) (f k)

/-- The tuple `f(X)`, without constant term, satisfies a functional equation of type `S`: the
coefficients of `f(X) - Σ_{i ≥ 1} Sᵢ σⁱ_* f(X^{qⁱ})` lie in `A` (the terms `i > N` do not touch the
coefficients of degree at most `N`). -/
structure IsOfType (S : ℕ+ → Matrix ι ι K) (f : ι → MvPowerSeries τ K) : Prop where
  /-- `f(0) = 0`. -/
  constantCoeff_eq_zero (j : ι) : constantCoeff (f j) = 0
  /-- The coefficients of the remainder lie in `A`. -/
  coeff_mem (j : ι) (n : τ →₀ ℕ) :
    coeff n (remainder D S f n.degree j) ∈ (algebraMap A K).range

variable {D} {S : ℕ+ → Matrix ι ι K} {f : ι → MvPowerSeries τ K}

/-- The coefficients of the remainders of the functional equation. -/
theorem coeff_remainder (f : ι → MvPowerSeries τ K) (N : ℕ) (j : ι) (n : τ →₀ ℕ)
    [DecidablePred fun i ↦ ∀ l, D.q ^ (i + 1) ∣ n l] :
    coeff n (remainder D S f N j) =
      coeff n (f j) - ∑ i ∈ (range N).filter fun i ↦ ∀ l, D.q ^ (i + 1) ∣ n l,
        ∑ k, S i.succPNat j k * (D.σ ^ (i + 1)) (coeff (quot (D.q ^ (i + 1)) n) (f k)) := by
  rw [remainder, map_sub, map_sum, sum_filter]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  split_ifs with h
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [← smul_eq_C_mul, coeff_smul, ← coeff_twist_smul, smul_quot h]
  · refine sum_eq_zero fun k _ ↦ ?_
    rw [← smul_eq_C_mul, coeff_smul, coeff_twist_of_not_dvd D _ _ h, mul_zero]

/-- The coefficients of degree at most `N` do not see the terms `i > N` of the functional
equation. -/
theorem coeff_remainder_eq (hf : ∀ j, constantCoeff (f j) = 0) (j : ι) {n : τ →₀ ℕ} {N : ℕ}
    (hn : n.degree ≤ N) : coeff n (remainder D S f N j) = coeff n (remainder D S f n.degree j) := by
  rw [remainder, remainder, map_sub, map_sub, map_sum, map_sum]
  congr 1
  refine (sum_subset (range_subset_range.2 hn) fun i _ hi ↦ ?_).symm
  rw [map_sum]
  refine sum_eq_zero fun k _ ↦ ?_
  rw [← smul_eq_C_mul, coeff_smul, coeff_twist_eq_zero_of_degree_le D (hf k),
    mul_zero]
  rw [mem_range] at hi
  omega

/-- A coefficient of degree at most `N` of the `N`-th remainder lies in `A`. -/
theorem IsOfType.coeff_remainder_mem (h : IsOfType D S f) (j : ι) {n : τ →₀ ℕ} {N : ℕ}
    (hn : n.degree ≤ N) : coeff n (remainder D S f N j) ∈ (algebraMap A K).range := by
  rw [coeff_remainder_eq h.constantCoeff_eq_zero j hn]
  exact h.coeff_mem j n

/-- Sums of tuples satisfying a functional equation of type `S` satisfy one. -/
theorem IsOfType.add {g : ι → MvPowerSeries τ K} (hf : IsOfType D S f) (hg : IsOfType D S g) :
    IsOfType D S fun j ↦ f j + g j := by
  refine ⟨fun j ↦ by rw [map_add, hf.constantCoeff_eq_zero, hg.constantCoeff_eq_zero, add_zero],
    fun j n ↦ ?_⟩
  have hrem : remainder D S (fun j ↦ f j + g j) n.degree j =
      remainder D S f n.degree j + remainder D S g n.degree j := by
    simp only [remainder, map_add, mul_add, sum_add_distrib]
    ring
  rw [hrem, map_add]
  exact add_mem (hf.coeff_mem j n) (hg.coeff_mem j n)

/-- `σⁱ` fixes what `σ` fixes. -/
theorem σ_pow_eq_self {c : K} (hc : D.σ c = c) (i : ℕ) : (D.σ ^ i) c = c := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ, RingHom.coe_mul, Function.comp_apply, hc, ih]

/-- If `σ` fixes `a ∈ A`, then `a f(X)` satisfies a functional equation of the same type as `f`. -/
theorem IsOfType.C_mul (h : IsOfType D S f) {a : A}
    (ha : D.σ (algebraMap A K a) = algebraMap A K a) :
    IsOfType D S fun j ↦ C (algebraMap A K a) * f j := by
  refine ⟨fun j ↦ by rw [map_mul, h.constantCoeff_eq_zero j, mul_zero], fun j n ↦ ?_⟩
  have htw (i : ℕ) : twist D τ i (C (algebraMap A K a)) = C (algebraMap A K a) := by
    rw [twist_apply, expand_C, map_C, σ_pow_eq_self ha]
  have hrem : remainder D S (fun j ↦ C (algebraMap A K a) * f j) n.degree j =
      C (algebraMap A K a) * remainder D S f n.degree j := by
    simp only [remainder, map_mul, htw, mul_sub, mul_sum, mul_left_comm (C (algebraMap A K a))]
  rw [hrem, ← smul_eq_C_mul, coeff_smul]
  exact mul_mem ⟨a, rfl⟩ (h.coeff_mem j n)

/-- Base change of functional equations along a ring map `ρ : K → K'` that respects the
ingredients. -/
theorem IsOfType.map (h : IsOfType D S f) {A' K' : Type*} [CommRing A'] [CommRing K']
    [Algebra A' K'] {D' : FunctionalEquationData A' K'} {ρ : K →+* K'} (hq : D'.q = D.q)
    (hσ : ∀ x, D'.σ (ρ x) = ρ (D.σ x))
    (hρ : ∀ x ∈ (algebraMap A K).range, ρ x ∈ (algebraMap A' K').range) :
    IsOfType D' (fun i ↦ (S i).map ρ) fun j ↦ MvPowerSeries.map ρ (f j) := by
  classical
  refine ⟨fun j ↦ by rw [constantCoeff_map, h.constantCoeff_eq_zero, map_zero], fun j n ↦ ?_⟩
  have hσi (i : ℕ) (x : K) : (D'.σ ^ i) (ρ x) = ρ ((D.σ ^ i) x) := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ, RingHom.coe_mul, Function.comp_apply, hσ, ih, pow_succ, RingHom.coe_mul,
        Function.comp_apply]
  have := hρ _ (h.coeff_mem j n)
  rw [coeff_remainder] at this ⊢
  simpa only [hq, map_sub, map_sum, map_mul, coeff_map, Matrix.map_apply, hσi] using this

/-- `𝔞 ^ r b ⊂ A` implies `𝔞 ^ r σⁱ(b) ⊂ A`. -/
theorem σ_pow_mul_mem (D : FunctionalEquationData A K) (i r : ℕ) {b : K}
    (h : ∀ a ∈ D.𝔞 ^ r, algebraMap A K a * b ∈ (algebraMap A K).range) :
    ∀ a ∈ D.𝔞 ^ r, algebraMap A K a * (D.σ ^ i) b ∈ (algebraMap A K).range := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply]
    exact D.σ_mul_mem r _ ih

/-- If `c 𝔞 ⊂ A` and `𝔞 ^ r b ⊂ A`, then `c b 𝔞 ^ (r + 1) ⊂ A`. -/
theorem mul_mul_mem {𝔞 : Ideal A} {r : ℕ} {b c : K}
    (hc : ∀ a ∈ 𝔞, c * algebraMap A K a ∈ (algebraMap A K).range)
    (hb : ∀ a ∈ 𝔞 ^ r, algebraMap A K a * b ∈ (algebraMap A K).range) {a : A}
    (ha : a ∈ 𝔞 ^ (r + 1)) : c * b * algebraMap A K a ∈ (algebraMap A K).range := by
  rw [pow_succ] at ha
  induction ha using Submodule.mul_induction_on' with
  | mem_mul_mem x hx y hy =>
    have := mul_mem (hc y hy) (hb x hx)
    rwa [show c * b * algebraMap A K (x * y) = c * algebraMap A K y * (algebraMap A K x * b) by
      rw [map_mul]; ring]
  | add x _ y _ hx hy =>
    rw [map_add, mul_add]
    exact add_mem hx hy

/-- The denominators of a series satisfying a functional equation: if `q ^ (r + 1)` does not divide
`n ≠ 0`, then `𝔞 ^ r` clears the denominator of the coefficient of `X^n`. -/
theorem IsOfType.mul_coeff_mem (h : IsOfType D S f)
    (hS : ∀ i j k, ∀ a ∈ D.𝔞, S i j k * algebraMap A K a ∈ (algebraMap A K).range)
    (n : τ →₀ ℕ) (r : ℕ) (hn : ¬ ∀ j, D.q ^ (r + 1) ∣ n j) (k : ι) :
    ∀ a ∈ D.𝔞 ^ r, algebraMap A K a * coeff n (f k) ∈ (algebraMap A K).range := by
  induction hN : n.degree using Nat.strong_induction_on generalizing n r k with
  | _ N ih =>
  intro a ha
  have hrem := h.coeff_remainder_mem k (n := n) le_rfl
  have hsplit : coeff n (f k) = coeff n (remainder D S f n.degree k) +
      ∑ i ∈ range n.degree, ∑ l, S i.succPNat k l * coeff n (twist D τ (i + 1) (f l)) := by
    rw [remainder, map_sub, map_sum]
    simp only [map_sum, ← smul_eq_C_mul, coeff_smul]
    rw [sub_add_cancel]
  rw [hsplit, mul_add, mul_sum]
  refine add_mem (mul_mem ⟨a, rfl⟩ hrem) (sum_mem fun i _ ↦ ?_)
  rw [mul_sum]
  refine sum_mem fun l _ ↦ ?_
  by_cases hd : ∀ j, D.q ^ (i + 1) ∣ n j
  · obtain ⟨m, rfl⟩ := exists_smul_eq hd
    have hir : i + 1 ≤ r := by
      by_contra hlt
      exact hn fun j ↦ (pow_dvd_pow D.q (by omega)).trans (hd j)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hir
    have hm0 : m.degree ≠ 0 := fun h0 ↦ hn fun j ↦ by
      rw [(Finsupp.degree_eq_zero_iff m).1 h0, smul_zero]
      exact dvd_zero _
    have hq1 : 1 < D.q ^ (i + 1) := one_lt_pow₀ (one_lt_q D) i.succ_ne_zero
    have hmlt : m.degree < N := by
      rw [← hN, map_nsmul, smul_eq_mul]
      nlinarith [Nat.pos_of_ne_zero hm0]
    have hm : ¬ ∀ j, D.q ^ (t + 1) ∣ m j := fun hm ↦ hn fun j ↦ by
      rw [Finsupp.smul_apply, smul_eq_mul, add_assoc, pow_add]
      exact mul_dvd_mul_left _ (hm j)
    have key := σ_pow_mul_mem D (i + 1) t (ih _ hmlt m t hm l rfl)
    rw [coeff_twist_smul, show algebraMap A K a * (S i.succPNat k l * (D.σ ^ (i + 1))
      (coeff m (f l))) = S i.succPNat k l * (D.σ ^ (i + 1)) (coeff m (f l)) * algebraMap A K a by
      ring]
    refine mul_mul_mem (hS _ _ _) key (Ideal.pow_le_pow_right (by omega) ha)
  · rw [coeff_twist_of_not_dvd D _ _ hd, mul_zero, mul_zero]
    exact zero_mem _

/-- A nonzero multi-index is `q ^ r • d` with `r` maximal. -/
theorem exists_eq_pow_smul {q : ℕ} (hq : 1 < q) {n : τ →₀ ℕ} (hn : n ≠ 0) :
    ∃ (r : ℕ) (d : τ →₀ ℕ), n = q ^ r • d ∧ ¬ ∀ j, q ^ (r + 1) ∣ n j := by
  obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
    by_contra! h
    exact hn (Finsupp.ext h)
  have hex : ∃ r, ¬ ∀ j, q ^ (r + 1) ∣ n j := by
    refine ⟨n j, fun h ↦ ?_⟩
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hj) (h j)
    have h2 : n j + 1 < q ^ (n j + 1) := Nat.lt_pow_self hq
    omega
  classical
  have hmin (r : ℕ) (hr : r < Nat.find hex) : ∀ j, q ^ (r + 1) ∣ n j :=
    not_not.1 (Nat.find_min hex hr)
  have hdvd : ∀ j, q ^ Nat.find hex ∣ n j := by
    rcases h : Nat.find hex with _ | r
    · simp
    · exact hmin r (h ▸ r.lt_succ_self)
  obtain ⟨d, hd⟩ := exists_smul_eq hdvd
  exact ⟨Nat.find hex, d, hd, Nat.find_spec hex⟩

/-- Let the coefficients of `φ` have denominators as in `IsOfType.mul_coeff_mem`, let `U ≡ V` modulo
`𝔞` be tuples over `A` without constant term and let `c 𝔞 ⊂ A`. Then `c (φ(U) - φ(V))` has its
coefficients in `A`. -/
theorem mul_coeff_subst_sub_subst_mem {φ : MvPowerSeries κ K}
    (hφ : ∀ (n : κ →₀ ℕ) (r : ℕ), (¬ ∀ j, D.q ^ (r + 1) ∣ n j) →
      ∀ a ∈ D.𝔞 ^ r, algebraMap A K a * coeff n φ ∈ (algebraMap A K).range)
    {U V : κ → MvPowerSeries τ A} (hU : ∀ j, constantCoeff (U j) = 0)
    (hV : ∀ j, constantCoeff (V j) = 0) (hUV : ∀ j, U j - V j ∈ coeffIdeal τ D.𝔞) {c : K}
    (hc : ∀ a ∈ D.𝔞, c * algebraMap A K a ∈ (algebraMap A K).range) (e : τ →₀ ℕ) :
    c * coeff e (φ.subst (fun j ↦ MvPowerSeries.map (algebraMap A K) (U j)) -
      φ.subst (fun j ↦ MvPowerSeries.map (algebraMap A K) (V j))) ∈ (algebraMap A K).range := by
  have hs {W : κ → MvPowerSeries τ A} (hW : ∀ j, constantCoeff (W j) = 0) :
      HasSubst fun j ↦ MvPowerSeries.map (algebraMap A K) (W j) :=
    hasSubst_of_constantCoeff_zero fun j ↦ by rw [constantCoeff_map, hW, map_zero]
  rw [map_sub, coeff_subst (hs hU), coeff_subst (hs hV), ← finsum_sub_distrib
    (coeff_subst_finite (hs hU) φ e) (coeff_subst_finite (hs hV) φ e), mul_finsum']
  swap
  · exact (coeff_subst_finite (hs hU) φ e).sub (coeff_subst_finite (hs hV) φ e)
  refine finsum_induction (· ∈ (algebraMap A K).range) (zero_mem _) (fun _ _ ↦ add_mem) fun n ↦ ?_
  have hprod (W : κ → MvPowerSeries τ A) :
      (n.prod fun s e ↦ (MvPowerSeries.map (algebraMap A K) (W s)) ^ e) =
        MvPowerSeries.map (algebraMap A K) (n.prod fun s e ↦ W s ^ e) := by
    rw [map_finsuppProd]
    simp only [map_pow]
  rw [hprod, hprod, coeff_map, coeff_map, ← smul_sub, ← map_sub, ← map_sub, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨r, d, hd, hr⟩ := exists_eq_pow_smul (one_lt_q D) hn
  have hW (W : κ → MvPowerSeries τ A) :
      (n.prod fun s e ↦ W s ^ e) = (d.prod fun s e ↦ W s ^ e) ^ D.q ^ r := by
    rw [hd, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), ← prod_pow]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [Finsupp.smul_apply, smul_eq_mul, mul_comm, pow_mul]
  have hdUV : (d.prod fun s e ↦ U s ^ e) - (d.prod fun s e ↦ V s ^ e) ∈ coeffIdeal τ D.𝔞 := by
    rw [← Ideal.Quotient.eq, map_finsuppProd, map_finsuppProd]
    refine Finsupp.prod_congr fun j _ ↦ ?_
    rw [map_pow, map_pow, Ideal.Quotient.eq.2 (hUV j)]
  obtain ⟨t, ht, hq⟩ := D.exists_q_eq
  have hmem := mem_coeffIdeal.1
    (pow_pow_sub_pow_pow_mem_coeffIdeal' D.p_mem ht hq hdUV r) e
  rw [hW, hW, ← mul_assoc]
  exact mul_mul_mem hc (hφ n r hr) hmem

/-- If the coefficients of degree at most `N` of `φ` lie in `A`, then so do those of `φ(G)`, for a
tuple `G` over `A` without constant term. -/
theorem coeff_subst_mem {φ : MvPowerSeries κ K} {N : ℕ}
    (hφ : ∀ n : κ →₀ ℕ, n.degree ≤ N → coeff n φ ∈ (algebraMap A K).range)
    {G : κ → MvPowerSeries τ A} (hG : ∀ j, constantCoeff (G j) = 0) {e : τ →₀ ℕ}
    (he : e.degree ≤ N) :
    coeff e (φ.subst fun j ↦ MvPowerSeries.map (algebraMap A K) (G j)) ∈
      (algebraMap A K).range := by
  have hG' (j : κ) : constantCoeff (MvPowerSeries.map (algebraMap A K) (G j)) = 0 := by
    rw [constantCoeff_map, hG, map_zero]
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hG')]
  refine finsum_induction (· ∈ (algebraMap A K).range) (zero_mem _) (fun _ _ ↦ add_mem) fun n ↦ ?_
  rcases le_or_gt n.degree e.degree with h | h
  · rw [smul_eq_mul]
    refine mul_mem (hφ n (h.trans he)) ?_
    have hprod : (n.prod fun s e ↦ (MvPowerSeries.map (algebraMap A K) (G s)) ^ e) =
        MvPowerSeries.map (algebraMap A K) (n.prod fun s e ↦ G s ^ e) := by
      rw [map_finsuppProd]
      simp only [map_pow]
    rw [hprod, coeff_map]
    exact ⟨_, rfl⟩
  · rw [coeff_prod_pow_eq_zero hG' h, smul_zero]
    exact zero_mem _

/-- The functional equation lemma (iii): if `f(X)` satisfies a functional equation of type `S`, so
does `f(G(Y))`, for every tuple `G` over `A` without constant term. -/
theorem IsOfType.subst {f : ι → MvPowerSeries κ K} (h : IsOfType D S f)
    (hS : ∀ i j k, ∀ a ∈ D.𝔞, S i j k * algebraMap A K a ∈ (algebraMap A K).range)
    {G : κ → MvPowerSeries τ A} (hG : ∀ j, constantCoeff (G j) = 0) :
    IsOfType D S fun j ↦ (f j).subst fun k ↦ MvPowerSeries.map (algebraMap A K) (G k) := by
  have hG' (j : κ) : constantCoeff (MvPowerSeries.map (algebraMap A K) (G j)) = 0 := by
    rw [constantCoeff_map, hG, map_zero]
  have hs := hasSubst_of_constantCoeff_zero hG'
  refine ⟨fun j ↦ constantCoeff_subst_eq_zero hs hG' (h.constantCoeff_eq_zero j), fun j e ↦ ?_⟩
  have hrem : remainder D S (fun j ↦ (f j).subst fun k ↦ MvPowerSeries.map (algebraMap A K) (G k))
      e.degree j = (remainder D S f e.degree j).subst
        (fun k ↦ MvPowerSeries.map (algebraMap A K) (G k)) +
      ∑ i ∈ range e.degree, ∑ k, C (S i.succPNat j k) *
        ((twist D κ (i + 1) (f k)).subst (fun k ↦ MvPowerSeries.map (algebraMap A K) (G k)) -
          twist D τ (i + 1) ((f k).subst fun k ↦ MvPowerSeries.map (algebraMap A K) (G k))) := by
    simp only [remainder, ← substAlgHom_apply hs, map_sub, map_sum, map_mul, mul_sub,
      sum_sub_distrib]
    simp only [substAlgHom_apply, subst_C]
    ring
  rw [hrem, map_add]
  refine add_mem (coeff_subst_mem (fun n hn ↦ h.coeff_remainder_mem j hn) hG le_rfl) ?_
  rw [map_sum]
  refine sum_mem fun i _ ↦ ?_
  rw [map_sum]
  refine sum_mem fun k _ ↦ ?_
  obtain ⟨t, ht, hq⟩ := D.exists_q_eq
  rw [twist_subst D _ _ hs, subst_twist D _ _ hs, ← smul_eq_C_mul, coeff_smul]
  simp only [twist_map, ← map_pow]
  refine mul_coeff_subst_sub_subst_mem (fun n r hn ↦ ?_) (fun l ↦ ?_) (fun l ↦ ?_) (fun l ↦ ?_)
    (hS _ _ _) e
  · rw [coeff_map]
    exact σ_pow_mul_mem D (i + 1) r (h.mul_coeff_mem hS n r hn k)
  · rw [map_pow, hG, zero_pow (pow_ne_zero _ (q_ne_zero D))]
  · rw [constantCoeff_map, constantCoeff_expand, hG, map_zero]
  · rw [← neg_mem_iff, neg_sub]
    refine map_expand_sub_pow_mem_coeffIdeal D.p_prime D.p_mem (s := t * (i + 1)) ?_
      (restrict_pow_sub_mem D (i + 1)) _ (G l)
    rw [hq, pow_mul]

/-- If `f ≡ X_j` modulo degree `2`, then `f(φ) - f(ψ)` and `φ_j - ψ_j` have the same coefficients in
degree `N`, for tuples `φ`, `ψ` without constant term which agree in degrees below `N`. -/
theorem coeff_subst_sub_subst {f : MvPowerSeries κ K} {j : κ} (hf : ModEqDegree 2 f (X j))
    {φ ψ : κ → MvPowerSeries τ K} {N : ℕ} (h : ∀ j, ModEqDegree N (φ j) (ψ j))
    (hφ : ∀ j, constantCoeff (φ j) = 0) (hψ : ∀ j, constantCoeff (ψ j) = 0) {e : τ →₀ ℕ}
    (he : e.degree ≤ N) :
    coeff e (f.subst φ - f.subst ψ) = coeff e (φ j - ψ j) := by
  have hs := hasSubst_of_constantCoeff_zero hφ
  have hs' := hasSubst_of_constantCoeff_zero hψ
  have h1 := modEqDegree_subst_succ h hφ hψ (f := f - X j)
    (fun n hn ↦ by rw [map_sub, hf n hn, sub_self]) e (Nat.lt_succ_of_le he)
  rw [subst_sub hs, subst_sub hs', subst_X hs, subst_X hs', map_sub, map_sub] at h1
  rw [map_sub, map_sub]
  linear_combination h1

/-- The functional equation lemma (ii): let `f(X) ≡ X` modulo degree `2` satisfy a functional
equation of type `S`. If `f(φ(Y))` satisfies a functional equation of the same type, then `φ` has
its coefficients in `A`. -/
theorem IsOfType.coeff_mem_of_subst {f : ι → MvPowerSeries ι K} (h : IsOfType D S f)
    (hS : ∀ i j k, ∀ a ∈ D.𝔞, S i j k * algebraMap A K a ∈ (algebraMap A K).range)
    (hlin : ∀ j, ModEqDegree 2 (f j) (X j)) {φ : ι → MvPowerSeries τ K}
    (hφ : ∀ j, constantCoeff (φ j) = 0) (hF : IsOfType D S fun j ↦ (f j).subst φ) (j : ι)
    (e : τ →₀ ℕ) : coeff e (φ j) ∈ (algebraMap A K).range := by
  induction hN : e.degree using Nat.strong_induction_on generalizing e j with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · rw [(Finsupp.degree_eq_zero_iff e).1 hN, coeff_zero_eq_constantCoeff_apply, hφ]
    exact zero_mem _
  classical
  let G : ι → MvPowerSeries τ A := fun j n ↦
    if hn : n.degree < N then (ih _ hn j n rfl).choose else 0
  have hG (j : ι) (n : τ →₀ ℕ) (hn : n.degree < N) :
      algebraMap A K (coeff n (G j)) = coeff n (φ j) := by
    have : coeff n (G j) = (ih _ hn j n rfl).choose := dif_pos hn
    rw [this]
    exact (ih _ hn j n rfl).choose_spec
  have hG0 (j : ι) : constantCoeff (G j) = 0 := D.injective <| by
    rw [← coeff_zero_eq_constantCoeff_apply, hG j 0 (by simpa using hpos),
      coeff_zero_eq_constantCoeff_apply, hφ, map_zero]
  set ψ : ι → MvPowerSeries τ K := fun j ↦ MvPowerSeries.map (algebraMap A K) (G j) with hψ
  have hψ0 (j : ι) : constantCoeff (ψ j) = 0 := by
    rw [hψ, constantCoeff_map, hG0, map_zero]
  have hψe : coeff e (ψ j) = 0 := by
    have : coeff e (G j) = 0 := dif_neg (by omega)
    rw [hψ, coeff_map, this, map_zero]
  have hmod (j : ι) : ModEqDegree N (φ j) (ψ j) := fun n hn ↦ by rw [hψ, coeff_map, hG j n hn]
  have hH : IsOfType D S fun j ↦ (f j).subst ψ := h.subst hS hG0
  have key := sub_mem (hF.coeff_mem j e) (hH.coeff_mem j e)
  suffices hs : coeff e (φ j) = coeff e (remainder D S (fun j ↦ (f j).subst φ) e.degree j) -
      coeff e (remainder D S (fun j ↦ (f j).subst ψ) e.degree j) by rwa [hs]
  have hdiff := coeff_subst_sub_subst (hlin j) hmod hφ hψ0 hN.le
  rw [map_sub, map_sub, hψe, sub_zero] at hdiff
  have hzero (i : ℕ) (k : ι) : coeff e (twist D τ (i + 1) ((f k).subst φ)) =
      coeff e (twist D τ (i + 1) ((f k).subst ψ)) := by
    by_cases hd : ∀ l, D.q ^ (i + 1) ∣ e l
    · obtain ⟨m, rfl⟩ := exists_smul_eq hd
      have hq1 : 1 < D.q ^ (i + 1) := one_lt_pow₀ (one_lt_q D) i.succ_ne_zero
      rw [map_nsmul, smul_eq_mul] at hN
      have hm : m.degree < N := by
        have : m.degree ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hN; omega
        nlinarith [Nat.pos_of_ne_zero this]
      rw [coeff_twist_smul, coeff_twist_smul, modEqDegree_subst hmod hφ hψ0 (f k) m hm]
    · rw [coeff_twist_of_not_dvd D _ _ hd, coeff_twist_of_not_dvd D _ _ hd]
  rw [remainder, remainder, map_sub, map_sub, map_sum, map_sum]
  simp only [map_sum, ← smul_eq_C_mul, coeff_smul, hzero]
  rw [sub_sub_sub_cancel_right, hdiff]

end Matrix

end ComplementaryLemmas.FunctionalEquation
