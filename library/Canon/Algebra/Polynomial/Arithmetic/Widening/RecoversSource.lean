import Canon.Algebra.Polynomial.Arithmetic.Sanity

noncomputable section

namespace Polynomial

theorem kroneckerUnpack_kroneckerSubst {R : Type*} [CommSemiring R] (t : ℕ) (g : R[X][X])
    (hg : ∀ i, (g.coeff i).natDegree < t) : kroneckerUnpack t (kroneckerSubst t g) = g := by
  have hmono : ∀ (n : ℕ) (a : R),
      kroneckerUnpack t (monomial n a) = monomial (n / t) (monomial (n % t) a) := by
    intro n a
    simp only [kroneckerUnpack, lsum_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    rw [sum_monomial_index _ _ (by simp)]
  have hmon : ∀ (i : ℕ) (p : R[X]), p.natDegree < t →
      kroneckerUnpack t (kroneckerSubst t (monomial i p)) = monomial i p := by
    intro i p hp
    have e : kroneckerSubst t (monomial i p) =
        ∑ j ∈ p.support, monomial (j + t * i) (p.coeff j) := by
      simp only [kroneckerSubst, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
      conv_lhs => rw [p.as_sum_support]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
    rw [e, map_sum]
    have hj : ∀ j ∈ p.support, kroneckerUnpack t (monomial (j + t * i) (p.coeff j)) =
        monomial i (monomial j (p.coeff j)) := by
      intro j hj
      have hjt : j < t := lt_of_le_of_lt (le_natDegree_of_mem_supp j hj) hp
      rw [hmono]
      congr 2
      · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hjt, zero_add]
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjt]
    rw [Finset.sum_congr rfl hj, ← map_sum, ← p.as_sum_support]
  conv_lhs => rw [g.as_sum_support]
  rw [map_sum, map_sum]
  conv_rhs => rw [g.as_sum_support]
  exact Finset.sum_congr rfl fun i _ => hmon i _ (hg i)

theorem kroneckerUnpack_kroneckerSubst_mul {R : Type*} [CommSemiring R] (k t : ℕ)
    (ht : 2 * k - 1 ≤ t) (g h : R[X][X]) (hg : ∀ i, (g.coeff i).natDegree < k)
    (hh : ∀ i, (h.coeff i).natDegree < k) :
    kroneckerUnpack t (kroneckerSubst t g * kroneckerSubst t h) = g * h := by
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (hg 0)
  rw [← map_mul]
  refine kroneckerUnpack_kroneckerSubst t _ fun i => ?_
  rw [coeff_mul]
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun x _ =>
    natDegree_mul_le.trans (Nat.add_le_add (Nat.le_sub_one_of_lt (hg x.1))
      (Nat.le_sub_one_of_lt (hh x.2)))) ?_
  omega

theorem kroneckerSubst_kroneckerUnpack {R : Type*} [CommSemiring R] (t : ℕ) (f : R[X]) :
    kroneckerSubst t (kroneckerUnpack t f) = f := by
  have hmono : ∀ (n : ℕ) (a : R),
      kroneckerUnpack t (monomial n a) = monomial (n / t) (monomial (n % t) a) := by
    intro n a
    simp only [kroneckerUnpack, lsum_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    rw [sum_monomial_index _ _ (by simp)]
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n a =>
    rw [hmono]
    simp only [kroneckerSubst, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← pow_mul, X_pow_eq_monomial, monomial_mul_monomial, mul_one, Nat.mod_add_div]

theorem kroneckerSubst_zero_example :
    kroneckerSubst 0 (C (1 + X) + C X * X : ℤ[X][X]) = 1 + 2 * X := by
  simp only [kroneckerSubst, map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self,
    RingHom.id_apply, pow_zero]
  ring

theorem kroneckerUnpack_X_pow_self {R : Type*} [CommSemiring R] {t : ℕ} (ht : 0 < t) :
    kroneckerUnpack t (X ^ t : R[X]) = X := by
  have hmono : ∀ (n : ℕ) (a : R),
      kroneckerUnpack t (monomial n a) = monomial (n / t) (monomial (n % t) a) := by
    intro n a
    simp only [kroneckerUnpack, lsum_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    rw [sum_monomial_index _ _ (by simp)]
  rw [X_pow_eq_monomial, hmono, Nat.div_self ht, Nat.mod_self,
    monomial_zero_left, C_1, monomial_one_one_eq_X]

theorem kroneckerUnpack_eq_C_iff (t : ℕ) : (∀ f : ℤ[X], kroneckerUnpack t f = C f) ↔ t = 0 := by
  constructor
  · intro hall
    by_contra ht
    have h := hall (X ^ t)
    rw [kroneckerUnpack_X_pow_self (Nat.pos_of_ne_zero ht)] at h
    have := congrArg natDegree h
    simp at this
  · rintro rfl f
    exact kroneckerUnpack_zero f

theorem kroneckerUnpack_three_X_pow_seven :
    kroneckerUnpack 3 (X ^ 7 : ℤ[X]) = C X * X ^ 2 := by
  have hmono : ∀ (n : ℕ) (a : ℤ),
      kroneckerUnpack 3 (monomial n a) = monomial (n / 3) (monomial (n % 3) a) := by
    intro n a
    simp only [kroneckerUnpack, lsum_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    rw [sum_monomial_index _ _ (by simp)]
  rw [X_pow_eq_monomial, hmono, ← C_mul_X_pow_eq_monomial]
  norm_num [monomial_one_one_eq_X]

theorem dft_pow_dft {R : Type*} [CommRing R] (n : ℕ) {ω : R} (hω : IsPrimitiveTwoPowRoot ω n)
    (a : Fin (2 ^ n) → R) : dft n (ω ^ (2 ^ n - 1)) (dft n ω a) = (2 : R) ^ n • a := by
  have h1 : ω ^ 2 ^ n = 1 := by
    cases n with
    | zero => have h : ω = 1 := hω; simp [h]
    | succ n =>
      have h : ω ^ 2 ^ n = -1 := hω
      rw [pow_succ, pow_mul, h]; norm_num
  have geom : ∀ e : ℕ, ¬ 2 ^ n ∣ e → ∑ j ∈ Finset.range (2 ^ n), (ω ^ e) ^ j = 0 := by
    intro e he
    cases n with
    | zero => exact absurd (by simp) he
    | succ n =>
      have hω' : ω ^ 2 ^ n = -1 := hω
      have he0 : e ≠ 0 := by rintro rfl; exact he (dvd_zero _)
      obtain ⟨s, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd he0
      have hs : s ≤ n := by
        by_contra hs
        exact he (Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) u)
      set ζ := ω ^ (2 ^ s * u)
      set d := 2 ^ (n - s)
      have hζd : ζ ^ d = -1 := by
        rw [← pow_mul, show 2 ^ s * u * d = 2 ^ n * u by
          rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' hs], pow_mul, hω', hu.neg_one_pow]
      have hblock : ∑ j ∈ Finset.range (2 * d), ζ ^ j = 0 := by
        rw [two_mul, Finset.sum_range_add]
        simp only [pow_add, hζd, ← Finset.mul_sum]
        ring
      have hall : ∀ r, ∑ j ∈ Finset.range (2 * d * r), ζ ^ j = 0 := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [mul_add, mul_one, Finset.sum_range_add, ih, zero_add]
          simp only [pow_add, ← Finset.mul_sum, hblock, mul_zero]
      have h2n : 2 ^ (n + 1) = 2 * d * 2 ^ s := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hs, pow_succ, mul_comm]
      rw [h2n]
      exact hall _
  funext k
  rw [Pi.smul_apply, smul_eq_mul, dft_apply]
  simp only [dft_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ i : Fin (2 ^ n), ∑ j : Fin (2 ^ n), a i * ω ^ ((i : ℕ) * j) *
      (ω ^ (2 ^ n - 1)) ^ ((j : ℕ) * k) =
        a i * ∑ j ∈ Finset.range (2 ^ n), (ω ^ ((i : ℕ) + (2 ^ n - 1) * k)) ^ j := by
    intro i
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
      (fun j => a i * (ω ^ ((i : ℕ) + (2 ^ n - 1) * k)) ^ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_mul, ← pow_mul, ← pow_add]
    congr 2
    ring
  simp only [hterm]
  rw [Finset.sum_eq_single k]
  · have e : (k : ℕ) + (2 ^ n - 1) * k = 2 ^ n * k := by
      have := Nat.one_le_two_pow (n := n)
      rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ (by omega))]
    rw [e, pow_mul, h1]
    simp [mul_comm]
  · intro i _ hik
    rw [geom, mul_zero]
    rintro ⟨c, hc⟩
    apply hik
    have hi := i.2
    have hk := k.2
    have e : (i : ℕ) + (2 ^ n - 1) * k + k = 2 ^ n * (k : ℕ) + i := by
      rw [Nat.sub_mul, one_mul]
      have : (k : ℕ) ≤ 2 ^ n * k := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    rw [hc] at e
    have hm := congrArg (· % 2 ^ n) e
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk] at hm
    exact Fin.ext hm.symm
  · simp

theorem dft_one_one_kills :
    dft 1 (1 : ℤ) (fun i => if (i : ℕ) = 0 then 1 else -1) = 0 := by
  funext j
  rw [dft_apply, Finset.sum_fin_eq_sum_range]
  simp [Finset.sum_range_succ]

theorem fft_eq_dft {R : Type*} [CommRing R] (n : ℕ) {ω : R} (hω : IsPrimitiveTwoPowRoot ω n)
    (a : Fin (2 ^ n) → R) : fft n ω a = dft n ω a := by
  induction n generalizing ω with
  | zero => exact fft_zero_eq_dft ω a
  | succ n ih =>
    have hω' : ω ^ 2 ^ n = -1 := hω
    have hω2 : IsPrimitiveTwoPowRoot (ω ^ 2) n := by
      cases n with
      | zero =>
        show ω ^ 2 = 1
        have h : ω = -1 := by simpa using hω'
        rw [h]; norm_num
      | succ m => show (ω ^ 2) ^ 2 ^ m = -1; rw [← pow_mul, ← pow_succ']; exact hω'
    have key : ∀ f : Fin (2 ^ (n + 1)) → R, ∑ i, f i = ∑ i : Fin (2 ^ n),
        (f ⟨2 * i, by have := i.2; rw [Nat.pow_succ]; omega⟩ +
          f ⟨2 * i + 1, by have := i.2; rw [Nat.pow_succ]; omega⟩) := by
      intro f
      let e : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) :=
        finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)
      rw [← e.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_two]
      congr 1
      · congr 1; ext; simp [e]
      · congr 1; ext; simp [e]; omega
    funext ⟨k, hk⟩
    rw [dft_apply, key]
    simp only [fft]
    rw [ih hω2, ih hω2]
    simp only [dft_apply]
    split_ifs with h
    · rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 ^ n := ⟨k - 2 ^ n, by omega⟩
      have p1 : ∀ i : ℕ, ω ^ (2 * i * (k' + 2 ^ n)) = (ω ^ 2) ^ (i * k') := fun i => by
        rw [show 2 * i * (k' + 2 ^ n) = 2 * (i * k') + 2 ^ n * (2 * i) by ring, pow_add,
          pow_mul ω 2, pow_mul ω (2 ^ n), hω', Even.neg_one_pow ⟨i, by ring⟩, mul_one]
      have p2 : ∀ i : ℕ, ω ^ ((2 * i + 1) * (k' + 2 ^ n)) = -((ω ^ 2) ^ (i * k') * ω ^ k') :=
        fun i => by
          rw [show (2 * i + 1) * (k' + 2 ^ n) = 2 * (i * k') + k' + 2 ^ n * (2 * i + 1) by ring,
            pow_add, pow_add, pow_mul ω 2, pow_mul ω (2 ^ n), hω', Odd.neg_one_pow ⟨i, rfl⟩]
          ring
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Nat.add_sub_cancel, p1, p2]
      ring

theorem fft_one_eq_dft_neg_one {R : Type*} [CommRing R] (ω : R) (a : Fin (2 ^ 1) → R) :
    fft 1 ω a = dft 1 (-1) a := by
  rw [← fft_eq_dft 1 (by show (-1 : R) ^ 2 ^ 0 = -1; simp)]
  funext ⟨k, hk⟩
  have hk2 : k < 2 := by simpa using hk
  interval_cases k <;> simp [fft]

theorem fft_one_one_ne_dft :
    fft 1 (1 : ℤ) (fun _ => 1) ⟨1, by norm_num⟩ = 0 ∧
      dft 1 (1 : ℤ) (fun _ => 1) ⟨1, by norm_num⟩ = 2 := by
  constructor
  · simp [fft]
  · rw [dft_apply]
    simp only [one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num

theorem fftMul_eq_mul {R : Type*} [CommRing R] [Invertible (2 : R)] {n : ℕ} {ω : R}
    (hω : IsPrimitiveTwoPowRoot ω n) {ℓ : ℕ} (hℓ : 2 * ℓ ≤ 2 ^ n) {g h : R[X]}
    (hg : g.len ≤ ℓ) (hh : h.len ≤ ℓ) : fftMul n ω ℓ g h = g * h := by
  have hg' : g.natDegree < ℓ := by unfold len at hg; omega
  have hh' : h.natDegree < ℓ := by unfold len at hh; omega
  have hG : (g * h).natDegree < 2 * ℓ - 1 := by
    have := natDegree_mul_le (p := g) (q := h); omega
  have back : ∀ G : R[X], G.natDegree < 2 ^ n →
      ofCoeffVector (2 ^ n) (fun i => G.coeff i) = G := by
    intro G hG
    rw [ofCoeffVector_apply, Fin.sum_univ_eq_sum_range (fun i => monomial i (G.coeff i))]
    exact (as_sum_range' G _ hG).symm
  have ev : ∀ (G : R[X]) (x : R), G.natDegree < 2 ^ n →
      ∀ j : Fin (2 ^ n), dft n x (fun i => G.coeff i) j = G.eval (x ^ (j : ℕ)) := by
    intro G x hG j
    simp only [dft, LinearMap.pi_apply, LinearMap.comp_apply, leval_apply, back G hG]
  have hinv : IsPrimitiveTwoPowRoot (ω ^ (2 ^ n - 1)) n := by
    cases n with
    | zero => have h1 : ω = 1 := hω; show ω ^ (2 ^ 0 - 1) = 1; simp [h1]
    | succ m =>
      have h1 : ω ^ 2 ^ m = -1 := hω
      show (ω ^ (2 ^ (m + 1) - 1)) ^ 2 ^ m = -1
      rw [← pow_mul, mul_comm, pow_mul, h1]
      have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      exact Odd.neg_one_pow ⟨2 ^ m - 1, by rw [pow_succ]; omega⟩
  have ha : (fun i : Fin (2 ^ n) => if (i : ℕ) < ℓ then g.coeff i else 0) =
      fun i : Fin (2 ^ n) => g.coeff i := by
    funext i
    split_ifs with hi
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hb : (fun i : Fin (2 ^ n) => if (i : ℕ) < ℓ then h.coeff i else 0) =
      fun i : Fin (2 ^ n) => h.coeff i := by
    funext i
    split_ifs with hi
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hprod : fft n ω (fun i => g.coeff i) * fft n ω (fun i => h.coeff i) =
      dft n ω (fun i => (g * h).coeff i) := by
    rw [fft_eq_dft n hω, fft_eq_dft n hω]
    funext j
    rw [Pi.mul_apply, ev g ω (by omega), ev h ω (by omega), ev (g * h) ω (by omega), eval_mul]
  have hc : (⅟(2 : R)) ^ n • fft n (ω ^ (2 ^ n - 1)) (dft n ω (fun i => (g * h).coeff i)) =
      fun i : Fin (2 ^ n) => (g * h).coeff i := by
    rw [fft_eq_dft n hinv, dft_pow_dft n hω, smul_smul, ← mul_pow, invOf_mul_self, one_pow,
      one_smul]
  simp only [fftMul]
  rw [ha, hb, hprod, hc]
  have hout : (fun i : Fin (2 ^ n) => if (i : ℕ) < 2 * ℓ - 1 then (g * h).coeff i else 0) =
      fun i : Fin (2 ^ n) => (g * h).coeff i := by
    funext i
    split_ifs with hi
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  rw [hout, back _ (by omega)]

theorem fftMul_congr {R : Type*} [CommRing R] [Invertible (2 : R)] (n : ℕ) (ω : R) (ℓ : ℕ)
    {g g' h h' : R[X]} (hg : ∀ i < ℓ, g.coeff i = g'.coeff i)
    (hh : ∀ i < ℓ, h.coeff i = h'.coeff i) : fftMul n ω ℓ g h = fftMul n ω ℓ g' h' := by
  have ea : (fun i : Fin (2 ^ n) => if (i : ℕ) < ℓ then g.coeff i else 0) =
      fun i : Fin (2 ^ n) => if (i : ℕ) < ℓ then g'.coeff i else 0 := by
    funext i
    split_ifs with hi
    · exact hg _ hi
    · rfl
  have eb : (fun i : Fin (2 ^ n) => if (i : ℕ) < ℓ then h.coeff i else 0) =
      fun i : Fin (2 ^ n) => if (i : ℕ) < ℓ then h'.coeff i else 0 := by
    funext i
    split_ifs with hi
    · exact hh _ hi
    · rfl
  simp only [fftMul]
  rw [ea, eb]

theorem fftMul_two_I_cuts : fftMul 2 Complex.I 1 (1 + X : ℂ[X]) 1 = 1 := by
  rw [fftMul_congr 2 _ 1 (g' := 1) (h' := 1) (fun i hi => by interval_cases i; simp)
    (fun _ _ => rfl)]
  rw [fftMul_eq_mul isPrimitiveTwoPowRoot_I (by norm_num) (by simp [len]) (by simp [len]),
    one_mul]

theorem fftMul_one_neg_one_wraps : fftMul 1 (-1 : ℚ) 2 X X = 1 := by
  ext i
  simp only [fftMul, ofCoeffVector_apply, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_fin_eq_sum_range]
  rcases i with _ | _ | i
  · simp [Finset.sum_range_succ, fft, coeff_X]
    norm_num
  · simp [Finset.sum_range_succ, fft, coeff_X, coeff_one]
  · simp [Finset.sum_range_succ, coeff_one]

theorem fftMul_len_zero {R : Type*} [CommRing R] [Invertible (2 : R)] (n : ℕ) (ω : R)
    (g h : R[X]) : fftMul n ω 0 g h = 0 := by
  simp [fftMul, ofCoeffVector_apply]

theorem manufacturedRootMul_go_eq_mul {R : Type*} [CommRing R] [Invertible (2 : R)]
    (k m n : ℕ) (g h : R[X]) (hk : 0 < k) (hm : 2 * m ≤ 2 ^ (n + 1))
    (hkn : 2 * k - 1 ≤ 2 ^ n) (hg : g.natDegree < k * m) (hh : h.natDegree < k * m) :
    manufacturedRootMul.go k m (n + 1) g h = g * h := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  have hq : (X ^ 2 ^ n + C 1 : R[X]).Monic := monic_X_pow_add_C 1 (by positivity)
  let _ : Invertible (2 : AdjoinRoot (X ^ 2 ^ n + C 1 : R[X])) :=
    (Invertible.map (AdjoinRoot.of _) 2).copy 2 (map_ofNat _ 2).symm
  show kroneckerSubst k ((fftMul (n + 1) (AdjoinRoot.root (X ^ 2 ^ n + C 1 : R[X])) m
      ((kroneckerUnpack k g).map (AdjoinRoot.mk (X ^ 2 ^ n + C 1)))
      ((kroneckerUnpack k h).map (AdjoinRoot.mk (X ^ 2 ^ n + C 1)))).sum
        fun i e => monomial i (AdjoinRoot.modByMonicHom hq e)) = g * h
  have hsum : ∀ f : R[X], kroneckerUnpack k f =
      ∑ j ∈ f.support, monomial (j / k) (monomial (j % k) (f.coeff j)) := by
    intro f
    conv_lhs => rw [f.as_sum_support]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [kroneckerUnpack, lsum_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    rw [sum_monomial_index _ _ (by simp)]
  have hblk : ∀ (f : R[X]) (i : ℕ), ((kroneckerUnpack k f).coeff i).natDegree ≤ k - 1 := by
    intro f i
    rw [hsum, finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    rw [coeff_monomial]
    split_ifs
    · exact (natDegree_monomial_le _).trans (by have := Nat.mod_lt j hk; omega)
    · simp
  have hcnt : ∀ f : R[X], f.natDegree < k * m →
      ((kroneckerUnpack k f).map (AdjoinRoot.mk (X ^ 2 ^ n + C 1))).len ≤ m := by
    intro f hf
    have hd : (kroneckerUnpack k f).natDegree ≤ m - 1 := by
      rw [hsum]
      refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      refine (natDegree_monomial_le _).trans ?_
      have hj' : j < k * m := lt_of_le_of_lt (le_natDegree_of_mem_supp j hj) hf
      have : j / k < m := (Nat.div_lt_iff_lt_mul hk).2 (by rw [mul_comm]; exact hj')
      omega
    have := natDegree_map_le (f := AdjoinRoot.mk (X ^ 2 ^ n + C 1 : R[X]))
      (p := kroneckerUnpack k f)
    have : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at hf
      · exact h0
    unfold len
    omega
  rw [fftMul_eq_mul (isPrimitiveTwoPowRoot_adjoinRoot n) hm (hcnt g hg) (hcnt h hh),
    ← Polynomial.map_mul]
  have hprod : ∀ j, ((kroneckerUnpack k g * kroneckerUnpack k h).coeff j).natDegree < 2 ^ n := by
    intro j
    rw [coeff_mul]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun x _ =>
      (natDegree_mul_le).trans (Nat.add_le_add (hblk g x.1) (hblk h x.2))) ?_
    omega
  have hlift : ((kroneckerUnpack k g * kroneckerUnpack k h).map
      (AdjoinRoot.mk (X ^ 2 ^ n + C 1))).sum
        (fun i e => monomial i (AdjoinRoot.modByMonicHom hq e)) =
      kroneckerUnpack k g * kroneckerUnpack k h := by
    ext j : 1
    rw [Polynomial.sum_def, finsetSum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    have e : ∀ c : R[X], c.natDegree < 2 ^ n →
        AdjoinRoot.modByMonicHom hq (AdjoinRoot.mk _ c) = c := by
      intro c hc
      rw [AdjoinRoot.modByMonicHom_mk, modByMonic_eq_self_iff hq]
      exact degree_lt_degree (by rw [natDegree_X_pow_add_C]; exact hc)
    split_ifs with hj
    · rw [coeff_map, e _ (hprod j)]
    · rw [mem_support_iff, not_not, coeff_map] at hj
      rw [← e _ (hprod j), hj, map_zero]
  rw [hlift, map_mul, kroneckerSubst_kroneckerUnpack, kroneckerSubst_kroneckerUnpack]

theorem manufacturedRootMul_eq_mul {R : Type*} [CommRing R] [Invertible (2 : R)] {ℓ : ℕ}
    {g h : R[X]} (hg : g.len ≤ ℓ) (hh : h.len ≤ ℓ) : manufacturedRootMul ℓ g h = g * h := by
  have hg' : g.natDegree < ℓ := by unfold len at hg; omega
  have hh' : h.natDegree < ℓ := by unfold len at hh; omega
  have hℓ : 1 ≤ ℓ := by omega
  simp only [manufacturedRootMul]
  generalize hkdef : max 1 (Nat.sqrt (ℓ / 2)) = k
  generalize hmdef : (ℓ + k - 1) / k = m
  have hk : 0 < k := by rw [← hkdef]; exact lt_of_lt_of_le one_pos (le_max_left _ _)
  have hkm : ℓ ≤ k * m := by
    have h1 := Nat.div_add_mod (ℓ + k - 1) k
    have h2 := Nat.mod_lt (ℓ + k - 1) hk
    rw [hmdef] at h1
    omega
  have h2k : 2 * k - 1 ≤ m := by
    rcases le_or_gt 1 (Nat.sqrt (ℓ / 2)) with hs | hs
    · have hks : k = Nat.sqrt (ℓ / 2) := by rw [← hkdef]; exact max_eq_right hs
      have hsq := Nat.sqrt_le (ℓ / 2)
      have hdiv := Nat.mul_div_le ℓ 2
      rw [← hks] at hsq
      have : k * (2 * k) ≤ k * m := by
        calc k * (2 * k) = 2 * (k * k) := by ring
          _ ≤ 2 * (ℓ / 2) := Nat.mul_le_mul_left 2 hsq
          _ ≤ ℓ := hdiv
          _ ≤ k * m := hkm
      have := Nat.le_of_mul_le_mul_left this hk
      omega
    · have hk1 : k = 1 := by rw [← hkdef]; exact max_eq_left (by omega)
      subst hk1
      omega
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hkm; omega
    · exact h0
  have hpos : 0 < Nat.clog 2 (2 * m) := Nat.clog_pos (by norm_num) (by omega)
  have hle : 2 * m ≤ 2 ^ Nat.clog 2 (2 * m) := Nat.le_pow_clog (by norm_num) _
  obtain ⟨n, hn⟩ : ∃ n, Nat.clog 2 (2 * m) = n + 1 := ⟨Nat.clog 2 (2 * m) - 1, by omega⟩
  rw [hn] at hle ⊢
  refine manufacturedRootMul_go_eq_mul k m n g h hk hle ?_ (by omega) (by omega)
  rw [pow_succ] at hle
  omega

theorem manufacturedRootMul_len_zero {R : Type*} [CommRing R] [Invertible (2 : R)]
    (g h : R[X]) : manufacturedRootMul 0 g h = 0 := by
  have hp : manufacturedRootMul 0 g h = manufacturedRootMul.go 1 0 0 g h := by
    show manufacturedRootMul.go _ _ _ _ _ = _
    congr
  let _ : Invertible (2 : AdjoinRoot (X ^ 2 ^ (0 - 1) + C 1 : R[X])) :=
    (Invertible.map (AdjoinRoot.of _) 2).copy 2 (map_ofNat _ 2).symm
  rw [hp]
  simp only [manufacturedRootMul.go]
  rw [fftMul_len_zero]
  simp

theorem manufacturedRootMul_one_X_X : manufacturedRootMul 1 (X : ℚ[X]) X = 0 := by
  have hp : manufacturedRootMul 1 (X : ℚ[X]) X = manufacturedRootMul.go 1 1 1 X X := by
    show manufacturedRootMul.go _ _ _ _ _ = _
    congr
  have hX : kroneckerUnpack 1 (X : ℚ[X]) = X := by
    simpa using kroneckerUnpack_X_pow_self (R := ℚ) (t := 1) one_pos
  let _ : Invertible (2 : AdjoinRoot (X ^ 2 ^ (1 - 1) + C 1 : ℚ[X])) :=
    (Invertible.map (AdjoinRoot.of _) 2).copy 2 (map_ofNat _ 2).symm
  rw [hp]
  simp only [manufacturedRootMul.go]
  rw [fftMul_congr _ _ 1 (g' := 0) (h' := 0) (fun i hi => by interval_cases i; simp [hX])
    (fun i hi => by interval_cases i; simp [hX])]
  rw [fftMul_eq_mul (isPrimitiveTwoPowRoot_adjoinRoot 0) (by norm_num) (by simp [len])
    (by simp [len]), mul_zero]
  simp

end Polynomial

end
