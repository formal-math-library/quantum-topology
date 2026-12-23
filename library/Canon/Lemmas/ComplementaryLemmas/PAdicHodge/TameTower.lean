import Canon.NumberTheory.LocalField.RamificationFiltration
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-!
# An infinite tamely ramified extension

The field `ℚ_2(2^(1/3), 2^(1/9), …)` is infinite over `ℚ_2` (`not_finiteDimensional`), and the upper
ramification groups `G ^ v`, `v > 0`, of its Galois closure act trivially on it
(`upperRamificationGroup_le`).
-/

noncomputable section

open Ideal IntermediateField MeasureTheory Polynomial

namespace ComplementaryLemmas.TameTower

/-! ### Upper ramification groups and the first ramification group -/

section Herbrand

variable {B : Type*} [CommRing B] (G : Type*) [Group G] [MulSemiringAction G B] (P : Ideal B)

theorem antitone_ramificationGroup : Antitone (ramificationGroup G P) := fun i j h _ hσ b =>
  Ideal.pow_le_pow_right (by omega : (i + 1).toNat ≤ (j + 1).toNat) (hσ b)

theorem antitone_card [Finite G] :
    Antitone fun t : ℝ => (Nat.card (lowerRamificationGroup G P t) : ℝ) /
      Nat.card (ramificationGroup G P 0) := fun s t h => by
  have h1 : lowerRamificationGroup G P t ≤ lowerRamificationGroup G P s :=
    antitone_ramificationGroup G P (Int.ceil_mono h)
  have h2 := Nat.card_mono (Set.toFinite _) h1
  dsimp only
  gcongr
  exact_mod_cast h2

/-- For `v > 0` the group `G ^ v` lies in the first ramification group `G_1`. -/
theorem upperRamificationGroup_le_one [Finite G] {v : ℝ} (hv : 0 < v) :
    Ideal.upperRamificationGroup G P v ≤ ramificationGroup G P 1 := by
  have hc : (0 : ℝ) < Nat.card (ramificationGroup G P 0) := by exact_mod_cast Nat.card_pos
  have h1 (u : ℝ) (hu : 0 ≤ u) : herbrandFun G P u ≤ u := by
    have := intervalIntegral.integral_mono_on hu
      ((antitone_card G P).intervalIntegrable (μ := volume))
      (intervalIntegrable_const (c := (1 : ℝ))) (fun t ht => by
        have h := antitone_card G P ht.1
        simp only [lowerRamificationGroup, Int.ceil_zero] at h
        rwa [div_self hc.ne'] at h)
    simpa [herbrandFun] using this
  have h2 (u : ℝ) (hu : u ≤ 0) : herbrandFun G P u ≤ 0 := by
    unfold herbrandFun
    rw [intervalIntegral.integral_symm, neg_nonpos]
    exact intervalIntegral.integral_nonneg hu fun t _ => by positivity
  have h3 (u : ℝ) (hu : 0 ≤ u) : u / Nat.card (ramificationGroup G P 0) ≤ herbrandFun G P u := by
    have := intervalIntegral.integral_mono_on hu
      (intervalIntegrable_const (c := (1 : ℝ) / Nat.card (ramificationGroup G P 0)))
      ((antitone_card G P).intervalIntegrable (μ := volume)) (fun t ht => by
        have : (1 : ℝ) ≤ Nat.card (lowerRamificationGroup G P t) := by exact_mod_cast Nat.card_pos
        gcongr)
    simpa [herbrandFun, div_eq_mul_inv] using this
  have h4 : v ≤ herbrandInv G P v := by
    refine le_csInf ⟨v * Nat.card (ramificationGroup G P 0), ?_, ?_⟩ fun u hu => ?_
    · have := mul_pos hv hc
      linarith
    · have := h3 _ (mul_pos hv hc).le
      rwa [mul_div_cancel_right₀ _ hc.ne'] at this
    · rcases le_total u 0 with h | h
      · have := h2 u h
        have := hu.2
        linarith
      · exact hu.2.trans (h1 u h)
  exact antitone_ramificationGroup G P (Int.one_le_ceil_iff.2 (hv.trans_le h4))

end Herbrand

/-! ### Tame characters -/

section Tame

variable {B : Type*} [CommRing B]

/-- A ring map that is trivial modulo `Q²` is trivial on all quotients `Qᵏ / Qᵏ⁺¹`. -/
theorem sub_mem_pow_succ (Q : Ideal B) (f : B →+* B) (h : ∀ b, f b - b ∈ Q ^ 2) (k : ℕ) :
    ∀ b ∈ Q ^ k, f b - b ∈ Q ^ (k + 1) := by
  induction k with
  | zero => exact fun b _ => Ideal.pow_le_pow_right (by norm_num) (h b)
  | succ k ih =>
    intro b hb
    rw [pow_succ] at hb
    refine Submodule.mul_induction_on hb (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · have h1 : f x ∈ Q ^ k := by
        have := add_mem (Ideal.pow_le_pow_right (Nat.le_succ k) (ih x hx)) hx
        rwa [sub_add_cancel] at this
      have e1 : f x * (f y - y) ∈ Q ^ (k + 1 + 1) := by
        rw [add_assoc, pow_add]
        exact Ideal.mul_mem_mul h1 (h y)
      have e2 : (f x - x) * y ∈ Q ^ (k + 1 + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih x hx) hy
      convert add_mem e1 e2 using 1
      rw [map_mul]
      ring
    · rw [map_add]
      convert add_mem hx hy using 1
      ring

/-- Over the residue characteristic `2`, a ring map that is trivial modulo `Q²` and multiplies some
`c ≠ 0` by a cube root of unity `z` has `z = 1`. -/
theorem eq_one_of_apply_eq_mul [IsDomain B] [IsNoetherianRing B] (Q : Ideal B) [hQ : Q.IsMaximal]
    (h2 : (2 : B) ∈ Q) (f : B →+* B) (h : ∀ b, f b - b ∈ Q ^ 2) (c z : B) (hc : c ≠ 0)
    (hz : z ^ 3 = 1) (hf : f c = z * c) : z = 1 := by
  obtain ⟨k, hk, hk'⟩ : ∃ k, c ∈ Q ^ k ∧ c ∉ Q ^ (k + 1) := by
    by_contra! hcon
    have : c ∈ ⨅ k, Q ^ k := by
      rw [Ideal.mem_iInf]
      intro k
      induction k with
      | zero => simp
      | succ k ih => exact hcon k ih
    rw [Ideal.iInf_pow_eq_bot_of_isDomain Q hQ.ne_top] at this
    exact hc this
  have h3 := sub_mem_pow_succ Q f h k c hk
  have h4 : z - 1 ∈ Q := by
    by_contra hz1
    obtain ⟨y, q, hq, hyq⟩ := hQ.exists_inv hz1
    have hcop : IsCoprime (Ideal.span {z - 1}) (Q ^ (k + 1)) := by
      refine IsCoprime.pow_right ?_
      rw [Ideal.isCoprime_iff_exists]
      exact ⟨y * (z - 1), Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _), q, hq, hyq⟩
    obtain ⟨r, hr, s, hs, hrs⟩ := Ideal.isCoprime_iff_exists.1 hcop
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 hr
    apply hk'
    have : c = r * (f c - c) + s * c := by
      rw [hf]
      linear_combination (-c) * hrs
    rw [this]
    exact add_mem (Ideal.mul_mem_left _ _ h3) (Ideal.mul_mem_right _ _ hs)
  by_contra hz1
  have h5 : z ^ 2 + z + 1 = 0 := by
    have : (z - 1) * (z ^ 2 + z + 1) = 0 := by linear_combination hz
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hz1)
  refine hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one)
  have : (1 : B) = -((z + 2) * (z - 1)) - 2 := by linear_combination h5
  rw [this]
  exact sub_mem (neg_mem (Ideal.mul_mem_left _ _ h4)) h2

end Tame

/-! ### The tower -/

section Tower

variable {L : Type*} [Field L] {a : ℕ → L} (h0 : a 0 = 2) (ha : ∀ n, a (n + 1) ^ 3 = a n)

include h0 ha in
theorem pow_three_pow (n : ℕ) : a n ^ 3 ^ n = 2 := by
  induction n with
  | zero => rw [pow_zero, pow_one, h0]
  | succ n ih => rw [pow_succ', pow_mul, ha, ih]

variable [Algebra ℚ_[2] L] [Normal ℚ_[2] L] [Algebra ℤ_[2] L] [IsScalarTower ℤ_[2] ℚ_[2] L]

include h0 ha in
/-- For `v > 0` the elements of `G ^ v` fix the roots `2 ^ (1 / 3ⁿ)`. -/
theorem apply_eq (σ : Gal(L/ℚ_[2])) {v : ℝ} (hv : 0 < v)
    (hσ : σ ∈ InfiniteGalois.upperRamificationGroup ℤ_[2] ℚ_[2] L v) (n : ℕ) : σ (a n) = a n := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[2] L).injective
  have h2 : (2 : L) ≠ 0 := two_ne_zero
  have hne (n : ℕ) : a n ≠ 0 := fun h => h2 (by
    rw [← pow_three_pow h0 ha n, h, zero_pow (by positivity)])
  induction n with
  | zero => rw [h0, map_ofNat]
  | succ n ih =>
    have hint : IsIntegral ℚ_[2] (a (n + 1)) := Normal.isIntegral ‹_› _
    have hfd : FiniteDimensional ℚ_[2] ℚ_[2]⟮a (n + 1)⟯ := adjoin.finiteDimensional hint
    let M : IntermediateField ℚ_[2] L := normalClosure ℚ_[2] ℚ_[2]⟮a (n + 1)⟯ L
    have hfM : FiniteDimensional ℚ_[2] M := normalClosure.is_finiteDimensional ℚ_[2] _ L
    have hnM : Normal ℚ_[2] M := normalClosure.normal ℚ_[2] _ L
    have hgM : IsGalois ℚ_[2] M := {}
    have haM : a (n + 1) ∈ M :=
      ℚ_[2]⟮a (n + 1)⟯.le_normalClosure (mem_adjoin_simple_self _ _)
    unfold InfiniteGalois.upperRamificationGroup at hσ
    simp only [Subgroup.mem_iInf] at hσ
    have h1 := upperRamificationGroup_le_one _ _ hv (Subgroup.mem_comap.1 (hσ M hgM hfM))
    let τ : Gal(M/ℚ_[2]) := AlgEquiv.restrictNormalHom M σ
    have hτ (y : M) : ((τ y : M) : L) = σ y := AlgEquiv.restrictNormal_commutes σ M y
    let B := integralClosure ℤ_[2] M
    have hB : IsNoetherianRing B := IsIntegralClosure.isNoetherianRing ℤ_[2] ℚ_[2] M B
    obtain ⟨Q, hQ, hQ'⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B)
      (IsLocalRing.maximalIdeal ℤ_[2]) (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _))
    have hPQ : ((IsLocalRing.maximalIdeal ℤ_[2]).map (algebraMap ℤ_[2] B)).radical ≤ Q :=
      hQ.isPrime.radical_le_iff.2 (Ideal.map_le_iff_le_comap.2 hQ'.ge)
    have h2Q : (2 : B) ∈ Q := by
      have : (2 : ℤ_[2]) ∈ Q.comap (algebraMap ℤ_[2] B) := by
        rw [hQ', PadicInt.maximalIdeal_eq_span_p]
        exact Ideal.mem_span_singleton_self _
      rwa [Ideal.mem_comap, map_ofNat] at this
    let c0 : M := ⟨a (n + 1), haM⟩
    have hc0 : c0 ≠ 0 := fun h => hne (n + 1) (congrArg Subtype.val h)
    have hcp : c0 ^ 3 ^ (n + 1) = 2 := Subtype.ext (pow_three_pow h0 ha _)
    have hτc : τ c0 ^ 3 = c0 ^ 3 := Subtype.ext (by
      change ((τ c0 : M) : L) ^ 3 = a (n + 1) ^ 3
      rw [hτ, ← map_pow]
      change σ (a (n + 1) ^ 3) = _
      rw [ha, ih])
    have hz0 : (τ c0 / c0) ^ 3 = 1 := by rw [div_pow, hτc, div_self (pow_ne_zero _ hc0)]
    let c : B := ⟨c0, IsIntegral.of_pow (n := 3 ^ (n + 1)) (by positivity) (by
      rw [hcp, ← map_ofNat (algebraMap ℤ_[2] M) 2]
      exact isIntegral_algebraMap)⟩
    let z : B := ⟨τ c0 / c0, IsIntegral.of_pow (n := 3) (by norm_num) (by
      rw [hz0]
      exact isIntegral_one)⟩
    have hz : z = 1 := eq_one_of_apply_eq_mul Q h2Q (MulSemiringAction.toRingHom Gal(M/ℚ_[2]) B τ)
      (fun b => Ideal.pow_right_mono hPQ 2 (h1 b)) c z (fun h => hc0 (congrArg Subtype.val h))
      (Subtype.ext hz0) (Subtype.ext (div_mul_cancel₀ _ hc0).symm)
    have hz : τ c0 / c0 = 1 := congrArg Subtype.val hz
    have hz := congrArg Subtype.val ((div_eq_one_iff_eq hc0).1 hz)
    rwa [hτ] at hz

end Tower

/-- The algebraic closure of `ℚ_2`. -/
abbrev Closure : Type := AlgebraicClosure ℚ_[2]

/-- A compatible system of roots `2 ^ (1 / 3ⁿ)`. -/
def root : ℕ → Closure
  | 0 => 2
  | n + 1 => (IsAlgClosed.exists_pow_nat_eq (root n) (n := 3) (by norm_num)).choose

theorem root_zero : root 0 = 2 := rfl

theorem root_succ_pow (n : ℕ) : root (n + 1) ^ 3 = root n :=
  (IsAlgClosed.exists_pow_nat_eq (root n) (n := 3) (by norm_num)).choose_spec

/-- The field `ℚ_2(2 ^ (1/3), 2 ^ (1/9), …)`. -/
def rootField : IntermediateField ℚ_[2] Closure :=
  adjoin ℚ_[2] (Set.range root)

theorem pow_three_ne (b : ℚ_[2]) : b ^ 3 ≠ 2 := by
  intro h
  have h1 := congrArg Padic.valuation h
  have h2 : Padic.valuation (2 : ℚ_[2]) = 1 := by exact_mod_cast Padic.valuation_p (p := 2)
  rw [Padic.valuation_pow, h2] at h1
  omega

/-- The tower is infinite. -/
theorem not_finiteDimensional : ¬FiniteDimensional ℚ_[2] rootField := by
  intro h
  have hr (n : ℕ) : Module.finrank ℚ_[2] ℚ_[2]⟮root n⟯ = 3 ^ n := by
    have hi : Irreducible (X ^ 3 ^ n - C (2 : ℚ_[2])) :=
      X_pow_sub_C_irreducible_of_prime_pow Nat.prime_three (by norm_num) n pow_three_ne
    have hm : (X ^ 3 ^ n - C (2 : ℚ_[2])).Monic := monic_X_pow_sub_C _ (by positivity)
    have h1 : minpoly ℚ_[2] (root n) = X ^ 3 ^ n - C (2 : ℚ_[2]) :=
      (minpoly.eq_of_irreducible_of_monic hi (by
        simp [pow_three_pow root_zero root_succ_pow, map_ofNat (algebraMap ℚ_[2] Closure) 2])
          hm).symm
    rw [adjoin.finrank (Algebra.IsIntegral.isIntegral _), h1, natDegree_X_pow_sub_C]
  have h2 (n : ℕ) : 3 ^ n ≤ Module.finrank ℚ_[2] rootField := hr n ▸
    finrank_le_of_le_right (adjoin_simple_le_iff.2 (subset_adjoin _ _ ⟨n, rfl⟩))
  exact absurd (h2 (Module.finrank ℚ_[2] rootField)) (not_le.2 (Nat.lt_pow_self (by norm_num)))

/-- The upper ramification group `G ^ 1` of the Galois closure fixes the tower. -/
theorem upperRamificationGroup_le :
    InfiniteGalois.upperRamificationGroup ℤ_[2] ℚ_[2] (normalClosure ℚ_[2] rootField Closure) 1 ≤
      (restrict rootField.le_normalClosure).fixingSubgroup := by
  intro σ hσ
  let M := normalClosure ℚ_[2] rootField Closure
  have hM (n : ℕ) : root n ∈ M := rootField.le_normalClosure (subset_adjoin _ _ ⟨n, rfl⟩)
  have h (n : ℕ) : σ ⟨root n, hM n⟩ = ⟨root n, hM n⟩ :=
    apply_eq (a := fun n => (⟨root n, hM n⟩ : M)) rfl (fun n => Subtype.ext (root_succ_pow n)) σ
      one_pos hσ n
  rw [IntermediateField.mem_fixingSubgroup_iff]
  rintro ⟨x, hxM⟩ hx
  replace hx : x ∈ rootField := (mem_restrict _ _).1 hx
  induction hx using adjoin_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    exact h n
  | algebraMap x => exact σ.commutes x
  | add x y hx hy ihx ihy =>
    have := congrArg₂ (· + ·) (ihx (rootField.le_normalClosure hx))
      (ihy (rootField.le_normalClosure hy))
    rwa [← map_add] at this
  | inv x hx ih =>
    have := congrArg (·⁻¹) (ih (rootField.le_normalClosure hx))
    rwa [← map_inv₀] at this
  | mul x y hx hy ihx ihy =>
    have := congrArg₂ (· * ·) (ihx (rootField.le_normalClosure hx))
      (ihy (rootField.le_normalClosure hy))
    rwa [← map_mul] at this

end ComplementaryLemmas.TameTower
