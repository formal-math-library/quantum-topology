/-
The modular category of U(N) at level k: orbits of the simple current.
-/
import Canon.Lemmas.ChernSimons.UnitaryCategory.Current
import Canon.Lemmas.ChernSimons.UnitaryCategory.Orbits
import Canon.Lemmas.ChernSimons.UnitaryCategory.Weights

/-!
# Condensing the simple current

The weights of `U(N)` with their twists, dimensions and S-matrix come from a modular category, the
product of `SU(N)` at level `k` with the charges of `U(1)`.  A power of the simple current that is a
boson is condensed; one representative of each orbit has its sum in an interval.

* `ChernSimons.exists_isModular_current`
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Real

universe u

namespace ChernSimons

variable {N k : ℕ}

/-- **Condensing the simple current.**  Let `E` be a modular category whose simple objects are the
weights of `U(N)` up to translation by `2 (k + N)`.  Let `ε n = 2 N`, with `ε (k + 1)` even.  Then
there is a modular category whose simple objects are the strictly increasing tuples of width less
than `k + N` that differ from `ρ` by multiples of `1 / ε`, all of the same class modulo `1`, and
whose sum lies between `0` and `ε (k + N)`; twists, dimensions and S-matrix are those of the
weights. -/
theorem exists_isModular_current (hN : 0 < N) {E : LinearRibbonCat.{u, 0} ℂ}
    (hE : IsModular ℂ E.twist) (cls : SpecialUnitaryLabel N k → ℤ → SimpleClass E.Obj)
    (hsurj : ∀ c, ∃ lam j, cls lam j = c)
    (hinj : ∀ lam j lam' j', cls lam j = cls lam' j' ↔
      lam = lam' ∧ ((4 * N * (k + N) : ℕ) : ℤ) ∣ j' - j)
    (hθ : ∀ lam j, twistScalar ℂ E.twist (cls lam j).out = unitaryTwist N k (unitaryPoint lam j))
    (hd : ∀ lam j, ribbonScalarDim ℂ E.twist (cls lam j).out =
      hopfDet k (unitaryPoint lam j) (weylVector N) / hopfDet k (weylVector N) (weylVector N))
    (hS : ∀ lam j lam' j', sMatrix ℂ E.twist (cls lam j) (cls lam' j') =
      hopfDet k (unitaryPoint lam j) (unitaryPoint lam' j') /
        hopfDet k (weylVector N) (weylVector N))
    (ε n : ℕ) (hε : ε * n = 2 * N) (hk : Even (ε * (k + 1))) (T : Set (Fin N → ℝ))
    (hT : ∀ a, a ∈ T ↔ StrictMono a ∧ (∀ i i', a i' - a i < ((k + N : ℕ) : ℝ)) ∧
      (∀ i, ∃ m : ℤ, a i = a ⟨0, hN⟩ + m) ∧
      (∃ m : ℤ, ε * (a ⟨0, hN⟩ - weylVector N ⟨0, hN⟩) = m) ∧ 0 ≤ ∑ i, a i ∧
      ∑ i, a i < ε * ((k + N : ℕ) : ℝ)) :
    ∃ (D : LinearRibbonCat.{u, 0} ℂ) (e : SimpleClass D.Obj ≃ T),
      IsModularTensorCategory ℂ D.twist ∧
      (∀ c, twistScalar ℂ D.twist c.out = unitaryTwist N k (e c).1) ∧
      (∀ c, ribbonScalarDim ℂ D.twist c.out =
        hopfDet k (e c).1 (weylVector N) / hopfDet k (weylVector N) (weylVector N)) ∧
      ∀ c d, sMatrix ℂ D.twist c d =
        hopfDet k (e c).1 (e d).1 / hopfDet k (weylVector N) (weylVector N) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hε0 : 0 < ε := Nat.pos_of_ne_zero fun h => by
    rw [h] at hε
    omega
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    rw [h] at hε
    omega
  have hF : IsFusion ℂ E.Obj := hE.1.1
  set l : ℤ := ((k + N : ℕ) : ℤ) with hl
  have hl0 : 0 < l := by omega
  have hdet : hopfDet k (weylVector N) (weylVector N) ≠ 0 := fun h => by
    have h1 := hd 0 0
    rw [h, div_zero] at h1
    exact ribbonScalarDim_ne_zero ℂ E.twist _ h1
  choose L J hLJ using hsurj
  -- the current on classes
  let σ : SimpleClass E.Obj → SimpleClass E.Obj := fun c =>
    cls (SpecialUnitaryLabel.next^[ε] (L c)) (J c + 2 * l * ε)
  have hσ (lam : SpecialUnitaryLabel N k) (j : ℤ) :
      σ (cls lam j) = cls (SpecialUnitaryLabel.next^[ε] lam) (j + 2 * l * ε) := by
    obtain ⟨h1, h2⟩ := (hinj _ _ _ _).1 (hLJ (cls lam j))
    refine (hinj _ _ _ _).2 ⟨by rw [h1], ?_⟩
    rw [add_sub_add_right_eq_sub]
    exact h2
  have hσi (lam : SpecialUnitaryLabel N k) (j : ℤ) (i : ℕ) :
      σ^[i] (cls lam j) = cls (SpecialUnitaryLabel.next^[ε * i] lam) (j + 2 * l * (ε * i : ℕ)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, hσ, ← Function.iterate_add_apply, Nat.mul_succ,
        add_comm ε]
      congr 1
      push_cast
      ring
  have hSi (lam : SpecialUnitaryLabel N k) (j : ℤ) (mu : SpecialUnitaryLabel N k) (m : ℤ) (i : ℕ) :
      sMatrix ℂ E.twist (cls lam j) (cls (SpecialUnitaryLabel.next^[i] mu) (m + 2 * l * i)) =
        currentPhase lam j ^ i * sMatrix ℂ E.twist (cls lam j) (cls mu m) := by
    rw [hS, hS, hopfDet_unitaryPoint_next hN, mul_div_assoc]
  have hS0 (lam : SpecialUnitaryLabel N k) (j : ℤ) :
      sMatrix ℂ E.twist (cls lam j) (cls 0 0) = ribbonScalarDim ℂ E.twist (cls lam j).out := by
    rw [hS, hd, unitaryPoint_zero]
  have hSb (lam : SpecialUnitaryLabel N k) (j : ℤ) :
      sMatrix ℂ E.twist (cls lam j) (σ (cls 0 0)) =
        currentPhase lam j ^ ε * ribbonScalarDim ℂ E.twist (cls lam j).out := by
    rw [hσ, hSi, hS0]
  have hfix (c : SimpleClass E.Obj) : σ^[n] c = c := by
    obtain ⟨lam, j, rfl⟩ : ∃ lam j, cls lam j = c := ⟨L c, J c, hLJ c⟩
    refine eq_of_sMatrix_eq hE fun z => ?_
    rw [← hLJ z, hσi, hε, hSi, currentPhase_pow hN, one_mul]
  have hfac : ((4 * N * (k + N) : ℕ) : ℤ) = 2 * l * ε * n := by
    have h : (ε : ℤ) * n = 2 * N := by exact_mod_cast hε
    rw [mul_assoc (2 * l), h, hl]
    push_cast
    ring
  have hlε : 0 < 2 * l * ε := by positivity
  obtain ⟨D, Φ, hD, hΦ, hiff, hDθ, hDd, hDS⟩ := exists_isModular_orbits hE (σ (cls 0 0)) σ n hn
    (fun a z => by
      rw [← hLJ a, ← hLJ z, hSb, hσ, hSi]
      ring)
    (hfix _)
    (by
      rw [hσ, hθ, unitaryTwist_unitaryPoint_next hN, currentPhase_zero, mul_one, ← pow_mul,
        mul_comm (k + 1), hk.neg_one_pow, one_mul, unitaryPoint_zero]
      simp [unitaryTwist])
    (by
      rw [hσ, hd, hopfDet_comm, ← unitaryPoint_zero (k := k), hopfDet_unitaryPoint_next hN,
        currentPhase_zero, one_pow, one_mul, unitaryPoint_zero, div_self hdet])
    (fun a i h0 hi h => by
      rw [← hLJ a, hσi, eq_comm, hinj, hfac] at h
      obtain ⟨m, hm⟩ := h.2
      have h1 : 2 * l * ε * (i : ℤ) = 2 * l * ε * (n * m) := by
        push_cast at hm
        linarith
      have h2 := mul_left_cancel₀ hlε.ne' h1
      have h3 : (n : ℤ) ∣ i := ⟨m, h2⟩
      exact absurd (Nat.le_of_dvd h0 (Int.natCast_dvd_natCast.1 h3)) (not_le.2 hi))
  have hphase (lam : SpecialUnitaryLabel N k) (j : ℤ) :
      sMatrix ℂ E.twist (cls lam j) (σ (cls 0 0)) = ribbonScalarDim ℂ E.twist (cls lam j).out ↔
        currentPhase lam j ^ ε = 1 := by
    rw [hSb, mul_eq_right₀ (ribbonScalarDim_ne_zero ℂ E.twist _)]
  have hphase' (lam : SpecialUnitaryLabel N k) (j : ℤ) : currentPhase lam j ^ ε = 1 ↔
      ∃ m : ℤ, ε * (unitaryPoint lam j ⟨0, hN⟩ - weylVector N ⟨0, hN⟩) = m := by
    rw [currentPhase_eq hN, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine exists_congr fun m => ?_
    rw [← mul_assoc, mul_comm (ε : ℂ), mul_assoc, mul_comm (m : ℂ),
      mul_right_inj' Complex.two_pi_I_ne_zero]
    exact_mod_cast Iff.rfl
  have hpt (a : T) : ∃ lam j, unitaryPoint (k := k) lam j = a.1 := by
    obtain ⟨h1, h2, h3, ⟨m, hm⟩, -, -⟩ := (hT a.1).1 a.2
    choose f hf using h3
    have h4 : ∑ i, a.1 i = ((n * m - N * (N - 1) + 2 * ∑ i, f i : ℤ) : ℝ) / 2 := by
      have h5 : (ε : ℝ) * n = 2 * N := by exact_mod_cast hε
      have h6 : 2 * N * (a.1 ⟨0, hN⟩ - weylVector N ⟨0, hN⟩) = n * m := by
        rw [← hm, ← h5]
        ring
      rw [Finset.sum_congr rfl fun i _ => hf i, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold weylVector at h6
      push_cast at h6 ⊢
      linarith
    obtain ⟨lam, hlam⟩ := exists_unitaryPoint_eq hN h1 h2 (fun i => ⟨f i, hf i⟩) h4
    exact ⟨lam, _, hlam⟩
  choose LT JT hLT using hpt
  let Ψ : T → SimpleClass D.Obj := fun a => Φ ⟨cls (LT a) (JT a), (hphase _ _).2 <|
    (hphase' _ _).2 <| by
      rw [hLT]
      exact ((hT a.1).1 a.2).2.2.2.1⟩
  have hJ (a : T) : 0 ≤ JT a ∧ JT a < 2 * l * ε := by
    obtain ⟨-, -, -, -, h1, h2⟩ := (hT a.1).1 a.2
    rw [← hLT a, sum_unitaryPoint hN] at h1 h2
    have h3 : (0 : ℝ) ≤ JT a := by linarith
    have h4 : (JT a : ℝ) < ((2 * l * ε : ℤ) : ℝ) := by
      rw [hl]
      push_cast at h2 ⊢
      linarith
    exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
  have hΨ : Function.Bijective Ψ := by
    refine ⟨fun a a' h => ?_, fun d => ?_⟩
    · obtain ⟨i, hi, h⟩ := (hiff _ _).1 h
      rw [hσi, hinj, hfac] at h
      obtain ⟨h1, t, ht⟩ := h
      have h2 : JT a' - JT a = 2 * l * ε * (n * t + i) := by
        push_cast at ht
        linarith
      have h3 : JT a = JT a' := by
        rw [← Int.emod_eq_of_lt (hJ a).1 (hJ a).2, ← Int.emod_eq_of_lt (hJ a').1 (hJ a').2]
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd ⟨-(n * t + i), by
          linarith⟩)
      rw [h3, sub_self, eq_comm, mul_eq_zero, or_iff_right hlε.ne'] at h2
      have h4 : (n : ℤ) ∣ i := ⟨-t, by linarith⟩
      rw [Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 h4) hi] at h1
      exact Subtype.ext ((hLT a).symm.trans ((congrArg₂ unitaryPoint h1 h3).trans (hLT a')))
    · obtain ⟨⟨c, hc⟩, rfl⟩ := hΦ d
      obtain ⟨lam, j, rfl⟩ : ∃ lam j, cls lam j = c := ⟨L c, J c, hLJ c⟩
      have hn0 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      let i : ℕ := ((-(j / (2 * l * ε))) % n).toNat
      have hi : (i : ℤ) = (-(j / (2 * l * ε))) % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn0)
      have hin : i < n := by
        have := Int.emod_lt_of_pos (-(j / (2 * l * ε))) (Nat.cast_pos.2 hn)
        omega
      let mu := SpecialUnitaryLabel.next^[ε * i] lam
      let m := j % (2 * l * ε)
      have hmu : cls mu (j + 2 * l * (ε * i : ℕ)) = cls mu m := by
        rw [hinj, hfac]
        refine ⟨rfl, (-(j / (2 * l * ε))) / n, ?_⟩
        have h1 := Int.emod_add_mul_ediv j (2 * l * ε)
        have h2 := Int.emod_add_mul_ediv (-(j / (2 * l * ε))) n
        rw [← hi] at h2
        push_cast
        linear_combination h1 - 2 * l * ε * h2
      have hm : currentPhase mu m ^ ε = 1 := by
        rw [← hphase, ← hmu, hphase, currentPhase_next_iterate hN, ← hphase, hc]
      have hsum := sum_unitaryPoint hN mu m
      have hm0 : 0 ≤ m := Int.emod_nonneg _ hlε.ne'
      have hm1 : m < 2 * l * ε := Int.emod_lt_of_pos _ hlε
      let a : T := ⟨unitaryPoint mu m, (hT _).2 ⟨strictMono_unitaryPoint mu m,
        unitaryPoint_sub_lt mu m,
        fun i => ⟨_, unitaryPoint_sub hN mu m i⟩, (hphase' _ _).1 hm, by
          rw [hsum]
          have : (0 : ℝ) ≤ m := by exact_mod_cast hm0
          linarith, by
          rw [hsum]
          have : (m : ℝ) < ((2 * l * ε : ℤ) : ℝ) := by exact_mod_cast hm1
          rw [hl] at this
          push_cast at this ⊢
          linarith⟩⟩
      have ha := unitaryPoint_injective hN (hLT a)
      refine ⟨a, ((hiff _ _).2 ⟨i, hin, ?_⟩).symm⟩
      change σ^[i] (cls lam j) = cls (LT a) (JT a)
      rw [hσi, ha.1, ha.2]
      exact hmu
  refine ⟨D, (Equiv.ofBijective Ψ hΨ).symm, hD, fun c => ?_, fun c => ?_, fun c d => ?_⟩
  · obtain ⟨a, rfl⟩ := hΨ.2 c
    rw [Equiv.ofBijective_symm_apply_apply, hDθ, hθ, hLT]
  · obtain ⟨a, rfl⟩ := hΨ.2 c
    rw [Equiv.ofBijective_symm_apply_apply, hDd, hd, hLT]
  · obtain ⟨a, rfl⟩ := hΨ.2 c
    obtain ⟨b, rfl⟩ := hΨ.2 d
    rw [Equiv.ofBijective_symm_apply_apply, Equiv.ofBijective_symm_apply_apply, hDS, hS, hLT, hLT]

end ChernSimons
