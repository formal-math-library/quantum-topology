/-
The sign of period `2P` carried by the eight residues of a Brieskorn sphere and the radial limits
of its Eichler integral.
-/
import Canon.Lemmas.EichlerIntegral.BrieskornStar
import Canon.Lemmas.EichlerIntegral.PeriodicModular
import Canon.Lemmas.QuantumModular.Automorphy
import Mathlib.Algebra.BigOperators.Fin

/-!
# The sign of a Brieskorn sphere

For `P = p₀ p₁ p₂` the sum over `ε ∈ {±1}³` of `-ε₀ ε₁ ε₂` on the class of
`P (1 + ∑ εᵢ / pᵢ)` modulo `2P` is `brieskornChi`; in the hyperbolic case the eight classes
differ, and the radial limits of its Eichler integral form a quantum modular form.

## Main results

* `EichlerIntegral.sum_signs_eq_brieskornChi`: the two forms of the sign agree.
* `EichlerIntegral.sum_signs_eq_of_modEq`: its value on each of the eight classes.
* `EichlerIntegral.exists_brieskornEichler_limit`: the radial limits and their modularity.
-/

noncomputable section

open Complex Filter Topology Finset MatrixGroups
open scoped Real

namespace EichlerIntegral

variable {p : Fin 3 → ℕ}

/-- The hypothesis `∑ 1/pᵢ < 1` without denominators. -/
theorem hyperbolic_of_sum_lt_one (hp : ∀ i, 0 < p i) (hlt : ∑ i, (1 : ℚ) / p i < 1) :
    p 1 * p 2 + p 0 * p 2 + p 0 * p 1 < p 0 * p 1 * p 2 := by
  have h0 : (0 : ℚ) < p 0 := Nat.cast_pos.2 (hp 0)
  have h1 : (0 : ℚ) < p 1 := Nat.cast_pos.2 (hp 1)
  have h2 : (0 : ℚ) < p 2 := Nat.cast_pos.2 (hp 2)
  rw [Fin.sum_univ_three] at hlt
  field_simp at hlt
  exact_mod_cast (show (p 1 : ℚ) * p 2 + p 0 * p 2 + p 0 * p 1 < p 0 * p 1 * p 2 by linarith)

/-- The sum over the signs `ε ∈ {±1}³` on the classes of `P + ε₀ p₁p₂ + ε₁ p₀p₂ + ε₂ p₀p₁` is
`brieskornChi`. -/
theorem sum_signs_eq_brieskornChi (p : Fin 3 → ℕ) (n : ℤ) :
    (∑ e : Fin 3 → ℤˣ,
      if n ≡ ((p 0 * p 1 * p 2 : ℕ) : ℤ) + e 0 * (p 1 * p 2 : ℕ) + e 1 * (p 0 * p 2 : ℕ) +
          e 2 * (p 0 * p 1 : ℕ) [ZMOD 2 * (p 0 * p 1 * p 2 : ℕ)]
        then -((e 0 * e 1 * e 2 : ℤˣ) : ℂ) else 0) = brieskornChi (p 0) (p 1) (p 2) n := by
  unfold brieskornChi
  refine Finset.sum_bij (fun e _ => (-(e 0 : ℤ), -(e 1 : ℤ), -(e 2 : ℤ))) (fun e _ => ?_)
    (fun e _ e' _ h => ?_) (fun t ht => ?_) (fun e _ => ?_)
  · simp only [starSigns, mem_product, mem_insert, mem_singleton]
    have h : ∀ i, -(e i : ℤ) = 1 ∨ -(e i : ℤ) = -1 := fun i => by
      rcases Int.units_eq_one_or (e i) with he | he <;> simp [he]
    exact ⟨h 0, h 1, h 2⟩
  · simp only [Prod.mk.injEq, neg_inj, Units.val_inj] at h
    funext i
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  · obtain ⟨x, y, z⟩ := t
    simp only [starSigns, mem_product, mem_insert, mem_singleton] at ht
    obtain ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ := ht <;>
      first
        | exact ⟨![-1, -1, -1], mem_univ _, by decide⟩
        | exact ⟨![-1, -1, 1], mem_univ _, by decide⟩
        | exact ⟨![-1, 1, -1], mem_univ _, by decide⟩
        | exact ⟨![-1, 1, 1], mem_univ _, by decide⟩
        | exact ⟨![1, -1, -1], mem_univ _, by decide⟩
        | exact ⟨![1, -1, 1], mem_univ _, by decide⟩
        | exact ⟨![1, 1, -1], mem_univ _, by decide⟩
        | exact ⟨![1, 1, 1], mem_univ _, by decide⟩
  · refine if_congr ?_ (by push_cast; ring) rfl
    rw [Int.modEq_comm, Int.modEq_iff_dvd, starResidue]
    refine iff_of_eq (congrArg _ ?_)
    push_cast
    ring

/-- In the hyperbolic case the eight classes differ: the sign has on each the value of its
term. -/
theorem sum_signs_eq_of_modEq (hp : ∀ i, 2 ≤ p i)
    (hcop : Pairwise fun i j => Nat.Coprime (p i) (p j)) (hlt : ∑ i, (1 : ℚ) / p i < 1)
    (e : Fin 3 → ℤˣ) (n : ℤ)
    (hn : n ≡ ((p 0 * p 1 * p 2 : ℕ) : ℤ) + e 0 * (p 1 * p 2 : ℕ) + e 1 * (p 0 * p 2 : ℕ) +
      e 2 * (p 0 * p 1 : ℕ) [ZMOD 2 * (p 0 * p 1 * p 2 : ℕ)]) :
    (∑ e' : Fin 3 → ℤˣ,
      if n ≡ ((p 0 * p 1 * p 2 : ℕ) : ℤ) + e' 0 * (p 1 * p 2 : ℕ) + e' 1 * (p 0 * p 2 : ℕ) +
          e' 2 * (p 0 * p 1 : ℕ) [ZMOD 2 * (p 0 * p 1 * p 2 : ℕ)]
        then -((e' 0 * e' 1 * e' 2 : ℤˣ) : ℂ) else 0) = -((e 0 * e 1 * e 2 : ℤˣ) : ℂ) := by
  rw [Finset.sum_eq_single e, if_pos hn]
  · refine fun e' _ hne => if_neg fun hn' => hne ?_
    have hyp := hyperbolic_of_sum_lt_one (fun i => zero_lt_two.trans_le (hp i)) hlt
    have hd := Int.modEq_iff_dvd.1 (hn.symm.trans hn')
    have hmem : ∀ g : Fin 3 → ℤˣ,
        0 < ((p 0 * p 1 * p 2 : ℕ) : ℤ) + g 0 * (p 1 * p 2 : ℕ) + g 1 * (p 0 * p 2 : ℕ) +
            g 2 * (p 0 * p 1 : ℕ) ∧
          ((p 0 * p 1 * p 2 : ℕ) : ℤ) + g 0 * (p 1 * p 2 : ℕ) + g 1 * (p 0 * p 2 : ℕ) +
            g 2 * (p 0 * p 1 : ℕ) < 2 * (p 0 * p 1 * p 2 : ℕ) := fun g => by
      rcases Int.units_eq_one_or (g 0) with h0 | h0 <;>
        rcases Int.units_eq_one_or (g 1) with h1 | h1 <;>
          rcases Int.units_eq_one_or (g 2) with h2 | h2 <;>
            simp only [h0, h1, h2, Units.val_one, Units.val_neg] <;> constructor <;> omega
    obtain ⟨hl, hu⟩ := hmem e
    obtain ⟨hl', hu'⟩ := hmem e'
    have heq := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by linarith, by linarith⟩)
    have key : ∀ i j k : Fin 3, i ≠ j → i ≠ k → ∀ x y z : ℤ, (x = 0 ∨ x = 2 ∨ x = -2) →
        x * ((p j : ℤ) * p k) + p i * (y * p k + z * p j) = 0 → p i ≠ 2 → x = 0 := by
      intro i j k hij hik x y z hx h h2
      have hdvd : (p i : ℤ) ∣ x * ((p j : ℤ) * p k) :=
        ⟨-(y * p k + z * p j), by linear_combination h⟩
      have hc : IsCoprime (p i : ℤ) ((p j : ℤ) * p k) :=
        (Nat.isCoprime_iff_coprime.2 (hcop hij)).mul_right (Nat.isCoprime_iff_coprime.2 (hcop hik))
      have h3 := hc.dvd_of_dvd_mul_right hdvd
      by_contra hx0
      have h4 : (p i : ℤ) ∣ 2 := by rcases hx with rfl | rfl | rfl <;> simp_all
      have h5 := Int.le_of_dvd two_pos h4
      have := hp i
      omega
    have hx : ∀ i, ((e' i : ℤ) - e i = 0 ∨ (e' i : ℤ) - e i = 2 ∨ (e' i : ℤ) - e i = -2) :=
      fun i => by
        rcases Int.units_eq_one_or (e i) with h | h <;>
          rcases Int.units_eq_one_or (e' i) with h' | h' <;> simp [h, h']
    have hsum : ((e' 0 : ℤ) - e 0) * ((p 1 : ℤ) * p 2) + ((e' 1 : ℤ) - e 1) * ((p 0 : ℤ) * p 2) +
        ((e' 2 : ℤ) - e 2) * ((p 0 : ℤ) * p 1) = 0 := by
      push_cast at heq
      linear_combination heq
    have k0 := key 0 1 2 (by decide) (by decide) _ ((e' 1 : ℤ) - e 1) ((e' 2 : ℤ) - e 2) (hx 0)
      (by linear_combination hsum)
    have k1 := key 1 0 2 (by decide) (by decide) _ ((e' 0 : ℤ) - e 0) ((e' 2 : ℤ) - e 2) (hx 1)
      (by linear_combination hsum)
    have k2 := key 2 0 1 (by decide) (by decide) _ ((e' 0 : ℤ) - e 0) ((e' 1 : ℤ) - e 1) (hx 2)
      (by linear_combination hsum)
    have hone : ∀ i j, i ≠ j → ¬ (p i = 2 ∧ p j = 2) := fun i j hij h => by
      simpa [h.1, h.2] using hcop hij
    have hpos : ∀ i, (p i : ℤ) ≠ 0 := fun i => by have := hp i; omega
    have hall : ∀ i, (e' i : ℤ) - e i = 0 := by
      intro i
      fin_cases i
      · by_cases h : p 0 = 2
        · have h1 := k1 fun h' => hone 0 1 (by decide) ⟨h, h'⟩
          have h2 := k2 fun h' => hone 0 2 (by decide) ⟨h, h'⟩
          rw [h1, h2, zero_mul, zero_mul, add_zero, add_zero, mul_eq_zero] at hsum
          exact hsum.resolve_right (mul_ne_zero (hpos 1) (hpos 2))
        · exact k0 h
      · by_cases h : p 1 = 2
        · have h1 := k0 fun h' => hone 0 1 (by decide) ⟨h', h⟩
          have h2 := k2 fun h' => hone 1 2 (by decide) ⟨h, h'⟩
          rw [h1, h2, zero_mul, zero_mul, zero_add, add_zero, mul_eq_zero] at hsum
          exact hsum.resolve_right (mul_ne_zero (hpos 0) (hpos 2))
        · exact k1 h
      · by_cases h : p 2 = 2
        · have h1 := k0 fun h' => hone 0 2 (by decide) ⟨h', h⟩
          have h2 := k1 fun h' => hone 1 2 (by decide) ⟨h', h⟩
          rw [h1, h2, zero_mul, zero_mul, zero_add, zero_add, mul_eq_zero] at hsum
          exact hsum.resolve_right (mul_ne_zero (hpos 0) (hpos 1))
        · exact k2 h
    exact funext fun i => Units.ext (sub_eq_zero.1 (hall i))
  · simp

/-- The radial limits of the Eichler integral of the sign exist at every rational number, are
those of `EichlerIntegral.tendsto_brieskornEichler`, and form a quantum modular form of weight
`1/2`, the sign not being zero. -/
theorem exists_brieskornEichler_limit (a b c : ℕ) [NeZero (2 * (a * b * c))]
    (hne : ∃ n, brieskornChi a b c n ≠ 0) :
    ∃ f : ℚ → ℂ,
      (∀ x : ℚ, Tendsto (fun t : ℝ => ∑' n : ℕ, brieskornChi a b c (n + 1) *
        cexp (2 * π * I * ((x : ℂ) + t * I) * ((n : ℂ) + 1) ^ 2 / (4 * (a * b * c : ℕ))))
        (𝓝[>] 0) (𝓝 (f x))) ∧
      (∀ N : ℕ, 0 < N → f (1 / N) = -(∑ n ∈ range (2 * (a * b * c) * N),
        (n : ℂ) * (brieskornChi a b c n *
          cexp (π * I * (n : ℂ) ^ 2 / (2 * (a * b * c) * N : ℕ)))) /
            (2 * (a * b * c) * N : ℕ)) ∧
      ∃ (Γ : Subgroup SL(2, ℤ)) (v : Γ → Circle),
        QuantumModular.IsQuantumModularForm (1 / 2) Γ v f := by
  have hM : Even (2 * (a * b * c)) := even_two_mul _
  have hper := brieskornChi_periodic a b c
  have hodd := brieskornChi_neg a b c
  have h0 : brieskornChi a b c 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    linear_combination h / 2
  choose f hf using exists_tendsto_eichler_odd hM hper hodd
  refine ⟨f, fun x => (hf x).congr fun t => ?_, fun N hN => ?_, ?_⟩
  · refine ((add_left_injective 1).tsum_eq (f := fun n : ℕ => brieskornChi a b c n *
      cexp (π * I * (n : ℂ) ^ 2 * ((x : ℂ) + t * I) / (2 * (a * b * c) : ℕ))) ?_).symm.trans
        (tsum_congr fun n => ?_)
    · intro n hn
      refine ⟨n - 1, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 fun h => hn ?_)⟩
      subst h
      simp [h0]
    · push_cast
      congr 2
      ring
  · have hpos : 0 < a * b * c := Nat.pos_of_ne_zero fun h =>
      NeZero.ne (2 * (a * b * c)) (by rw [h, mul_zero])
    refine tendsto_nhds_unique (hf (1 / N)) ((tendsto_brieskornEichler ?_ ?_ ?_ hN).congr
      fun t => by push_cast; simp)
    · exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hpos)
    · exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hpos)
    · exact Nat.pos_of_mul_pos_left hpos
  · obtain ⟨ε, hε, hmod, hlaw⟩ := exists_quantum_modular_odd hM hper hodd hf
    obtain ⟨Γ, v, hv, -⟩ :=
      QuantumModular.exists_isQuantumModularForm (k := 1) (K := 2 * (2 * (a * b * c))) hε
        (fun γ hγ => by simpa using hmod γ hγ)
        fun A hA B hB x hxB hxAB => by simpa using hlaw hne A hA B hB x hxB hxAB
    exact ⟨Γ, v, by simpa using hv⟩

end EichlerIntegral
