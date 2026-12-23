/-
A pointwise bound of a form of top degree from its values on vectors adapted to scales.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Forms bounded on vectors adapted to scales

Let `ℓ` be a finite separating family of linear functionals on a vector space, `z` a point and
`ρ` weights in `(0, 1]` with `|ℓ a z| ≤ ρ a` below one, each value below one being attained. A
vector is tame at `z` if, for some threshold `σ`, it multiplies the functionals of weight at
most `σ` as a scaling of `z` does and is bounded by the weights on the others, the scaling being
no faster than the weights above the threshold allow.

If an alternating form of top degree is bounded on tame vectors, its value on a fixed basis is
at most a constant times `∏ ρ (B i) ^ (ε - 1)` for some independent selection `B` of the
functionals, with a fixed `ε > 0`.  The gain `ε` comes from one scaling vector, taken at the
largest gap between consecutive weights.  This replaces compactifications of configuration
spaces in proofs of convergence.

* `BVBFV.IsScaleTame`: the tame vectors.
* `BVBFV.exists_scaleBound`: the bound.
-/

open Module Function

noncomputable section

namespace BVBFV

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {A : Type*}

/-- The vector `v` is tame at `z` for the functionals `ℓ` with weights `ρ`, with constant `C`. -/
def IsScaleTame (ℓ : A → V →ₗ[ℝ] ℝ) (ρ : A → ℝ) (z : V) (C : ℝ) (v : V) : Prop :=
  ∃ σ lam : ℝ, σ < 1 ∧ 0 ≤ lam ∧ lam * σ ≤ C ∧ (∀ a, ρ a ≤ σ → ℓ a v = lam * ℓ a z) ∧
    ∀ a, σ < ρ a → |ℓ a v| ≤ C * ρ a ∧ lam * σ ≤ C * ρ a

/-- Among finitely many positive weights, either all weights below one are close to a greater
one, or there is a gap at least as large as the root of the smallest. -/
theorem exists_scale_gap [Fintype A] (ρ : A → ℝ) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (a₀ : A)
    (ha₀ : ρ a₀ ≤ q ^ Fintype.card A) :
    ∃ a, ρ a < 1 ∧ ρ a / q ≤ 1 ∧ ∀ b, ρ a < ρ b → ρ a / q ≤ ρ b := by
  classical
  by_contra! h
  have key : ∀ j a, (Finset.univ.filter fun b => ρ a < ρ b).card = j → q ^ (j + 1) < ρ a := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro a ha
      by_cases hlt : ρ a < 1
      · by_cases hone : ρ a / q ≤ 1
        · obtain ⟨b, hab, hb⟩ := h a hlt hone
          have hss : (Finset.univ.filter fun c => ρ b < ρ c) ⊂
              Finset.univ.filter fun c => ρ a < ρ c := by
            refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨b, by simp [hab], by simp⟩
            intro c hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
            exact hab.trans hc
          have hcard := Finset.card_lt_card hss
          rw [ha] at hcard
          have hb' := ih _ hcard b rfl
          rw [lt_div_iff₀ hq0] at hb
          calc q ^ (j + 1) ≤ q ^ ((Finset.univ.filter fun c => ρ b < ρ c).card + 1) * q := by
                rw [← pow_succ]
                exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
            _ < ρ b * q := mul_lt_mul_of_pos_right hb' hq0
            _ < ρ a := hb
        · rw [not_le, lt_div_iff₀ hq0, one_mul] at hone
          exact lt_of_le_of_lt (pow_le_of_le_one hq0.le hq1.le (by omega)) hone
      · exact lt_of_lt_of_le (pow_lt_one₀ hq0.le hq1 (by omega)) (not_lt.1 hlt)
  have hlt := key _ a₀ rfl
  have hcard : (Finset.univ.filter fun b => ρ a₀ < ρ b).card < Fintype.card A :=
    Finset.card_lt_card (s := Finset.univ.filter fun b => ρ a₀ < ρ b) (t := Finset.univ)
      (Finset.filter_ssubset.2 ⟨a₀, Finset.mem_univ _, lt_irrefl _⟩)
  exact absurd (lt_of_lt_of_le hlt ha₀)
    (not_lt.2 (pow_le_pow_of_le_one hq0.le hq1.le hcard))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A separating family contains as many independent functionals as the dimension. -/
theorem exists_injective_pi [Fintype A] (ℓ : A → V →ₗ[ℝ] ℝ) (e : Basis ι ℝ V)
    (hsep : ∀ v, (∀ a, ℓ a v = 0) → v = 0) :
    ∃ B : ι → A, Injective (LinearMap.pi fun i => ℓ (B i)) := by
  classical
  have := e.finiteDimensional_of_finite
  have hinj : Injective (LinearMap.pi ℓ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun v hv => hsep v fun a => congrFun hv a
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range ℓ) := by
    intro φ _
    obtain ⟨ψ, rfl⟩ := LinearMap.dualMap_surjective_of_injective hinj φ
    have hψ : (LinearMap.pi ℓ).dualMap ψ = ∑ a, ψ (Pi.single a 1) • ℓ a := by
      ext v
      rw [LinearMap.dualMap_apply, LinearMap.sum_apply]
      conv_lhs => rw [pi_eq_sum_univ (LinearMap.pi ℓ v)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, LinearMap.smul_apply, LinearMap.pi_apply, smul_eq_mul, smul_eq_mul,
        mul_comm]
      congr 1
      congr 1
      funext b
      simp [Pi.single_apply, eq_comm]
    rw [hψ]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  let b := Basis.ofSpan hspan
  have : Fintype ((linearIndepOn_empty ℝ (id : Module.Dual ℝ V → _)).extend
      (Set.empty_subset (Set.range ℓ))) := FiniteDimensional.fintypeBasisIndex b
  let eqv := e.dualBasis.indexEquiv b
  have hmem : ∀ i, b (eqv i) ∈ Set.range ℓ := fun i => Basis.ofSpan_subset hspan ⟨_, rfl⟩
  choose B hB using hmem
  refine ⟨B, ?_⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  refine (Module.forall_dual_apply_eq_zero_iff ℝ v).1 fun φ => ?_
  rw [← (b.reindex eqv.symm).sum_repr φ, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [LinearMap.smul_apply, Basis.reindex_apply, Equiv.symm_symm, ← hB i]
  have h0 : ℓ (B i) v = 0 := congrFun hv i
  rw [h0, smul_zero]

/-- A form of top degree which is bounded on tame vectors is bounded on a fixed basis by the
product of the weights of an independent selection of functionals to a power above minus one. -/
theorem exists_scaleBound [Fintype A] (ℓ : A → V →ₗ[ℝ] ℝ) (e : Basis ι ℝ V)
    (hsep : ∀ v, (∀ a, ℓ a v = 0) → v = 0) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ C ∧ ∀ (ρ : A → ℝ) (z : V), (∀ a, 0 < ρ a) → (∀ a, ρ a ≤ 1) →
      (∀ a, ρ a < 1 → |ℓ a z| ≤ ρ a) → (∀ a, ρ a < 1 → ∃ b, ρ b = ρ a ∧ ρ a ≤ |ℓ b z|) →
      ∀ (Ω : V [⋀^ι]→ₗ[ℝ] ℝ) (M : ℝ),
        (∀ w : ι → V, (∀ i, IsScaleTame ℓ ρ z C (w i)) → |Ω w| ≤ M) →
        ∃ B : ι → A, Injective (LinearMap.pi fun i => ℓ (B i)) ∧
          |Ω e| ≤ C * M * ∏ i, ρ (B i) ^ (ε - 1) := by
  classical
  have := e.finiteDimensional_of_finite
  let Good := {B : ι → A // Injective (LinearMap.pi fun i => ℓ (B i))}
  have : Nonempty Good :=
    let ⟨B, hB⟩ := exists_injective_pi ℓ e hsep
    ⟨⟨B, hB⟩⟩
  have hfr : finrank ℝ V = finrank ℝ (ι → ℝ) := by
    rw [finrank_eq_card_basis e, finrank_pi]
  let J : Good → V ≃ₗ[ℝ] (ι → ℝ) := fun B =>
    LinearEquiv.ofInjectiveOfFinrankEq (LinearMap.pi fun i => ℓ (B.1 i)) B.2 hfr
  let b : Good → Basis ι ℝ V := fun B => Basis.ofEquivFun (J B)
  have hJ : ∀ (B : Good) v i, J B v i = ℓ (B.1 i) v := fun B v i => rfl
  have hdual : ∀ (B : Good) i j, ℓ (B.1 j) (b B i) = if j = i then 1 else 0 := fun B i j => by
    rw [← hJ, Basis.coe_ofEquivFun]
    simp [Pi.single_apply]
  have hexp : ∀ (B : Good) v, v = ∑ i, ℓ (B.1 i) v • b B i := fun B v =>
    ((b B).sum_equivFun v).symm
  let K : ℝ := 1 + (∑ B : Good, ∑ a, ∑ i, |ℓ a (b B i)|) + ∑ B : Good, |(b B).det e|
  have hK1 : 1 ≤ K := by
    have h1 : 0 ≤ ∑ B : Good, ∑ a, ∑ i, |ℓ a (b B i)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ B : Good, |(b B).det e| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [K]; linarith
  have hKcoef : ∀ (B : Good) a, ∑ i, |ℓ a (b B i)| ≤ K := fun B a => by
    have h2 : 0 ≤ ∑ B : Good, |(b B).det e| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h3 := Finset.single_le_sum (f := fun B : Good => ∑ a, ∑ i, |ℓ a (b B i)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ B)
    have h4 := Finset.single_le_sum (f := fun a => ∑ i, |ℓ a (b B i)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    simp only [K]; linarith
  have hKdet : ∀ B : Good, |(b B).det e| ≤ K := fun B => by
    have h1 : 0 ≤ ∑ B : Good, ∑ a, ∑ i, |ℓ a (b B i)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h3 := Finset.single_le_sum (f := fun B : Good => |(b B).det e|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ B)
    simp only [K]; linarith
  let ε : ℝ := 1 / ((Fintype.card A + 1 : ℕ) * (Fintype.card ι + 1 : ℕ))
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  refine ⟨ε, K * K, by positivity, ?_, one_le_mul_of_one_le_of_one_le hK1 hK1, ?_⟩
  · refine (div_le_one (by positivity)).2 ?_
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  intro ρ z hpos hle hval hatt Ω M hΩ
  obtain ⟨B, -, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun B : Good => ∑ i, ρ (B.1 i)) Finset.univ_nonempty
  have hKK : K ≤ K * K := le_mul_of_one_le_left hK0 hK1
  -- expansions only use smaller weights
  have hbelow : ∀ a i, ℓ a (b B i) ≠ 0 → ρ (B.1 i) ≤ ρ a := by
    intro a i hne
    have hgood : Injective (LinearMap.pi fun j => ℓ (update B.1 i a j)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have hj : ∀ j, j ≠ i → ℓ (B.1 j) v = 0 := fun j hj => by
        have := congrFun hv j
        simpa [update_of_ne hj] using this
      have ha : ℓ a v = 0 := by simpa using congrFun hv i
      rw [hexp B v, map_sum, Finset.sum_eq_single i (fun j _ hji => by
        rw [hj j hji, zero_smul, map_zero]) (by simp)] at ha
      rw [map_smul, smul_eq_mul, mul_eq_zero] at ha
      rw [hexp B v]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hji : j = i
      · rw [hji, ha.resolve_right hne, zero_smul]
      · rw [hj j hji, zero_smul]
    have h := hmin ⟨update B.1 i a, hgood⟩ (Finset.mem_univ _)
    have hsum : ∑ j, ρ (update B.1 i a j) = ∑ j, ρ (B.1 j) - ρ (B.1 i) + ρ a := by
      rw [show (fun j => ρ (update B.1 i a j)) = update (fun j => ρ (B.1 j)) i (ρ a) from
        funext fun j => apply_update (fun _ => ρ) B.1 i a j,
        Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sum_eq_sum_sdiff_singleton_add
          (Finset.mem_univ i) fun j => ρ (B.1 j)]
      ring
    simp only at h
    linarith [h, hsum]
  -- the frame of independent scalings
  let w : ι → V := fun i => ρ (B.1 i) • b B i
  have hw : ∀ i, IsScaleTame ℓ ρ z (K * K) (w i) := by
    refine fun i => ⟨0, 0, zero_lt_one, le_rfl, ?_, fun a ha => absurd ha (not_le.2 (hpos a)),
      fun a _ => ⟨?_, ?_⟩⟩
    · rw [mul_zero]; positivity
    · simp only [w, map_smul, smul_eq_mul, abs_mul, abs_of_pos (hpos _)]
      by_cases h0 : ℓ a (b B i) = 0
      · rw [h0, abs_zero, mul_zero]; exact mul_nonneg (by positivity) (hpos a).le
      · have h1 := Finset.single_le_sum (f := fun i => |ℓ a (b B i)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        calc ρ (B.1 i) * |ℓ a (b B i)| ≤ ρ a * (K * K) :=
              mul_le_mul (hbelow a i h0) ((h1.trans (hKcoef B a)).trans hKK) (abs_nonneg _)
                (hpos a).le
          _ = K * K * ρ a := mul_comm _ _
    · rw [mul_zero]; exact mul_nonneg (by positivity) (hpos a).le
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΩ w hw)
  refine ⟨B.1, B.2, ?_⟩
  have hprodpos : 0 < ∏ i, ρ (B.1 i) := Finset.prod_pos fun i _ => hpos _
  have hΩw : Ω w = (∏ i, ρ (B.1 i)) * Ω (b B) := by
    rw [AlternatingMap.map_smul_univ, smul_eq_mul]
  have hexpE : Ω e = (b B).det e * Ω (b B) := by
    have h1 : Ω = (Ω (b B)) • (b B).det := Ω.eq_smul_basis_det (b B)
    conv_lhs => rw [h1]
    rw [AlternatingMap.smul_apply, smul_eq_mul, mul_comm]
  -- the gain from one scaling vector
  have hgain : |Ω w| ≤ K * M * ∏ i, ρ (B.1 i) ^ ε := by
    by_cases hex : ∀ a, ρ a = 1
    · have : ∏ i, ρ (B.1 i) ^ ε = 1 :=
        Finset.prod_eq_one fun i _ => by rw [hex, Real.one_rpow]
      rw [this, mul_one]
      exact (hΩ w hw).trans (le_mul_of_one_le_left hM hK1)
    push Not at hex
    obtain ⟨a₁, ha₁⟩ := hex
    have : Nonempty A := ⟨a₁⟩
    obtain ⟨a₀, -, ha₀⟩ := Finset.exists_min_image Finset.univ ρ Finset.univ_nonempty
    have ha₀1 : ρ a₀ < 1 :=
      lt_of_le_of_lt (ha₀ a₁ (Finset.mem_univ _)) (lt_of_le_of_ne (hle a₁) ha₁)
    have hN : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
    let q : ℝ := ρ a₀ ^ (1 / (Fintype.card A : ℝ))
    have hq0 : 0 < q := Real.rpow_pos_of_pos (hpos _) _
    have hq1 : q < 1 := Real.rpow_lt_one (hpos _).le ha₀1 (by positivity)
    have hqN : ρ a₀ ≤ q ^ Fintype.card A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos _).le, one_div,
        inv_mul_cancel₀ hN.ne', Real.rpow_one]
    have hqε : q ≤ ∏ i, ρ (B.1 i) ^ ε := by
      calc q ≤ ρ a₀ ^ (ε * Fintype.card ι) := by
            refine Real.rpow_le_rpow_of_exponent_ge (hpos _) (hle _) ?_
            have h1 : ε * Fintype.card ι ≤ 1 / ((Fintype.card A + 1 : ℕ) : ℝ) := by
              simp only [ε, Nat.cast_add, Nat.cast_one]
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [hN]
            refine h1.trans ?_
            gcongr
            linarith
        _ = ∏ _i : ι, ρ a₀ ^ ε := by
            rw [Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast,
              ← Real.rpow_mul (hpos _).le]
        _ ≤ _ := Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (hpos _).le _) fun i _ =>
            Real.rpow_le_rpow (hpos _).le (ha₀ _ (Finset.mem_univ _)) (by positivity)
    obtain ⟨a, ha1, haq, hagap⟩ := exists_scale_gap ρ q hq0 hq1 a₀ hqN
    obtain ⟨b', hb'ρ, hb'⟩ := hatt a ha1
    let S := Finset.univ.filter fun i => ρ (B.1 i) ≤ ρ a
    have hout : ∀ c, ρ c ≤ ρ a → ∀ i, i ∉ S → ℓ c (b B i) = 0 := fun c hc i hi => by
      by_contra hne
      exact hi (by simpa [S] using (hbelow c i hne).trans hc)
    have hexpz : ∀ c, ρ c ≤ ρ a → ℓ c z = ∑ i ∈ S, ℓ (B.1 i) z * ℓ c (b B i) := by
      intro c hc
      conv_lhs => rw [hexp B z]
      rw [map_sum, Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by
        rw [hout c hc i hi, mul_zero]]
      simp
    have hSne : S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := hexpz b' hb'ρ.le
      rw [hS, Finset.sum_empty] at this
      rw [this, abs_zero] at hb'
      exact absurd (hpos a) (not_lt.2 hb')
    obtain ⟨β, hβS, hβ⟩ := Finset.exists_max_image S (fun i => |ℓ (B.1 i) z|) hSne
    have hβ1 : ρ a ≤ K * |ℓ (B.1 β) z| :=
      calc ρ a ≤ |ℓ b' z| := hb'
        _ ≤ ∑ i ∈ S, |ℓ (B.1 i) z| * |ℓ b' (b B i)| := by
            rw [hexpz b' hb'ρ.le]
            exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ => abs_mul _ _)
        _ ≤ ∑ i ∈ S, |ℓ (B.1 β) z| * |ℓ b' (b B i)| :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hβ i hi) (abs_nonneg _)
        _ ≤ |ℓ (B.1 β) z| * ∑ i, |ℓ b' (b B i)| := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun _ _ _ => abs_nonneg _) (abs_nonneg _)
        _ ≤ K * |ℓ (B.1 β) z| := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hKcoef B b') (abs_nonneg _)
    let v : V := ∑ i ∈ S, (q⁻¹ * ℓ (B.1 i) z) • b B i
    have hv : IsScaleTame ℓ ρ z (K * K) v := by
      have hqa : ρ a / q = q⁻¹ * ρ a := by rw [div_eq_inv_mul]
      refine ⟨ρ a, q⁻¹, ha1, (inv_pos.2 hq0).le, ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩⟩
      · rw [← hqa]; exact haq.trans (hK1.trans hKK)
      · rw [hexpz c hc, Finset.mul_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
      · have hbound : ∀ i ∈ S, q⁻¹ * |ℓ (B.1 i) z| ≤ ρ c := fun i hi => by
          have hiS : ρ (B.1 i) ≤ ρ a := by simpa [S] using hi
          refine le_trans ?_ (hagap c hc)
          rw [hqa]
          exact mul_le_mul_of_nonneg_left
            ((hval _ (lt_of_le_of_lt hiS ha1)).trans hiS) (inv_pos.2 hq0).le
        rw [map_sum]
        calc |∑ i ∈ S, ℓ c ((q⁻¹ * ℓ (B.1 i) z) • b B i)|
            ≤ ∑ i ∈ S, ρ c * |ℓ c (b B i)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
              rw [map_smul, smul_eq_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hq0)]
              exact mul_le_mul_of_nonneg_right (hbound i hi) (abs_nonneg _)
          _ ≤ ρ c * ∑ i, |ℓ c (b B i)| := by
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ _) fun _ _ _ => abs_nonneg _) (hpos c).le
          _ ≤ K * K * ρ c := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right ((hKcoef B c).trans hKK) (hpos c).le
      · rw [← hqa]
        exact (hagap c hc).trans (le_mul_of_one_le_left (hpos c).le (hK1.trans hKK))
    have hupd : Ω (update w β v) = q⁻¹ * ℓ (B.1 β) z / ρ (B.1 β) * Ω w := by
      simp only [v]
      rw [AlternatingMap.map_update_sum, Finset.sum_eq_single β ?_ (fun h => absurd hβS h)]
      · have hb : (q⁻¹ * ℓ (B.1 β) z) • b B β =
            (q⁻¹ * ℓ (B.1 β) z / ρ (B.1 β)) • w β := by
          simp only [w, smul_smul]
          rw [div_mul_cancel₀ _ (hpos _).ne']
        rw [hb, AlternatingMap.map_update_smul, update_eq_self, smul_eq_mul]
      · intro i _ hiβ
        have hb : (q⁻¹ * ℓ (B.1 i) z) • b B i =
            (q⁻¹ * ℓ (B.1 i) z / ρ (B.1 i)) • w i := by
          simp only [w, smul_smul]
          rw [div_mul_cancel₀ _ (hpos _).ne']
        rw [hb, AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _ hiβ.symm,
          smul_zero]
    have hbd : |Ω (update w β v)| ≤ M := hΩ _ fun i => by
      by_cases h : i = β
      · rw [h, update_self]; exact hv
      · rw [update_of_ne h]; exact hw i
    rw [hupd, abs_mul, abs_div, abs_mul, abs_of_pos (inv_pos.2 hq0),
      abs_of_pos (hpos (B.1 β))] at hbd
    have hβa : ρ (B.1 β) ≤ ρ a := by simpa [S] using hβS
    have hzpos : 0 < |ℓ (B.1 β) z| :=
      pos_of_mul_pos_right (lt_of_lt_of_le (hpos a) hβ1) hK0
    rw [← le_div_iff₀' (div_pos (mul_pos (inv_pos.2 hq0) hzpos) (hpos _))] at hbd
    calc |Ω w| ≤ M / (q⁻¹ * |ℓ (B.1 β) z| / ρ (B.1 β)) := hbd
      _ = q * M * (ρ (B.1 β) / |ℓ (B.1 β) z|) := by field_simp
      _ ≤ q * M * K := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ hzpos]
          exact hβa.trans hβ1
      _ ≤ (∏ i, ρ (B.1 i) ^ ε) * M * K := by gcongr
      _ = K * M * ∏ i, ρ (B.1 i) ^ ε := by ring
  have hsplit : ∏ i, ρ (B.1 i) ^ (ε - 1) = (∏ i, ρ (B.1 i) ^ ε) / ∏ i, ρ (B.1 i) := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [Real.rpow_sub_one (hpos _).ne']
  rw [hexpE, abs_mul, hsplit]
  calc |(b B).det e| * |Ω (b B)| ≤ K * |Ω (b B)| :=
        mul_le_mul_of_nonneg_right (hKdet B) (abs_nonneg _)
    _ = K * (|Ω w| / ∏ i, ρ (B.1 i)) := by
        rw [hΩw, abs_mul, abs_of_pos hprodpos, mul_div_cancel_left₀ _ hprodpos.ne']
    _ ≤ K * (K * M * (∏ i, ρ (B.1 i) ^ ε) / ∏ i, ρ (B.1 i)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hgain hprodpos.le) hK0
    _ = K * K * M * ((∏ i, ρ (B.1 i) ^ ε) / ∏ i, ρ (B.1 i)) := by ring

end BVBFV
