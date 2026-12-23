import Canon.AlgebraicGeometry.GromovWitten.TorusKnotBrane.Disc
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.DiscContribution
import Mathlib.Algebra.Exact.Basic

/-!
# Tests for the deformations and obstructions of the discs of a torus-knot brane
-/

noncomputable section

namespace GromovWitten.TorusKnotBrane.DiscSanity

open Complex ComplexConjugate Finset Metric FurtherNotions.TorusKnotBrane

/-! ### The deformations -/

/-- The sections in the description of the deformations are deformations. -/
theorem exists_polynomial_deformation {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ)
    {a : ℤ → ℂ} (ha : ∀ n, a (-n) = -conj (a n)) :
    ∃ v : discH0 P Q ε μ,
      (∀ n : ℕ, n < (P + Q) * μ → sectionMode P Q μ 0 (-n) v.1 =
        if n ≤ min P Q * μ then Q * a (-n) else 0) ∧
      v.1.1 = (ball 0 1 \ {0}).indicator fun t : ℂ =>
        ∑ n ∈ Icc (-(min P Q * μ) : ℤ) (min P Q * μ),
          a n • ![Q * t ^ (Q * μ + n), P * t ^ (P * μ + n), 0] := by
  obtain ⟨κ₀, -, κ₁, -, hT⟩ := exists_mem_braneTangent_iff hP hQ ε
  let b : ℤ → ℂ := fun n => if |n| ≤ min P Q * μ then a n else 0
  have hb (n : ℤ) : conj (b (-n)) = -b n := by
    simp only [b, abs_neg]
    split_ifs
    · rw [ha, map_neg, conj_conj]
    · rw [map_zero, neg_zero]
  have hb0 {n : ℤ} (hn : n < -(min P Q * μ)) : b n = 0 :=
    if_neg fun h => by linarith [(abs_le.1 h).1]
  have hPμ : (min P Q * μ : ℤ) ≤ P * μ := by
    exact_mod_cast Nat.mul_le_mul_right μ (min_le_left P Q)
  have hQμ : (min P Q * μ : ℤ) ≤ Q * μ := by
    exact_mod_cast Nat.mul_le_mul_right μ (min_le_right P Q)
  have hv : (modeSection P Q μ ![(Q : ℂ) • b, (P : ℂ) • b, 0]).1 =
      (ball 0 1 \ {0}).indicator fun t : ℂ =>
        ∑ n ∈ Icc (-(min P Q * μ) : ℤ) (min P Q * μ),
          a n • ![Q * t ^ (Q * μ + n), P * t ^ (P * μ + n), 0] := by
    change puncturedDisc.indicator _ = puncturedDisc.indicator _
    refine congrArg _ (funext fun t => funext fun i => ?_)
    have h0 : Icc (-(min P Q * μ) : ℤ) (min P Q * μ) ⊆
        Ioo (-((P + Q) * μ : ℤ)) ((P + Q) * μ) := fun n hn => by
      have h1 : (min P Q * μ : ℤ) < (P + Q) * μ :=
        mul_lt_mul_of_pos_right (by omega) (by exact_mod_cast hμ)
      rw [mem_Icc] at hn
      exact mem_Ioo.2 ⟨by linarith, by linarith⟩
    rw [Finset.sum_apply, ← sum_subset h0 fun n _ hn => ?_]
    · refine sum_congr rfl fun n hn => ?_
      have h : b n = a n := if_pos (abs_le.2 (mem_Icc.1 hn))
      fin_cases i <;> simp [discWeight, add_comm n, h] <;> ring
    · have h : b n = 0 := if_neg fun h => hn (mem_Icc.2 (abs_le.1 h))
      fin_cases i <;> simp [h]
  refine ⟨⟨_, modeSection_mem_interiorSections (Fin.forall_fin_succ.2 ⟨fun n _ hn => ?_,
    Fin.forall_fin_two.2 ⟨fun n _ hn => ?_, fun _ _ _ => rfl⟩⟩),
    modeSection_mem_boundarySections hT fun n => ?_⟩, fun n h => ?_, hv⟩
  · have h : b n = 0 := hb0 (by simp [discWeight] at hn; linarith)
    simp [h]
  · have h : b n = 0 := hb0 (by simp [discWeight] at hn; linarith)
    simp [h]
  · simp [hb]
    ring
  · zify at h
    rw [sectionMode_modeSection _ _ _ _ _ (mem_Ioo.2 ⟨by linarith, by linarith⟩)]
    simp [b]
    norm_cast

/-- A deformation has no modes beyond the smaller winding of the disc. -/
theorem deformationModes_eq_zero {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) {ε : ℝ}
    (v : discH0 P Q ε μ) {n : ℕ} (hn : min P Q * μ < n) :
    deformationModes P Q ε μ v n = 0 := by
  obtain ⟨κ₀, h₀, κ₁, h₁, hT⟩ := exists_mem_braneTangent_iff hP hQ ε
  have hm := (sectionMode_of_deformation hP hQ hμ h₀ h₁ hT v.2.1 v.2.2 (-n)).2.2
  rcases min_choice P Q with h | h <;> rw [h] at hn <;> zify at hn
  · rw [sectionMode_eq_zero v.2.1 (i := 1) (by simp [discWeight]; linarith), mul_zero] at hm
    exact (mul_eq_zero.1 hm).resolve_left (Nat.cast_ne_zero.2 hP.ne')
  · exact sectionMode_eq_zero v.2.1 (by simp [discWeight]; linarith)

/-- The deformations are the sections `∑ aₙ (Q t^(Qμ + n), P t^(Pμ + n), 0)`, `|n| ≤ min (Pμ) (Qμ)`,
in which `aₙ` and `a₋ₙ` are opposite conjugates. -/
theorem exists_coe_eq_iff {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ)
    (s : ℂ → Fin 3 → ℂ) :
    (∃ v : discH0 P Q ε μ, v.1.1 = s) ↔
      ∃ a : ℤ → ℂ, (∀ n, a (-n) = -conj (a n)) ∧
        s = (ball 0 1 \ {0}).indicator fun t : ℂ =>
          ∑ n ∈ Icc (-(min P Q * μ) : ℤ) (min P Q * μ),
            a n • ![Q * t ^ (Q * μ + n), P * t ^ (P * μ + n), 0] := by
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨κ₀, h₀, κ₁, h₁, hT⟩ := exists_mem_braneTangent_iff hP hQ ε
    have hQ' : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
    have hm := sectionMode_of_deformation hP hQ hμ h₀ h₁ hT v.2.1 v.2.2
    let a : ℤ → ℂ := fun n => sectionMode P Q μ 0 n v.1 / Q
    have ha (n : ℤ) : a (-n) = -conj (a n) := by
      simp only [a]
      rw [(hm (-n)).2.1, neg_neg, neg_div, map_div₀, conj_natCast]
    obtain ⟨w, hw, hw'⟩ := exists_polynomial_deformation hP hQ hμ ε ha
    refine ⟨a, ha, (congrArg (fun v : discH0 P Q ε μ => v.1.1) ?_).trans hw'⟩
    refine deformationModes_injective hP hQ hμ ε (funext fun n => ?_)
    rcases lt_or_ge (min P Q * μ) n with hn | hn
    · rw [deformationModes_eq_zero hP hQ hμ v hn, deformationModes_eq_zero hP hQ hμ w hn]
    · change sectionMode P Q μ 0 (-n) v.1 = sectionMode P Q μ 0 (-n) w.1
      rw [hw n (hn.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hμ)), if_pos hn,
        mul_div_cancel₀ _ hQ']
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨v, -, hv⟩ := exists_polynomial_deformation hP hQ hμ ε ha
    exact ⟨v, hv⟩

/-- No deformation moves the disc off the surface `ζ = 0`. -/
theorem coe_two_eq_zero {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ)
    (v : discH0 P Q ε μ) (t : ℂ) : v.1.1 t 2 = 0 := by
  obtain ⟨a, -, ha⟩ := (exists_coe_eq_iff hP hQ hμ ε _).1 ⟨v, rfl⟩
  rw [ha]
  by_cases ht : t ∈ ball (0 : ℂ) 1 \ {0}
  · rw [Set.indicator_of_mem ht, Finset.sum_apply]
    exact sum_eq_zero fun n _ => mul_zero _
  · rw [Set.indicator_of_notMem ht, Pi.zero_apply]

/-- The sections with three modes, as multiples of the derivative of the disc. -/
theorem sum_smul_deriv {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (a : ℤ → ℂ) (t : ℂ) :
    (μ : ℂ) • ∑ n ∈ {-1, 0, 1}, a n • ![Q * t ^ (Q * μ + n), P * t ^ (P * μ + n), 0] =
      (a (-1) + a 0 * t + a 1 * t ^ 2) • deriv (discMap P Q μ) t := by
  have h1 {k : ℕ} (hk : 0 < k) : t ^ ((k : ℤ) + -1) = t ^ (k - 1) ∧
      t ^ ((k : ℤ) + 0) = t * t ^ (k - 1) ∧ t ^ ((k : ℤ) + 1) = t ^ 2 * t ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.succ_sub_one, ← pow_succ', ← pow_add, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast]
    refine ⟨congrArg _ ?_, congrArg _ ?_, congrArg _ ?_⟩ <;> push_cast <;> ring
  obtain ⟨e1, e2, e3⟩ := h1 (Nat.mul_pos hQ hμ)
  obtain ⟨e4, e5, e6⟩ := h1 (Nat.mul_pos hP hμ)
  push_cast at e1 e2 e3 e4 e5 e6
  have hd : HasDerivAt (discMap P Q μ)
      ![Q * μ * t ^ (Q * μ - 1), P * μ * t ^ (P * μ - 1), 0] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact_mod_cast hasDerivAt_pow (Q * μ) t
    · exact_mod_cast hasDerivAt_pow (P * μ) t
    · exact hasDerivAt_const t 0
  rw [hd.deriv, sum_insert (by decide), sum_insert (by decide), sum_singleton, e1, e2, e3, e4, e5,
    e6]
  ext i
  fin_cases i <;> simp <;> ring

/-- The infinitesimal automorphisms of the disc give deformations. -/
theorem exists_deformation_of_automorphism {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ)
    (ε : ℝ) (a : ℂ) (b : ℝ) : ∃ v : discH0 P Q ε μ, ∀ t ∈ puncturedDisc,
      v.1.1 t = (a + b * I * t - conj a * t ^ 2) • deriv (discMap P Q μ) t := by
  let c : ℤ → ℂ := fun n => if n = -1 then a else if n = 0 then b * I else
    if n = 1 then -conj a else 0
  have hc (n : ℤ) : μ * c (-n) = -conj (μ * c n) := by
    by_cases h1 : n = -1
    · simp [c, h1]
    · by_cases h2 : n = 0
      · simp [c, h2]
      · by_cases h3 : n = 1
        · simp [c, h3]
        · simp [c, h1, h2, h3, neg_eq_iff_eq_neg]
  obtain ⟨v, hv⟩ := (exists_coe_eq_iff hP hQ hμ ε _).2 ⟨fun n => μ * c n, hc, rfl⟩
  refine ⟨v, fun t ht => ?_⟩
  have h0 : ({-1, 0, 1} : Finset ℤ) ⊆ Icc (-(min P Q * μ) : ℤ) (min P Q * μ) := by
    have : (0 : ℤ) < min P Q * μ := by positivity
    intro n hn
    simp only [mem_insert, mem_singleton] at hn
    rw [Finset.mem_Icc]
    constructor <;> omega
  have h1 := sum_smul_deriv hP hQ hμ c t
  simp only [smul_sum, smul_smul] at h1
  rw [hv, Set.indicator_of_mem (show t ∈ ball 0 1 \ {0} from ht),
    ← sum_subset h0 fun n _ hn => ?_, h1]
  · simp [c, sub_eq_add_neg]
  · simp only [mem_insert, mem_singleton, not_or] at hn
    simp [c, hn]

/-- If one winding of the disc is `1`, then its only deformations come from its automorphisms. -/
theorem exists_automorphism_of_deformation {P Q μ : ℕ} (h : min P Q * μ = 1) (ε : ℝ)
    (v : discH0 P Q ε μ) : ∃ (a : ℂ) (b : ℝ), ∀ t ∈ puncturedDisc,
      v.1.1 t = (a + b * I * t - conj a * t ^ 2) • deriv (discMap P Q μ) t := by
  obtain ⟨h0, rfl⟩ := mul_eq_one.1 h
  obtain ⟨hP, hQ⟩ := lt_min_iff.1 (h0 ▸ one_pos : 0 < min P Q)
  obtain ⟨a, ha, hv⟩ := (exists_coe_eq_iff hP hQ one_pos ε _).1 ⟨v, rfl⟩
  refine ⟨a (-1), (a 0).im, fun t ht => ?_⟩
  have h1 : (a 0).re = 0 := by
    have h2 := congrArg re (ha 0)
    rw [neg_zero, neg_re, conj_re] at h2
    linarith
  have h3 := sum_smul_deriv hP hQ one_pos a t
  have h4 : ((a 0).im * I : ℂ) = a 0 := Complex.ext (by simp [h1]) (by simp)
  have h5 : a (-1) + a 0 * t - conj (a (-1)) * t ^ 2 = a (-1) + a 0 * t + a 1 * t ^ 2 := by
    have h6 : a 1 = -conj (a (-1)) := by rw [← ha, neg_neg]
    rw [h6]
    ring
  rw [Nat.cast_one, one_smul] at h3
  rw [hv, Set.indicator_of_mem (show t ∈ ball 0 1 \ {0} from ht), h0, h4, h5, ← h3]
  rfl

/-! ### The obstructions -/

/-- A section `∑ γₙ t^n ∂_ζ` and the obstructions that it gives. -/
theorem exists_normalSection {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) {γ : ℤ → ℂ}
    (hγ : ∀ n ∉ Ioo (-(min P Q * μ) : ℤ) 0, γ n = 0) :
    ∃ s : puncturedSections, (∀ t ∈ puncturedDisc,
      s.1 t = ![0, 0, ∑ n ∈ Ioo (-(min P Q * μ) : ℤ) 0, γ n * t ^ n]) ∧
      ∀ (κ₀ κ₁ : ℝ) (n : ℤ), n ∈ Ioo (-(min P Q * μ) : ℤ) 0 →
        obstruction P Q μ κ₀ κ₁ (-(n + (P + Q) * μ)) s =
          -((P ^ 2 + Q ^ 2) / κ₀ + κ₁) * conj (γ n) := by
  have hd : (0 : ℤ) ≤ min P Q * μ := by positivity
  have hN : (min P Q * μ : ℤ) < (P + Q) * μ :=
    mul_lt_mul_of_pos_right (by omega) (by exact_mod_cast hμ)
  refine ⟨modeSection P Q μ ![0, 0, fun k => γ (k - (P + Q) * μ)], fun t ht => funext fun i => ?_,
    fun κ₀ κ₁ n hn => ?_⟩
  · rw [modeSection_apply _ ht]
    fin_cases i
    · simp
    · simp
    · refine (sum_subset (s₁ := (Ioo (-(min P Q * μ) : ℤ) 0).map
        (addRightEmbedding ((P + Q) * μ : ℤ))) (fun k hk => ?_) fun k _ hk => ?_).symm.trans ?_
      · obtain ⟨n, hn, rfl⟩ := mem_map.1 hk
        rw [mem_Ioo] at hn
        rw [addRightEmbedding_apply, mem_Ioo]
        constructor <;> linarith
      · exact mul_eq_zero_of_left (hγ _ fun h => hk (mem_map.2 ⟨_, h, sub_add_cancel _ _⟩)) _
      · rw [sum_map]
        refine sum_congr rfl fun n _ => ?_
        simp [discWeight]
  · rw [mem_Ioo] at hn
    have h1 : -(n + (P + Q) * μ) ∈ Ioo (-((P + Q) * μ : ℤ)) ((P + Q) * μ) :=
      mem_Ioo.2 ⟨by linarith, by linarith⟩
    have h2 : - -(n + (P + Q) * μ) ∈ Ioo (-((P + Q) * μ : ℤ)) ((P + Q) * μ) :=
      mem_Ioo.2 ⟨by linarith, by linarith⟩
    have h3 : γ (-(n + (P + Q) * μ) - (P + Q) * μ) = 0 := hγ _ fun h => by
      linarith [(mem_Ioo.1 h).1]
    have h4 : γ (- -(n + (P + Q) * μ) - (P + Q) * μ) = γ n := by rw [neg_neg, add_sub_cancel_right]
    simp only [obstruction, LinearMap.coe_mk, AddHom.coe_mk, sectionMode_modeSection _ _ _ _ _ h1,
      sectionMode_modeSection _ _ _ _ _ h2, Matrix.cons_val, h3, h4, Pi.zero_apply]
    ring

/-- Each obstruction is the class of exactly one section `∑ γₙ t^n ∂_ζ` with
`-min (Pμ) (Qμ) < n < 0`. -/
theorem existsUnique_mk_eq {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ)
    (v : discH1 P Q ε μ) :
    ∃! γ : ℤ → ℂ, (∀ n ∉ Ioo (-(min P Q * μ) : ℤ) 0, γ n = 0) ∧
      ∃ s : puncturedSections, Submodule.Quotient.mk s = v ∧ ∀ t ∈ puncturedDisc,
        s.1 t = ![0, 0, ∑ n ∈ Ioo (-(min P Q * μ) : ℤ) 0, γ n * t ^ n] := by
  obtain ⟨κ₀, h₀, κ₁, h₁, hT⟩ := exists_mem_braneTangent_iff hP hQ ε
  have hD : -((P ^ 2 + Q ^ 2) / κ₀ + κ₁ : ℂ) ≠ 0 := by
    have : (P ^ 2 + Q ^ 2) / κ₀ + κ₁ ≠ 0 := by positivity
    exact_mod_cast neg_ne_zero.2 this
  have hI {n : ℤ} : n ∈ Ioo (-(min P Q * μ) : ℤ) 0 ↔
      -(P * μ : ℤ) < n ∧ -(Q * μ : ℤ) < n ∧ n < 0 := by
    rw [mem_Ioo, ← and_assoc, ← max_lt_iff, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul,
      max_neg_neg, ← Nat.cast_min, min_mul_of_nonneg _ _ μ.zero_le]
  obtain ⟨s₀, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  let γ : ℤ → ℂ := fun n => if n ∈ Ioo (-(min P Q * μ) : ℤ) 0 then
    conj (obstruction P Q μ κ₀ κ₁ (-(n + (P + Q) * μ)) s₀ / -((P ^ 2 + Q ^ 2) / κ₀ + κ₁)) else 0
  have hγ : ∀ n ∉ Ioo (-(min P Q * μ) : ℤ) 0, γ n = 0 := fun n hn => if_neg hn
  obtain ⟨s, hs, ho⟩ := exists_normalSection hP hQ hμ hγ
  have hv : (Submodule.Quotient.mk s : discH1 P Q ε μ) = Submodule.Quotient.mk s₀ := by
    refine (Submodule.Quotient.eq _).2 (mem_of_obstruction_eq_zero hP hQ hμ h₀.ne' hT
      fun k e1 e2 e3 => ?_)
    have hk : -k - (P + Q) * μ ∈ Ioo (-(min P Q * μ) : ℤ) 0 :=
      hI.2 ⟨by linarith, by linarith, by linarith⟩
    have h := ho κ₀ κ₁ _ hk
    have h' : γ (-k - (P + Q) * μ) =
        conj (obstruction P Q μ κ₀ κ₁ k s₀ / -((P ^ 2 + Q ^ 2) / κ₀ + κ₁)) := by
      simp only [γ, if_pos hk, sub_add_cancel, neg_neg]
    rw [sub_add_cancel, neg_neg, h', conj_conj, mul_div_cancel₀ _ hD] at h
    rw [map_sub, h, sub_self]
  refine ⟨γ, ⟨hγ, s, hv, hs⟩, ?_⟩
  rintro γ' ⟨hγ', s', hv', hs'⟩
  obtain ⟨s'', hs'', ho'⟩ := exists_normalSection hP hQ hμ hγ'
  obtain rfl : s' = s'' := Subtype.ext (funext fun t => by
    by_cases ht : t ∈ puncturedDisc
    · rw [hs' t ht, hs'' t ht]
    · rw [s'.2.2 t ht, s''.2.2 t ht])
  ext n
  by_cases hn : n ∈ Ioo (-(min P Q * μ) : ℤ) 0
  · obtain ⟨e1, e2, e3⟩ := hI.1 hn
    have h := obstruction_eq_zero h₀.ne' hT ((Submodule.Quotient.eq _).1 (hv.trans hv'.symm))
      (k := -(n + (P + Q) * μ)) (by linarith) (by linarith) (by linarith)
    rw [map_sub, ho κ₀ κ₁ n hn, ho' κ₀ κ₁ n hn, sub_eq_zero] at h
    exact (starRingEnd ℂ).injective (mul_left_cancel₀ hD h).symm
  · rw [hγ n hn, hγ' n hn]

/-- If one winding of the disc is `1`, then it has no obstructions. -/
theorem subsingleton_discH1 {P Q μ : ℕ} (h : min P Q * μ = 1) (ε : ℝ) :
    Subsingleton (discH1 P Q ε μ) := by
  obtain ⟨h0, rfl⟩ := mul_eq_one.1 h
  obtain ⟨hP, hQ⟩ := lt_min_iff.1 (h0 ▸ one_pos : 0 < min P Q)
  refine subsingleton_of_forall_eq 0 fun v => ?_
  obtain ⟨γ, ⟨-, s, rfl, hs⟩, -⟩ := existsUnique_mk_eq hP hQ one_pos ε v
  have h1 : s = 0 := Subtype.ext (funext fun t => by
    by_cases ht : t ∈ puncturedDisc
    · rw [hs t ht, h0]
      ext i
      fin_cases i <;> rfl
    · exact s.2.2 t ht)
  rw [h1]
  rfl

/-! ### The circle -/

/-- The circle acts on the class of `t^n ∂_ζ` with the weight `-((P + Q)μ + n)`. -/
theorem rho_mk {P Q μ : ℕ} (ε : ℝ) (c : Circle) {n : ℤ} {γ : ℂ} {s s' : puncturedSections}
    (hs : ∀ t ∈ puncturedDisc, s.1 t = ![0, 0, γ * t ^ n])
    (hs' : ∀ t ∈ puncturedDisc,
      s'.1 t = ![0, 0, (c : ℂ) ^ (-((P + Q) * μ + n) : ℤ) * γ * t ^ n]) :
    (discH1 P Q ε μ).ρ c (Submodule.Quotient.mk s) = Submodule.Quotient.mk s' := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun t => ?_) :
    sectionRotation P Q μ c s = s')
  by_cases ht : t ∈ puncturedDisc
  · rw [hs' t ht]
    refine (congrArg (rotation P Q (c ^ μ)) (hs _ ((mul_mem_puncturedDisc c⁻¹).2 ht))).trans ?_
    have h : (c : ℂ) ^ (-((P + Q) * μ + n) : ℤ) =
        c ^ (-((P + Q) * μ) : ℤ) * (c⁻¹ : Circle) ^ n := by
      rw [neg_add, zpow_add₀ c.coe_ne_zero, Circle.coe_inv, inv_zpow']
    ext i
    rw [rotation_pow_apply, h]
    fin_cases i
    · exact mul_zero _
    · exact mul_zero _
    · change (c : ℂ) ^ (-((P + Q) * μ) : ℤ) * (γ * ((c⁻¹ : Circle) * t) ^ n) =
        c ^ (-((P + Q) * μ) : ℤ) * (c⁻¹ : Circle) ^ n * γ * t ^ n
      rw [mul_zpow]
      ring
  · rw [s'.2.2 t ht, (sectionRotation P Q μ c s).2.2 t ht]

/-- The circle fixes the deformations that turn the disc in itself, and no others. -/
theorem rho_eq_self_iff {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ)
    (v : discH0 P Q ε μ) :
    (∀ c, (discH0 P Q ε μ).ρ c v = v) ↔ ∃ b : ℝ, ∀ t ∈ puncturedDisc,
      v.1.1 t = (b * I) • ![Q * t ^ (Q * μ), P * t ^ (P * μ), 0] := by
  have h1 {v : discH0 P Q ε μ} (hv : ∀ c, (discH0 P Q ε μ).ρ c v = v) {n : ℕ}
      (hn : n ≠ 0) : deformationModes P Q ε μ v n = 0 := by
    obtain ⟨c, hc⟩ := exists_re_pow_ne hn
    have h := deformationModes_apply P Q ε μ c v n
    rw [hv c, ← sub_eq_zero, ← one_sub_mul] at h
    refine (mul_eq_zero.1 h).resolve_left fun h0 => hc ?_
    rw [pow_zero, sub_eq_zero.1 h0]
  have h2 {v : discH0 P Q ε μ} {b : ℝ} (hb : ∀ t ∈ puncturedDisc,
      v.1.1 t = (b * I) • ![Q * t ^ (Q * μ), P * t ^ (P * μ), 0]) (c : Circle) :
      (discH0 P Q ε μ).ρ c v = v := by
    refine Subtype.ext (Subtype.ext (funext fun t => ?_))
    by_cases ht : t ∈ puncturedDisc
    · rw [hb t ht]
      refine (congrArg (rotation P Q (c ^ μ)) (hb _ ((mul_mem_puncturedDisc c⁻¹).2 ht))).trans ?_
      have h (k : ℕ) (x : ℂ) :
          (c : ℂ) ^ (k : ℤ) * (b * I * (x * ((c⁻¹ : Circle) * t) ^ k)) = b * I * (x * t ^ k) := by
        have := pow_ne_zero k c.coe_ne_zero
        rw [zpow_natCast, Circle.coe_inv, mul_pow, inv_pow]
        field_simp
      ext i
      rw [rotation_pow_apply]
      fin_cases i
      · exact_mod_cast h (Q * μ) Q
      · exact_mod_cast h (P * μ) P
      · exact (mul_eq_zero_of_right _ (mul_zero _)).trans (mul_zero _).symm
    · exact (((discH0 P Q ε μ).ρ c v).1.2.2 t ht).trans (v.1.2.2 t ht).symm
  refine ⟨fun h => ?_, fun ⟨b, hb⟩ => h2 hb⟩
  obtain ⟨κ₀, h₀, κ₁, h₁, hT⟩ := exists_mem_braneTangent_iff hP hQ ε
  have hm := (sectionMode_of_deformation hP hQ hμ h₀ h₁ hT v.2.1 v.2.2 0).2.1
  set x := sectionMode P Q μ 0 0 v.1 with hx
  let a : ℤ → ℂ := fun n => if n = 0 then (x.im / Q : ℝ) * I else 0
  obtain ⟨w, hw, hw'⟩ := exists_polynomial_deformation hP hQ hμ ε (a := a) fun n => by
    by_cases hn : n = 0 <;> simp [a, hn]
  have hb : ∀ t ∈ puncturedDisc,
      w.1.1 t = ((x.im / Q : ℝ) * I) • ![Q * t ^ (Q * μ), P * t ^ (P * μ), 0] := by
    intro t ht
    rw [hw', Set.indicator_of_mem (show t ∈ ball 0 1 \ {0} from ht), sum_eq_single 0]
    · simp only [a, if_pos]
      exact_mod_cast rfl
    · intro n _ hn
      simp [a, hn]
    · exact fun h => absurd (mem_Icc.2 ⟨by simp; positivity, by positivity⟩) h
  suffices hv : v = w from ⟨_, hv ▸ hb⟩
  refine deformationModes_injective hP hQ hμ ε (funext fun n => ?_)
  by_cases hn : n = 0
  · have hQ' : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hQ.ne'
    have hx' : x.re = 0 := by
      have := congrArg re hm
      rw [neg_zero, neg_re, conj_re] at this
      linarith
    have h3 := hw 0 (by positivity)
    rw [if_pos (Nat.zero_le _), Nat.cast_zero, neg_zero] at h3
    subst hn
    change sectionMode P Q μ 0 (-(0 : ℕ)) v.1 = sectionMode P Q μ 0 (-(0 : ℕ)) w.1
    rw [Nat.cast_zero, neg_zero, h3, ← hx]
    refine Complex.ext ?_ ?_ <;> simp [a, hx']
    field_simp
  · rw [h1 h hn, h1 (h2 hb) hn]

/-- The circle acts on the deformations with no weight beyond the smaller winding of the disc. -/
theorem weightPart_eq_bot {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ) {k : ℕ}
    (hk : min P Q * μ < k) : weightPart (discH0 P Q ε μ).ρ k = ⊥ := by
  have hL := deformationModes_injective hP hQ hμ ε
  refine (Submodule.eq_bot_iff _).2 fun v hv => hL (funext fun n => ?_)
  rw [map_zero]
  by_cases hn : n = k
  · exact deformationModes_eq_zero hP hQ hμ v (hn ▸ hk)
  · exact (mem_weightPart_iff hL (deformationModes_apply P Q ε μ)).1 hv n hn

/-- The weights of the circle: `1, …, s` on the deformations, besides a fixed line, and
`r + 1, …, r + s - 1` on the obstructions, where `r` and `s` are the windings of the disc. -/
theorem finrank_weightPart {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ) (k : ℕ) :
    Module.finrank ℝ (weightPart (discH0 P Q ε μ).ρ k) =
        (if k = 0 then 1 else if k ≤ min (P * μ) (Q * μ) then 2 else 0) ∧
      Module.finrank ℝ (weightPart (discH1 P Q ε μ).ρ k) =
        if max (P * μ) (Q * μ) < k ∧ k < P * μ + Q * μ then 2 else 0 := by
  refine ⟨?_, add_mul P Q μ ▸ finrank_weightPart_discH1 hP hQ hμ ε k⟩
  split_ifs with h h'
  · rw [h, finrank_weightPart_zero_discH0 hP hQ hμ ε]
  · rw [finrank_weightPart_discH0 hP hQ hμ ε (Nat.pos_of_ne_zero h), if_pos h']
  · rw [finrank_weightPart_discH0 hP hQ hμ ε (Nat.pos_of_ne_zero h), if_neg h']

/-! ### Euler classes -/

/-- In a sum of characters of the circle the vectors of weight `k` are those whose other components,
where the character is not `c^k` or `c^(-k)`, vanish. -/
theorem mem_weightPart_characters {m : ℕ} {n : Fin m → ℤ}
    {ρ : Representation ℝ Circle (Fin m → ℂ)} (hρ : ∀ c v i, ρ c v i = (c : ℂ) ^ n i * v i) {k : ℕ}
    {v : Fin m → ℂ} : v ∈ weightPart ρ k ↔ ∀ i, (n i).natAbs ≠ k → v i = 0 := by
  let L : (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ := LinearMap.pi fun i =>
    (if 0 ≤ n i then LinearMap.id else conjAe.toLinearMap) ∘ₗ LinearMap.proj i
  have hL (v : Fin m → ℂ) (i : Fin m) : L v i = if 0 ≤ n i then v i else conj (v i) := by
    simp only [L, LinearMap.pi_apply, LinearMap.comp_apply]
    split_ifs <;> rfl
  have h0 (v : Fin m → ℂ) (i : Fin m) : L v i = 0 ↔ v i = 0 := by
    rw [hL]
    split_ifs <;> simp
  rw [mem_weightPart_iff (L := L) (n := fun i => (n i).natAbs)
    ((injective_iff_map_eq_zero L).2 fun v hv => funext fun i => (h0 v i).1 (congrFun hv i))
    fun c v i => ?_]
  · simp only [h0]
  · rw [hL, hL, hρ]
    split_ifs with h
    · rw [← zpow_natCast, Int.natAbs_of_nonneg h]
    · rw [← zpow_natCast, Int.ofNat_natAbs_of_nonpos (by omega), map_mul, map_zpow₀,
        ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow']

/-- The Euler class of a sum of characters of the circle is the product of the weights that are not
zero. -/
theorem movingEuler_characters {m : ℕ} {n : Fin m → ℤ} {ρ : Representation ℝ Circle (Fin m → ℂ)}
    (hρ : ∀ c v i, ρ c v i = (c : ℂ) ^ n i * v i) {K : Type*} [Field K] (w : K) :
    movingEuler ρ w = ∏ i with n i ≠ 0, (n i).natAbs * w := by
  have h (k : ℕ) : Module.finrank ℝ (weightPart ρ k) = 2 * #{i | (n i).natAbs = k} := by
    have h1 : weightPart ρ k = ⨅ i ∈ {i | (n i).natAbs ≠ k}, LinearMap.ker
        (LinearMap.proj i : (Fin m → ℂ) →ₗ[ℝ] ℂ) := by
      ext v
      simp [mem_weightPart_characters hρ]
    rw [h1, (LinearMap.iInfKerProjEquiv ℝ (fun _ : Fin m => ℂ) (I := {i | (n i).natAbs = k})
      (J := {i | (n i).natAbs ≠ k}) (Set.disjoint_left.2 fun i h h' => h' h)
      fun i _ => em _).finrank_eq, Module.finrank_pi_fintype]
    simp [Fintype.card_subtype, mul_comm]
  have h2 (k : ℕ) : ((k + 1) * w) ^ (Module.finrank ℝ (weightPart ρ (k + 1)) / 2) =
      ∏ i ∈ {i | n i ≠ 0} with (n i).natAbs - 1 = k, ((n i).natAbs * w) := by
    rw [h, Nat.mul_div_cancel_left _ two_pos, ← Finset.prod_const]
    refine Finset.prod_congr (Finset.ext fun i => ?_) fun i hi => ?_
    · simp only [mem_filter, mem_univ, true_and]
      omega
    · simp only [mem_filter, mem_univ, true_and] at hi
      have h3 : (n i).natAbs = k + 1 := by omega
      rw [h3, Nat.cast_succ]
  rw [movingEuler, finprod_congr h2, finprod_eq_prod_of_mulSupport_subset
    (s := image (fun i => (n i).natAbs - 1) {i | n i ≠ 0}) _ fun k hk => ?_]
  · exact Finset.prod_fiberwise_of_maps_to (fun i hi => mem_image_of_mem _ hi) _
  · by_contra h3
    refine hk (Finset.prod_eq_one fun i hi => ?_)
    rw [mem_filter] at hi
    exact absurd (mem_coe.2 (mem_image.2 ⟨i, hi⟩)) h3

end GromovWitten.TorusKnotBrane.DiscSanity

end
