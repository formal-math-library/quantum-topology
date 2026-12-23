import Canon.Lemmas.ComplementaryLemmas.FormalGroup.LogarithmModule
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.OneVariable
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.ResidueData

/-!
# Formal modules of height one over a valuation ring

Let `V` be a valuation ring of a field `L` with finite residue field of `q` elements. A formal
`V`-module over `V` whose logarithm satisfies `f(X) - s f(X^q) ∈ V[[X]]`, where `s ϖ` is a unit of
`V`, has `[ϖ](X) ≡ u X^q` modulo the maximal ideal and degree `q + 1`, with a unit `u`; so its
`V`-height is `1`.
-/

noncomputable section

open IsLocalRing

namespace ComplementaryLemmas.FunctionalEquation

/-- The coefficients of `f(φ(X)^q)` in degree at most `q`, for a series `φ` without constant
term. -/
theorem coeff_subst_pow {R : Type*} [CommRing R] {f φ : PowerSeries R} (h0 : f.constantCoeff = 0)
    (h1 : PowerSeries.coeff 1 f = 1) (hφ : φ.constantCoeff = 0) {q : ℕ} (hq : q ≠ 0) {n : ℕ}
    (hn : n ≤ q) : PowerSeries.coeff n (f.subst (φ ^ q)) =
      if n = q then PowerSeries.coeff 1 φ ^ q else 0 := by
  have hφq : MvPowerSeries.constantCoeff (φ ^ q : PowerSeries R) = 0 := by
    rw [map_pow]
    exact (congrArg (· ^ q) hφ).trans (zero_pow hq)
  obtain ⟨w, hw, h⟩ := exists_subst_eq_mul h0 h1 hφq
  obtain ⟨k, rfl⟩ := PowerSeries.X_dvd_iff.2 hφ
  have hw' : PowerSeries.constantCoeff w = 1 := hw
  rw [h, mul_pow, mul_assoc, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_succ_X_mul 0 k]
  split_ifs with hqn hnq hnq
  · rw [hnq, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, hw',
      mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · omega
  · omega
  · rfl

variable {L : Type*} [Field L] {V : ValuationSubring L} [Finite (ResidueField V)] {s : L}
  {f : PowerSeries L}

/-- If the logarithm `f` of a formal `V`-module satisfies `f(X) - s f(X^q) ∈ V[[X]]`, where `s ϖ` is
a unit of `V`, then the reduction of `[ϖ](X)` has order `q`. -/
theorem order_map_residue_smul {M : FormalAModule V V} (hM : M.IsALogarithm f)
    (hf : ∀ n, PowerSeries.coeff n f - s * (if Nat.card (ResidueField V) ∣ n then
      PowerSeries.coeff (n / Nat.card (ResidueField V)) f else 0) ∈ V) {ϖ : V}
    (hϖ : ϖ ∈ maximalIdeal V) {u : Vˣ} (hu : (u : L) = s * ϖ) :
    (PowerSeries.map (residue V) (M.smul ϖ)).order = Nat.card (ResidueField V) := by
  obtain ⟨⟨h0, h1, -⟩, hsmul⟩ := hM
  have hq : 1 < Nat.card (ResidueField V) := Finite.one_lt_card
  set q := Nat.card (ResidueField V)
  set H := PowerSeries.map (algebraMap V L) (M.smul ϖ)
  have hsm0 := M.constantCoeff_smul ϖ
  have hH0 : H.constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hsm0, map_zero]
  have hH1 : PowerSeries.coeff 1 H = ϖ := by
    rw [PowerSeries.coeff_map, M.coeff_one_smul]
    rfl
  let T : PowerSeries L := twist (residueData V L) Unit 1 f
  have hT (n : ℕ) : PowerSeries.coeff n T =
      if q ∣ n then PowerSeries.coeff (n / q) f else 0 := coeff_twist_one (D := residueData V L) f n
  have hTH : T.subst H = f.subst (H ^ q) := by
    have h := twist_subst (residueData V L) 1 f (W := fun _ : Unit ↦ H)
      (PowerSeries.HasSubst.of_constantCoeff_zero hH0).const
    rw [pow_one, pow_one] at h
    exact h.trans (congrArg (MvPowerSeries.subst _) (RingHom.congr_fun MvPowerSeries.map_id f))
  let g : PowerSeries V := PowerSeries.mk fun n ↦ ⟨_, hf n⟩
  have hg : PowerSeries.map (algebraMap V L) g = f - PowerSeries.C s * T := by
    ext n
    rw [map_sub, PowerSeries.coeff_C_mul, hT, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rfl
  have hgH (n : ℕ) : algebraMap V L (PowerSeries.coeff n (g.subst (M.smul ϖ))) =
      ϖ * PowerSeries.coeff n f - s * PowerSeries.coeff n (f.subst (H ^ q)) := by
    have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hH0
    have h : PowerSeries.map (algebraMap V L) (g.subst (M.smul ϖ)) =
        PowerSeries.C (ϖ : L) * f - PowerSeries.C s * f.subst (H ^ q) := by
      refine (PowerSeries.map_subst (.of_constantCoeff_zero' hsm0) g).trans ?_
      rw [hg, ← hTH]
      change PowerSeries.subst H (f - PowerSeries.C s * T) = _
      rw [← PowerSeries.coe_substAlgHom hs, map_sub, map_mul, PowerSeries.coe_substAlgHom hs,
        PowerSeries.subst_C]
      exact congrArg (· - _) (hsmul ϖ)
    rw [← PowerSeries.coeff_map, h, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  have hfg (n : ℕ) : PowerSeries.coeff n f = algebraMap V L (PowerSeries.coeff n g) +
      s * PowerSeries.coeff n T := by
    rw [← PowerSeries.coeff_map, hg, map_sub, PowerSeries.coeff_C_mul, sub_add_cancel]
  have hT0 (n : ℕ) (hn : n < q) : PowerSeries.coeff n T = 0 := by
    rw [hT]
    split_ifs with h
    · rw [Nat.eq_zero_of_dvd_of_lt h hn, Nat.zero_div,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
    · rfl
  have hlt (n : ℕ) (hn : n < q) : PowerSeries.coeff n (g.subst (M.smul ϖ)) =
      ϖ * PowerSeries.coeff n g := by
    refine Subtype.val_injective ((hgH n).trans ?_)
    rw [coeff_subst_pow h0 h1 hH0 (by omega) hn.le, if_neg hn.ne, mul_zero, sub_zero, hfg, hT0 n hn,
      mul_zero, add_zero]
    rfl
  have heq : PowerSeries.coeff q (g.subst (M.smul ϖ)) =
      ϖ * PowerSeries.coeff q g + u - u * ϖ ^ (q - 1) := by
    refine Subtype.val_injective ((hgH q).trans ?_)
    rw [coeff_subst_pow h0 h1 hH0 (by omega) le_rfl, if_pos rfl, hfg, hT, if_pos dvd_rfl,
      Nat.div_self (by omega), h1, hH1]
    change (ϖ : L) * ((PowerSeries.coeff q g : V) + s * 1) - s * (ϖ : L) ^ q =
      (ϖ : L) * (PowerSeries.coeff q g : V) + (u : V) - (u : V) * (ϖ : L) ^ (q - 1)
    rw [hu, ← mul_pow_sub_one (by omega : q ≠ 0) (ϖ : L)]
    ring
  have hg0 : (PowerSeries.map (residue V) g).constantCoeff = 0 := by
    have h : PowerSeries.coeff 0 g = 0 := Subtype.val_injective <| by
      have := hfg 0
      rw [hT0 0 (by omega), mul_zero, add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        h0] at this
      exact this.symm
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, h, map_zero]
  have hg1 : PowerSeries.coeff 1 (PowerSeries.map (residue V) g) = 1 := by
    have h : PowerSeries.coeff 1 g = 1 := Subtype.val_injective <| by
      have := hfg 1
      rw [hT0 1 hq, mul_zero, add_zero, h1] at this
      exact this.symm
    rw [PowerSeries.coeff_map, h, map_one]
  have hϖ0 : residue V ϖ = 0 := (residue_eq_zero_iff ϖ).2 hϖ
  have hr0 : MvPowerSeries.constantCoeff (PowerSeries.map (residue V) (M.smul ϖ)) = 0 := by
    refine (MvPowerSeries.constantCoeff_map _ _).trans ?_
    exact (congrArg (residue V) hsm0).trans (map_zero _)
  obtain ⟨w, hw, h⟩ := exists_subst_eq_mul hg0 hg1 hr0
  have hred := (PowerSeries.map_subst (.of_constantCoeff_zero' hsm0) (h := residue V) g).trans h
  have hord : (PowerSeries.map (residue V) (g.subst (M.smul ϖ))).order = q := by
    refine PowerSeries.order_eq_nat.2 ⟨?_, fun n hn ↦ ?_⟩
    · rw [PowerSeries.coeff_map, heq, map_sub, map_add, map_mul, map_mul, map_pow, hϖ0, zero_mul,
        zero_add, zero_pow (by omega), mul_zero, sub_zero]
      exact (u.isUnit.map (residue V)).ne_zero
    · rw [PowerSeries.coeff_map, hlt n hn, map_mul, hϖ0, zero_mul]
  have hw0 : PowerSeries.order w = (0 : ℕ) := PowerSeries.order_eq_nat.2
    ⟨by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact ne_of_eq_of_ne hw one_ne_zero,
      fun i hi ↦ absurd hi i.not_lt_zero⟩
  rw [← hord]
  refine (add_zero _).symm.trans ?_
  rw [← Nat.cast_zero, ← hw0, ← PowerSeries.order_mul]
  exact congrArg PowerSeries.order hred.symm

/-- A formal `V`-module whose logarithm satisfies `f(X) - s f(X^q) ∈ V[[X]]`, where `s ϖ` is a unit
of `V`, has `V`-height `1`. -/
theorem aHeight_eq_one {M : FormalAModule V V} (hM : M.IsALogarithm f)
    (hf : ∀ n, PowerSeries.coeff n f - s * (if Nat.card (ResidueField V) ∣ n then
      PowerSeries.coeff (n / Nat.card (ResidueField V)) f else 0) ∈ V) {ϖ : V}
    (hϖ : ϖ ∈ maximalIdeal V) {u : Vˣ} (hu : (u : L) = s * ϖ) : M.aHeight ϖ = 1 := by
  have hq : 1 < Nat.card (ResidueField V) := Finite.one_lt_card
  rw [FormalAModule.aHeight, order_map_residue_smul hM hf hϖ hu]
  refine le_antisymm (iSup₂_le fun k hk ↦ ?_) (le_iSup₂_of_le 1 (by rw [pow_one]) le_rfl)
  have hk' : Nat.card (ResidueField V) ^ k ≤ Nat.card (ResidueField V) ^ 1 := by
    rw [pow_one]
    exact_mod_cast hk
  exact_mod_cast (pow_le_pow_iff_right₀ hq).1 hk'

/-- A formal group law over a valuation ring `V` with finite residue field whose logarithm satisfies
`f(X) - s f(X^q) ∈ V[[X]]`, where `s 𝔪 ⊂ V`, is a formal `V`-module. -/
theorem exists_formalAModule_of_valuation (hs : ∀ a ∈ maximalIdeal V, s * a ∈ V)
    (hf : ∀ n, PowerSeries.coeff n f - s * (if Nat.card (ResidueField V) ∣ n then
      PowerSeries.coeff (n / Nat.card (ResidueField V)) f else 0) ∈ V) {F : FormalGroup.FGL V}
    (hF : FormalGroup.IsLogarithm (F.toFormalGroup.map (algebraMap V L)) f) :
    ∃ M : FormalAModule V V, M.law = F ∧ M.IsALogarithm f := by
  refine exists_formalAModule Subtype.val_injective hF fun a ↦ ?_
  obtain ⟨h0, h1, -⟩ := hF
  have hu : IsUnit (PowerSeries.coeff 1 f) := h1 ▸ isUnit_one
  have haf : PowerSeries.constantCoeff (PowerSeries.C (a : L) * f) = 0 := by
    rw [map_mul, h0, mul_zero]
  set φ : PowerSeries L := (f.substInvOfIsUnit hu).subst (PowerSeries.C (a : L) * f)
  have hφ0 : φ.constantCoeff = 0 := PowerSeries.constantCoeff_subst_eq_zero haf _
    (PowerSeries.constantCoeff_substInvOfIsUnit f hu)
  have hφ : f.subst φ = PowerSeries.C (a : L) * f := by
    have hs := PowerSeries.HasSubst.of_constantCoeff_zero' haf
    rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.substInvOfIsUnit f hu) hs,
      PowerSeries.subst_substInvOfIsUnit_right f h0 hu, PowerSeries.subst_X hs]
  have hmem := coeff_mem_of_subst_eq_mul (D := residueData V L) (s := s) h0 h1
    (fun a ha ↦ ⟨⟨_, hs a ha⟩, rfl⟩) (isOfType_singleType h0 fun n ↦ ⟨⟨_, hf n⟩, rfl⟩) (a := a) rfl
    hφ0 hφ
  have hg : PowerSeries.map (algebraMap V L) (PowerSeries.mk fun n ↦ (hmem n).choose) = φ := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    exact (hmem n).choose_spec
  refine ⟨PowerSeries.mk fun n ↦ (hmem n).choose, Subtype.val_injective ?_,
    (congrArg (PowerSeries.subst · f) hg).trans hφ⟩
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  refine (PowerSeries.coeff_map (algebraMap V L) 0 _).symm.trans ?_
  rw [hg, PowerSeries.coeff_zero_eq_constantCoeff_apply, hφ0]
  rfl

/-- If moreover `s` does not lie in `V`, then this module has height `1`, for every irreducible
element. -/
theorem exists_formalAModule_aHeight_eq_one (hs : ∀ a ∈ maximalIdeal V, s * a ∈ V) (hsV : s ∉ V)
    (hf : ∀ n, PowerSeries.coeff n f - s * (if Nat.card (ResidueField V) ∣ n then
      PowerSeries.coeff (n / Nat.card (ResidueField V)) f else 0) ∈ V) {F : FormalGroup.FGL V}
    (hF : FormalGroup.IsLogarithm (F.toFormalGroup.map (algebraMap V L)) f) :
    ∃ M : FormalAModule V V, M.law = F ∧ M.IsALogarithm f ∧
      ∀ ϖ, Irreducible ϖ → M.aHeight ϖ = 1 := by
  obtain ⟨M, hMF, hM⟩ := exists_formalAModule_of_valuation hs hf hF
  refine ⟨M, hMF, hM, fun ϖ hϖ ↦ ?_⟩
  have hmem : ϖ ∈ maximalIdeal V := (mem_maximalIdeal ϖ).2 hϖ.not_isUnit
  have hs0 : s ≠ 0 := fun h ↦ hsV (h ▸ V.zero_mem)
  have hinv : s⁻¹ ∈ V := (V.mem_or_inv_mem s).resolve_left hsV
  have hprod : ϖ = ⟨s⁻¹, hinv⟩ * ⟨s * ϖ, hs ϖ hmem⟩ := Subtype.val_injective <| by
    exact (inv_mul_cancel_left₀ hs0 _).symm
  obtain h | ⟨u, hu⟩ := hϖ.isUnit_or_isUnit hprod
  · refine absurd ?_ hsV
    obtain ⟨b, hb⟩ := h.exists_right_inv
    have : s⁻¹ * (b : L) = 1 := congrArg Subtype.val hb
    rw [← inv_inv s, ← eq_inv_of_mul_eq_one_right this]
    exact b.2
  · exact aHeight_eq_one hM hf hmem (u := u) (congrArg Subtype.val hu)

end ComplementaryLemmas.FunctionalEquation
