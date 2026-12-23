/-
The LMOV invariants of a knot with a matching quiver are combinations of its DT invariants.
-/
import Canon.KnotsQuivers.Statements
import Canon.Lemmas.FoamCategories.KnotsQuivers.AdamsExponential
import Canon.Lemmas.QuiverSeries.Fields
import Canon.Lemmas.QuiverSeries.PlethysticExp
import Canon.Lemmas.QuiverSeries.Specialization

/-!
# LMOV invariants from Donaldson–Thomas invariants

The proof of `KnotsQuivers.lmov_eq_motivicDT`.
-/

noncomputable section

namespace KnotsQuivers

open Homfly Homfly.AQField
open scoped Manifold

/-- The specialised series is the motivic series at `x_i = c_i q⁻¹ x`. -/
private theorem specializedSeries_eq_subst {σ : Type*} [Fintype σ] [DecidableEq σ]
    (C : Matrix σ σ ℤ) (c : σ → AQField) :
    specializedSeries C c = MvPowerSeries.subst (fun i => PowerSeries.C (c i) * PowerSeries.X)
      ((MvPowerSeries.rescale (fun _ => (RatFunc.X : RatFunc ℚ)⁻¹) (motivicSeries C)).map ofQ) := by
  refine MvPowerSeries.ext fun e => ?_
  rw [QuiverSeries.coeff_specialize, ← PowerSeries.coeff_def (n := e ())
    (Finsupp.unique_single e ▸ by simp), coeff_specializedSeries]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [QuiverSeries.coeff_rescale_motivicSeries]
  simp [qPochhammerSelf, QuiverSeries.ofQ_X]
  ring

/-- Twisted by `q ^ |d|`, a family gives the invariants of a quiver if and only if the series
divided by `q` in every variable is its plethystic exponential. -/
private theorem isMotivicDT_twist_iff {σ : Type*} [Fintype σ] (C : Matrix σ σ ℤ)
    (Ω : (σ →₀ ℕ) → LaurentPolynomial ℤ) :
    IsMotivicDT C (fun d => LaurentPolynomial.T (d.degree : ℤ) * Ω d) ↔
      C.IsSymm ∧ (∀ i j, 0 ≤ C i j) ∧ Ω 0 = 0 ∧
        MvPowerSeries.rescale (fun _ => (RatFunc.X : RatFunc ℚ)⁻¹) (motivicSeries C) =
          plethysticExp qAdams RatFunc.X (fun _ => qAdams_ratFuncX)
            fun d => laurentToRatFunc (Ω d) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hT : ∀ n : ℕ, laurentToRatFunc (LaurentPolynomial.T (n : ℤ)) = RatFunc.X ^ n := fun n => by
    simp [laurentToRatFunc]
  have hinv : ∀ s, s ≠ 0 → qAdams s (RatFunc.X : RatFunc ℚ)⁻¹ = (RatFunc.X⁻¹) ^ s := fun s hs => by
    rw [map_inv₀, qAdams_ratFuncX hs, inv_pow]
  unfold IsMotivicDT
  rw [adamsExp_div algebraicIndependent_ratFuncX closure_range_ratFuncX qAdams
    (fun _ hs _ => qAdams_ratFuncX hs) RatFunc.X
    (fun _ => qAdams_ratFuncX)]
  simp only [map_zero, Nat.cast_zero, LaurentPolynomial.T_zero, one_mul, map_mul, hT]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, QuiverSeries.rescale_plethysticExp _ hinv]
    simp [hX]
  · have h' := congrArg (MvPowerSeries.rescale fun _ => (RatFunc.X : RatFunc ℚ)) h
    rw [MvPowerSeries.rescale_rescale,
      QuiverSeries.rescale_plethysticExp _ (fun s hs => qAdams_ratFuncX hs)] at h'
    have h1 : (fun _ : σ => (RatFunc.X : RatFunc ℚ)⁻¹) * (fun _ => RatFunc.X) = 1 :=
      funext fun _ => inv_mul_cancel₀ hX
    rwa [h1, MvPowerSeries.rescale_one, RingHom.id_apply] at h'

/-- The operations `ψ_s` raise `q` to the power `s`. -/
private theorem adams_q_pow (s : ℕ) (hs : s ≠ 0) : adams s (q : AQField) = (q : AQField) ^ s :=
  adams_var_pow s hs 1

/-- A family is that of a series if and only if, multiplied by `q⁻¹ - q`, it factorises the series
with the denominators `q ^ (-s) - q ^ s`. -/
private theorem isLMOVFamily_iff (hq : (q : AQField)⁻¹ - q ≠ 0) (P : PowerSeries AQField)
    (f : ℕ → AQField) :
    IsLMOVFamily P f ↔ f 0 = 0 ∧
      P = plethysticExp adams (q : AQField) adams_q_pow fun d =>
        ((q : AQField)⁻¹ - q) * f (d ()) := by
  have e : (PowerSeries.mk f : MvPowerSeries Unit AQField) =
      fun d => ((q : AQField)⁻¹ - q) * f (d ()) / ((q : AQField)⁻¹ - q) := by
    funext d
    rw [mul_div_cancel_left₀ _ hq]
    rfl
  unfold IsLMOVFamily
  rw [e, adamsExp_div algebraicIndependent_var closure_range_var adams adams_var_pow _ adams_q_pow]

/-- Route: departs from the citation of Efimov's theorem, proved by him through the cohomological
Hall algebra: integrality is `QuiverSeries.IsMotivic.laurentPolynomial_of_plethysticExp`, from
the functional equations of the motivic series (`QuiverSeries.isMotivic_motivicSeries`) by
congruences modulo prime powers and values at roots of unity
(`QuiverSeries.IsMotivic.exists_laurentPolynomial`). The substitution of the source is
`QuiverSeries.specialize_exp_subst` with `QuiverSeries.specialize_plethysticSum`, and both
factorisations are unique by `QuiverSeries.existsUnique_plethysticExp`, applied through
`KnotsQuivers.adamsExp_div`. -/
theorem lmov_eq_motivicDT_proved {m : ℕ} (C : Matrix (Fin m) (Fin m) ℕ) (hC : C.IsSymm)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (P : ℕ → AQField)
    (_hP : IsSymmetricColouredHomfly K P) (α l : Fin m → ℤ)
    (h : specializedSeries (C.map Nat.cast)
        (fun i => ((a ^ α i * q ^ l i : AQFieldˣ) : AQField)) = PowerSeries.mk P) :
    (∃! Ω : (Fin m →₀ ℕ) → LaurentPolynomial ℤ,
      IsMotivicDT (C.map Nat.cast : Matrix (Fin m) (Fin m) ℤ)
        (fun d => LaurentPolynomial.T (d.degree : ℤ) * Ω d)) ∧
      (∃! f, IsLMOVFamily (PowerSeries.mk P) f) ∧
      ∀ (Ω : (Fin m →₀ ℕ) → LaurentPolynomial ℤ) (f : ℕ → AQField),
        IsMotivicDT (C.map Nat.cast : Matrix (Fin m) (Fin m) ℤ)
          (fun d => LaurentPolynomial.T (d.degree : ℤ) * Ω d) →
        IsLMOVFamily (PowerSeries.mk P) f → ∀ r : ℕ, 1 ≤ r →
          (((q : AQField)⁻¹ - q) * f r = ∑ d ∈ (Finset.univ : Finset (Fin m)).finsuppAntidiag r,
            ((a ^ (∑ i, α i * d i) * q ^ (∑ i, l i * d i) : AQFieldˣ) : AQField) *
              LaurentPolynomial.eval₂ (Int.castRingHom AQField) q (Ω d)) ∧
          (∃ N, IsLMOVInvariants (f r) (-N)) ∧
          ∀ N, IsLMOVInvariants (f r) (-N) → ∀ i j : ℤ,
            N (i, j) = ((∑ d ∈ (Finset.univ : Finset (Fin m)).finsuppAntidiag r with
              ∑ k, α k * d k = i, (Ω d).coeff (j - ∑ k, l k * d k) : ℤ) : ℚ) := by
  classical
  set Cz : Matrix (Fin m) (Fin m) ℤ := C.map Nat.cast with hCz
  set c : Fin m → AQField := fun i => ((a ^ α i * q ^ l i : AQFieldˣ) : AQField) with hcdef
  have hCs : Cz.IsSymm := hC.map _
  have hM := QuiverSeries.isMotivic_motivicSeries hCs
  have hinj := QuiverSeries.evalAt_ratFuncX_injective
  have hq : (RatFunc.X : RatFunc ℚ)⁻¹ - RatFunc.X ≠ 0 := by
    rw [sub_ne_zero]
    intro h0
    apply QuiverSeries.pow_ne_one_of_injective hinj two_ne_zero
    change (RatFunc.X : RatFunc ℚ) ^ 2 = 1
    rw [sq]; nth_rw 1 [← h0]; exact inv_mul_cancel₀ RatFunc.X_ne_zero
  have hq' : ((q : AQField))⁻¹ - q ≠ 0 := by
    rw [← QuiverSeries.ofQ_X, ← map_inv₀, ← map_sub]
    exact (map_ne_zero _).2 hq
  obtain ⟨F, ⟨hF0, hF⟩, hFu⟩ := QuiverSeries.existsUnique_plethysticExp (ψ := qAdams)
    (q := RatFunc.X) (fun _ => qAdams_ratFuncX) QuiverSeries.qAdams_one hq hM.constantCoeff
  have hint : ∀ d, ∃ Ω : LaurentPolynomial ℤ, F d = laurentToRatFunc Ω := fun d => by
    rw [QuiverSeries.laurentToRatFunc_eq]
    rcases eq_or_ne d 0 with rfl | hd
    · exact ⟨0, by rw [hF0, map_zero]⟩
    · exact hM.laurentPolynomial_of_plethysticExp hinj QuiverSeries.qAdams_qAdams
        QuiverSeries.qAdams_one (fun _ => qAdams_ratFuncX) hF hd
  choose Ω₀ hΩ₀ using hint
  have hlinj : Function.Injective laurentToRatFunc := by
    rw [QuiverSeries.laurentToRatFunc_eq]; exact hinj
  have hΩ₀DT : IsMotivicDT Cz fun d => LaurentPolynomial.T (d.degree : ℤ) * Ω₀ d :=
    (isMotivicDT_twist_iff Cz Ω₀).2
      ⟨hCs, fun i j => by simp [hCz], hlinj (by rw [map_zero, ← hΩ₀, hF0]),
        by simpa only [← hΩ₀] using hF⟩
  have hmk : MvPowerSeries.subst (fun i => PowerSeries.C (c i) * PowerSeries.X)
      ((MvPowerSeries.rescale (fun _ => (RatFunc.X : RatFunc ℚ)⁻¹) (motivicSeries Cz)).map ofQ) =
        PowerSeries.mk P := (specializedSeries_eq_subst Cz c).symm.trans h
  have hP1 : MvPowerSeries.constantCoeff (PowerSeries.mk P : MvPowerSeries Unit AQField) = 1 := by
    rw [← hmk, QuiverSeries.constantCoeff_specialize, hM.constantCoeff, map_one]
  obtain ⟨G, ⟨hG0, hG⟩, hGu⟩ := QuiverSeries.existsUnique_plethysticExp (ψ := adams)
    (q := (q : AQField)) adams_q_pow QuiverSeries.adams_one hq' hP1
  have hsingle : ∀ e : Unit →₀ ℕ, Finsupp.single () (e ()) = e := fun e =>
    (Finsupp.unique_single e).symm
  have hfam : ∀ g : ℕ → AQField, g 0 = 0 → (PowerSeries.mk P : PowerSeries AQField) =
      plethysticExp adams (q : AQField) adams_q_pow (fun e : Unit →₀ ℕ => g (e ())) →
      ∀ e, g (e ()) = G e := fun g hg0 hg e =>
    congrFun (hGu (fun e => g (e ())) ⟨by simpa using hg0, hg⟩) e
  have hfam' : ∀ f, IsLMOVFamily (PowerSeries.mk P) f → ∀ e,
      ((q : AQField)⁻¹ - q) * f (e ()) = G e := fun f hf =>
    hfam (fun r => ((q : AQField)⁻¹ - q) * f r) (by simp [hf.1])
      ((isLMOVFamily_iff hq' _ f).1 hf).2
  refine ⟨⟨Ω₀, hΩ₀DT, fun Ω hΩ => ?_⟩,
    ⟨fun r => G (Finsupp.single () r) / ((q : AQField)⁻¹ - q), ?_, ?_⟩, ?_⟩
  · funext d
    refine hlinj ?_
    rw [← hΩ₀]
    have hΩ' := (isMotivicDT_twist_iff Cz Ω).1 hΩ
    exact congrFun (hFu (fun d => laurentToRatFunc (Ω d)) ⟨by simp [hΩ'.2.2.1], hΩ'.2.2.2⟩) d
  · refine (isLMOVFamily_iff hq' _ _).2 ⟨by simp [hG0], ?_⟩
    simpa only [mul_div_cancel₀ _ hq', hsingle] using hG
  · intro f hf
    funext r
    rw [eq_div_iff hq', mul_comm]
    simpa using hfam' f hf (Finsupp.single () r)
  intro Ω f hΩ hf r hr
  replace hΩ := (isMotivicDT_twist_iff Cz Ω).1 hΩ
  -- the collected family solves the factorisation of the series of the knot
  let g : ℕ → AQField := fun r => if r = 0 then 0 else
      ∑ d ∈ (Finset.univ : Finset (Fin m)).finsuppAntidiag r,
        (∏ i, c i ^ d i) * ofQ (laurentToRatFunc (Ω d))
  have hcol : (PowerSeries.mk P : PowerSeries AQField) =
      plethysticExp adams (q : AQField) adams_q_pow (fun e : Unit →₀ ℕ => g (e ())) := by
    rw [← hmk, hΩ.2.2.2, plethysticExp,
      QuiverSeries.specialize_exp_subst _ _ (QuiverSeries.constantCoeff_plethysticSum _),
      QuiverSeries.specialize_plethysticSum ofQ
        (fun s x hs => QuiverSeries.adams_ofQ s x hs) c
        (fun s i hs => QuiverSeries.adams_monomial hs _ _),
      QuiverSeries.ofQ_X, plethysticExp]
    congr 2
    funext e
    simp only [g]
    split_ifs with he
    · rw [he, Finset.finsuppAntidiag_zero, Finset.sum_singleton, hΩ.2.2.1]
      simp
    · rfl
  have hc : ∀ d : Fin m →₀ ℕ, ∏ i, c i ^ d i =
      ((a ^ (∑ i, α i * d i) * q ^ (∑ i, l i * d i) : AQFieldˣ) : AQField) := fun d => by
    simp only [hcdef, ← Units.val_pow_eq_pow_val, ← Units.coe_prod, mul_pow,
      Finset.prod_mul_distrib, QuiverSeries.prod_zpow_pow]
  have hfr : ((q : AQField)⁻¹ - q) * f r = ∑ d ∈ (Finset.univ : Finset (Fin m)).finsuppAntidiag r,
      ((a ^ (∑ i, α i * d i) * q ^ (∑ i, l i * d i) : AQFieldˣ) : AQField) *
        LaurentPolynomial.eval₂ (Int.castRingHom AQField) q (Ω d) := by
    have e := (hfam' f hf (Finsupp.single () r)).trans
      (hfam g (if_pos rfl) hcol (Finsupp.single () r)).symm
    simpa [g, Nat.one_le_iff_ne_zero.mp hr, hc, QuiverSeries.ofQ_laurentToRatFunc] using e
  let N₀ : ℤ × ℤ →₀ ℚ := ∑ d ∈ (Finset.univ : Finset (Fin m)).finsuppAntidiag r,
    (Ω d).coeff.sum fun j z => Finsupp.single (∑ k, α k * d k, (∑ k, l k * d k) + j) (z : ℚ)
  have hiff : ∀ N, IsLMOVInvariants (f r) (-N) ↔
      ((q : AQField)⁻¹ - q) * f r =
        N.sum fun ij x => x • ((a ^ ij.1 * q ^ ij.2 : AQFieldˣ) : AQField) := fun N => by
    change f r = Finsupp.linearCombination ℚ
      (fun ij : ℤ × ℤ => ((a ^ ij.1 * q ^ ij.2 : AQFieldˣ) : AQField)) (-N) / _ ↔ _
    rw [map_neg, ← neg_sub ((q : AQField))⁻¹, neg_div_neg_eq, eq_div_iff hq', mul_comm]
    rfl
  have hN₀ : IsLMOVInvariants (f r) (-N₀) := by
    have e : ∀ N : ℤ × ℤ →₀ ℚ, (N.sum fun ij x =>
        x • ((a ^ ij.1 * q ^ ij.2 : AQFieldˣ) : AQField)) =
      Finsupp.linearCombination ℚ
        (fun ij : ℤ × ℤ => ((a ^ ij.1 * q ^ ij.2 : AQFieldˣ) : AQField)) N := fun N => rfl
    rw [hiff, e, hfr, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_finsuppSum, QuiverSeries.eval₂_eq_sum, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun j _ => ?_
    rw [Finsupp.linearCombination_single]
    rw [QuiverSeries.intCast_smul]
    simp [zpow_add]
    ring
  refine ⟨hfr, ⟨N₀, hN₀⟩, fun N hN i j => ?_⟩
  rw [hiff] at hN hN₀
  rw [(by
    refine QuiverSeries.linearIndependent_monomial.finsuppLinearCombination_injective ?_
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    exact hN.symm.trans hN₀ : N = N₀)]
  simp only [N₀, Finsupp.finsetSum_apply, Finsupp.sum_apply, Int.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finsupp.sum_eq_single (j - ∑ k, l k * d k)]
  · split_ifs with hd
    · simp [hd]
    · simp [hd]
  · intro b _ hb
    rw [Finsupp.single_apply, if_neg]
    rintro h0
    simp only [Prod.mk.injEq] at h0
    omega
  · simp

end KnotsQuivers
