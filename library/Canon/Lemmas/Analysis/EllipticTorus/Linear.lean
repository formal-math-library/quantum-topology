/-
Linearity, finite approximation and scalar cut-offs for coefficient families on the torus.
-/
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Canon.Lemmas.Analysis.EllipticTorus.Estimate

/-!
# Cut-offs on coefficient families

Finitely supported families are dense in every Sobolev norm, so identities between bounded
additive maps are decided on single modes.  This gives that multiplication by a scalar function
commutes with the coefficients of a system, and commutes with the system up to one order less.

## Main definitions

* `EllipticTorus.scalarKer`: the kernel of multiplication by a scalar function.
* `EllipticTorus.Localises`: the first cut-off does not see what the second one removes.

## Main results

* `EllipticTorus.eq_zero_of_single`: a bounded additive map vanishing on single modes vanishes.
* `EllipticTorus.conv_scalarKer_comm`: scalar multiplications commute with convolutions.
* `EllipticTorus.sobNorm_cutoff_commutator_le`: the commutator with a derivative.
* `EllipticTorus.Localises.conv_deriv`: locality for families of finite norm.
-/

open scoped ENNReal NNReal Topology
open MeasureTheory Filter

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]
variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]

/-- A family has norm zero exactly when it vanishes. -/
theorem sobNorm_eq_zero_iff {s : ℤ} {c : (ι → ℤ) → V} : sobNorm s c = 0 ↔ c = 0 := by
  refine ⟨fun h => funext fun n => ?_, fun h => h ▸ sobNorm_zero s⟩
  have h1 := le_ellTwo (fun m => ENNReal.ofReal (weight m ^ s) * ‖c m‖ₑ) n
  rw [← sobNorm, h, nonpos_iff_eq_zero, mul_eq_zero] at h1
  simpa [(zpow_pos (weight_pos n) s).not_ge] using h1

/-- A single mode has finite norm. -/
theorem sobNorm_single_ne_top [DecidableEq ι] (s : ℤ) (p : ι → ℤ) (v : V) :
    sobNorm s (Pi.single p v : (ι → ℤ) → V) ≠ ⊤ := by
  rw [sobNorm, ellTwo, tsum_eq_single p fun n hn => by simp [hn]]
  exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.rpow_ne_top_of_nonneg zero_le_two
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top))

/-- The finite parts of a family of finite norm converge to it. -/
theorem tendsto_sobNorm_sub_sum_single [DecidableEq ι] {s : ℤ} {c : (ι → ℤ) → V}
    (hc : sobNorm s c ≠ ⊤) :
    Tendsto (fun F : Finset (ι → ℤ) => sobNorm s (c - ∑ p ∈ F, Pi.single p (c p))) atTop
      (𝓝 0) := by
  set f : (ι → ℤ) → ℝ≥0∞ := fun n => (ENNReal.ofReal (weight n ^ s) * ‖c n‖ₑ) ^ (2 : ℝ)
  have hf : ∑' n, f n ≠ ⊤ := fun h => hc (by
    show (∑' n, f n) ^ (1 / 2 : ℝ) = ⊤
    rw [h]; exact ENNReal.top_rpow_of_pos (by norm_num))
  have h0 : Tendsto (fun F : Finset (ι → ℤ) => (∑' n : { n // n ∉ F }, f n) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    simpa [ENNReal.zero_rpow_of_pos, Function.comp_def] using
      (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp
        (ENNReal.tendsto_tsum_compl_atTop_zero hf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun F => bot_le)
    fun F => ?_
  refine ENNReal.rpow_le_rpow (le_of_eq ?_) (by norm_num)
  rw [show (∑' n : { n // n ∉ F }, f n) = ∑' n, ({n | n ∉ F} : Set _).indicator f n from
    tsum_subtype {n | n ∉ F} f]
  refine tsum_congr fun n => ?_
  by_cases hn : n ∈ F <;> simp [hn, f, Finset.sum_apply, Finset.sum_pi_single]

/-- A bounded additive map that kills the single modes is zero on families of finite norm. -/
theorem eq_zero_of_single [DecidableEq ι] {s t : ℤ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {G : ((ι → ℤ) → V) → (ι → ℤ) → W}
    (hadd : ∀ c d, sobNorm s c ≠ ⊤ → sobNorm s d ≠ ⊤ → G (c + d) = G c + G d)
    (hbound : ∀ c, sobNorm s c ≠ ⊤ → sobNorm t (G c) ≤ C * sobNorm s c)
    (hsingle : ∀ p v, G (Pi.single p v) = 0) {c : (ι → ℤ) → V} (hc : sobNorm s c ≠ ⊤) :
    G c = 0 := by
  have hG0 : G 0 = 0 := sobNorm_eq_zero_iff.1 (nonpos_iff_eq_zero.1
    ((hbound 0 (by simp)).trans_eq (by simp)) : sobNorm t (G 0) = 0)
  have hfin : ∀ F : Finset (ι → ℤ), sobNorm s (∑ p ∈ F, Pi.single p (c p)) ≠ ⊤ ∧
      G (∑ p ∈ F, Pi.single p (c p)) = 0 := fun F => by
    induction F using Finset.induction_on with
    | empty => simp [hG0]
    | insert a F ha ih =>
      rw [Finset.sum_insert ha]
      refine ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨sobNorm_single_ne_top _ _ _, ih.1⟩)
        (sobNorm_add_le _ _ _), ?_⟩
      rw [hadd _ _ (sobNorm_single_ne_top _ _ _) ih.1, hsingle, ih.2, add_zero]
  have hle : ∀ F : Finset (ι → ℤ),
      sobNorm t (G c) ≤ C * sobNorm s (c - ∑ p ∈ F, Pi.single p (c p)) := fun F => by
    have hd : sobNorm s (c - ∑ p ∈ F, Pi.single p (c p)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hc, (hfin F).1⟩) (sobNorm_sub_le _ _ _)
    have := hadd _ _ hd (hfin F).1
    rw [sub_add_cancel, (hfin F).2, add_zero] at this
    exact this ▸ hbound _ hd
  have hlim : Tendsto (fun F : Finset (ι → ℤ) =>
      C * sobNorm s (c - ∑ p ∈ F, Pi.single p (c p))) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (tendsto_sobNorm_sub_sum_single hc) (Or.inr hC)
  exact sobNorm_eq_zero_iff.1 (nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim hle))

variable [NormedSpace ℂ V] [NormedSpace ℂ W]

/-- The derivative of a sum of families. -/
theorem deriv_add (α : ι → ℕ) (c d : (ι → ℤ) → V) :
    deriv α (c + d) = deriv α c + deriv α d :=
  funext fun _ => smul_add _ _ _

/-- The derivative of a single mode. -/
theorem deriv_single [DecidableEq ι] (α : ι → ℕ) (p : ι → ℤ) (v : V) :
    deriv α (Pi.single p v) = Pi.single p (monomial α p • v) := by
  funext n
  by_cases h : n = p
  · subst h; simp [deriv]
  · simp [deriv, h]

/-- A derivative of a family of finite norm has finite norm. -/
theorem sobNorm_deriv_ne_top {s : ℤ} {d : ℕ} {α : ι → ℕ} (hd : degree α ≤ d)
    {c : (ι → ℤ) → V} (hc : sobNorm (s + d) c ≠ ⊤) : sobNorm s (deriv α c) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc) (sobNorm_deriv_le s hd c)

/-- The kernel of the multiplication by a scalar function. -/
def scalarKer (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] (χ : (ι → ℤ) → ℂ) :
    (ι → ℤ) → V →L[ℂ] V :=
  fun k => χ k • ContinuousLinearMap.id ℂ V

omit [Fintype ι] in
/-- The convolution with a scalar kernel. -/
theorem conv_scalarKer_apply (χ : (ι → ℤ) → ℂ) (c : (ι → ℤ) → V) (n : ι → ℤ) :
    conv (scalarKer V χ) c n = ∑' m, χ (n - m) • c m := rfl

/-- The weighted sum of a scalar kernel. -/
theorem kerNorm_scalarKer_le (r : ℕ) (χ : (ι → ℤ) → ℂ) :
    kerNorm r (scalarKer V χ) ≤ kerNorm r χ := by
  refine ENNReal.tsum_le_tsum fun k => mul_le_mul' le_rfl ?_
  rw [scalarKer, enorm_smul]
  refine mul_le_of_le_one_right' ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 ContinuousLinearMap.norm_id_le

/-- A scalar kernel of finite weighted sum. -/
theorem kerNorm_scalarKer_ne_top {r : ℕ} {χ : (ι → ℤ) → ℂ} (h : kerNorm r χ ≠ ⊤) :
    kerNorm r (scalarKer V χ) ≠ ⊤ :=
  ne_top_of_le_ne_top h (kerNorm_scalarKer_le r χ)

/-- A convolution of finite data has finite norm. -/
theorem sobNorm_conv_ne_top {s : ℤ} {b : (ι → ℤ) → V →L[ℂ] W} {c : (ι → ℤ) → V}
    (hb : kerNorm s.natAbs b ≠ ⊤) (hc : sobNorm s c ≠ ⊤) : sobNorm s (conv b c) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hb hc) (sobNorm_conv_le s b c)

/-- The convolution with a single mode. -/
theorem conv_single [DecidableEq ι] (b : (ι → ℤ) → V →L[ℂ] W) (p : ι → ℤ) (v : V)
    (n : ι → ℤ) : conv b (Pi.single p v) n = b (n - p) v := by
  rw [conv, tsum_eq_single p fun m hm => by simp [hm]]
  simp

variable [CompleteSpace W]

/-- Convolution is additive on families of finite norm. -/
theorem conv_add {s : ℤ} {b : (ι → ℤ) → V →L[ℂ] W} (hb : kerNorm s.natAbs b ≠ ⊤)
    {c d : (ι → ℤ) → V} (hc : sobNorm s c ≠ ⊤) (hd : sobNorm s d ≠ ⊤) :
    conv b (c + d) = conv b c + conv b d := by
  funext n
  simp only [conv, Pi.add_apply, map_add]
  exact (summable_conv hb hc n).tsum_add (summable_conv hb hd n)

/-- Multiplication by a scalar commutes with a convolution by operators. -/
theorem conv_scalarKer_comm [CompleteSpace V] {s : ℤ} {χ : (ι → ℤ) → ℂ}
    {b : (ι → ℤ) → V →L[ℂ] W} (hχ : kerNorm s.natAbs χ ≠ ⊤) (hb : kerNorm s.natAbs b ≠ ⊤)
    {c : (ι → ℤ) → V} (hc : sobNorm s c ≠ ⊤) :
    conv b (conv (scalarKer V χ) c) = conv (scalarKer W χ) (conv b c) := by
  classical
  have hV := kerNorm_scalarKer_ne_top (V := V) hχ
  have hW := kerNorm_scalarKer_ne_top (V := W) hχ
  refine sub_eq_zero.1 (eq_zero_of_single (s := s) (t := s)
    (G := fun c => conv b (conv (scalarKer V χ) c) - conv (scalarKer W χ) (conv b c))
    (C := kerNorm s.natAbs b * kerNorm s.natAbs (scalarKer V χ) +
      kerNorm s.natAbs (scalarKer W χ) * kerNorm s.natAbs b)
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hb hV, ENNReal.mul_ne_top hW hb⟩)
    (fun c d hc hd => ?_) (fun c _ => ?_) (fun p v => ?_) hc)
  · rw [conv_add hV hc hd, conv_add hb (sobNorm_conv_ne_top hV hc) (sobNorm_conv_ne_top hV hd),
      conv_add hb hc hd, conv_add hW (sobNorm_conv_ne_top hb hc) (sobNorm_conv_ne_top hb hd)]
    abel
  · refine (sobNorm_sub_le _ _ _).trans ?_
    rw [add_mul, mul_assoc, mul_assoc]
    exact add_le_add ((sobNorm_conv_le _ _ _).trans (mul_le_mul' le_rfl (sobNorm_conv_le _ _ _)))
      ((sobNorm_conv_le _ _ _).trans (mul_le_mul' le_rfl (sobNorm_conv_le _ _ _)))
  · funext n
    have e1 : conv (scalarKer V χ) (Pi.single p v) = fun m => χ (m - p) • v :=
      funext fun m => conv_single _ p v m
    have e2 : conv b (Pi.single p v) = fun m => b (m - p) v :=
      funext fun m => conv_single _ p v m
    show conv b _ n - conv (scalarKer W χ) _ n = 0
    rw [e1, e2, sub_eq_zero, conv, conv_scalarKer_apply,
      ← (Equiv.subLeft (n + p)).tsum_eq (fun m => χ (n - m) • b (m - p) v)]
    refine tsum_congr fun m => ?_
    simp only [Equiv.subLeft_apply, map_smul]
    congr 2 <;> abel_nf

omit [CompleteSpace W] in
/-- A constant coefficient commutes with multiplication by a scalar. -/
theorem map_conv_scalarKer [CompleteSpace V] {s : ℤ} {χ : (ι → ℤ) → ℂ}
    (hχ : kerNorm s.natAbs χ ≠ ⊤) (T : V →L[ℂ] W) {c : (ι → ℤ) → V} (hc : sobNorm s c ≠ ⊤) :
    (fun n => T (conv (scalarKer V χ) c n)) = conv (scalarKer W χ) fun n => T (c n) := by
  funext n
  rw [conv_scalarKer_apply]
  refine (T.map_tsum (summable_conv (kerNorm_scalarKer_ne_top hχ) hc n)).trans ?_
  exact tsum_congr fun m => map_smul T _ _

omit [CompleteSpace W] in
/-- Multipliers of one degree vary by one order less. -/
theorem norm_monomial_sub_le (α : ι → ℕ) (n m : ι → ℤ) :
    ‖monomial α n - monomial α m‖ ≤ degree α * (2 * Real.pi) ^ degree α *
      weight (n - m) ^ degree α * weight m ^ ((degree α : ℤ) - 1) := by
  classical
  set a : ℝ := 2 * Real.pi
  set d := weight (n - m)
  set w := weight m
  have ha : 0 < a := by positivity
  have hd : 1 ≤ d := one_le_weight _
  have hw : 1 ≤ w := one_le_weight _
  set z : (ι → ℤ) → ι → ℂ := fun k i => 2 * Real.pi * Complex.I * (k i : ℂ)
  have hz : ∀ k i, ‖z k i‖ ≤ a * weight k := fun k i => by
    have h : |(k i : ℝ)| ≤ weight k :=
      (Finset.single_le_sum (f := fun j => |(k j : ℝ)|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    simpa [z, a, abs_of_pos Real.pi_pos] using mul_le_mul_of_nonneg_left h ha.le
  have hzd : ∀ i, ‖z n i - z m i‖ ≤ a * d := fun i => by
    refine le_trans (le_of_eq ?_) (hz (n - m) i)
    simp [z, mul_sub]
  have hpow : ∀ i (k : ℕ), ‖z n i ^ k - z m i ^ k‖ ≤ k * a ^ k * d ^ k * w ^ ((k : ℤ) - 1) := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : ‖z n i ^ k‖ ≤ (a * (d * w)) ^ k := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hz n i).trans
          (mul_le_mul_of_nonneg_left (weight_le_mul n m) ha.le)) k
      have e : z n i ^ (k + 1) - z m i ^ (k + 1) =
          z n i ^ k * (z n i - z m i) + (z n i ^ k - z m i ^ k) * z m i := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      refine (add_le_add (mul_le_mul h1 (hzd i) (norm_nonneg _) (by positivity))
        (mul_le_mul ih (hz m i) (norm_nonneg _) (by positivity))).trans ?_
      have hwk : w ^ ((k : ℤ) - 1) * w = w ^ (k : ℤ) := by
        rw [← zpow_add_one₀ (by positivity : w ≠ 0)]; ring_nf
      have hd1 : d ^ k ≤ d ^ (k + 1) := pow_le_pow_right₀ hd (by omega)
      rw [show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by push_cast; ring]
      calc (a * (d * w)) ^ k * (a * d) + k * a ^ k * d ^ k * w ^ ((k : ℤ) - 1) * (a * w)
          = a ^ (k + 1) * d ^ (k + 1) * w ^ (k : ℤ) + k * a ^ (k + 1) * d ^ k * w ^ (k : ℤ) := by
            rw [zpow_natCast] at hwk ⊢
            linear_combination (k * a ^ (k + 1) * d ^ k) * hwk
        _ ≤ a ^ (k + 1) * d ^ (k + 1) * w ^ (k : ℤ) +
            k * a ^ (k + 1) * d ^ (k + 1) * w ^ (k : ℤ) := by gcongr
        _ = _ := by push_cast; ring
  suffices ∀ S : Finset ι, ‖∏ i ∈ S, z n i ^ α i - ∏ i ∈ S, z m i ^ α i‖ ≤
      (∑ i ∈ S, α i : ℕ) * a ^ (∑ i ∈ S, α i) * d ^ (∑ i ∈ S, α i) *
        w ^ (((∑ i ∈ S, α i : ℕ) : ℤ) - 1) from this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    set k := α i
    set K := ∑ j ∈ S, α j
    have e : z n i ^ k * ∏ j ∈ S, z n j ^ α j - z m i ^ k * ∏ j ∈ S, z m j ^ α j =
        (z n i ^ k - z m i ^ k) * ∏ j ∈ S, z n j ^ α j +
          z m i ^ k * (∏ j ∈ S, z n j ^ α j - ∏ j ∈ S, z m j ^ α j) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖∏ j ∈ S, z n j ^ α j‖ ≤ (a * (d * w)) ^ K := by
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hz n j).trans
          (mul_le_mul_of_nonneg_left (weight_le_mul n m) ha.le)) _
    have h2 : ‖z m i ^ k‖ ≤ (a * w) ^ k := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hz m i) k
    refine (add_le_add (mul_le_mul (hpow i k) h1 (norm_nonneg _) (by positivity))
      (mul_le_mul h2 ih (norm_nonneg _) (by positivity))).trans ?_
    have hwk : ∀ p q : ℕ, w ^ p * w ^ ((q : ℤ) - 1) = w ^ (((p + q : ℕ) : ℤ) - 1) := fun p q => by
      rw [← zpow_natCast, ← zpow_add₀ (by positivity : w ≠ 0)]; push_cast; ring_nf
    calc k * a ^ k * d ^ k * w ^ ((k : ℤ) - 1) * (a * (d * w)) ^ K +
          (a * w) ^ k * (K * a ^ K * d ^ K * w ^ ((K : ℤ) - 1))
        = k * a ^ (k + K) * d ^ (k + K) * (w ^ K * w ^ ((k : ℤ) - 1)) +
          K * a ^ (k + K) * d ^ K * (w ^ k * w ^ ((K : ℤ) - 1)) := by ring
      _ ≤ k * a ^ (k + K) * d ^ (k + K) * (w ^ K * w ^ ((k : ℤ) - 1)) +
          K * a ^ (k + K) * d ^ (k + K) * (w ^ k * w ^ ((K : ℤ) - 1)) := by
          gcongr; first | assumption | omega
      _ = _ := by rw [hwk, hwk, add_comm K k]; push_cast; ring

/-- A derivative commutes with a cut-off up to one order less. -/
theorem sobNorm_cutoff_commutator_le [CompleteSpace V] (s : ℤ) {χ : (ι → ℤ) → ℂ}
    (hχ : ∀ r, kerNorm r χ ≠ ⊤) {d : ℕ} {α : ι → ℕ} (hα : degree α ≤ d) {c : (ι → ℤ) → V}
    (hc : sobNorm (s + d - 1) c ≠ ⊤) :
    sobNorm s (deriv α (conv (scalarKer V χ) c) - conv (scalarKer V χ) (deriv α c)) ≤
      ENNReal.ofReal (d * (2 * Real.pi) ^ d) * kerNorm (s.natAbs + d) χ *
        sobNorm (s + d - 1) c := by
  have h1 := conv_smul (s := s + d - 1) (t := s - 1) (b := scalarKer V χ) (c := c) (monomial α)
    (kerNorm_scalarKer_ne_top (hχ _)) hc (kerNorm_scalarKer_ne_top (hχ _))
    (sobNorm_deriv_ne_top hα (by rwa [show s - 1 + (d : ℤ) = s + d - 1 by ring]))
  rw [show deriv α (conv (scalarKer V χ) c) = fun n => monomial α n • conv (scalarKer V χ) c n
    from rfl, h1, show deriv α c = fun m => monomial α m • c m from rfl, add_sub_cancel_left]
  refine (sobNorm_commutator_le (s := s) (t := s + d - 1) (p := d)
    (C := d * (2 * Real.pi) ^ d) (by positivity) _ (fun n m => ?_) _ c).trans
      (mul_le_mul' (mul_le_mul' le_rfl (kerNorm_scalarKer_le _ _)) le_rfl)
  rw [show s + (d : ℤ) - 1 = s + ((d : ℤ) - 1) by ring, zpow_add₀ (weight_pos m).ne']
  have hp : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  calc weight m ^ s * ‖monomial α n - monomial α m‖
      ≤ weight m ^ s * (d * (2 * Real.pi) ^ d * weight (n - m) ^ d *
          weight m ^ ((d : ℤ) - 1)) := by
        refine mul_le_mul_of_nonneg_left ((norm_monomial_sub_le α n m).trans ?_)
          (zpow_nonneg (weight_pos m).le _)
        have := one_le_weight (n - m)
        have := weight_pos (n - m)
        have := weight_pos m
        refine mul_le_mul (mul_le_mul (mul_le_mul (Nat.cast_le.2 hα) (pow_le_pow_right₀ hp hα)
          (by positivity) (by positivity)) (pow_le_pow_right₀ (one_le_weight _) hα)
          (by positivity) (by positivity))
          (zpow_le_zpow_right₀ (one_le_weight m) (by omega)) (by positivity) (by positivity)
    _ = d * (2 * Real.pi) ^ d * weight (n - m) ^ d *
          (weight m ^ s * weight m ^ ((d : ℤ) - 1)) := by ring

/-- The cut-off `χ` does not see what the cut-off `θ` removes, also after a derivative. -/
def Localises [DecidableEq ι] (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (χ θ : (ι → ℤ) → ℂ) : Prop :=
  ∀ (α : ι → ℕ) (p : ι → ℤ) (v : V),
    conv (scalarKer V χ) (deriv α (conv (scalarKer V θ) (Pi.single p v))) =
      conv (scalarKer V χ) (deriv α (Pi.single p v))

/-- Locality on families of finite norm. -/
theorem Localises.conv_deriv [DecidableEq ι] [CompleteSpace V] {χ θ : (ι → ℤ) → ℂ}
    (h : Localises V χ θ) (hχ : ∀ r, kerNorm r χ ≠ ⊤) (hθ : ∀ r, kerNorm r θ ≠ ⊤)
    (α : ι → ℕ) {s : ℤ} {c : (ι → ℤ) → V} (hc : sobNorm s c ≠ ⊤) :
    conv (scalarKer V χ) (deriv α (conv (scalarKer V θ) c)) =
      conv (scalarKer V χ) (deriv α c) := by
  set t : ℤ := s - degree α
  have hst : t + (degree α : ℤ) = s := sub_add_cancel _ _
  have hV := fun r => kerNorm_scalarKer_ne_top (V := V) (hχ r)
  have hθV := fun r => kerNorm_scalarKer_ne_top (V := V) (hθ r)
  have hd : ∀ x : (ι → ℤ) → V, sobNorm s x ≠ ⊤ → sobNorm t (deriv α x) ≠ ⊤ := fun x hx =>
    sobNorm_deriv_ne_top le_rfl (by rwa [hst])
  refine sub_eq_zero.1 (eq_zero_of_single (s := s) (t := t)
    (G := fun c => conv (scalarKer V χ) (deriv α (conv (scalarKer V θ) c)) -
      conv (scalarKer V χ) (deriv α c))
    (C := kerNorm t.natAbs (scalarKer V χ) * ENNReal.ofReal ((2 * Real.pi) ^ degree α) *
      (kerNorm s.natAbs (scalarKer V θ) + 1))
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (hV _) ENNReal.ofReal_ne_top)
      (ENNReal.add_ne_top.2 ⟨hθV _, ENNReal.one_ne_top⟩))
    (fun c d hc hd' => ?_) (fun c _ => ?_) (fun p v => sub_eq_zero.2 (h α p v)) hc)
  · rw [conv_add (hθV _) hc hd', deriv_add, deriv_add,
      conv_add (hV _) (hd _ (sobNorm_conv_ne_top (hθV _) hc))
        (hd _ (sobNorm_conv_ne_top (hθV _) hd')), conv_add (hV _) (hd _ hc) (hd _ hd')]
    abel
  · have hb : ∀ x : (ι → ℤ) → V, sobNorm t (conv (scalarKer V χ) (deriv α x)) ≤
        kerNorm t.natAbs (scalarKer V χ) * ENNReal.ofReal ((2 * Real.pi) ^ degree α) *
          sobNorm s x := fun x => by
      rw [mul_assoc, ← hst]
      exact (sobNorm_conv_le _ _ _).trans (mul_le_mul' le_rfl (sobNorm_deriv_le _ le_rfl x))
    refine (sobNorm_sub_le _ _ _).trans ((add_le_add (hb _) (hb c)).trans ?_)
    rw [mul_assoc _ (_ + (1 : ℝ≥0∞)), add_mul, one_mul, mul_add]
    exact add_le_add (mul_le_mul' le_rfl (sobNorm_conv_le _ _ _)) le_rfl

end EllipticTorus
