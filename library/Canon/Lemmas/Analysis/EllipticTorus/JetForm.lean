/-
Forms bounded by finitely many derivatives and their coefficient families on the torus.
-/
import Canon.Lemmas.Analysis.EllipticTorus.Freeze
import Canon.Lemmas.Analysis.EllipticTorus.RealCutoff
import Canon.Lemmas.Analysis.JetCutoff

/-!
# Forms of finite order on the torus

A complex linear form on smooth functions which is bounded by the derivatives up to an order `N`
on a set is determined on periodic functions by its values on the monomials: it is the sum of
these times the coefficients.  Read at the opposite index these values are a coefficient family
of order `-N - card ι`, on which cut-offs act by convolution.

## Main definitions

* `EllipticTorus.IsJetForm`: linear and bounded by derivatives on a set.
* `EllipticTorus.formFamily`: the coefficient family of finitely many forms.

## Main results

* `EllipticTorus.IsJetForm.hasSum`: the expansion on periodic functions.
* `EllipticTorus.sobNorm_formFamily_ne_top`: the order of the family.
* `EllipticTorus.conv_cutKer_formFamily`: cut-offs.
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]

/-- A complex linear form on smooth functions bounded by the derivatives up to order `N` on a
set. -/
structure IsJetForm (L : Set (ι → ℝ)) (N : ℕ) (K : ℝ) (T : ((ι → ℝ) → ℂ) → ℂ) : Prop where
  /-- The form is additive. -/
  map_add : ∀ f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → T (f + g) = T f + T g
  /-- The form commutes with scalars. -/
  map_smul : ∀ (a : ℂ) f, ContDiff ℝ ∞ f → T (a • f) = a * T f
  /-- The constant is not negative. -/
  nonneg : 0 ≤ K
  /-- The form is bounded by the derivatives on the set. -/
  norm_le : ∀ f, ContDiff ℝ ∞ f → ∀ c : ℝ, 0 ≤ c →
    (∀ i ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ i f x‖ ≤ c) → ‖T f‖ ≤ K * c

namespace IsJetForm

variable {L : Set (ι → ℝ)} {N : ℕ} {K : ℝ} {T : ((ι → ℝ) → ℂ) → ℂ}

/-- A form takes differences to differences. -/
theorem map_sub (h : IsJetForm L N K T) {f g : (ι → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : T (f - g) = T f - T g := by
  have hg' : ContDiff ℝ ∞ ((-1 : ℂ) • g) := hg.const_smul (-1 : ℂ)
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g, h.map_add _ _ hf hg',
    h.map_smul _ _ hg]
  ring

/-- A form commutes with finite combinations. -/
theorem map_sum_mul (h : IsJetForm L N K T) {β : Type*} (s : Finset β) (a : β → ℂ)
    {f : β → (ι → ℝ) → ℂ} (hf : ∀ b ∈ s, ContDiff ℝ ∞ (f b)) :
    T (∑ b ∈ s, a b • f b) = ∑ b ∈ s, a b * T (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.map_smul 0 0 contDiff_const
  | insert b s hb ih =>
    have hs : ∀ b ∈ s, ContDiff ℝ ∞ (f b) := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hsum : ContDiff ℝ ∞ (∑ b ∈ s, a b • f b) := by
      simp only [Finset.sum_fn]
      exact ContDiff.sum fun b hb => (hs b hb).const_smul (a b)
    have hb' : ContDiff ℝ ∞ (a b • f b) := (hf b (Finset.mem_insert_self b s)).const_smul (a b)
    rw [Finset.sum_insert hb, Finset.sum_insert hb, h.map_add _ _ hb' hsum,
      h.map_smul _ _ (hf b (Finset.mem_insert_self b s)), ih hs]

/-- A form depends only on the function near the set. -/
theorem apply_congr (h : IsJetForm L N K T) {f g : (ι → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hfg : ∀ x ∈ L, f =ᶠ[𝓝 x] g) : T f = T g := by
  have h0 : ‖T (f - g)‖ ≤ K * 0 := h.norm_le _ (hf.sub hg) 0 le_rfl fun i _ x hx => by
    have he : f - g =ᶠ[𝓝 x] fun _ => (0 : ℂ) := (hfg x hx).mono fun y hy => by simp [hy]
    show ‖iteratedFDeriv ℝ i (f - g) x‖ ≤ 0
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
  rw [mul_zero, norm_le_zero_iff, h.map_sub hf hg, sub_eq_zero] at h0
  exact h0

/-- On a monomial a form grows at most like the power `N` of the weight. -/
theorem norm_character_le (h : IsJetForm L N K T) (n : ι → ℤ) :
    ‖T (character n)‖ ≤ K * (2 * Real.pi * weight n) ^ N := by
  refine h.norm_le _ (contDiff_character n) _
    (pow_nonneg (mul_nonneg (by positivity) (weight_pos n).le) N) fun i hi x _ => ?_
  have hb := norm_iteratedFDeriv_character_smul_le i n (1 : ℂ) x
  simp only [smul_eq_mul, mul_one, norm_one] at hb
  refine hb.trans (pow_le_pow_right₀ ?_ hi)
  nlinarith [one_le_weight n, Real.two_le_pi]

/-- **A form on periodic functions is the series of its values on the monomials.** -/
theorem hasSum (h : IsJetForm L N K T) {f : (ι → ℝ) → ℂ} (hf : IsPeriodic f)
    (hd : ContDiff ℝ ∞ f) : HasSum (fun n => coeff f n * T (character n)) (T f) := by
  classical
  have hk := fun r => kerNorm_coeff_ne_top r hf hd
  let v : (ι → ℤ) → ℝ := fun n => (2 * Real.pi * weight n) ^ N * ‖coeff f n‖
  have hv : Summable v := ((summable_weight_pow_mul_norm (hk N)).mul_left ((2 * Real.pi) ^ N)).congr
    fun n => by simp only [v, mul_pow]; ring
  have hv0 : ∀ n, 0 ≤ v n := fun n =>
    mul_nonneg (pow_nonneg (mul_nonneg (by positivity) (weight_pos n).le) N) (norm_nonneg _)
  have hterm : ∀ x, Summable fun n => coeff f n * character n x := fun x =>
    (summable_character_smul (hk 0) x).congr fun n => by rw [smul_eq_mul, mul_comm]
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun F => norm_nonneg _) (fun F => ?_)
    (by simpa using (tendsto_tsum_compl_atTop_zero v).const_mul K))
  let q : {n // n ∉ F} → (ι → ℝ) → ℂ := fun n x => coeff f n * character n x
  have hq : ∀ n, ContDiff ℝ (N : ℕ∞) (q n) := fun n =>
    contDiff_const.mul (contDiff_character n.1)
  have hqb : ∀ (k : ℕ) (n : {n // n ∉ F}) (x : ι → ℝ), (k : ℕ∞) ≤ (N : ℕ∞) →
      ‖iteratedFDeriv ℝ k (q n) x‖ ≤ v n := fun k n x hk' => by
    have e : q n = fun y => character n.1 y • coeff f n := funext fun y => by
      simp [q, mul_comm]
    rw [e]
    refine (norm_iteratedFDeriv_character_smul_le k n.1 _ x).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ?_ (by exact_mod_cast hk')) (norm_nonneg _))
    nlinarith [one_le_weight n.1, Real.two_le_pi]
  have hsub : Summable fun n : {n // n ∉ F} => v n := hv.subtype _
  have hS : ContDiff ℝ ∞ (∑ n ∈ F, coeff f n • character n : (ι → ℝ) → ℂ) := by
    simp only [Finset.sum_fn]
    refine ContDiff.sum fun n _ => ?_
    exact (contDiff_character n).const_smul (coeff f n)
  have hrest : f - ∑ n ∈ F, coeff f n • character n = fun x => ∑' n, q n x := by
    funext x
    have h1 := (hterm x).sum_add_tsum_compl (s := F)
    have h2 : ∑' n, coeff f n * character n x = f x := by
      conv_rhs => rw [eq_fourierSeries hf hd.continuous (hk 0)]
      exact tsum_congr fun n => by rw [smul_eq_mul, mul_comm]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← h2, ← h1, add_sub_cancel_left]
    rfl
  have hT : T (f - ∑ n ∈ F, coeff f n • character n) =
      T f - ∑ n ∈ F, coeff f n * T (character n) := by
    rw [h.map_sub hd hS, h.map_sum_mul F _ fun n _ => contDiff_character n]
  rw [norm_sub_rev, ← hT]
  refine h.norm_le _ (hd.sub hS) _ (tsum_nonneg fun n => hv0 n) fun i hi x _ => ?_
  show ‖iteratedFDeriv ℝ i (f - ∑ n ∈ F, coeff f n • character n) x‖ ≤ _
  rw [hrest, iteratedFDeriv_tsum_apply hq (fun _ _ => hsub) hqb
    (by exact_mod_cast hi : (i : ℕ∞) ≤ (N : ℕ∞))]
  have hle : ∀ n, ‖iteratedFDeriv ℝ i (q n) x‖ ≤ v n := fun n => hqb i n x (by exact_mod_cast hi)
  exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle hsub)).trans
    ((Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle hsub).tsum_le_tsum hle hsub)

/-- A form after multiplication with a compactly supported function is a form on its support. -/
theorem exists_mul (h : IsJetForm L N K T) {ψ : (ι → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∃ K' : ℝ, IsJetForm (tsupport ψ) N K' fun f => T fun x => (ψ x : ℂ) * f x := by
  obtain ⟨A, hA, hb⟩ := exists_cutoff_jet_bound (V := ℂ) hψ hψc N
  have hm : ∀ {f : (ι → ℝ) → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun x => (ψ x : ℂ) * f x :=
    fun hf => (Complex.ofRealCLM.contDiff.comp hψ).mul hf
  refine ⟨K * A, fun f g hf hg => ?_, fun a f hf => ?_, mul_nonneg h.nonneg hA.le,
    fun f hf c hc hbd => ?_⟩
  · rw [← h.map_add _ _ (hm hf) (hm hg)]
    exact congrArg T (funext fun x => by simp [mul_add])
  · rw [← h.map_smul _ _ (hm hf)]
    exact congrArg T (funext fun x => by simp [mul_left_comm])
  · rw [mul_assoc]
    refine h.norm_le _ (hm hf) _ (mul_nonneg hA.le hc) fun i hi x _ => ?_
    have e : (fun x => (ψ x : ℂ) * f x) = fun y => ψ y • f y :=
      funext fun y => (Complex.real_smul).symm
    rw [e]
    exact hb f hf c hc hbd i hi x

end IsJetForm

variable {J : Type*} [Fintype J]

/-- The coefficient family of finitely many forms: their values on the opposite monomials. -/
def formFamily (T : J → ((ι → ℝ) → ℂ) → ℂ) : (ι → ℤ) → EuclideanSpace ℂ J :=
  fun p => WithLp.toLp 2 fun j => T j (character (-p))

variable {T : J → ((ι → ℝ) → ℂ) → ℂ} {L : Set (ι → ℝ)} {N : ℕ} {K : ℝ}

/-- Forms of order `N` give a family of order `-N - card ι`. -/
theorem sobNorm_formFamily_ne_top (h : ∀ j, IsJetForm L N K (T j)) :
    sobNorm (-((N : ℤ) + Fintype.card ι)) (formFamily T) ≠ ⊤ := by
  classical
  set p := Fintype.card ι
  have hJ : ∀ v : EuclideanSpace ℂ J, ‖v‖ ≤ ∑ j, ‖v j‖ := fun v => by
    conv_lhs => rw [show v = ∑ j, v j • EuclideanSpace.single j (1 : ℂ) from by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
  set C : ℝ := (∑ _j : J, K) * (2 * Real.pi) ^ N
  have hb : ∀ n, weight n ^ (-((N : ℤ) + p)) * ‖formFamily T n‖ ≤ C * (weight n ^ p)⁻¹ :=
      fun n => by
    have hn : ‖formFamily T n‖ ≤ C * weight n ^ N := by
      refine (hJ _).trans ?_
      simp only [formFamily, C, Finset.sum_mul, mul_assoc, ← mul_pow]
      exact Finset.sum_le_sum fun j _ => by
        simpa [weight, mul_assoc] using (h j).norm_character_le (-n)
    have hw := (weight_pos n).ne'
    refine (mul_le_mul_of_nonneg_left hn (zpow_nonneg (weight_pos n).le _)).trans_eq ?_
    rw [neg_add, zpow_add₀ hw, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    field_simp
  refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top
    ((summable_inv_weight_pow (ι := ι) (p := 2 * p) le_rfl).mul_left (C ^ 2)).tsum_ofReal_ne_top
    (ENNReal.tsum_le_tsum fun n => ?_))
  dsimp only
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (zpow_nonneg (weight_pos n).le _), ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (mul_nonneg (zpow_nonneg (weight_pos n).le _) (norm_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀
    (mul_nonneg (zpow_nonneg (weight_pos n).le _) (norm_nonneg _)) (hb n) 2).trans_eq ?_)
  rw [mul_pow, inv_pow, ← pow_mul, mul_comm p 2]

/-- A cut-off of the family is the family of the forms after multiplication with the cut-off. -/
theorem conv_cutKer_formFamily (h : ∀ j, IsJetForm L N K (T j)) (hL : L ⊆ openCube ι)
    {χ : (ι → ℝ) → ℝ} (hχ : tsupport χ ⊆ openCube ι) (hd : ContDiff ℝ ∞ χ) :
    conv (scalarKer (EuclideanSpace ℂ J) (cutKer χ)) (formFamily T) =
      formFamily fun j f => T j fun x => (χ x : ℂ) * f x := by
  classical
  funext p
  refine PiLp.ext fun j => ?_
  have hsum := summable_conv (kerNorm_scalarKer_ne_top (V := EuclideanSpace ℂ J)
    (kerNorm_cutKer_ne_top hχ hd _)) (sobNorm_formFamily_ne_top h) p
  set g : (ι → ℝ) → ℂ := fun x => (χ x : ℂ) * character (-p) x
  have hgd : ContDiff ℝ ∞ g :=
    (Complex.ofRealCLM.contDiff.comp hd).mul (contDiff_character _)
  have hgs : tsupport g ⊆ openCube ι :=
    (tsupport_mul_subset_left (f := fun x => (χ x : ℂ))).trans (tsupport_ofReal_comp_subset hχ)
  have hs := (h j).hasSum (isPeriodic_periodize g) (contDiff_periodize hgs hgd)
  have he : T j (periodize g) = T j g :=
    (h j).apply_congr (contDiff_periodize hgs hgd) hgd fun x hx =>
      (isOpen_openCube.eventually_mem (hL hx)).mono fun y hy => periodize_of_mem_openCube g hy
  have hc : ∀ m, coeff (periodize g) (-m) = cutKer χ (p - m) := fun m => by
    rw [coeff_periodize hgs, cutKer, coeff_periodize (tsupport_ofReal_comp_subset hχ)]
    rw [show g = fun x => character (-p) x • (χ x : ℂ) from funext fun x => by simp [g, mul_comm],
      coeff_character_smul]
    rw [show -m - -p = p - m by abel]
  show (EuclideanSpace.proj (𝕜 := ℂ) j) (∑' m, scalarKer _ (cutKer χ) (p - m) (formFamily T m)) = _
  rw [(EuclideanSpace.proj (𝕜 := ℂ) j).map_tsum hsum]
  refine Eq.trans ?_ (hs.tsum_eq.trans he)
  rw [← (Equiv.neg (ι → ℤ)).tsum_eq fun n => coeff (periodize g) n * T j (character n)]
  exact tsum_congr fun m => by simp [scalarKer, formFamily, hc]

end EllipticTorus
