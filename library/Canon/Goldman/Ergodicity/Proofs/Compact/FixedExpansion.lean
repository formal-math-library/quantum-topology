/-
The fixed vectors of a small element times a regular element of a torus, to second order.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.Regular
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fixed vectors to second order

Let `U` be an operator whose fixed space is a subspace `t` with a partial inverse `N` of `1 - U`,
and let operators `e n` tend to `1` like `exp (-ε n • A)`.  If the kernel of `U - e n` is no
smaller than `t`, it contains for every `H' ∈ t` a vector `H' + ε n • v n` with `v n` tending to
`N (A H')`, and the next term is `N (A (N (A H')) - A (A H') / 2)`.  This is used with `U` the
adjoint action of a regular element of a torus and `e n` that of a small element.

## Main results

* `Goldman.CompactErgodicity.exists_fixed_expansion`: the expansion.
* `Goldman.CompactErgodicity.tendsto_slope_chartAd` and
  `Goldman.CompactErgodicity.tendsto_second_slope_chartAd`: one-parameter subgroups have the
  asymptotics that are needed.
* `Goldman.CompactErgodicity.sub_partialInverse_mem`: the partial inverse at a torus element.
-/

open Filter Module LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In finite dimension pointwise convergence of operators is convergence. -/
theorem tendsto_clm_of_forall_apply {κ : Type*} {l : Filter κ} {T : κ → E →L[ℝ] E}
    {L : E →L[ℝ] E} (h : ∀ x, Tendsto (fun a => T a x) l (𝓝 (L x))) : Tendsto T l (𝓝 L) := by
  let b := Module.finBasis ℝ E
  let Φ : (E →L[ℝ] E) →ₗ[ℝ] Fin (finrank ℝ E) → E :=
    { toFun := fun T i => T (b i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΦ : Function.Injective Φ := fun S T hST =>
    ContinuousLinearMap.coe_injective (b.ext fun i => congrFun hST i)
  rw [(LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 hΦ)).isInducing.tendsto_nhds_iff]
  exact tendsto_pi_nhds.2 fun i => h (b i)

/-- **The expansion of the fixed vectors.** -/
theorem exists_fixed_expansion (U N A : E →L[ℝ] E) (e : ℕ → E →L[ℝ] E) (ε : ℕ → ℝ)
    (t : Submodule ℝ E) (hε : Tendsto ε atTop (𝓝 0)) (hε0 : ∀ n, ε n ≠ 0)
    (h1 : ∀ x, Tendsto (fun n => (ε n)⁻¹ • (e n x - x)) atTop (𝓝 (-A x)))
    (h2 : ∀ x, Tendsto (fun n => (ε n)⁻¹ • ((ε n)⁻¹ • (e n x - x) + A x)) atTop
      (𝓝 ((1 / 2 : ℝ) • A (A x))))
    (hN : ∀ x, x - N (x - U x) ∈ t)
    (hdim : ∀ n, finrank ℝ t ≤ finrank ℝ (LinearMap.ker (U - e n).toLinearMap))
    {H' : E} (hH' : H' ∈ t) :
    ∃ v : ℕ → E, (∀ᶠ n in atTop, U (H' + ε n • v n) = e n (H' + ε n • v n)) ∧
      Tendsto v atTop (𝓝 (N (A H'))) ∧
      Tendsto (fun n => (ε n)⁻¹ • (v n - N (A H'))) atTop
        (𝓝 (N (A (N (A H')) - (1 / 2 : ℝ) • A (A H')))) := by
  set D : ℕ → E →L[ℝ] E := fun n => (ε n)⁻¹ • (e n - ContinuousLinearMap.id ℝ E) with hD
  have hDapply : ∀ n x, D n x = (ε n)⁻¹ • (e n x - x) := fun n x => by simp [hD]
  have hDlim : Tendsto D atTop (𝓝 (-A)) :=
    tendsto_clm_of_forall_apply fun x => by simpa [hDapply] using h1 x
  have he : ∀ n x, e n x = x + ε n • D n x := fun n x => by
    rw [hDapply, smul_inv_smul₀ (hε0 n), add_sub_cancel]
  -- the perturbation is small
  set δ : ℕ → E →L[ℝ] E := fun n => ε n • N ∘L D n with hδ
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have h := hε.smul (((ContinuousLinearMap.compL ℝ E E E) N).continuous.tendsto _ |>.comp hDlim)
    simpa [hδ] using h
  have hsmall : ∀ᶠ n in atTop, ‖δ n‖ < 1 / 2 :=
    (tendsto_norm_zero.comp hδlim).eventually (eventually_lt_nhds (by norm_num))
  have hex : ∀ᶠ n in atTop, ∃ w, (U (H' + ε n • w) = e n (H' + ε n • w)) ∧
      w + N (D n H') + δ n w = 0 := by
    filter_upwards [hsmall] with n hn
    set K := LinearMap.ker (U - e n).toLinearMap
    have hK : ∀ x, x ∈ K → x - N (x - U x) = x + δ n x := fun x hx => by
      have hx' : U x = e n x := sub_eq_zero.1 (LinearMap.mem_ker.1 hx)
      rw [hx', he, sub_add_cancel_left, map_neg, map_smul, sub_neg_eq_add]
      simp [hδ]
    let π : K →ₗ[ℝ] t :=
      ((LinearMap.id - N.toLinearMap ∘ₗ (LinearMap.id - U.toLinearMap)) ∘ₗ K.subtype).codRestrict t
        fun x => hN x
    have hπ : ∀ x : K, (π x : E) = x - N (x - U x) := fun x => rfl
    have hinj : Function.Injective π := (injective_iff_map_eq_zero π).2 fun x hx => by
      have h := congrArg Subtype.val hx
      rw [hπ, hK x x.2] at h
      have hx0 : (x : E) = -δ n x := eq_neg_of_add_eq_zero_left (by simpa using h)
      have hle : ‖(x : E)‖ ≤ ‖δ n‖ * ‖(x : E)‖ := by
        conv_lhs => rw [hx0, norm_neg]
        exact (δ n).le_opNorm _
      exact Subtype.ext (norm_eq_zero.1 (by nlinarith [norm_nonneg (x : E)]))
    have hfin : finrank ℝ K = finrank ℝ t :=
      le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) (hdim n)
    obtain ⟨F, hF⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj
      ⟨H', hH'⟩
    have hF' : (F : E) + δ n F = H' := by
      rw [← hK F F.2, ← hπ, hF]
    refine ⟨(ε n)⁻¹ • ((F : E) - H'), ?_, ?_⟩
    · rw [smul_inv_smul₀ (hε0 n), add_sub_cancel]
      exact sub_eq_zero.1 (LinearMap.mem_ker.1 F.2)
    · refine smul_right_injective E (hε0 n) ?_
      simp only [smul_zero, smul_add, map_smul, map_sub, smul_inv_smul₀ (hε0 n)]
      have hH : δ n H' = ε n • N (D n H') := by simp [hδ]
      rw [← hH]
      linear_combination (norm := module) hF'
  classical
  let v : ℕ → E := fun n => if h : ∃ w, (U (H' + ε n • w) = e n (H' + ε n • w)) ∧
      w + N (D n H') + δ n w = 0 then h.choose else 0
  have hv : ∀ᶠ n in atTop, U (H' + ε n • v n) = e n (H' + ε n • v n) ∧
      v n + N (D n H') + δ n (v n) = 0 := hex.mono fun n hn => by
    simp only [v, dif_pos hn]
    exact hn.choose_spec
  have hR : Tendsto (fun n => -N (D n H')) atTop (𝓝 (N (A H'))) := by
    have h := ((N.continuous.tendsto _).comp
      (((continuous_clm_apply.1 continuous_id) H').tendsto _ |>.comp hDlim)).neg
    simpa [Function.comp_def] using h
  have hv0 : Tendsto v atTop (𝓝 (N (A H'))) := by
    have hdiff : Tendsto (fun n => δ n (v n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n => ‖δ n‖ * (2 * ‖N (D n H')‖)) ?_ ?_
      · filter_upwards [hv, hsmall] with n hn hs
        refine ((δ n).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        have e1 : v n = -N (D n H') - δ n (v n) := by linear_combination (norm := module) hn.2
        have e2 := norm_sub_le (-N (D n H')) (δ n (v n))
        rw [← e1, norm_neg] at e2
        nlinarith [(δ n).le_opNorm (v n), norm_nonneg (v n)]
      · simpa using (tendsto_norm_zero.comp hδlim).mul ((hR.norm).const_mul 2)
    have h := hR.sub hdiff
    rw [sub_zero] at h
    exact h.congr' (hv.mono fun n hn => by linear_combination (norm := module) -hn.2)
  refine ⟨v, hv.mono fun n hn => hn.1, hv0, ?_⟩
  have hDv : Tendsto (fun n => D n (v n)) atTop (𝓝 (-A (N (A H')))) := by
    simpa [Function.comp_def] using (continuous_fst.clm_apply continuous_snd).tendsto
      (-A, N (A H')) |>.comp (hDlim.prodMk_nhds hv0)
  have hlim := ((N.continuous.tendsto _).comp ((h2 H').add hDv)).neg
  rw [show -N ((1 / 2 : ℝ) • A (A H') + -A (N (A H'))) =
    N (A (N (A H')) - (1 / 2 : ℝ) • A (A H')) by rw [← map_neg]; congr 1; abel] at hlim
  refine hlim.congr' (hv.mono fun n hn => ?_)
  have e1 : v n = -N (D n H') - δ n (v n) := by linear_combination (norm := module) hn.2
  have e2 : δ n (v n) = ε n • N (D n (v n)) := by simp [hδ]
  simp only [Function.comp_apply]
  conv_rhs => rw [e1, e2]
  rw [hDapply n H', map_add, map_smul, map_add]
  simp only [smul_sub, smul_neg, inv_smul_smul₀ (hε0 n), map_sub, map_smul]
  module

variable {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {v : E} {γ : ℝ → G} (h0 : γ 0 = 1)
  (hγ : ∀ w s, HasDerivAt (fun r => chartAd 𝓘(ℝ, E) (γ r) w)
    (-structureForm 𝓘(ℝ, E) G v (chartAd 𝓘(ℝ, E) (γ s) w)) s)

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G] in
include hγ in
/-- The derivative along the reversed subgroup. -/
theorem hasDerivAt_chartAd_neg (x : E) (s : ℝ) :
    HasDerivAt (fun r => chartAd 𝓘(ℝ, E) (γ (-r)) x)
      (structureForm 𝓘(ℝ, E) G v (chartAd 𝓘(ℝ, E) (γ (-s)) x)) s :=
  ((hγ x (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by simp)

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G] in
include h0 hγ in
/-- The first order of a one-parameter subgroup. -/
theorem tendsto_slope_chartAd (x : E) :
    Tendsto (fun s : ℝ => s⁻¹ • (chartAd 𝓘(ℝ, E) (γ (-s)) x - x)) (𝓝[≠] 0)
      (𝓝 (structureForm 𝓘(ℝ, E) G v x)) := by
  simpa [h0, chartAd_one] using (hasDerivAt_chartAd_neg hγ x 0).tendsto_slope_zero

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G] in
include h0 hγ in
/-- The second order of a one-parameter subgroup. -/
theorem tendsto_second_slope_chartAd (x : E) :
    Tendsto (fun s : ℝ => s⁻¹ • (s⁻¹ • (chartAd 𝓘(ℝ, E) (γ (-s)) x - x) -
        structureForm 𝓘(ℝ, E) G v x)) (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℝ) • structureForm 𝓘(ℝ, E) G v (structureForm 𝓘(ℝ, E) G v x))) := by
  set A : E →L[ℝ] E := structureForm 𝓘(ℝ, E) G v with hA
  set g := fun r => chartAd 𝓘(ℝ, E) (γ (-r)) x with hg
  set f := fun r : ℝ => g r - x - r • A x - (r ^ 2 / 2) • A (A x) with hf
  have hg0 : g 0 = x := by simp [hg, h0, chartAd_one]
  have hfd : ∀ s, HasDerivAt f (A (g s - x - s • A x)) s := fun s => by
    have h := (((hasDerivAt_chartAd_neg hγ x s).sub_const x).sub
      ((hasDerivAt_id s).smul_const (A x))).sub (((hasDerivAt_pow 2 s).div_const 2).smul_const
        (A (A x)))
    refine h.congr_deriv ?_
    simp only [map_sub, map_smul, one_smul, Nat.cast_ofNat]
    rw [show (2 : ℝ) * s ^ (2 - 1) / 2 = s by ring]
  rw [Metric.tendsto_nhds]
  intro η hη
  have hfirst : ∀ᶠ s in 𝓝 (0 : ℝ), ‖A (g s - x - s • A x)‖ ≤ η / 2 * |s| := by
    have hlo : (fun s : ℝ => g s - x - s • A x) =o[𝓝 0] fun s => s := by
      have h := (hasDerivAt_chartAd_neg hγ x 0).isLittleO
      simpa [hg, hg0, h0, chartAd_one] using h
    filter_upwards [((A.isBigO_comp _ _).trans_isLittleO hlo).bound (half_pos hη)] with s hs
    simpa using hs
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hfirst
  refine eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2 ⟨ρ, hρ, fun s hs hs0 => ?_⟩)
  simp only [dist_zero_right, Real.norm_eq_abs] at hs
  have hbound : ‖f s - f 0‖ ≤ η / 2 * |s| * ‖s - 0‖ :=
    (convex_uIcc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hfd u).hasDerivWithinAt) (fun u hu => by
        have hus : |u| ≤ |s| := by
          rcases Set.mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg h1]; exact h2.trans (le_abs_self s)
          · rw [abs_of_nonpos h2]; exact (neg_le_neg h1).trans (neg_le_abs s)
        refine (hball (by simpa using hus.trans_lt hs)).trans ?_
        exact mul_le_mul_of_nonneg_left hus (half_pos hη).le)
      Set.left_mem_uIcc Set.right_mem_uIcc
  rw [sub_zero, Real.norm_eq_abs] at hbound
  have hfs : f s - f 0 = (s * s) •
      (s⁻¹ • (s⁻¹ • (g s - x) - A x) - (1 / 2 : ℝ) • A (A x)) := by
    simp only [hf, hg0]
    have hs0' : s ≠ 0 := hs0
    match_scalars <;> field_simp <;> ring
  rw [hfs, norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc (η / 2)] at hbound
  have hss : 0 < |s| * |s| := mul_pos (abs_pos.2 hs0) (abs_pos.2 hs0)
  rw [dist_eq_norm]
  calc _ ≤ η / 2 := le_of_mul_le_mul_left (by rwa [mul_comm (η / 2)] at hbound) hss
    _ < η := half_lt_self hη

variable (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {t : Submodule ℝ E} (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
  {ι : Type*} [Fintype ι] (α : ι → E →L[ℝ] ℝ) (J : ι → E →L[ℝ] E)
  (hJ3 : ∀ i a, J i (J i (J i a)) = -J i a)
  (hJij : ∀ i j, i ≠ j → ∀ a, J i (J j a) = 0)
  (hdec : ∀ a, a + ∑ i, J i (J i a) ∈ t)
  (hbr : ∀ x ∈ t, ∀ a, structureForm 𝓘(ℝ, E) G x a = ∑ i, α i x • J i a)

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
include hB hpos h0 hγ habel hJ3 hJij hdec hbr in
/-- **The partial inverse at a torus element**: with `k i` the cotangent of half the angle on the
`i`-th plane, `-1/2 • ∑ (J i ∘ J i + k i • J i)` inverts `1 - U` outside `t`. -/
theorem sub_partialInverse_mem (hv : v ∈ t) (hreg : ∀ i, Real.sin (α i v / 2) ≠ 0) (x : E) :
    x - (-(1 / 2 : ℝ) • ∑ i, (J i ∘L J i + Real.cot (α i v / 2) • J i))
      (x - chartAd 𝓘(ℝ, E) (γ 1) x) ∈ t := by
  classical
  set β := structureForm 𝓘(ℝ, E) G
  set U := chartAd 𝓘(ℝ, E) (γ 1)
  have hA : ∀ a b, Bc (-β v a) b + Bc a (-β v b) = 0 := fun a b => by
    simp only [map_neg, neg_apply]
    linarith [structureForm_invariant 𝓘(ℝ, E) Bc hB v a b]
  -- the rotation of one plane
  have hrot : ∀ i a, U (J i (J i a)) =
      Real.cos (α i v) • J i (J i a) + Real.sin (α i v) • J i a := fun i a => by
    have hne : α i v ≠ 0 := fun h => hreg i (by simp [h])
    have hb : ∀ w, -β v (J i w) = -(α i v) • J i (J i w) := fun w => by
      rw [hbr v hv, Finset.sum_eq_single i (fun j _ hj => by rw [hJij j i hj, smul_zero])
        (by simp), neg_smul]
    have hY : (-β v) ((-β v) (J i (J i a))) = -(α i v ^ 2) • J i (J i a) := by
      have hb' : ∀ w, (-β v) (J i w) = -(α i v) • J i (J i w) := fun w => by
        rw [neg_apply, hb]
      rw [hb', hJ3, map_smul, map_neg, hb']
      module
    have h := eq_rotation_of_hasDerivAt Bc hpos (-β v) hA hne hY
      (f := fun s => chartAd 𝓘(ℝ, E) (γ s) (J i (J i a))) (fun s => hγ _ s) (by simp [h0]) 1
    rw [h, neg_apply, hb, hJ3, mul_one]
    match_scalars <;> field_simp
  have hUt : ∀ y ∈ t, U y = y := fun y hy =>
    chartAd_oneParameter_apply_of_structureForm_eq_zero Bc hB hpos (habel v hv y hy) h0 hγ 1
  have hsub : x - U x =
      ∑ i, (-(1 - Real.cos (α i v)) • J i (J i x) + Real.sin (α i v) • J i x) := by
    have h := hUt _ (hdec x)
    rw [map_add, map_sum] at h
    simp only [hrot, Finset.sum_add_distrib] at h
    simp only [neg_smul, sub_smul, one_smul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_sub_distrib]
    linear_combination (norm := module) -h
  set N : E →L[ℝ] E := -(1 / 2 : ℝ) • ∑ i, (J i ∘L J i + Real.cot (α i v / 2) • J i)
  have hN : ∀ i y, N (J i y) = -(1 / 2 : ℝ) •
      (-J i y + Real.cot (α i v / 2) • J i (J i y)) := fun i y => by
    simp only [N, smul_apply, _root_.sum_apply, add_apply, ContinuousLinearMap.comp_apply]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hJij j i hj]) (by simp), hJ3]
  have hres : N (x - U x) = -∑ i, J i (J i x) := by
    rw [hsub, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_smul, map_smul, hN, hN, hJ3]
    have e1 : Real.sin (α i v) = 2 * Real.sin (α i v / 2) * Real.cos (α i v / 2) := by
      rw [← Real.sin_two_mul]; ring_nf
    have e2 : Real.cos (α i v) = 1 - 2 * Real.sin (α i v / 2) ^ 2 := by
      have h := Real.cos_two_mul (α i v / 2)
      rw [show 2 * (α i v / 2) = α i v by ring] at h
      linear_combination h + 2 * Real.sin_sq_add_cos_sq (α i v / 2)
    rw [e1, e2, Real.cot_eq_cos_div_sin]
    have hs := hreg i
    match_scalars
    · field_simp
      linear_combination (-2 : ℝ) * Real.sin_sq_add_cos_sq (α i v / 2)
    · field_simp
      ring
  rw [hres, sub_neg_eq_add]
  exact hdec x

end Goldman.CompactErgodicity
