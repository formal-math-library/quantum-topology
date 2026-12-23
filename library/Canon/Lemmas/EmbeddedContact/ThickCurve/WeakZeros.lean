/-
Weak convergence of thick curves to the zeros of a function.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.FibreZeros

/-!
# Weak convergence along the fibres

Let thick curves of bounded mass tend to the zeros of a holomorphic function `f` of two variables.
Then the parts of their two-forms along the second factor tend weakly to the sum over the zeros of
`f` in the fibres, with multiplicities.

## Main results

* `EmbeddedContact.TendstoZeros.continuous_finsum`: the sum depends continuously on the fibre.
* `EmbeddedContact.TendstoZeros.tendsto_integral`,
  `EmbeddedContact.TendstoZeros.tendsto_integral_of_isThickCurve`: the convergence.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

/-- The integral of a function against a density whose integral is the number of some points, and
the sum over the points. -/
theorem enorm_setIntegral_sub_sum_le {B : Set ℂ} (hB : MeasurableSet B) {φ γ : ℂ → ℝ} {c η : ℝ}
    {A : Finset ℂ} {N : ℂ → ℕ} (hφ : IntegrableOn φ B) (hγφ : IntegrableOn (fun z => γ z * φ z) B)
    (hA : ∀ a ∈ A, a ∈ B) (hη : 0 ≤ η) (hγ : ∀ z ∈ B, |γ z - c| ≤ η)
    (h : ∫ z in B, φ z = ∑ a ∈ A, (N a : ℝ)) :
    ‖(∫ z in B, γ z * φ z) - ∑ a ∈ A, N a * γ a‖ₑ ≤
      ENNReal.ofReal (2 * η) * ∫⁻ z in B, ‖φ z‖ₑ := by
  have h1 : (∫ z in B, γ z * φ z) - ∑ a ∈ A, N a * γ a =
      (∫ z in B, (γ z - c) * φ z) - ∑ a ∈ A, N a * (γ a - c) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [integral_sub hγφ (hφ.const_mul c), integral_const_mul, h]
    ring
  have h2 : ‖∫ z in B, (γ z - c) * φ z‖ ≤ η * ∫ z in B, ‖φ z‖ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hφ.norm.const_mul η)
      (ae_restrict_of_forall_mem hB fun z hz => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hγ z hz) (norm_nonneg _)
  have h3 : ‖∑ a ∈ A, N a * (γ a - c)‖ ≤ η * ∫ z in B, ‖φ z‖ := by
    calc ‖∑ a ∈ A, N a * (γ a - c)‖ ≤ ∑ a ∈ A, N a * η := norm_sum_le_of_le _ fun a ha => by
          rw [norm_mul, Real.norm_natCast]
          exact mul_le_mul_of_nonneg_left (hγ a (hA a ha)) (by positivity)
      _ = η * ∫ z in B, φ z := by rw [h, ← Finset.sum_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (norm_integral_le_integral_norm φ)) hη
  rw [← ofReal_integral_norm_eq_lintegral_enorm hφ, ← ENNReal.ofReal_mul (by positivity),
    ← ofReal_norm, h1]
  exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by linarith))

variable {W : Set (ℂ × ℂ)} {Z : ℕ → Set (ℂ × ℂ)}
  {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {f : ℂ × ℂ → ℂ}

/-- Near each fibre the sum over the zeros is nearly constant, and the integrals over the fibres
tend to it up to a small multiple of their masses. -/
theorem TendstoZeros.exists_forall_sub_le (hW : IsOpen W) (h : TendstoZeros W Z τ f)
    (hτ : ∀ n, ContDiffOn ℝ ∞ (τ n) W ∧ (∀ p ∈ W, extDeriv (τ n) p = 0) ∧
      ∀ p ∈ W \ Z n, τ n p = 0) {g : ℂ × ℂ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (hgW : tsupport g ⊆ W) (hf : ∀ p ∈ tsupport g, ∃ᶠ w in 𝓝 p.2, f (p.1, w) ≠ 0) {R : ℂ → ℝ}
    (hR : ∀ x, R x = ∑ᶠ w, (analyticOrderAt (fun w => f (x, w)) w).toNat * g (x, w)) (x₁ : ℂ) :
    ∃ C : ℝ, ∀ η > 0, ∃ δ > 0, (∀ x ∈ ball x₁ δ, |R x - R x₁| ≤ η * C) ∧
      ∀ᶠ n in atTop, ∀ x ∈ ball x₁ δ, ‖(∫ z, g (x, z) * τ n (x, z) ![(0, 1), (0, I)]) - R x‖ₑ ≤
        ENNReal.ofReal (2 * η) * ∫⁻ z in {z | (x, z) ∈ W}, ‖τ n (x, z) ![(0, 1), (0, I)]‖ₑ := by
  have hT : IsClosed (tsupport g) := isClosed_tsupport g
  have hfc (p : ℂ × ℂ) (hp : p ∈ W) : ContinuousAt f p := (h.analyticOnNhd p hp).continuousAt
  have hfa (x z : ℂ) (hp : (x, z) ∈ W) : AnalyticAt ℂ (fun z => f (x, z)) z :=
    (h.analyticOnNhd (x, z) hp).comp₂ analyticAt_const analyticAt_id
  set N : ℂ → ℂ → ℕ := fun x z => (analyticOrderAt (fun w => f (x, w)) z).toNat with hN
  -- the zeros in the given fibre
  have hCs : IsCompact {z | (x₁, z) ∈ tsupport g} :=
    (hc.isCompact.image continuous_snd).of_isClosed_subset (hT.preimage (by fun_prop))
      fun z hz => ⟨_, hz, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset ℂ, ∀ z, z ∈ S ↔ (x₁, z) ∈ tsupport g ∧ f (x₁, z) = 0 :=
    ⟨_, fun z => (finite_zeros hCs (fun z hz => hfa x₁ z (hgW hz))
      fun z hz => hf (x₁, z) hz).mem_toFinset⟩
  refine ⟨∑ w ∈ S, (N x₁ w : ℝ), fun η hη => ?_⟩
  obtain ⟨ρ, hρ, hρg⟩ := Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous hg) η hη
  -- small discs about these zeros
  obtain ⟨r, ⟨hr, hrρ⟩, hr0⟩ : ∃ r : ℝ, ((∀ w ∈ S,
      closedBall w r ⊆ {z | (x₁, z) ∈ W ∧ (z ≠ w → f (x₁, z) ≠ 0)} ∧
        ∀ w' ∈ S, w ≠ w' → Disjoint (ball w r) (ball w' r)) ∧ r < ρ) ∧ 0 < r := by
    have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
    have hlt {c : ℝ} (hc : 0 < c) : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < c :=
      (gt_mem_nhds hc).filter_mono nhdsWithin_le_nhds
    refine ((((eventually_all_finset S).2 fun w hw => ?_).and (hlt hρ)).and hpos).exists
    have h1 := ((hS w).1 hw).1
    have h2 : ∀ᶠ z in 𝓝 w, (x₁, z) ∈ W :=
      (by fun_prop : Continuous fun z : ℂ => (x₁, z)).continuousAt (hW.mem_nhds (hgW h1))
    have h3 : ∀ᶠ z in 𝓝 w, z ≠ w → f (x₁, z) ≠ 0 := by
      rcases (hfa x₁ w (hgW h1)).eventually_eq_zero_or_eventually_ne_zero with h4 | h4
      · exact absurd (h4.mono fun z hz => not_not.2 hz) (hf _ h1)
      · exact eventually_nhdsWithin_iff.1 h4
    refine ((eventually_closedBall_subset (h2.and h3)).filter_mono nhdsWithin_le_nhds).and
      ((eventually_all_finset S).2 fun b hb => ?_)
    rcases eq_or_ne w b with hwb | hwb
    · exact .of_forall fun ρ hρ => absurd hwb hρ
    · filter_upwards [hlt (half_pos (dist_pos.2 hwb))] with ρ hρ _
      exact ball_disjoint_ball (by linarith)
  -- nearby fibres
  have hd : ∀ᶠ x in 𝓝 x₁, ∀ w ∈ S, ∀ z ∈ closedBall w r,
      (x, z) ∈ W ∧ (r / 2 ≤ dist z w → f (x, z) ≠ 0) := by
    refine (eventually_all_finset S).2 fun w hw =>
      (isCompact_closedBall w r).eventually_forall_of_forall_eventually fun z hz => ?_
    obtain ⟨hzW, hz0⟩ := (hr w hw).1 hz
    refine .and (hW.mem_nhds hzW) ?_
    rcases eq_or_ne z w with rfl | hzw
    · have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (x₁, z), p.2 ∈ ball z (r / 2) :=
        continuous_snd.continuousAt (ball_mem_nhds z (half_pos hr0))
      exact h1.mono fun p hp hp' => absurd hp hp'.not_gt
    · exact ((hfc _ hzW).eventually_ne (hz0 hzw)).mono fun p hp _ => hp
  have he : ∀ᶠ x in 𝓝 x₁, ∀ z ∈ Prod.snd '' tsupport g, (x, z) ∈ tsupport g →
      (∀ w ∈ S, z ∉ ball w r) → f (x, z) ≠ 0 := by
    refine (hc.isCompact.image continuous_snd).eventually_forall_of_forall_eventually fun z _ => ?_
    by_cases h1 : (x₁, z) ∈ tsupport g
    · by_cases h2 : ∃ w ∈ S, z ∈ ball w r
      · obtain ⟨w, hw, hz⟩ := h2
        have h3 : ∀ᶠ p : ℂ × ℂ in 𝓝 (x₁, z), p.2 ∈ ball w r :=
          continuous_snd.continuousAt (isOpen_ball.mem_nhds hz)
        exact h3.mono fun p hp _ hp' => absurd hp (hp' w hw)
      · have h3 : f (x₁, z) ≠ 0 := fun h3 => h2 ⟨z, (hS z).2 ⟨h1, h3⟩, mem_ball_self hr0⟩
        exact ((hfc _ (hgW h1)).eventually_ne h3).mono fun p hp _ _ => hp
    · filter_upwards [hT.isOpen_compl.mem_nhds h1] with p hp hp' using absurd hp' hp
  obtain ⟨δ, hδ, hδx⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (hd.and (he.and (ball_mem_nhds x₁ hρ)))
  have hx₁ : x₁ ∈ ball x₁ δ := mem_ball_self hδ
  have h1 (w : ℂ) (hw : w ∈ S) := h.exists_forall_setIntegral_fibre_eq hτ hδ hr0
    (half_lt_self hr0) fun x hx z hz => (hδx hx).1 w hw z hz
  choose! m A hA hAn using h1
  have hR' (x : ℂ) (hx : x ∈ ball x₁ δ) : R x = ∑ w ∈ S, ∑ a ∈ A w x, N x a * g (x, a) := by
    have h1 : (S : Set ℂ).PairwiseDisjoint fun w => A w x := fun w hw w' hw' hne =>
      Finset.disjoint_left.2 fun z hz hz' => Set.disjoint_left.1 ((hr w hw).2 w' hw' hne)
        (((hA w hw x hx).1 z).1 hz).1 (((hA w' hw' x hx).1 z).1 hz').1
    rw [hR, finsum_eq_sum_of_support_subset (s := S.biUnion fun w => A w x) _ fun z hz => ?_,
      Finset.sum_biUnion h1]
    have h2 : (x, z) ∈ tsupport g := subset_tsupport g (right_ne_zero_of_mul hz)
    have h3 : f (x, z) = 0 := by
      by_contra h3
      exact hz (by simp [(hfa x z (hgW h2)).analyticOrderAt_eq_zero.2 h3])
    obtain ⟨w, hw, hzw⟩ : ∃ w ∈ S, z ∈ ball w r := by
      by_contra! h4
      exact (hδx (ball_subset_closedBall hx)).2.1 z ⟨_, h2, rfl⟩ h2 h4 h3
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨w, hw, ((hA w hw x hx).1 z).2 ⟨hzw, h3⟩⟩)
  have hA₁ (w : ℂ) (hw : w ∈ S) : A w x₁ = {w} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨((hA w hw x₁ hx₁).1 w).2
      ⟨mem_ball_self hr0, ((hS w).1 hw).2⟩, fun z hz => ?_⟩
    obtain ⟨hz1, hz2⟩ := ((hA w hw x₁ hx₁).1 z).1 hz
    by_contra hzw
    exact ((hr w hw).1 (ball_subset_closedBall hz1)).2 hzw hz2
  have hm (w : ℂ) (hw : w ∈ S) : m w = N x₁ w := by
    rw [← (hA w hw x₁ hx₁).2, hA₁ w hw, Finset.sum_singleton]
  have hgη {x w z : ℂ} (hx : x ∈ ball x₁ δ) (hz : z ∈ ball w r) :
      |g (x, z) - g (x₁, w)| ≤ η :=
    (hρg (max_lt (hδx (ball_subset_closedBall hx)).2.2 ((mem_ball.1 hz).trans hrρ))).le
  have hsum {x w : ℂ} (hx : x ∈ ball x₁ δ) (hw : w ∈ S) : ∑ a ∈ A w x, (N x a : ℝ) = N x₁ w := by
    rw [← hm w hw, ← (hA w hw x hx).2]
    push_cast
    rfl
  refine ⟨δ, hδ, fun x hx => ?_, ?_⟩
  · have h1 : R x₁ = ∑ w ∈ S, ∑ a ∈ A w x, N x a * g (x₁, w) := by
      rw [hR' x₁ hx₁]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [hA₁ w hw, Finset.sum_singleton, ← Finset.sum_mul, hsum hx hw]
    rw [hR' x hx, h1, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w hw => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← hsum hx hw, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← mul_sub, abs_mul, Nat.abs_cast, mul_comm]
    exact mul_le_mul_of_nonneg_right (hgη hx (((hA w hw x hx).1 a).1 ha).1) (by positivity)
  · have hK : IsCompact (tsupport g ∩ closedBall x₁ δ ×ˢ (⋃ w ∈ S, ball w r)ᶜ) :=
      hc.isCompact.inter_right (isClosed_closedBall.prod
        (isOpen_biUnion fun _ _ => isOpen_ball).isClosed_compl)
    filter_upwards [h.eventually_notMem _ hK (fun p hp => hgW hp.1)
      (fun p hp => (hδx hp.2.1).2.1 p.2 ⟨p, hp.1, rfl⟩ hp.1 fun w hw hpw =>
        hp.2.2 (mem_biUnion hw hpw)),
      (eventually_all_finset S).2 hAn] with n hn hn' x hx
    set φ : ℂ → ℝ := fun z => τ n (x, z) ![(0, 1), (0, I)]
    have hB {w : ℂ} (hw : w ∈ S) : closedBall w r ⊆ {z | (x, z) ∈ W} := fun z hz =>
      ((hδx (ball_subset_closedBall hx)).1 w hw z hz).1
    have hφ : ContinuousOn φ {z | (x, z) ∈ W} :=
      (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![(0, 1), (0, I)]).continuous.comp_continuousOn
        ((hτ n).1.continuousOn.comp (f := fun z => (x, z)) (by fun_prop) fun z hz => hz)
    have hint {ψ : ℂ → ℝ} (hψ : ContinuousOn ψ {z | (x, z) ∈ W}) (w : ℂ) (hw : w ∈ S) :
        IntegrableOn ψ (ball w r) :=
      ((hψ.mono (hB hw)).integrableOn_compact (isCompact_closedBall w r)).mono_set
        ball_subset_closedBall
    have hgφ : ContinuousOn (fun z => g (x, z) * φ z) {z | (x, z) ∈ W} :=
      (by fun_prop : Continuous fun z => g (x, z)).continuousOn.mul hφ
    have h1 : ∫ z, g (x, z) * φ z = ∑ w ∈ S, ∫ z in ball w r, g (x, z) * φ z := by
      rw [← integral_biUnion_finset S (fun _ _ => measurableSet_ball)
        (fun w hw w' hw' => (hr w hw).2 w' hw') (hint hgφ)]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
      by_cases hg0 : (x, z) ∈ tsupport g
      · have h2 : τ n (x, z) = 0 :=
          (hτ n).2.2 _ ⟨hgW hg0, hn _ ⟨hg0, ball_subset_closedBall hx, hz⟩⟩
        simp [φ, h2]
      · rw [image_eq_zero_of_notMem_tsupport hg0, zero_mul]
    rw [h1, hR' x hx, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ w ∈ S, ‖(∫ z in ball w r, g (x, z) * φ z) - ∑ a ∈ A w x, N x a * g (x, a)‖ₑ :=
          enorm_sum_le _ _
      _ ≤ ∑ w ∈ S, ENNReal.ofReal (2 * η) * ∫⁻ z in ball w r, ‖φ z‖ₑ :=
          Finset.sum_le_sum fun w hw => enorm_setIntegral_sub_sum_le measurableSet_ball
            (hint hφ w hw) (hint hgφ w hw) (fun a ha => (((hA w hw x hx).1 a).1 ha).1) hη.le
              (fun z hz => hgη hx hz) (by rw [hn' w hw x hx, hsum hx hw, hm w hw])
      _ = ENNReal.ofReal (2 * η) * ∫⁻ z in ⋃ w ∈ S, ball w r, ‖φ z‖ₑ := by
          rw [lintegral_biUnion_finset (fun w hw w' hw' => (hr w hw).2 w' hw')
            (fun _ _ => measurableSet_ball), Finset.mul_sum]
      _ ≤ _ := by
          gcongr
          exact iUnion₂_subset fun w hw => ball_subset_closedBall.trans (hB hw)

/-- The sum over the zeros depends continuously on the fibre. -/
theorem TendstoZeros.continuous_finsum (hW : IsOpen W) (h : TendstoZeros W Z τ f)
    (hτ : ∀ n, ContDiffOn ℝ ∞ (τ n) W ∧ (∀ p ∈ W, extDeriv (τ n) p = 0) ∧
      ∀ p ∈ W \ Z n, τ n p = 0) {g : ℂ × ℂ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (hgW : tsupport g ⊆ W) (hf : ∀ p ∈ tsupport g, ∃ᶠ w in 𝓝 p.2, f (p.1, w) ≠ 0) :
    Continuous fun x => ∑ᶠ w, (analyticOrderAt (fun w => f (x, w)) w).toNat * g (x, w) := by
  refine continuous_iff_continuousAt.2 fun x₁ => Metric.continuousAt_iff.2 fun ε hε => ?_
  obtain ⟨C, h1⟩ := h.exists_forall_sub_le hW hτ hg hc hgW hf (fun _ => rfl) x₁
  obtain ⟨δ, hδ, h2, -⟩ := h1 (ε / (|C| + 1)) (by positivity)
  refine ⟨δ, hδ, fun x hx => (h2 x hx).trans_lt ?_⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left ((le_abs_self C).trans_lt (lt_add_one _)) hε

/-- **Weak convergence** of the part of the two-forms along the second factor. -/
theorem TendstoZeros.tendsto_integral (hW : IsOpen W) (h : TendstoZeros W Z τ f) {K : ℝ}
    (hτ : ∀ n, ContDiffOn ℝ ∞ (τ n) W ∧ (∀ p ∈ W, extDeriv (τ n) p = 0) ∧
      ∀ p ∈ W \ Z n, τ n p = 0) (hi : ∀ n, IntegrableOn (τ n) W)
    (hK : ∀ n, ∫ p in W, ‖τ n p‖ ≤ K) {g : ℂ × ℂ → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) (hgW : tsupport g ⊆ W)
    (hf : ∀ p ∈ tsupport g, ∃ᶠ w in 𝓝 p.2, f (p.1, w) ≠ 0) :
    Tendsto (fun n => ∫ p, g p * τ n p ![(0, 1), (0, I)]) atTop (𝓝 (∫ x, ∑ᶠ w,
      (analyticOrderAt (fun w => f (x, w)) w).toNat * g (x, w))) := by
  set R : ℂ → ℝ := fun x => ∑ᶠ w, (analyticOrderAt (fun w => f (x, w)) w).toNat * g (x, w) with hR
  have key := h.exists_forall_sub_le hW hτ hg hc hgW hf (R := R) fun _ => rfl
  have hg0 {x : ℂ} (hx : x ∉ Prod.fst '' tsupport g) (z : ℂ) : g (x, z) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h1 => hx ⟨_, h1, rfl⟩
  have hC : IsCompact (Prod.fst '' tsupport g) := hc.isCompact.image continuous_fst
  have hR0 (x : ℂ) (hx : x ∉ Prod.fst '' tsupport g) : R x = 0 := by simp [hR, hg0 hx]
  have hRc : Continuous R := h.continuous_finsum hW hτ hg hc hgW hf
  have happ (n : ℕ) : ContinuousOn (fun p => τ n p ![(0, 1), (0, I)]) W :=
    (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![(0, 1), (0, I)]).continuous.comp_continuousOn
      (hτ n).1.continuousOn
  have hgi (n : ℕ) : Integrable (fun p => g p * τ n p ![(0, 1), (0, I)])
      ((volume : Measure ℂ).prod volume) := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport g)
      ((hg.continuousOn.mul ((happ n).mono hgW)).integrableOn_compact hc.isCompact) fun p hp => ?_
    rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]
  have h1 (n : ℕ) : ∫ p, g p * τ n p ![(0, 1), (0, I)] =
      ∫ x, ∫ z, g (x, z) * τ n (x, z) ![(0, 1), (0, I)] := integral_prod _ (hgi n)
  simp only [h1]
  refine tendsto_integral_of_L1 R hRc.aestronglyMeasurable
    (.of_forall fun n => (hgi n).integral_prod_left) ?_
  have h2 (n : ℕ) : ∫⁻ x, ∫⁻ z in {z | (x, z) ∈ W}, ‖τ n (x, z) ![(0, 1), (0, I)]‖ₑ ≤
      ENNReal.ofReal K := by
    have h3 : AEMeasurable (W.indicator fun p => ‖τ n p ![(0, 1), (0, I)]‖ₑ)
        ((volume : Measure ℂ).prod volume) :=
      (aemeasurable_indicator_iff hW.measurableSet).2
        ((happ n).aestronglyMeasurable hW.measurableSet).enorm
    calc _ = ∫⁻ p in W, ‖τ n p ![(0, 1), (0, I)]‖ₑ := by
          rw [← lintegral_indicator hW.measurableSet]
          refine Eq.trans (lintegral_congr fun x => ?_) (lintegral_prod _ h3).symm
          exact (lintegral_indicator (s := {z | (x, z) ∈ W})
            (hW.measurableSet.preimage (by fun_prop)) _).symm
      _ ≤ ∫⁻ p in W, ‖τ n p‖ₑ := by
          refine lintegral_mono fun p => enorm_le_iff_norm_le.2 ?_
          simpa [Fin.prod_univ_two, Prod.norm_def] using (τ n p).le_opNorm ![(0, 1), (0, I)]
      _ ≤ _ := by
          rw [← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
          exact ENNReal.ofReal_le_ofReal (hK n)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal (2 * η) * ENNReal.ofReal K ≤ ε := by
    have h3 : Tendsto (fun η : ℝ => ENNReal.ofReal (2 * η * K)) (𝓝[>] 0) (𝓝 0) :=
      ((ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨η, h4, hη⟩ := ((h3.eventually_le_const hε).and self_mem_nhdsWithin).exists
    exact ⟨η, hη, (ENNReal.ofReal_mul (mul_nonneg zero_le_two (le_of_lt hη))).symm.trans_le h4⟩
  have h3 : ∀ᶠ n in atTop, ∀ x ∈ Prod.fst '' tsupport g,
      ‖(∫ z, g (x, z) * τ n (x, z) ![(0, 1), (0, I)]) - R x‖ₑ ≤
        ENNReal.ofReal (2 * η) * ∫⁻ z in {z | (x, z) ∈ W}, ‖τ n (x, z) ![(0, 1), (0, I)]‖ₑ := by
    refine hC.induction_on (p := fun s => ∀ᶠ n in atTop, ∀ x ∈ s,
      ‖(∫ z, g (x, z) * τ n (x, z) ![(0, 1), (0, I)]) - R x‖ₑ ≤
        ENNReal.ofReal (2 * η) * ∫⁻ z in {z | (x, z) ∈ W}, ‖τ n (x, z) ![(0, 1), (0, I)]‖ₑ)
      (by simp) (fun s t hst ht => ht.mono fun n hn x hx => hn x (hst hx))
      (fun s t hs ht => (hs.and ht).mono fun n hn x hx => hx.elim (hn.1 x) (hn.2 x)) fun x₁ _ => ?_
    obtain ⟨C, h4⟩ := key x₁
    obtain ⟨δ, hδ, -, h5⟩ := h4 η hη
    exact ⟨ball x₁ δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x₁ hδ), h5⟩
  filter_upwards [h3] with n hn
  refine le_trans (lintegral_mono fun x => ?_) ((lintegral_const_mul' (ENNReal.ofReal (2 * η)) _
    ENNReal.ofReal_ne_top).trans_le ((mul_le_mul_right (h2 n) _).trans hηε))
  by_cases hx : x ∈ Prod.fst '' tsupport g
  · exact hn x hx
  · simp [hR0 x hx, hg0 hx]

/-- **Weak convergence of thick curves** over bounded sets. -/
theorem TendstoZeros.tendsto_integral_of_isThickCurve {V : Set (ℂ × ℂ)}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K : ℝ} {ε : ℕ → ℝ} (hV : IsOpen V) (hVW : V ⊆ W)
    (h : TendstoZeros V Z τ f) (hW : IsOpen W) (hb : Bornology.IsBounded W)
    (hτ : ∀ᶠ n in atTop, IsThickCurve J K (ε n) W (Z n) (τ n) ∧ ∫ p in W, ‖τ n p‖ ≤ K)
    {g : ℂ × ℂ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (hgV : tsupport g ⊆ V)
    (hf : ∀ p ∈ tsupport g, ∃ᶠ w in 𝓝 p.2, f (p.1, w) ≠ 0) :
    Continuous (fun x => ∑ᶠ w, (analyticOrderAt (fun w => f (x, w)) w).toNat * g (x, w)) ∧
      Tendsto (fun n => ∫ p, g p * τ n p ![(0, 1), (0, I)]) atTop (𝓝 (∫ x, ∑ᶠ w,
        (analyticOrderAt (fun w => f (x, w)) w).toNat * g (x, w))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hτ
  have h1 (n : ℕ) := hN (n + N) (Nat.le_add_left _ _)
  have h2 := tendsto_add_atTop_nat N
  have h3 : TendstoZeros V (fun n => Z (n + N)) (fun n => τ (n + N)) f :=
    ⟨h.analyticOnNhd, h.frequently_ne,
      fun K hK hKV hf => h2.eventually (h.eventually_notMem K hK hKV hf),
      fun D m hD hDV hm => h2.eventually (h.eventually_eq D m hD hDV hm)⟩
  have h4 (n : ℕ) : ContDiffOn ℝ ∞ (τ (n + N)) V ∧ (∀ p ∈ V, extDeriv (τ (n + N)) p = 0) ∧
      ∀ p ∈ V \ Z (n + N), τ (n + N) p = 0 :=
    ⟨(h1 n).1.contDiffOn.mono hVW, fun p hp => (h1 n).1.extDeriv_eq_zero p (hVW hp),
      fun p hp => (h1 n).1.eq_zero p (hVW hp.1) hp.2⟩
  have h5 (n : ℕ) : IntegrableOn (τ (n + N)) W := .of_bound hb.measure_lt_top
    ((h1 n).1.contDiffOn.continuousOn.aestronglyMeasurable hW.measurableSet) _
    (ae_restrict_of_forall_mem hW.measurableSet (h1 n).1.norm_le)
  refine ⟨h3.continuous_finsum hV h4 hg hc hgV hf, (tendsto_add_atTop_iff_nat N).1
    (h3.tendsto_integral hV h4 (fun n => (h5 n).mono_set hVW) (K := K) (fun n => ?_) hg hc hgV hf)⟩
  exact (setIntegral_mono_set (h5 n).norm (.of_forall fun p => norm_nonneg _)
    hVW.eventuallyLE).trans (h1 n).2

end EmbeddedContact
