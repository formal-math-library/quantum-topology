/-
Collapsing a collar of a surface and squeezing a disc into a small ball.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide

/-!
# Collapses and squeezes

A collar of a regular compact zero set is collapsed to it keeping the signs of the function, and
a disc in a chart is squeezed into a small ball missing a given nowhere dense set.

## Main results

* `WaldhausenSphere.mfderiv_neg_mul_ne_zero`: products of functions with disjoint zero sets.
* `WaldhausenSphere.exists_collapse`: the collapse.
* `WaldhausenSphere.exists_squeeze`: the squeeze, given by the motion that undoes it.
-/

open Set Metric Filter Function Topology Canon
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N]

omit [TopologicalSpace N] in
/-- Where `0 ≤ a` implies `0 < b`, minus the product is nonnegative between the two zero sets. -/
theorem nonneg_neg_mul_iff {a b : N → ℝ} (hab : ∀ x, 0 ≤ a x → 0 < b x) (x : N) :
    0 ≤ -(a x * b x) ↔ a x ≤ 0 ∧ 0 ≤ b x := by
  refine ⟨fun hx => ?_, fun hx => neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg hx.1 hx.2)⟩
  rcases lt_or_ge (a x) 0 with ha | ha
  · exact ⟨ha.le, by nlinarith⟩
  · have := hab x ha
    exact ⟨by nlinarith, this.le⟩

omit [TopologicalSpace N] in
/-- Where `0 ≤ a` implies `0 < b`, minus the product is positive strictly between the zero sets. -/
theorem pos_neg_mul_iff {a b : N → ℝ} (hab : ∀ x, 0 ≤ a x → 0 < b x) (x : N) :
    0 < -(a x * b x) ↔ a x < 0 ∧ 0 < b x := by
  refine ⟨fun hx => ?_, fun hx => neg_pos.2 (mul_neg_of_neg_of_pos hx.1 hx.2)⟩
  rcases lt_or_ge (a x) 0 with ha | ha
  · exact ⟨ha, by nlinarith⟩
  · nlinarith [hab x ha]

section Smooth

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Minus the product of functions regular on their disjoint zero sets is regular on its own. -/
theorem mfderiv_neg_mul_ne_zero {a b : N → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b)
    (hra : ∀ x, a x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) a x ≠ 0)
    (hrb : ∀ x, b x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b x ≠ 0)
    (hab : ∀ x, 0 ≤ a x → 0 < b x) (x : N) (hx : -(a x * b x) = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -(a y * b y)) x ≠ 0 := by
  have h := (((ha x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt.mul
    ((hb x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt).neg
  intro h0
  rw [show (fun y => -(a y * b y)) = -(a * b) from rfl, h.mfderiv] at h0
  let da : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) a x
  let db : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b x
  have h1 : ∀ v, a x * db v + b x * da v = 0 := fun v =>
    neg_eq_zero.1 (DFunLike.congr_fun h0 v)
  rcases mul_eq_zero.1 (neg_eq_zero.1 hx) with hax | hbx
  · refine hra x hax (ContinuousLinearMap.ext fun v => ?_)
    have := h1 v
    rw [hax, zero_mul, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left (hab x hax.ge).ne'
  · refine hrb x hbx (ContinuousLinearMap.ext fun v => ?_)
    have := h1 v
    rw [hbx, zero_mul, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_left fun hax => (hab x hax.ge).ne' hbx

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- A thin collar of a regular zero set is collapsed to it by a map keeping weak signs and fixing
the zero set and the points outside twice the collar. -/
theorem exists_collapse {h : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (η : ℝ) (r : N → N), 0 < η ∧ 2 * η ≤ η₀ ∧ Continuous r ∧ (∀ x, h x = 0 → r x = x) ∧
      (∀ x, 2 * η ≤ |h x| → r x = x) ∧ (∀ x, |h x| ≤ η → h (r x) = 0) ∧
      (∀ x, 0 ≤ h x → 0 ≤ h (r x)) ∧ (∀ x, h x ≤ 0 → h (r x) ≤ 0) ∧
      ∀ x, |h x| ≤ 2 * η → |h (r x)| ≤ 2 * η := by
  classical
  obtain ⟨ε, c, hε, hc, hch, hc0⟩ := Chartwise.IsCompactSide.exists_slab (h := h)
    ⟨hh, hreg, (isClosed_le continuous_const hh.continuous).isCompact⟩
  obtain ⟨η₁, hη₁, hrange⟩ : ∃ η₁ > (0 : ℝ), ∀ x, |h x| < η₁ → x ∈ range c := by
    obtain ⟨m, hm, hle⟩ := hc.isOpen_range.isClosed_compl.isCompact.exists_forall_le'
      hh.continuous.abs.continuousOn (a := 0)
      fun x (hx : x ∉ range c) => abs_pos.2 fun h0 => hx ⟨_, hc0 ⟨x, h0⟩⟩
    exact ⟨m, hm, fun x hx => by_contra fun hn => (hle x hn).not_gt hx⟩
  set η := min η₀ (min η₁ ε) / 4
  have hη : 0 < η := by positivity
  have hηη₀ : 2 * η ≤ η₀ := by
    have := min_le_left η₀ (min η₁ ε)
    simp only [η]
    linarith
  have hηη₁ : 2 * η < η₁ := by
    have := (min_le_right η₀ (min η₁ ε)).trans (min_le_left η₁ ε)
    simp only [η]
    linarith
  have hηε : 2 * η < ε := by
    have := (min_le_right η₀ (min η₁ ε)).trans (min_le_right η₁ ε)
    simp only [η]
    linarith
  set φ : ℝ → ℝ := fun u => max (-(2 * η)) (min (2 * η) (2 * (u - max (-η) (min η u))))
  have hφI : ∀ u, φ u / ε ∈ Ioo (-1 : ℝ) 1 := fun u => by
    have h1 : -(2 * η) ≤ φ u := le_max_left _ _
    have h2 : φ u ≤ 2 * η := max_le (by linarith) (min_le_left _ _)
    exact ⟨by rw [lt_div_iff₀ hε]; linarith, by rw [div_lt_iff₀ hε]; linarith⟩
  let κ : {x | h x = 0} × Ioo (-1 : ℝ) 1 → N := fun p =>
    c (p.1, ⟨φ (ε * p.2) / ε, hφI _⟩)
  have hκ : Continuous κ := hc.continuous.comp (continuous_fst.prodMk
    (Continuous.subtype_mk (by fun_prop) _))
  set R : N → N := Function.extend c κ id
  have hR : ∀ p, R (c p) = κ p := fun p => hc.injective.extend_apply _ _ p
  have hRc : ContinuousOn R (range c) := by
    rintro _ ⟨p, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    rw [← hc.continuousAt_iff]
    exact hκ.continuousAt.congr (Eventually.of_forall fun q => (hR q).symm)
  set r : N → N := fun x => if |h x| ≤ 2 * η then R x else x
  have hval : ∀ x, |h x| ≤ 2 * η → h (r x) = φ (h x) := fun x hx => by
    obtain ⟨⟨s, t⟩, rfl⟩ := hrange x (hx.trans_lt hηη₁)
    simp only [r, if_pos hx, hR, κ, hch]
    rw [mul_div_cancel₀ _ hε.ne']
  have hfix : ∀ x, |h x| = 2 * η ∨ h x = 0 → R x = x := fun x hx => by
    have hx' : |h x| ≤ 2 * η := hx.elim le_of_eq fun h0 => by rw [h0, abs_zero]; positivity
    obtain ⟨⟨s, t⟩, rfl⟩ := hrange x (hx'.trans_lt hηη₁)
    rw [hR]
    refine congrArg (fun u => c (s, u)) (Subtype.ext ?_)
    show φ (ε * (t : ℝ)) / ε = t
    have hφ : φ (ε * t) = ε * t := by
      rw [hch] at hx
      rcases hx with h2 | h0
      · rcases (abs_eq (by positivity)).1 h2 with h3 | h3 <;> rw [h3] <;>
          simp only [φ, max_def, min_def] <;> split_ifs <;> linarith
      · simp only [φ, h0, max_def, min_def]
        split_ifs <;> linarith
    rw [hφ, mul_div_cancel_left₀ _ hε.ne']
  refine ⟨η, r, hη, hηη₀, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · exact continuous_if_le hh.continuous.abs continuous_const
      (hRc.mono fun x hx => hrange x (lt_of_le_of_lt hx hηη₁)) continuous_id.continuousOn
      fun x hx => hfix x (.inl hx)
  · simp only [r]
    split_ifs with h1
    exacts [hfix x (.inr hx), rfl]
  · simp only [r]
    split_ifs with h1
    exacts [hfix x (.inl (le_antisymm h1 hx)), rfl]
  · rw [hval x (hx.trans (by linarith))]
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    simp only [φ, max_def, min_def]
    split_ifs <;> linarith
  · by_cases h1 : |h x| ≤ 2 * η
    · rw [hval x h1]
      simp only [φ, max_def, min_def]
      split_ifs <;> linarith
    · simpa only [r, if_neg h1] using hx
  · by_cases h1 : |h x| ≤ 2 * η
    · rw [hval x h1]
      simp only [φ, max_def, min_def]
      split_ifs <;> linarith
    · simpa only [r, if_neg h1] using hx
  · rw [hval x hx]
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

end Smooth

variable [T2Space N]

/-- A disc in a chart is squeezed into a small ball off a nowhere dense set: the motion undoing
the squeeze carries that set off the rim and moves points only inside a given open set about the
disc. -/
theorem exists_squeeze {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (hsrc : closedBall 0 1 ×ˢ {0} ⊆ e.source) {O : Set N} (hO : IsOpen O)
    (heO : MapsTo e (closedBall 0 1 ×ˢ {0}) O) {K : Set N} (hK : IsClosed K)
    (hKd : Dense Kᶜ) :
    ∃ Φ : C(I × N, N), (∀ x, Φ (0, x) = x) ∧ (∀ t, Injective fun x => Φ (t, x)) ∧
      (∀ t, ∀ x ∉ O, Φ (t, x) = x) ∧ (∀ t, ∀ x ∈ O, Φ (t, x) ∈ O) ∧
      ∀ x ∈ K, Φ (1, x) ∉ (fun z : ℂ => e (z, 0)) '' sphere 0 1 := by
  classical
  -- a ball of a stretched chart inside `O`
  obtain ⟨ρ, hρ, hρsub⟩ : ∃ ρ > (0 : ℝ), ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 + ρ → |p.2| ≤ ρ →
      p ∈ e.source ∩ e ⁻¹' O := by
    obtain ⟨δ, hδ, hthick⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
      (isCompact_singleton (x := (0 : ℝ)))).exists_thickening_subset_open
      (e.isOpen_inter_preimage hO) fun p hp => ⟨hsrc hp, heO hp⟩
    refine ⟨δ / 2, half_pos hδ, fun p h1 h2 => hthick (mem_thickening_iff.2
      ⟨((min 1 ‖p.1‖⁻¹) • p.1, 0), ⟨?_, rfl⟩, ?_⟩)⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      rcases eq_or_ne ‖p.1‖ 0 with h0 | h0
      · simp [h0]
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans
          (inv_mul_cancel₀ h0).le
    · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, dist_eq_norm]
      refine ⟨?_, by linarith⟩
      rcases le_total ‖p.1‖ 1 with h3 | h3
      · rcases eq_or_ne ‖p.1‖ 0 with h0 | h0
        · simp [norm_eq_zero.1 h0, hδ]
        · rw [min_eq_left ((one_le_inv₀ (lt_of_le_of_ne (norm_nonneg _) h0.symm)).2 h3), one_smul,
            sub_self, norm_zero]
          exact hδ
      · rw [min_eq_right (inv_le_one_of_one_le₀ h3),
          show p.1 - ‖p.1‖⁻¹ • p.1 = (1 - ‖p.1‖⁻¹) • p.1 by rw [sub_smul, one_smul], norm_smul,
          Real.norm_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ h3)), sub_mul, one_mul,
          inv_mul_cancel₀ (by linarith)]
        linarith
  have hs : ρ / (1 + ρ) ≠ 0 := by positivity
  let L : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (ρ / (1 + ρ)) hs))
  have hL : ∀ q, L q = (q.1, ρ / (1 + ρ) * q.2) := fun _ => rfl
  set f := L.toHomeomorph.transOpenPartialHomeomorph e
  have hball : ∀ q : ℂ × ℝ, ‖q‖ ≤ 1 + ρ → q ∈ f.source ∧ f q ∈ O := fun q hq => by
    obtain ⟨h1, h2⟩ := max_le_iff.1 ((Prod.norm_def q).symm.trans_le hq)
    refine hρsub (L q) (by rw [hL]; exact h1) ?_
    rw [hL, abs_mul, abs_of_pos (by positivity), ← Real.norm_eq_abs]
    calc ρ / (1 + ρ) * ‖q.2‖ ≤ ρ / (1 + ρ) * (1 + ρ) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ρ := div_mul_cancel₀ _ (by positivity)
  -- a centre off the set
  obtain ⟨c, hcρ, hcK⟩ : ∃ c : ℂ × ℝ, ‖c‖ < ρ / 4 ∧ f c ∉ K := by
    have hsub : ball (0 : ℂ × ℝ) (ρ / 4) ⊆ f.source := fun q hq =>
      (hball q (by linarith [mem_ball_zero_iff.1 hq])).1
    obtain ⟨y, ⟨q, hq, rfl⟩, hy⟩ := hKd.inter_open_nonempty _
      (f.isOpen_image_of_subset_source isOpen_ball hsub)
      ⟨_, mem_image_of_mem f (mem_ball_self (by positivity))⟩
    exact ⟨q, mem_ball_zero_iff.1 hq, hy⟩
  set R := 1 + 3 * ρ / 4
  have hB : ∀ q ∈ closedBall c R, q ∈ f.source ∧ f q ∈ O := fun q hq => hball q (by
    have := norm_le_norm_add_norm_sub' q c
    rw [mem_closedBall, dist_eq_norm] at hq
    simp only [R] at hq
    linarith)
  obtain ⟨ε, hε, hε4, hεK⟩ : ∃ ε > (0 : ℝ), ε ≤ ρ / 4 ∧ ∀ q ∈ closedBall c ε, f q ∉ K := by
    have hcs : c ∈ f.source := (hball c (by linarith)).1
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1
      ((f.isOpen_inter_preimage hK.isOpen_compl).mem_nhds ⟨hcs, hcK⟩)
    refine ⟨min (ε / 2) (ρ / 4), by positivity, min_le_right _ _, fun q hq => (hsub ?_).2⟩
    rw [mem_ball]
    linarith [mem_closedBall.1 hq, min_le_left (ε / 2) (ρ / 4)]
  set r₁ := 1 + ρ / 4
  have hRpos : 0 < R := by simp only [R]; linarith
  have hr₁R : r₁ < R := by simp only [R, r₁]; linarith
  have hεr₁ : ε < r₁ := by simp only [r₁]; linarith
  set β := 1 - r₁ / R
  have hβ0 : 0 < β := sub_pos.2 ((div_lt_one hRpos).2 hr₁R)
  have hβ1 : β < 1 := by
    have : 0 < r₁ / R := div_pos (by linarith) hRpos
    simp only [β]
    linarith
  have hcoef : 0 < r₁ / ε - β := by
    linarith [(one_lt_div hε).2 hεr₁]
  set a : I → ℝ → ℝ := fun t r =>
    (1 - t) + t * max 1 (β + (r₁ / ε - β) * (ε / max r ε))
  have ha1 : ∀ t r, 1 ≤ a t r := fun t r => by
    have := mul_le_mul_of_nonneg_left
      (le_max_left 1 (β + (r₁ / ε - β) * (ε / max r ε))) t.2.1
    simp only [a]
    linarith
  have hac : Continuous fun p : I × ℝ => a p.1 p.2 := by
    have : Continuous fun p : I × ℝ => ε / max p.2 ε := continuous_const.div (by fun_prop)
      fun p => (lt_max_of_lt_right hε).ne'
    fun_prop
  have hmono : ∀ t, StrictMonoOn (fun r => r * a t r) (Ici 0) := fun t r hr r' hr' hlt => by
    have key : ∀ x, 0 ≤ x → x * max 1 (β + (r₁ / ε - β) * (ε / max x ε)) =
        max x (β * x + (r₁ / ε - β) * min x ε) := fun x hx => by
      rw [mul_max_of_nonneg _ _ hx, mul_one]
      congr 1
      rcases le_total x ε with h | h
      · rw [max_eq_right h, min_eq_left h, div_self hε.ne']
        ring
      · rw [max_eq_left h, min_eq_right h]
        field_simp [(hε.trans_le h).ne']
    simp only [a, mul_add, mul_left_comm _ (t : ℝ), key r hr, key r' hr']
    rcases t.2.2.eq_or_lt with ht | ht
    · rw [ht]
      have h1 : β * r < β * r' := mul_lt_mul_of_pos_left hlt hβ0
      have h2 := mul_le_mul_of_nonneg_left (min_le_min_right ε hlt.le) hcoef.le
      have h3 : max r (β * r + (r₁ / ε - β) * min r ε) <
          max r' (β * r' + (r₁ / ε - β) * min r' ε) := max_lt_max hlt (by linarith)
      linarith
    · have h1 : r * (1 - (t : ℝ)) < r' * (1 - (t : ℝ)) :=
        mul_lt_mul_of_pos_right hlt (by linarith)
      have h3 : max r (β * r + (r₁ / ε - β) * min r ε) ≤
          max r' (β * r' + (r₁ / ε - β) * min r' ε) := by
        refine max_le_max hlt.le (add_le_add (mul_le_mul_of_nonneg_left hlt.le hβ0.le) ?_)
        exact mul_le_mul_of_nonneg_left (min_le_min_right ε hlt.le) hcoef.le
      linarith [mul_le_mul_of_nonneg_left h3 t.2.1]
  have haR : ∀ t r, R ≤ r → a t r = 1 := fun t r hr => by
    have hεr : ε ≤ r := (hεr₁.trans hr₁R).le.trans hr
    have : β + (r₁ / ε - β) * (ε / max r ε) ≤ 1 := by
      rw [max_eq_left hεr]
      have h1 : (r₁ / ε - β) * (ε / r) ≤ r₁ / r := by
        rw [show r₁ / r = r₁ / ε * (ε / r) by field_simp]
        exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le (hε.le.trans hεr))
      have h2 : r₁ / r ≤ r₁ / R := div_le_div_of_nonneg_left (by linarith) hRpos hr
      simp only [β] at h1 ⊢
      linarith
    simp only [a, max_eq_left this]
    ring
  let ψ : I → ℂ × ℝ → ℂ × ℝ := fun t q => c + a t ‖q - c‖ • (q - c)
  have hψn : ∀ t q, ‖ψ t q - c‖ = ‖q - c‖ * a t ‖q - c‖ := fun t q => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (zero_le_one.trans (ha1 _ _)),
      mul_comm]
  have hψB : ∀ t, MapsTo (ψ t) (closedBall c R) (closedBall c R) := fun t q hq => by
    rw [mem_closedBall, dist_eq_norm] at hq ⊢
    rw [hψn]
    exact ((hmono t).monotoneOn (norm_nonneg _) hRpos.le hq).trans_eq (by simp [haR t R le_rfl])
  have hψi : ∀ t, Injective (ψ t) := fun t p q h => by
    have hn : ‖p - c‖ = ‖q - c‖ := (hmono t).injOn (norm_nonneg _) (norm_nonneg _)
      (by simp only [← hψn, h])
    have h' : a t ‖q - c‖ • (p - c) = a t ‖q - c‖ • (q - c) := by
      simpa [ψ, hn] using h
    exact sub_left_injective
      (smul_right_injective _ (by linarith [ha1 t ‖q - c‖] : a t ‖q - c‖ ≠ 0) h')
  set B := f '' closedBall c R
  have hBc : IsClosed B := ((isCompact_closedBall c R).image_of_continuousOn
    (f.continuousOn.mono fun q hq => (hB q hq).1)).isClosed
  have hBo : IsOpen (f '' ball c R) := f.isOpen_image_of_subset_source isOpen_ball
    fun q hq => (hB q (ball_subset_closedBall hq)).1
  have hBsym : ∀ x ∈ B, f.symm x ∈ closedBall c R ∧ f (f.symm x) = x := by
    rintro _ ⟨q, hq, rfl⟩
    rw [f.left_inv (hB q hq).1]
    exact ⟨hq, rfl⟩
  let Φ : I × N → N := fun p => if p.2 ∈ B then f (ψ p.1 (f.symm p.2)) else p.2
  have hin : ∀ t x, x ∈ B → Φ (t, x) = f (ψ t (f.symm x)) ∧ Φ (t, x) ∈ B := fun t x hx => by
    simp only [Φ, if_pos hx, true_and]
    exact mem_image_of_mem f (hψB t (hBsym x hx).1)
  have hout : ∀ t x, x ∉ B → Φ (t, x) = x := fun t x hx => if_neg hx
  have hedge : ∀ t x, x ∉ f '' ball c R → Φ (t, x) = x := fun t x hx => by
    by_cases hxB : x ∈ B
    · obtain ⟨q, hq, rfl⟩ := hxB
      have hq' : R ≤ ‖q - c‖ := by
        rw [← dist_eq_norm]
        exact not_lt.1 fun hlt => hx (mem_image_of_mem f (mem_ball.2 hlt))
      rw [(hin t _ (mem_image_of_mem f hq)).1, f.left_inv (hB q hq).1]
      simp [ψ, haR t _ hq']
    · exact hout t x hxB
  have hΦ : Continuous Φ := by
    rw [← continuousOn_univ]
    refine (ContinuousOn.union_of_isClosed (s := univ ×ˢ B) (t := univ ×ˢ (f '' ball c R)ᶜ)
      ?_ ?_ (isClosed_univ.prod hBc) (isClosed_univ.prod hBo.isClosed_compl)).mono
      fun p _ => (em (p.2 ∈ B)).imp (fun hp => ⟨trivial, hp⟩)
        fun hp => ⟨trivial, fun h' => hp (image_mono ball_subset_closedBall h')⟩
    · refine (f.continuousOn.comp ?_ fun p hp => (hB _ (hψB p.1 (hBsym _ hp.2).1)).1).congr
        fun p hp => (hin p.1 p.2 hp.2).1
      have hsym : ContinuousOn (fun p : I × N => f.symm p.2 - c) (univ ×ˢ B) :=
        (f.continuousOn_symm.comp continuous_snd.continuousOn fun p hp => by
          obtain ⟨h1, h2⟩ := hBsym _ hp.2
          exact h2 ▸ f.map_source (hB _ h1).1).sub continuousOn_const
      exact continuousOn_const.add
        ((hac.comp_continuousOn (continuousOn_fst.prodMk hsym.norm)).smul hsym)
    · exact continuous_snd.continuousOn.congr fun p hp => hedge p.1 p.2 hp.2
  refine ⟨⟨Φ, hΦ⟩, fun x => ?_, fun t x y hxy => ?_, fun t x hx => ?_, fun t x hx => ?_,
    fun x hx => ?_⟩
  · by_cases hxB : x ∈ B
    · show Φ (0, x) = x
      rw [(hin 0 x hxB).1]
      simp [ψ, a, (hBsym x hxB).2]
    · exact hout 0 x hxB
  · change Φ (t, x) = Φ (t, y) at hxy
    by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B
    · rw [(hin t x hxB).1, (hin t y hyB).1] at hxy
      have h1 := hψi t (f.injOn (hB _ (hψB t (hBsym x hxB).1)).1
        (hB _ (hψB t (hBsym y hyB).1)).1 hxy)
      rw [← (hBsym x hxB).2, ← (hBsym y hyB).2, h1]
    · exact absurd ((hxy.trans (hout t y hyB)) ▸ (hin t x hxB).2) hyB
    · exact absurd (((hout t x hxB).symm.trans hxy).symm ▸ (hin t y hyB).2) hxB
    · rwa [hout t x hxB, hout t y hyB] at hxy
  · exact hout t x fun ⟨q, hq, hqx⟩ => hx (hqx ▸ (hB q hq).2)
  · by_cases hxB : x ∈ B
    · obtain ⟨q, hq, hqx⟩ := (hin t x hxB).2
      show Φ (t, x) ∈ O
      exact hqx ▸ (hB q hq).2
    · show Φ (t, x) ∈ O
      rwa [hout t x hxB]
  · rintro ⟨u, hu, hux⟩
    change e (u, 0) = Φ (1, x) at hux
    have hu1 := mem_sphere_zero_iff_norm.1 hu
    have hud : ‖((u, 0) : ℂ × ℝ) - c‖ ≤ r₁ := by
      refine (norm_sub_le _ _).trans ?_
      rw [Prod.norm_def, hu1, norm_zero, max_eq_left zero_le_one]
      simp only [r₁]
      linarith
    have hfu : f (u, 0) = e (u, 0) := by
      show e (L (u, 0)) = e (u, 0)
      rw [hL, mul_zero]
    have huB : e (u, 0) ∈ B := hfu ▸ mem_image_of_mem f
      (mem_closedBall.2 ((dist_eq_norm _ _).trans_le (hud.trans hr₁R.le)))
    have hxB : x ∈ B := by
      by_contra hxB
      exact hxB (hout 1 x hxB ▸ hux ▸ huB)
    obtain ⟨hq, hfq⟩ := hBsym x hxB
    rw [(hin 1 x hxB).1, ← hfu] at hux
    have hψq : ψ 1 (f.symm x) = (u, 0) :=
      f.injOn (hB _ (hψB 1 hq)).1 (hball _ (by simp [Prod.norm_def, hu1]; linarith)).1 hux.symm
    refine hεK (f.symm x) ?_ (hfq.symm ▸ hx)
    rw [mem_closedBall, dist_eq_norm]
    refine not_lt.1 fun hlt => ?_
    have h1 : ‖ψ 1 (f.symm x) - c‖ ≤ r₁ := hψq ▸ hud
    have h2 := hmono 1 hε.le (norm_nonneg _) hlt
    rw [hψn] at h1
    have h3 : r₁ ≤ ε * a 1 ε := by
      simp only [a, Icc.coe_one, sub_self, zero_add, one_mul, max_self, div_self hε.ne', mul_one,
        add_sub_cancel]
      exact (mul_div_cancel₀ r₁ hε.ne').ge.trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le)
    linarith

end WaldhausenSphere
