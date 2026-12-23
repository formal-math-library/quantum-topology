/-
Broken limits of closed two-forms that count intersections.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BrokenLimits
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderEnergy
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LocalLimits
import Canon.Lemmas.EmbeddedContact.WeightedCurve.NearlyMonotone
import Canon.Lemmas.EmbeddedContact.WeightedCurve.NoEnergy

/-!
# Broken limits of thick forms

We consider closed two-forms on the product of the line with a contact manifold that are thick
curves wherever their energy is bounded. If they tend to cylinders over closed orbits far up and far
down, the energy is bounded at all heights, and a subsequence has a broken limit.

## Main results

* `EmbeddedContact.exists_monotone_limit`: functions that nearly increase have a limit.
* `EmbeddedContact.eventually_slabEnergy_le_add`: the energies of thick forms nearly increase.
* `EmbeddedContact.exists_isBrokenLimit_of_isThickFormAt`: broken limits of thick forms.
-/

open Filter Manifold Manifold3 MeasureTheory Metric Module Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- **Functions that nearly increase** and do not jump have a limit. -/
theorem exists_monotone_limit {f : ℕ → ℝ → ℝ} (h : ∀ R : ℝ, ∃ C : ℝ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R, s ≤ t →
      |f n s| ≤ C ∧ f n s ≤ f n t + ε ∧ f n t ≤ f n s + C * (t - s)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ g : ℝ → ℝ, Monotone g ∧ ∀ b t, Tendsto b atTop (𝓝 t) →
      Tendsto (fun n => f (ψ n) (b n)) atTop (𝓝 (g t)) := by
  -- convergence at rational points
  have hB (q : ℚ) : ∃ B : ℝ, ∀ n, f n q ∈ Icc (-B) B := by
    obtain ⟨C, hC⟩ := h |(q : ℝ)|
    have h1 : IsBoundedUnder (· ≤ ·) atTop fun n => |f n q| := by
      refine ⟨C, eventually_map.2 ((hC 1 one_pos).mono fun n hn => ?_)⟩
      exact (hn q ⟨neg_abs_le _, le_abs_self _⟩ q ⟨neg_abs_le _, le_abs_self _⟩ le_rfl).1
    obtain ⟨B, hB⟩ := h1.bddAbove_range
    exact ⟨B, fun n => abs_le.1 (hB (mem_range_self n))⟩
  choose B hB using hB
  obtain ⟨G, -, ψ, hψ, hG⟩ := (isCompact_univ_pi fun q : ℚ => isCompact_Icc (a := -B q)
    (b := B q)).tendsto_subseq (x := fun n (q : ℚ) => f n q) fun n q _ => hB q n
  have hG (q : ℚ) : Tendsto (fun n => f (ψ n) q) atTop (𝓝 (G q)) := tendsto_pi_nhds.1 hG q
  have hbound (R : ℝ) : ∃ C : ℝ, ∀ s t : ℚ, (s : ℝ) ∈ Icc (-R) R → (t : ℝ) ∈ Icc (-R) R → s ≤ t →
      G s ≤ G t ∧ G t ≤ G s + C * (t - s) := by
    obtain ⟨C, hC⟩ := h R
    refine ⟨C, fun s t hs ht hst => ⟨le_of_forall_pos_le_add fun ε hε => ?_, ?_⟩⟩
    · refine le_of_tendsto_of_tendsto (hG s) ((hG t).add_const ε) ?_
      filter_upwards [hψ.tendsto_atTop.eventually (hC ε hε)] with n hn
      exact (hn s hs t ht (Rat.cast_le.2 hst)).2.1
    · refine le_of_tendsto_of_tendsto (hG t) ((hG s).add_const _) ?_
      filter_upwards [hψ.tendsto_atTop.eventually (hC 1 one_pos)] with n hn
      exact (hn s hs t ht (Rat.cast_le.2 hst)).2.2
  have hmono : Monotone G := fun s t hst => by
    obtain ⟨C, hC⟩ := hbound (max |(s : ℝ)| |(t : ℝ)|)
    exact (hC s t (abs_le.1 (le_max_left _ _)) (abs_le.1 (le_max_right _ _)) hst).1
  -- the limit
  let g (t : ℝ) : ℝ := ⨅ q : {q : ℚ // t < q}, G q
  have hne (t : ℝ) : Nonempty {q : ℚ // t < q} := (exists_rat_gt t).elim fun q hq => ⟨⟨q, hq⟩⟩
  have hg₀ {t : ℝ} {q : ℚ} (hq : (q : ℝ) < t) : G q ≤ g t :=
    le_ciInf fun q' => hmono (Rat.cast_le.1 (hq.trans q'.2).le)
  have hbdd (t : ℝ) : BddBelow (range fun q : {q : ℚ // t < q} => G q) := by
    obtain ⟨q, hq⟩ := exists_rat_lt t
    exact ⟨G q, forall_mem_range.2 fun q' => hmono (Rat.cast_le.1 (hq.trans q'.2).le)⟩
  have hg₁ {t : ℝ} {q : ℚ} (hq : t < q) : g t ≤ G q := ciInf_le (hbdd t) ⟨q, hq⟩
  refine ⟨ψ, hψ, g, fun s t hst => le_ciInf fun q => hg₁ (hst.trans_lt q.2), fun b t hb => ?_⟩
  obtain ⟨C, hC⟩ := h (|t| + 1)
  obtain ⟨C', hC'⟩ := hbound (|t| + 1)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hδ : 0 < min 1 (ε / (8 * (|C'| + 1))) := lt_min one_pos (by positivity)
  set δ := min 1 (ε / (8 * (|C'| + 1)))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : |C'| * (2 * δ) ≤ ε / 4 := by
    have h1 : δ * (8 * (|C'| + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [abs_nonneg C']
  obtain ⟨q₁, h1, h2⟩ := exists_rat_btwn (sub_lt_self t hδ)
  obtain ⟨q₂, h3, h4⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
  have ht := neg_abs_le t
  have ht' := le_abs_self t
  have hq₁ : (q₁ : ℝ) ∈ Icc (-(|t| + 1)) (|t| + 1) := ⟨by linarith, by linarith⟩
  have hq₂ : (q₂ : ℝ) ∈ Icc (-(|t| + 1)) (|t| + 1) := ⟨by linarith, by linarith⟩
  have h5 := (hC' q₁ q₂ hq₁ hq₂ (Rat.cast_le.1 (h2.trans h3).le)).2
  have h6 : C' * (q₂ - q₁) ≤ |C'| * (2 * δ) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C') (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C'))
  filter_upwards [hb.eventually (Ioo_mem_nhds h2 h3), hψ.tendsto_atTop.eventually
    (hC (ε / 4) (by positivity)), (hG q₁).eventually (lt_mem_nhds (sub_lt_self _ (show 0 < ε / 4 by
      positivity))), (hG q₂).eventually (gt_mem_nhds (lt_add_of_pos_right _ (show 0 < ε / 4 by
      positivity)))] with n hbn hn h7 h8
  have hbn' : b n ∈ Icc (-(|t| + 1)) (|t| + 1) :=
    ⟨hq₁.1.trans hbn.1.le, hbn.2.le.trans hq₂.2⟩
  have h9 := (hn _ hq₁ _ hbn' hbn.1.le).2.1
  have h10 := (hn _ hbn' _ hq₂ hbn.2.le).2.1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hg₀ h2, hg₁ h3]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ}
  {τ : ℕ → ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ}

/-- **Subsequences** of thick forms are thick. -/
theorem IsThickFormAt.comp {a : ℕ → ℝ} {x : ℝ × M} (h : IsThickFormAt X Z τ a x) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : IsThickFormAt X (Z ∘ φ) (τ ∘ φ) (a ∘ φ) x := by
  obtain ⟨K, ε, Φ, J₀, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨K, ε ∘ φ, Φ, J₀, h1, h2, h3, h4, fun n => h5 (φ n), h6.comp hφ.tendsto_atTop,
    hφ.tendsto_atTop.eventually h7⟩

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {he : IsLocalFrameOn (𝓡 3) Space ∞ e univ}
  {o : Manifold.Orientation (𝓡 3) M}

/-- The energy depends continuously on the height. -/
theorem IsCountingForm.continuous_slabEnergy (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
    {Z : Set (ℝ × M)} {c : (ℂ → ℝ × M) → ℤ} {τ : ℝ × M → (ℝ × Space) [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsCountingForm Z c τ) (hα : IsSmoothForm (𝓡 3) α) : Continuous (slabEnergy e α τ) := by
  have h1 := continuous_iff_continuousAt.2 fun t => (h.hasDerivAt_integral he hα t).continuousAt
  have h2 := intervalIntegral.continuous_primitive
    (fun a b => h1.intervalIntegrable (μ := MeasureTheory.volume) a b) 0
  refine ((h2.comp (continuous_add_const 1)).sub h2).congr fun s => ?_
  exact intervalIntegral.integral_interval_sub_left (h1.intervalIntegrable _ _)
    (h1.intervalIntegrable _ _)

variable (ho : ∀ y, ((he.toBasisAt (mem_univ y)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y)
  (hα : IsContactForm o α) (hX : IsTamedStructure α X) (hc : ∀ n, IsDiscCount (Z n) (c n))
  (hτ : ∀ n, IsCountingForm (Z n) (c n) (τ n))
include ho hα hX hc hτ

/-- **The energies of thick forms** have a limit for a subsequence, and if it is constant it is the
action of an orbit set. -/
theorem exists_limit_slabEnergy {a : ℕ → ℝ} (h : ∀ x, IsThickFormAt X Z τ a x) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ g : ℝ → ℝ, Monotone g ∧
      (∀ b t, Tendsto b atTop (𝓝 t) →
        Tendsto (fun n => slabEnergy e α (τ (ψ n)) (a (ψ n) + b n)) atTop (𝓝 (g t))) ∧
      ∀ C, (∀ t, g t = C) → ∃ q, IsOrbitSet α q ∧ action α q = C := by
  obtain ⟨ψ, hψ, g, hg, hgt⟩ := exists_monotone_limit
    (f := fun n s => slabEnergy e α (τ n) (a n + s)) (exists_slabEnergy_le ho hα hX hτ h)
  refine ⟨ψ, hψ, g, hg, hgt, fun C hC => ?_⟩
  obtain ⟨χ, hχ, w, hw, hwt⟩ := exists_tendstoCurve_of_isThickAt hX (fun n => hc (ψ n))
    isOpen_univ fun x _ => ((h x).isThickAt hτ).comp hψ
  have h1 (b : ℝ) : Tendsto (fun n => slabEnergy e α (τ (ψ (χ n))) (a (ψ (χ n)) + b)) atTop
      (𝓝 C) := hC b ▸ (hgt _ _ tendsto_const_nhds).comp hχ.tendsto_atTop
  have h2 : Tendsto (fun n => slabEnergy e α (τ (ψ (χ n))) (a (ψ (χ n)))) atTop (𝓝 C) := by
    simpa using h1 0
  have h3 (x : ℝ × M) := ((h x).comp hψ).comp hχ
  obtain ⟨q, hq, rfl⟩ := exists_eq_cylinderWeight_of_slabEnergy ho hα hX
    (fun n => hτ (ψ (χ n))) h3 hw hwt
    fun b => by simpa using (h1 b).sub h2
  exact ⟨q, hq, tendsto_nhds_unique (tendsto_slabEnergy ho hα hX (fun n => hτ (ψ (χ n))) h3 hq hwt)
    h2⟩

omit hc in
/-- The energies near an end tend to the action of its orbits. -/
theorem eventually_forall_abs_slabEnergy_sub_le {P : ℕ → ℝ → Prop} (hP : ∀ n, ∃ t, P n t)
    {q : Set M →₀ ℕ} (hq : IsOrbitSet α q) (h : ∀ b : ℕ → ℝ, (∀ n, P n (b n)) →
      (∀ x, IsThickFormAt X Z τ b x) ∧ TendstoCurve α X univ Z c b (cylinderWeight q)) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ t, P n t → |slabEnergy e α (τ n) t - action α q| ≤ δ := by
  have h1 (n : ℕ) : ∃ t, P n t ∧ (|slabEnergy e α (τ n) t - action α q| ≤ δ →
      ∀ t, P n t → |slabEnergy e α (τ n) t - action α q| ≤ δ) := by
    by_cases h2 : ∀ t, P n t → |slabEnergy e α (τ n) t - action α q| ≤ δ
    · exact (hP n).imp fun t ht => ⟨ht, fun _ => h2⟩
    · push Not at h2
      exact h2.imp fun t ht => ⟨ht.1, fun h3 => (ht.2.not_ge h3).elim⟩
  choose b hb hb' using h1
  have h2 := tendsto_slabEnergy ho hα hX hτ (h b hb).1 hq (h b hb).2
  filter_upwards [h2.eventually (Metric.closedBall_mem_nhds _ hδ)] with n hn
  exact hb' n hn

/-- **The energies of thick forms nearly increase**, if the forms are thick wherever their energy is
bounded. -/
theorem eventually_slabEnergy_le_add {L : ℝ} (hn : IsNondegenerateBelow α L)
    (hthick : ∀ (φ : ℕ → ℕ) (a : ℕ → ℝ) (B : ℝ), StrictMono φ →
      (∀ n, |slabEnergy e α (τ (φ n)) (a n)| ≤ B) → ∀ x, IsThickFormAt X (Z ∘ φ) (τ ∘ φ) a x)
    {p q : Set M →₀ ℕ} (hL : action α p < L ∧ action α q < L)
    (hp : IsOrbitSet α p ∧ ∃ b₀ : ℕ → ℝ, ∀ b : ℕ → ℝ, (∀ n, b₀ n ≤ b n) →
      (∀ x, IsThickFormAt X Z τ b x) ∧ TendstoCurve α X univ Z c b (cylinderWeight p))
    (hq : IsOrbitSet α q ∧ ∃ b₀ : ℕ → ℝ, ∀ b : ℕ → ℝ, (∀ n, b n ≤ b₀ n) →
      (∀ x, IsThickFormAt X Z τ b x) ∧ TendstoCurve α X univ Z c b (cylinderWeight q))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∀ s t, s ≤ t → slabEnergy e α (τ n) s ≤ slabEnergy e α (τ n) t + ε) ∧
      ∀ t, slabEnergy e α (τ n) t ∈ Icc (-ε) (max (action α p) (action α q) + ε) := by
  obtain ⟨hp, b₁, hb₁⟩ := hp
  obtain ⟨hq, b₀, hb₀⟩ := hq
  let E (n : ℕ) (s : ℝ) : ℝ := slabEnergy e α (τ n) s
  have hE (n : ℕ) : Continuous (E n) := (hτ n).continuous_slabEnergy he hα.1
  set Λ := max (action α p) (action α q) with hΛ
  have hΛ0 : 0 ≤ Λ := action_nonneg.trans (le_max_left _ _)
  have hΛL : Λ < L := max_lt hL.1 hL.2
  set L₀ := (Λ + L) / 2 with hL₀
  -- where the energy is bounded, it has limits
  have hlim (φ : ℕ → ℕ) (a : ℕ → ℝ) (B : ℝ) (hφ : StrictMono φ) (h : ∀ n, |E (φ n) (a n)| ≤ B) :=
    exists_limit_slabEnergy ho hα hX (fun n => hc (φ n)) (fun n => hτ (φ n)) (hthick φ a B hφ h)
  -- where it tends to infinity, it does so nearby
  have hinf (φ : ℕ → ℕ) (a b : ℕ → ℝ) (t : ℝ) (hφ : StrictMono φ)
      (h : Tendsto (fun n => E (φ n) (a n)) atTop atTop) (hb : Tendsto b atTop (𝓝 t)) :
      Tendsto (fun n => E (φ n) (a n + b n)) atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    by_contra h1
    obtain ⟨χ, hχ, h2⟩ := extraction_of_frequently_atTop
      ((not_eventually.1 h1).and_eventually (h.eventually_ge_atTop K))
    have h3 (n : ℕ) : ∃ s ∈ uIcc 0 (b (χ n)), E (φ (χ n)) (a (χ n) + s) = K :=
      intermediate_value_uIcc ((hE _).comp (continuous_const_add _)).continuousOn
        (mem_uIcc.2 (.inr ⟨(not_le.1 (h2 n).1).le, by simpa using (h2 n).2⟩))
    choose s hs hs' using h3
    obtain ⟨R, hR⟩ := (hb.comp hχ.tendsto_atTop).abs.bddAbove_range
    have h4 (n : ℕ) : |s n| ≤ R := by
      have h5 := abs_sub_left_of_mem_uIcc (hs n)
      simp only [sub_zero] at h5
      exact h5.trans (hR (mem_range_self n))
    obtain ⟨C, hC⟩ := exists_slabEnergy_le ho hα hX (fun n => hτ (φ (χ n)))
      (hthick (φ ∘ χ) (fun n => a (χ n) + s n) |K| (hφ.comp hχ)
        fun n => (congrArg abs (hs' n)).le) R
    obtain ⟨n, hn, hn'⟩ := ((hC 1 one_pos).and
      ((h.comp hχ.tendsto_atTop).eventually_gt_atTop C)).exists
    have h5 : -s n ∈ Icc (-R) R := abs_le.1 ((abs_neg _).trans_le (h4 n))
    have h6 := (hn _ h5 _ h5 le_rfl).1
    rw [add_neg_cancel_right] at h6
    exact ((le_abs_self _).trans h6).not_gt hn'
  -- the energies nearly increase
  have hmono (ε : ℝ) (hε : 0 < ε) := exists_forall_le_add (f := fun n s => min (E n s) L₀)
    (S := insert L₀ (action α '' {q | IsOrbitSet α q ∧ action α q ≤ L₀})) (L := Λ)
    (fun n => (hE n).min continuous_const)
    (fun B => (((hn.finite_setOf_action_le hα (by linarith)).image _).insert _).inter_of_left _)
    (fun φ a hφ ⟨B, hB⟩ => by
      by_cases h : Tendsto (fun n => E (φ n) (a n)) atTop atTop
      · refine ⟨id, strictMono_id, fun _ => L₀, monotone_const, fun b t hb => ?_,
          fun c hc => .inl (hc 0).symm⟩
        exact tendsto_const_nhds.congr' (((hinf φ a b t hφ h hb).eventually_ge_atTop L₀).mono
          fun n hn => (min_eq_right hn).symm)
      · rw [Filter.tendsto_atTop] at h
        push Not at h
        obtain ⟨K, hK⟩ := h
        obtain ⟨χ, hχ, h2⟩ := extraction_of_frequently_atTop hK
        obtain ⟨ψ, hψ, g, hg, hgt, hgS⟩ := hlim (φ ∘ χ) (a ∘ χ) (max |K| B) (hφ.comp hχ) fun n =>
          abs_le'.2 ⟨(h2 n).le.trans ((le_abs_self K).trans (le_max_left _ _)),
            neg_le.1 ((neg_le_neg (le_max_right _ _)).trans
              ((abs_le.1 (hB (χ n))).1.trans (min_le_left _ _)))⟩
        refine ⟨χ ∘ ψ, hχ.comp hψ, fun t => min (g t) L₀, fun s t h => min_le_min_right _ (hg h),
          fun b t hb => (hgt b t hb).min tendsto_const_nhds, fun C hC => ?_⟩
        replace hC : ∀ t, min (g t) L₀ = C := hC
        rcases (min_le_right (g 0) L₀).eq_or_lt with h3 | h3
        · exact .inl ((hC 0).symm.trans h3)
        · obtain ⟨r, hr, rfl⟩ := hgS C fun t => by
            have h4 := hC t
            rw [hC 0] at h3
            rcases min_choice (g t) L₀ with h5 | h5
            · rwa [h5] at h4
            · exact (h3.ne (h4.symm.trans h5)).elim
          exact .inr ⟨r, ⟨hr, (hC 0).symm.trans_le (min_le_right _ _)⟩, rfl⟩)
    (fun δ hδ => by
      filter_upwards [eventually_forall_abs_slabEnergy_sub_le ho hα hX hτ
        (P := fun n t => b₁ n ≤ t) (fun n => ⟨b₁ n, le_rfl⟩) hp hb₁ hδ] with n hn
      filter_upwards [eventually_ge_atTop (b₁ n)] with s hs
      have h1 := abs_le.1 (hn s hs)
      have h2 := action_nonneg (α := α) (q := p)
      exact ⟨le_min (by linarith) (by linarith), (min_le_left _ _).trans
        (by linarith [le_max_left (action α p) (action α q)])⟩)
    (fun δ hδ => by
      filter_upwards [eventually_forall_abs_slabEnergy_sub_le ho hα hX hτ
        (P := fun n t => t ≤ b₀ n) (fun n => ⟨b₀ n, le_rfl⟩) hq hb₀ hδ] with n hn
      filter_upwards [eventually_le_atBot (b₀ n)] with s hs
      have h1 := abs_le.1 (hn s hs)
      have h2 := action_nonneg (α := α) (q := q)
      exact ⟨le_min (by linarith) (by linarith), (min_le_left _ _).trans
        (by linarith [le_max_right (action α p) (action α q)])⟩) hε
  -- they are bounded
  filter_upwards [hmono (min ε ((L - Λ) / 4)) (lt_min hε (by linarith))] with n hn
  have h1 (t : ℝ) : min (E n t) L₀ = E n t := (min_choice _ _).resolve_right fun h1 => by
    linarith [(hn.2 t).2, min_le_right ε ((L - Λ) / 4)]
  simp only [h1] at hn
  exact ⟨fun s t h => (hn.1 s t h).trans (add_le_add_right (min_le_left _ _) _), fun t =>
    ⟨(neg_le_neg (min_le_left _ _)).trans (hn.2 t).1, (hn.2 t).2.trans
      (add_le_add_right (min_le_left _ _) _)⟩⟩

/-- **Thick forms have broken limits**, if they are thick wherever their energy is bounded. -/
theorem exists_isBrokenLimit_of_isThickFormAt {L : ℝ} (hn : IsNondegenerateBelow α L)
    (hthick : ∀ (φ : ℕ → ℕ) (a : ℕ → ℝ) (B : ℝ), StrictMono φ →
      (∀ n, |slabEnergy e α (τ (φ n)) (a n)| ≤ B) → ∀ x, IsThickFormAt X (Z ∘ φ) (τ ∘ φ) a x)
    {p q : Set M →₀ ℕ} (hL : action α p < L ∧ action α q < L)
    (hp : IsOrbitSet α p ∧ ∃ b₀ : ℕ → ℝ, ∀ b : ℕ → ℝ, (∀ n, b₀ n ≤ b n) →
      (∀ x, IsThickFormAt X Z τ b x) ∧ TendstoCurve α X univ Z c b (cylinderWeight p))
    (hq : IsOrbitSet α q ∧ ∃ b₀ : ℕ → ℝ, ∀ b : ℕ → ℝ, (∀ n, b n ≤ b₀ n) →
      (∀ x, IsThickFormAt X Z τ b x) ∧ TendstoCurve α X univ Z c b (cylinderWeight q)) :
    ∃ (φ : ℕ → ℕ) (k : ℕ) (a : ℕ → Fin k → ℝ) (𝒞 : Fin k → Set (ℝ × M) →₀ ℕ)
      (r : Fin (k + 1) → Set M →₀ ℕ), StrictMono φ ∧ r 0 = q ∧ r (Fin.last k) = p ∧
        IsBrokenLimit α X (Z ∘ φ) (c ∘ φ) a 𝒞 r ∧
          ∀ i, ∃ v, IsResolution α X (r i.succ) (r i.castSucc) (𝒞 i) v := by
  obtain ⟨hp, b₁, hb₁⟩ := hp
  obtain ⟨hq, b₀, hb₀⟩ := hq
  have hmono {ε : ℝ} (hε : 0 < ε) := eventually_slabEnergy_le_add ho hα hX hc hτ hn hthick hL
    ⟨hp, b₁, hb₁⟩ ⟨hq, b₀, hb₀⟩ hε
  have hΛL := max_lt hL.1 hL.2
  set Λ := max (action α p) (action α q)
  have hΛ0 : 0 ≤ Λ := action_nonneg.trans (le_max_left _ _)
  set L₀ := (Λ + L) / 2 with hL₀
  -- drop finitely many forms
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmono (show 0 < (L - Λ) / 2 by linarith))
  have hEL (n : ℕ) (t : ℝ) : |slabEnergy e α (τ (n + N)) t| ≤ L₀ := by
    obtain ⟨h1, h2⟩ := (hN (n + N) (Nat.le_add_left N n)).2 t
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hs : StrictMono (· + N) := strictMono_id.add_const N
  have hth {φ : ℕ → ℕ} (a : ℕ → ℝ) (hφ : StrictMono φ) := hthick ((· + N) ∘ φ) a L₀ (hs.comp hφ)
    fun n => hEL (φ n) (a n)
  have hend {r : Set M →₀ ℕ} {P : ℕ → ℝ → Prop} (hP : ∀ n, ∃ t, P n t) (h : ∀ b : ℕ → ℝ,
      (∀ n, P n (b n)) → TendstoCurve α X univ Z c b (cylinderWeight r)) (b : ℕ → ℝ)
      (hb : ∀ n, P (n + N) (b n)) :
      TendstoCurve α X univ (Z ∘ (· + N)) (c ∘ (· + N)) b (cylinderWeight r) := by
    choose b' hb' using hP
    have h1 := (h (fun n => if N ≤ n then b (n - N) else b' n) fun n => by
      split_ifs with h1
      · simpa [Nat.sub_add_cancel h1] using hb (n - N)
      · exact hb' n).comp hs
    convert h1 using 1
    funext n
    simp
  obtain ⟨φ, k, a, 𝒞, r, hφ, h⟩ := hn.exists_isBrokenLimit (show L₀ < L by linarith) hα hX
    (fun n => hc (n + N)) (e := fun n => slabEnergy e α (τ (n + N))) hL.1 hEL
    (fun ε hε => (hs.tendsto_atTop.eventually (hmono hε)).mono fun n hn => hn.1)
    (fun φ a hφ => exists_tendstoCurve_of_isThickAt hX (fun n => hc (φ n + N)) isOpen_univ
      fun x _ => (hth a hφ x).isThickAt fun n => hτ (φ n + N))
    (fun φ a w hφ hw hwt => ⟨exists_eq_cylinderWeight_of_slabEnergy ho hα hX
      (fun n => hτ (φ n + N)) (hth a hφ) hw hwt, fun r hr hwr =>
        tendsto_slabEnergy ho hα hX (fun n => hτ (φ n + N)) (hth a hφ) hr (hwr ▸ hwt)⟩)
    ⟨hp, fun n => b₁ (n + N), hend (P := fun n t => b₁ n ≤ t) (fun n => ⟨_, le_rfl⟩)
      fun b hb => (hb₁ b hb).2⟩
    ⟨hq, fun n => b₀ (n + N), hend (P := fun n t => t ≤ b₀ n) (fun n => ⟨_, le_rfl⟩)
      fun b hb => (hb₀ b hb).2⟩
  exact ⟨(· + N) ∘ φ, k, a, 𝒞, r, hs.comp hφ, h⟩

end EmbeddedContact
