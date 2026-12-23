/-
Motions of polygonal strings through string links and self-crossings.
-/
import Canon.Lemmas.Checks.StringLinkMoves.Meeting
import Canon.Lemmas.Checks.StringLinkMoves.SelfCrossing
import Canon.Lemmas.Checks.StringLinkMoves.Strings

/-!
# Motions of polygonal strings

Polygonal strings move with constant velocities.  At every time they are disjoint and without double
points, or one string crosses itself once and the strands pass each other.  Then the string links at
the beginning and at the end, with rounded corners, are related by isotopies and self-crossing
changes.

## Main definitions and results

* `Checks.StringLinkMoves.AreEmbedded`, `Checks.StringLinkMoves.HasPassing`
* `Checks.StringLinkMoves.eventually_areRelated`
-/

open Set Filter AffineMap DiscStringLink LinkHomotopy Checks.VerticalPosition
open scoped ContDiff Topology

namespace Checks.StringLinkMoves

variable {n M : ℕ} {q : Fin n → ℂ} {w D : Fin n → ℕ → ℂ × ℝ}

/-- The polygonal lines are disjoint and without double points. -/
def AreEmbedded (M : ℕ) (w : Fin n → ℕ → ℂ × ℝ) : Prop :=
  ∀ i j, ∀ u ∈ Icc (0 : ℝ) M, ∀ u' ∈ Icc (0 : ℝ) M,
    bend 0 M (w i) u = bend 0 M (w j) u' → i = j ∧ u = u'

/-- The only double point of the polygonal lines is one where two edges of a line pass each other
when the vertices move with the velocities `D`. -/
def HasPassing (M : ℕ) (w D : Fin n → ℕ → ℂ × ℝ) : Prop :=
  ∃ i k l r r' v, IsPassing M (w i) (D i) k l r r' v ∧
    ∀ j j', ∀ u ∈ Icc (0 : ℝ) M, ∀ u' ∈ Icc (0 : ℝ) M, bend 0 M (w j) u = bend 0 M (w j') u' →
      (j = j' ∧ u = u') ∨ (j = i ∧ j' = i ∧
        ((u = k + r ∧ u' = l + r') ∨ (u = l + r' ∧ u' = k + r)))

/-- Polygonal strings stay such for a short time. -/
theorem ArePolygonalStrings.eventually_moved (h : ArePolygonalStrings q M w)
    (hD : ∀ i, D i 0 = 0 ∧ D i M = 0) : ∀ᶠ t in 𝓝 0, ArePolygonalStrings q M (moved w D t) := by
  have h1 : ∀ᶠ t in 𝓝 0, ∀ i, ∀ k ∈ Finset.range M, 0 < k → moved w D t i k ∈ innerCylinder := by
    refine eventually_all.2 fun i => (Finset.eventually_all _).2 fun k hk => ?_
    by_cases h0 : 0 < k
    · have hc : Continuous fun t => moved w D t i k := by
        unfold moved
        fun_prop
      filter_upwards [(isOpen_innerCylinder.preimage hc).mem_nhds (x := 0) (by
        simpa [moved] using h.inner i k h0 (Finset.mem_range.1 hk))] with t ht _ using ht
    · exact Eventually.of_forall fun t h => absurd h h0
  have h2 : ∀ᶠ t in 𝓝 0, ∀ i, ∀ k ∈ Finset.range M, k + 2 ≤ M → ∀ r ∈ Icc (0 : ℝ) 1,
      lineMap (moved w D t i (k + 1) - moved w D t i k)
        (moved w D t i (k + 2) - moved w D t i (k + 1)) r ≠ 0 := by
    refine eventually_all.2 fun i => (Finset.eventually_all _).2 fun k _ => ?_
    by_cases h0 : k + 2 ≤ M
    · exact (eventually_turn (h.turn i k h0)).mono fun t ht _ => ht
    · exact Eventually.of_forall fun t h => absurd h h0
  filter_upwards [h1, h2] with t h1 h2
  exact ⟨fun i => by rw [moved, (hD i).1, smul_zero, add_zero, h.bottom],
    fun i => by rw [moved, (hD i).2, smul_zero, add_zero, h.top],
    fun i k h0 hk => h1 i k (Finset.mem_range.2 hk) h0,
    fun i k hk => h2 i k (Finset.mem_range.2 (by omega)) hk⟩

/-- The moving strings depend smoothly on the time. -/
theorem contDiff_strings_moved {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hM : 2 ≤ M)
    (w D : Fin n → ℕ → ℂ × ℝ) (i : Fin n) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => strings ε M (moved w D (f z.1)) i z.2 := by
  have h1 : ∀ w : ℕ → ℂ × ℝ, ContDiff ℝ ∞ fun z : ℝ × ℝ => bend ε M w (M * z.2) := fun w =>
    (contDiff_bend hε hε' hM).comp (by fun_prop)
  have h2 : (fun z : ℝ × ℝ => strings ε M (moved w D (f z.1)) i z.2) = fun z =>
      bend ε M (w i) (M * z.2) + f z.1 • bend ε M (D i) (M * z.2) :=
    funext fun z => bend_add_smul _ _ _ _ _ _
  rw [h2]
  exact (h1 _).add ((hf.comp contDiff_fst).smul (h1 _))

/-- **Isotopies.**  A motion through string links is an isotopy. -/
theorem areRelated_moved {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hM : 2 ≤ M) {t t' : ℝ}
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, IsSmoothStringLink q (strings ε M (moved w D (t + τ * (t' - t))))) :
    AreRelated q (strings ε M (moved w D t)) (strings ε M (moved w D t')) := by
  have h0 := h 0 (by simp)
  have h1 := h 1 (by simp)
  rw [zero_mul, add_zero] at h0
  rw [one_mul, add_sub_cancel] at h1
  have hc : ∀ i, ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      strings ε M (moved w D (t + z.1 * (t' - t))) i z.2 := fun i =>
    contDiff_strings_moved hε hε' hM w D i (f := fun x => t + x * (t' - t)) (by fun_prop)
  have hiso : SmoothlyIsotopic q (strings ε M (moved w D t)) (strings ε M (moved w D t')) := by
    refine ⟨fun i z => strings ε M (moved w D (t + z.1 * (t' - t))) i z.2,
      fun i => (hc i).contDiffOn, h, fun i s _ => ?_⟩
    dsimp only
    rw [zero_mul, add_zero, one_mul, add_sub_cancel]
    exact ⟨rfl, rfl⟩
  exact .of_smoothlyIsotopic hiso h0 h1

/-- Edges of a line that pass each other make a self-crossing change. -/
theorem IsPassing.isSelfCrossingChange {i : Fin n} {k l : ℕ} {r r' : ℝ} {v : ℂ × ℝ}
    (h : IsPassing M (w i) (D i) k l r r' v) (hM : 2 ≤ M) (hq : ∀ i, q i ∈ openDisc) {ε κ : ℝ}
    (hε : 0 < ε) (hε' : ε < 1 / 4) (hr : ε < r ∧ ε < 1 - r) (hr' : ε < r' ∧ ε < 1 - r') (hκ : κ ≠ 0)
    (hstr : ∀ t, |t| ≤ |κ| → ArePolygonalStrings q M (moved w D t))
    (hmeet : ∀ t, |t| ≤ |κ| → ∀ j j', ∀ u ∈ Icc (0 : ℝ) M, ∀ u' ∈ Icc (0 : ℝ) M,
      bend ε M (moved w D t j) u = bend ε M (moved w D t j') u' → (j = j' ∧ u = u') ∨
        (t = 0 ∧ j = i ∧ j' = i ∧ ((u = k + r ∧ u' = l + r') ∨ (u = l + r' ∧ u' = k + r)))) :
    IsSelfCrossingChange q (strings ε M (moved w D (-κ))) (strings ε M (moved w D κ)) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hκt : ∀ t ∈ Icc (-1 : ℝ) 1, |κ * t| ≤ |κ| := fun t ht => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ht)
  have hMs : ∀ s ∈ Icc (0 : ℝ) 1, M * s ∈ Icc (0 : ℝ) M := fun s hs =>
    ⟨mul_nonneg hM0.le hs.1, mul_le_of_le_one_right hM0.le hs.2⟩
  -- the strands are straight near the crossing
  have hedge : ∀ (t : ℝ) (m : ℕ), m < M → ∀ x, ε < x → x < 1 - ε → ∀ s, s = (m + x) / M →
      strings ε M (moved w D t) i s =
        lineMap (w i m) (w i (m + 1)) x + t • lineMap (D i m) (D i (m + 1)) x := by
    rintro t m hm x h0 h1 s rfl
    rw [strings, mul_div_cancel₀ _ hM0.ne', bend_edge hε.le (by linarith) hM hm (Or.inr h0.le)
      (Or.inr h1.le), moved, moved, lineMap_apply_module, lineMap_apply_module,
      lineMap_apply_module]
    module
  have hmem : ∀ m : ℕ, m < M → ∀ x, ε < x → x < 1 - ε → (m + x) / M ∈ Ioo (0 : ℝ) 1 :=
    fun m hm x h0 h1 => by
      have h2 : (m : ℝ) + 1 ≤ M := by exact_mod_cast hm
      have h3 : 0 < x := by linarith
      exact ⟨by positivity, (div_lt_one hM0).2 (by linarith)⟩
  have hr2 : r < 1 - ε := by linarith [hr.2]
  have hr2' : r' < 1 - ε := by linarith [hr'.2]
  -- the velocities
  have hvel : ∀ m : ℕ, m < M → ∀ x, ε < x → x < 1 - ε →
      HasDerivAt (fun s => strings ε M (moved w D (κ * 0)) i s) ((M : ℝ) • (w i (m + 1) - w i m))
        ((m + x) / M) := fun m hm x h0 h1 => by
    have h2 : HasDerivAt (fun s : ℝ => w i m + (M * s - m) • (w i (m + 1) - w i m))
        ((M : ℝ) • (w i (m + 1) - w i m)) ((m + x) / M) := by
      have h3 : HasDerivAt (fun s : ℝ => M * s - m) (M : ℝ) ((m + x) / M) := by
        simpa using ((hasDerivAt_id ((m + x) / M)).const_mul (M : ℝ)).sub_const (m : ℝ)
      exact (h3.smul_const _).const_add _
    refine h2.congr_of_eventuallyEq ?_
    have hI := Ioo_mem_nhds (show (m + ε) / M < (m + x) / M by gcongr)
      (show (m + x) / M < (m + (1 - ε)) / M by gcongr)
    filter_upwards [hI] with s hs
    rw [mem_Ioo, div_lt_iff₀ hM0, lt_div_iff₀ hM0] at hs
    rw [hedge (κ * 0) m hm (M * s - m) (by linarith [hs.1]) (by linarith [hs.2]) s (by
      field_simp
      ring), mul_zero, zero_smul, add_zero, lineMap_apply_module']
    module
  have hpass : ∀ m : ℕ, m < M → ∀ x, ε < x → x < 1 - ε →
      deriv (fun t => strings ε M (moved w D (κ * t)) i ((m + x) / M)) 0 =
        κ • lineMap (D i m) (D i (m + 1)) x := fun m hm x h0 h1 => by
    have h2 : (fun t => strings ε M (moved w D (κ * t)) i ((m + x) / M)) = fun t =>
        lineMap (w i m) (w i (m + 1)) x + (κ * t) • lineMap (D i m) (D i (m + 1)) x :=
      funext fun t => hedge (κ * t) m hm x h0 h1 _ rfl
    have h3 : HasDerivAt (fun t : ℝ => κ * t) κ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul κ
    rw [h2]
    exact ((h3.smul_const _).const_add _).deriv
  refine ⟨fun j z => strings ε M (moved w D (κ * z.1)) j z.2, i, (k + r) / M, (l + r') / M,
    ⟨fun j => (contDiff_strings_moved hε (by linarith) hM w D j (by fun_prop)).contDiffOn,
      fun j t ht => ((hstr _ (hκt t ht)).smooth hε (by linarith) hM j).2,
      fun j t ht => (hstr _ (hκt t ht)).ends hε.le (by linarith) hM j,
      fun j t ht s hs => (hstr _ (hκt t ht)).mem_innerCylinder hq hε.le hε'.le hM j hs,
      ⟨hmem k h.lt r hr.1 hr2, hmem l h.lt' r' hr'.1 hr2'⟩, fun j j' t ht s hs s' hs' => ⟨fun he =>
        ?_, ?_⟩, ?_⟩, fun j s _ => ⟨by simp, by simp⟩⟩
  · rcases hmeet _ (hκt t ht) j j' _ (hMs s hs) _ (hMs s' hs') he with ⟨h1, h2⟩ | ⟨h0, h1, h2, h3⟩
    · exact Or.inl ⟨h1, mul_left_cancel₀ hM0.ne' h2⟩
    · refine Or.inr ⟨(mul_eq_zero.1 h0).resolve_left hκ, h1, h2, h3.imp ?_ ?_⟩ <;>
      · rintro ⟨h4, h5⟩
        rw [← h4, ← h5, mul_div_cancel_left₀ _ hM0.ne', mul_div_cancel_left₀ _ hM0.ne']
        exact ⟨rfl, rfl⟩
  · have hcross : strings ε M (moved w D (κ * 0)) i ((k + r) / M) =
        strings ε M (moved w D (κ * 0)) i ((l + r') / M) := by
      rw [hedge _ k h.lt r hr.1 hr2 _ rfl, hedge _ l h.lt' r' hr'.1 hr2' _ rfl, h.eq, mul_zero,
        zero_smul, zero_smul]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · rfl
    · exact hcross
    · exact hcross.symm
  · obtain ⟨c, hc, hcv⟩ := h.moves r h.mem
    rw [(hvel k h.lt r hr.1 hr2).deriv, (hvel l h.lt' r' hr'.1 hr2').deriv,
      hpass k h.lt r hr.1 hr2, hpass l h.lt' r' hr'.1 hr2', h.rests.1, h.rests.2,
      lineMap_same_apply, smul_zero, sub_zero, hcv, smul_smul]
    have h1 := h.linearIndependent.units_smul ![Units.mk0 (M : ℝ) hM0.ne',
      Units.mk0 (M : ℝ) hM0.ne', Units.mk0 (κ * c) (mul_ne_zero hκ hc)]
    have h2 : ![(M : ℝ) • (w i (k + 1) - w i k), (M : ℝ) • (w i (l + 1) - w i l), (κ * c) • v] =
        ![Units.mk0 (M : ℝ) hM0.ne', Units.mk0 (M : ℝ) hM0.ne', Units.mk0 (κ * c)
          (mul_ne_zero hκ hc)] • ![w i (k + 1) - w i k, w i (l + 1) - w i l, v] := by
      funext m
      fin_cases m <;> rfl
    rw [h2]
    exact h1

/-- Two motions after one another. -/
theorem moved_moved (w D : Fin n → ℕ → ℂ × ℝ) (t t' : ℝ) :
    moved (moved w D t) D t' = moved w D (t + t') := by
  funext i k
  simp only [moved]
  module

/-- **Near a fixed time** all string links are related. -/
theorem exists_areRelated (hM : 2 ≤ M) (hq : ∀ i, q i ∈ openDisc) (hD : ∀ i, D i 0 = 0 ∧ D i M = 0)
    (hw : ArePolygonalStrings q M w) (h : AreEmbedded M w ∨ HasPassing M w D) :
    ∃ ρ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t t', |t| < ρ → |t'| < ρ → (t ≠ 0 ∨ AreEmbedded M w) →
      (t' ≠ 0 ∨ AreEmbedded M w) →
        AreRelated q (strings ε M (moved w D t)) (strings ε M (moved w D t')) := by
  have hstr := (hw.eventually_moved hD).prod_inl (𝓝[>] (0 : ℝ))
  have hε : ∀ᶠ z : ℝ × ℝ in 𝓝 0 ×ˢ 𝓝[>] 0, z.2 ∈ Ioo (0 : ℝ) (1 / 4) :=
    tendsto_snd.eventually (Ioo_mem_nhdsGT (by norm_num))
  -- neighbourhoods of the time
  have hnhd : ∀ {P : ℝ × ℝ → Prop}, (∀ᶠ z in 𝓝 0 ×ˢ 𝓝[>] 0, P z) →
      ∃ ρ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t, |t| < ρ → P (t, ε) := fun {P} hP => by
    obtain ⟨pa, ha, pb, hb, h⟩ := eventually_prod_iff.1 hP
    obtain ⟨ρ, hρ, ha⟩ := Metric.eventually_nhds_iff.1 ha
    exact ⟨ρ, hρ, hb.mono fun ε hε t ht => h (ha (by rwa [Real.dist_eq, sub_zero])) hε⟩
  rcases h with h | ⟨i, k, l, r, r', v, hp, h⟩
  · obtain ⟨ρ, hρ, hall⟩ := hnhd ((hstr.and hε).and (eventually_meet (D := D) hM hw.turn
      (X := fun _ _ _ _ => False) (fun i j u hu u' hu' e => Or.inl (h i j u hu u' hu' e))
      fun _ _ _ _ h => h.elim))
    refine ⟨ρ, hρ, hall.mono fun ε hall t t' ht ht' _ _ => ?_⟩
    have hε := (hall 0 (by rwa [abs_zero])).1.2
    refine areRelated_moved hε.1 (by linarith [hε.2]) hM fun τ hτ => ?_
    have hm := (convex_Ioo (-ρ) ρ).add_smul_sub_mem (abs_lt.1 ht) (abs_lt.1 ht') hτ
    obtain ⟨⟨h1, -⟩, h2⟩ := hall _ (abs_lt.2 hm)
    exact h1.isSmoothStringLink hq hε.1 hε.2.le hM fun i j u hu u' hu' e =>
      (h2 i j u hu u' hu' e).resolve_right fun h => h.2
  · have hε' : ∀ᶠ z : ℝ × ℝ in 𝓝 0 ×ˢ 𝓝[>] 0, z.2 < r ∧ z.2 < 1 - r ∧ z.2 < r' ∧ z.2 < 1 - r' := by
      have h1 : ∀ {x : ℝ}, 0 < x → ∀ᶠ z : ℝ × ℝ in 𝓝 0 ×ˢ 𝓝[>] 0, z.2 < x := fun hx =>
        tendsto_snd.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx))
      exact (h1 hp.mem.1).and ((h1 (sub_pos.2 hp.mem.2)).and ((h1 hp.mem'.1).and
        (h1 (sub_pos.2 hp.mem'.2))))
    obtain ⟨ρ, hρ, hall⟩ := hnhd ((hstr.and (hε.and hε')).and (eventually_meet (D := D) hM hw.turn
      (X := fun j u j' u' => j = i ∧ j' = i ∧
        ((u = k + r ∧ u' = l + r') ∨ (u = l + r' ∧ u' = k + r))) h (by
      rintro j u j' u' ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · filter_upwards [hp.eventually hM] with z hz e
        exact ⟨(hz e).1, rfl, rfl, Or.inl (hz e).2⟩
      · have hswap : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1, z.2.swap))
            ((𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 ((l : ℝ) + r', (k : ℝ) + r))
            ((𝓝 0 ×ˢ 𝓝[>] 0) ×ˢ 𝓝 ((k : ℝ) + r, (l : ℝ) + r')) :=
          tendsto_fst.prodMk ((continuous_swap.tendsto _).comp tendsto_snd)
        filter_upwards [hswap.eventually (hp.eventually hM)] with z hz e
        exact ⟨(hz e.symm).1, rfl, rfl, Or.inr ⟨(hz e.symm).2.2, (hz e.symm).2.1⟩⟩)))
    refine ⟨ρ, hρ, hall.mono fun ε hall t t' ht ht' h0 h0' => ?_⟩
    obtain ⟨⟨-, hε, hr1, hr2, hr3, hr4⟩, -⟩ := hall 0 (by rwa [abs_zero])
    dsimp only at hε hr1 hr2 hr3 hr4
    have hlink : ∀ t, t ≠ 0 → |t| < ρ → IsSmoothStringLink q (strings ε M (moved w D t)) :=
      fun t h0 ht => (hall t ht).1.1.isSmoothStringLink hq hε.1 hε.2.le hM
        fun i j u hu u' hu' e => ((hall t ht).2 i j u hu u' hu' e).resolve_right fun h => h0 h.1
    -- the polygons themselves have a double point
    have hnot : ¬AreEmbedded M w := fun he => by
      have hmem : ∀ m : ℕ, m < M → ∀ x ∈ Ioo (0 : ℝ) 1, (m : ℝ) + x ∈ Icc (0 : ℝ) M :=
        fun m hm x hx => by
          have h2 : (m : ℝ) + 1 ≤ M := by exact_mod_cast hm
          exact ⟨by have := hx.1; positivity, by linarith [hx.2]⟩
      exact hp.ne (he i i _ (hmem k hp.lt r hp.mem) _ (hmem l hp.lt' r' hp.mem') (by
        rw [bend_edge le_rfl (by norm_num) hM hp.lt (Or.inr hp.mem.1.le)
          (Or.inr (by linarith [hp.mem.2])), bend_edge le_rfl (by norm_num) hM hp.lt'
          (Or.inr hp.mem'.1.le) (Or.inr (by linarith [hp.mem'.2])), hp.eq])).2
    have h0 := h0.resolve_right hnot
    have h0' := h0'.resolve_right hnot
    -- times on the same side
    have hside : ∀ t t', 0 < t * t' → |t| < ρ → |t'| < ρ →
        AreRelated q (strings ε M (moved w D t)) (strings ε M (moved w D t')) := by
      intro t t' htt ht ht'
      refine areRelated_moved hε.1 (by linarith [hε.2]) hM fun τ hτ => hlink _ ?_ ?_
      · intro e
        have e' : (1 - τ) * (t * t) + τ * (t * t') = 0 := by linear_combination t * e
        have ht2 : 0 < t * t := mul_self_pos.2 fun h => by simp [h] at htt
        rcases hτ.1.eq_or_lt with rfl | h1
        · linarith
        · nlinarith [mul_pos h1 htt, mul_nonneg (sub_nonneg.2 hτ.2) ht2.le]
      · exact abs_lt.2 ((convex_Ioo (-ρ) ρ).add_smul_sub_mem (abs_lt.1 ht) (abs_lt.1 ht') hτ)
    rcases lt_or_gt_of_ne (mul_ne_zero h0 h0') with htt | htt
    · -- the crossing is passed
      have hneg : 0 < t * -t' := by linarith
      refine (hside t (-t') hneg ht (by rwa [abs_neg])).trans
        (.of_isSelfCrossingChange (hp.isSelfCrossingChange hM hq hε.1 hε.2 ⟨hr1, hr2⟩ ⟨hr3, hr4⟩ h0'
          (fun τ hτ => (hall τ (hτ.trans_lt ht')).1.1) fun τ hτ =>
            (hall τ (hτ.trans_lt ht')).2) (hlink _ (neg_ne_zero.2 h0') (by rwa [abs_neg]))
          (hlink _ h0' ht'))
    · exact hside t t' htt ht ht'

/-- **Motions through string links and self-crossings.**  The string links at the beginning and at
the end are related. -/
theorem eventually_areRelated (hM : 2 ≤ M) (hq : ∀ i, q i ∈ openDisc)
    (hD : ∀ i, D i 0 = 0 ∧ D i M = 0)
    (hstr : ∀ t ∈ Icc (0 : ℝ) 1, ArePolygonalStrings q M (moved w D t))
    (hmeet : ∀ t ∈ Icc (0 : ℝ) 1, AreEmbedded M (moved w D t) ∨ HasPassing M (moved w D t) D)
    (h0 : AreEmbedded M (moved w D 0)) (h1 : AreEmbedded M (moved w D 1)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AreRelated q (strings ε M (moved w D 0)) (strings ε M (moved w D 1)) := by
  have hloc : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ ρ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ σ σ', |σ - τ| < ρ →
      |σ' - τ| < ρ → (σ ≠ τ ∨ AreEmbedded M (moved w D τ)) →
      (σ' ≠ τ ∨ AreEmbedded M (moved w D τ)) →
        AreRelated q (strings ε M (moved w D σ)) (strings ε M (moved w D σ')) := fun τ hτ => by
    obtain ⟨ρ, hρ, h⟩ := exists_areRelated hM hq hD (hstr τ hτ) (hmeet τ hτ)
    refine ⟨ρ, hρ, h.mono fun ε h σ σ' hσ hσ' g g' => ?_⟩
    have := h (σ - τ) (σ' - τ) hσ hσ' (g.imp_left sub_ne_zero.2) (g'.imp_left sub_ne_zero.2)
    rwa [moved_moved, moved_moved, add_sub_cancel, add_sub_cancel] at this
  have key := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).induction₂
    (fun τ τ' => ∃ ρ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ σ σ', |σ - τ| < ρ → |σ' - τ'| < ρ →
      (σ ≠ τ ∨ AreEmbedded M (moved w D τ)) → (σ' ≠ τ' ∨ AreEmbedded M (moved w D τ')) →
        AreRelated q (strings ε M (moved w D σ)) (strings ε M (moved w D σ')))
    (fun τ hτ => ?_) (fun τ₁ τ₂ τ₃ _ hτ₂ _ h₁ h₂ => ?_) (fun τ₁ τ₂ _ _ h₁ => ?_)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  · obtain ⟨ρ, hρ, h⟩ := key
    exact h.mono fun ε h => h 0 1 (by simpa using hρ) (by simpa using hρ) (Or.inr h0) (Or.inr h1)
  · obtain ⟨ρ, hρ, h⟩ := hloc τ hτ
    refine mem_nhdsWithin_of_mem_nhds (Metric.mem_nhds_iff.2 ⟨ρ / 2, half_pos hρ, fun τ' hτ' => ?_⟩)
    have h2 : |τ' - τ| < ρ / 2 := hτ'
    by_cases hne : τ' = τ
    · subst hne
      exact ⟨ρ, hρ, h⟩
    · have hpos : 0 < |τ' - τ| := abs_pos.2 (sub_ne_zero.2 hne)
      refine ⟨|τ' - τ|, hpos, h.mono fun ε h σ σ' hσ hσ' g _ =>
        h σ σ' (by linarith) ?_ g (Or.inl fun e => ?_)⟩
      · have h3 := abs_sub_le σ' τ' τ
        linarith
      · rw [e, abs_sub_comm] at hσ'
        exact lt_irrefl _ hσ'
  · obtain ⟨ρ₁, hρ₁, h₁⟩ := h₁
    obtain ⟨ρ₂, hρ₂, h₂⟩ := h₂
    have hpos : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
    have e0 : |τ₂ + min ρ₁ ρ₂ / 2 - τ₂| < min ρ₁ ρ₂ := by
      rw [add_sub_cancel_left, abs_of_pos (half_pos hpos)]
      exact half_lt_self hpos
    have hne : τ₂ + min ρ₁ ρ₂ / 2 ≠ τ₂ := by linarith
    refine ⟨min ρ₁ ρ₂, hpos, ?_⟩
    filter_upwards [h₁, h₂] with ε h₁ h₂ σ σ' hσ hσ' g g'
    exact (h₁ σ _ (hσ.trans_le (min_le_left _ _)) (e0.trans_le (min_le_left _ _)) g
      (Or.inl hne)).trans (h₂ _ σ' (e0.trans_le (min_le_right _ _))
        (hσ'.trans_le (min_le_right _ _)) (Or.inl hne) g')
  · obtain ⟨ρ, hρ, h₁⟩ := h₁
    exact ⟨ρ, hρ, h₁.mono fun ε h₁ σ σ' hσ hσ' g g' => (h₁ σ' σ hσ' hσ g' g).symm⟩

end Checks.StringLinkMoves
