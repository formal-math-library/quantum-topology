/-
The model state surface across an overcrossing arc.
-/
import Canon.Knot.StateSurface.Proofs.Model.Band
import Canon.Knot.StateSurface.Proofs.Model.Slope

/-!
# The surface across an overcrossing arc

In the coordinates `(u, v, z)` of a box the surface near the overcrossing arc lies below the arc
and is a graph `v = g (u, z)` over the half plane below it: the band inside the box, the disc
beyond it, and both at the end of the arc, the band above the plane and the disc below it.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.exists_box_deriv`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.eventually_le_over`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.eventually_eq_over`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.eventually_exists_over`
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

/-- The end of the corner path at the end `s` of the first axis, as a graph over it. -/
def cornerLine (s u : ℝ) : ℝ := s * min (|u| - 1) 0

/-- The line of a corner is Lipschitz. -/
theorem lipschitzWith_cornerLine {s : ℝ} (hs : s = 1 ∨ s = -1) :
    LipschitzWith 1 (cornerLine s) := by
  refine LipschitzWith.of_dist_le_mul fun u u' => ?_
  have h : |s| = 1 := by rcases hs with e | e <;> simp [e]
  rw [Real.dist_eq, Real.dist_eq, cornerLine, cornerLine, ← mul_sub, abs_mul, h, one_mul,
    NNReal.coe_one, one_mul]
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
  rw [sub_sub_sub_cancel_right]
  exact abs_abs_sub_abs_le_abs_sub u u'

/-- Band heights vanish above the diagonal only at the corner segment. -/
theorem bandHeight_pos {δ a b : ℝ} (hδ : 0 < δ) (hb : 0 ≤ b) (hab : b < a) (h1 : a + b < 1) :
    0 < bandHeight δ a b :=
  mul_pos (mul_pos hδ (profile_pos (by rw [abs_of_pos (by linarith)]; exact h1)))
    (div_pos (sub_pos.2 hab) (by linarith))

/-- A band below the diagonal is below the plane. -/
theorem bandHeight_nonpos {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hab : a ≤ b) :
    bandHeight δ a b ≤ 0 := by
  rw [bandHeight_swap δ b a, neg_nonpos]
  exact bandHeight_nonneg hδ ha hab

variable {n : ℕ}

namespace BoxSystem

variable {D : PlaneDiagram n} (X : BoxSystem D)

/-- The chart of a box has an invertible derivative. -/
theorem exists_box_deriv (x : D.crossings) {p : ℝ × ℝ} (hp : p ∈ wide) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasStrictFDerivAt (X.box x) (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) p := by
  set B := fderiv ℝ (X.box x) p
  have hpos := X.planeDet_fderiv_box_pos x hp
  have hinj : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).2 fun v hv => ?_
    have hdec : B v = v.1 • B (1, 0) + v.2 • B (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    rw [hv] at hdec
    have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) hdec
    have e1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) hdec
    simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1
    unfold planeDet at hpos
    have a1 : v.1 * (B (1, 0) 0 * B (0, 1) 1 - B (1, 0) 1 * B (0, 1) 0) = 0 := by
      linear_combination B (0, 1) 0 * e1 - B (0, 1) 1 * e0
    have a2 : v.2 * (B (1, 0) 0 * B (0, 1) 1 - B (1, 0) 1 * B (0, 1) 0) = 0 := by
      linear_combination B (1, 0) 1 * e0 - B (1, 0) 0 * e1
    exact Prod.ext ((mul_eq_zero.1 a1).resolve_right hpos.ne')
      ((mul_eq_zero.1 a2).resolve_right hpos.ne')
  refine ⟨(B.toLinearMap.linearEquivOfInjective hinj (by simp)).toContinuousLinearEquiv, ?_⟩
  have h := (X.contDiff_box x).contDiffAt.hasStrictFDerivAt (x := p) (by simp)
  exact h

/-- Beyond the end of the first axis the state circles are the line of the corner. -/
theorem eventually_stateCurves_over (x : D.crossings) {u₀ : ℝ} (h1 : 1 ≤ |u₀|)
    (h2 : |u₀| < 3 / 2) {s : ℝ} (hs : s = 1 ∨ s = -1) (hu : s * u₀ = |u₀|) :
    ∀ᶠ p in 𝓝 ((u₀, 0) : ℝ × ℝ), (X.box x p ∈ X.stateCurves ↔ p.2 = cornerLine s p.1) := by
  have hnhds : ∀ᶠ p in 𝓝 ((u₀, 0) : ℝ × ℝ),
      1 / 2 < s * p.1 ∧ |p.1| < 3 / 2 ∧ p ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 := by
    exact (((continuous_const.mul continuous_fst).tendsto (u₀, (0 : ℝ))).eventually_const_lt
      (show (1 / 2 : ℝ) < s * u₀ by linarith)).and
      ((((continuous_abs.comp continuous_fst).tendsto (u₀, (0 : ℝ))).eventually_lt_const
        (show |u₀| < 3 / 2 from h2)).and
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨abs_lt.1 (by linarith), by norm_num, by norm_num⟩))
  filter_upwards [hnhds] with p ⟨hp1, hp2, hp3⟩
  have hpw : p ∈ wide := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp3
  have habs : |p.1| = s * p.1 := by
    rcases hs with e | e <;> rw [e] at hp1 ⊢
    · rw [one_mul, abs_of_pos (by linarith)]
    · rw [neg_one_mul, abs_of_neg (by linarith)]
  have hmax : max (1 - |p.1|) 0 = -min (|p.1| - 1) 0 := by
    rw [← max_neg_neg, neg_zero, neg_sub]
  constructor
  · intro h
    have key : ∀ σ τ, (σ = 1 ∨ σ = -1) → τ ∈ Ioo (-1 : ℝ) 2 →
        X.box x (cornerPath σ τ) = X.box x p → p.2 = cornerLine s p.1 := by
      intro σ τ hσ hτ he
      obtain rfl := X.injOn_box x (cornerPath_mem_wide hσ (Ioo_subset_Icc_self hτ)) hpw he
      simp only [cornerPath, cornerLine] at hp1 hmax habs ⊢
      have hmpos : 0 < max (1 - τ) 0 := by
        by_contra hc
        have h0 : max (1 - τ) 0 = 0 := le_antisymm (not_lt.1 hc) (le_max_right _ _)
        rw [h0, zero_mul, mul_zero] at hp1
        linarith
      have hσs : σ = s := by
        rcases hσ with e | e <;> rcases hs with e' | e' <;> rw [e, e'] at hp1 <;>
          linarith
      subst hσs
      have hτ1 : 0 < 1 - τ := by
        rcases max_choice (1 - τ) 0 with e | e <;> rw [e] at hmpos
        exacts [hmpos, absurd hmpos (lt_irrefl 0)]
      rw [show |max (1 - τ) 0 * σ| = 1 - τ by
        rw [max_eq_left hτ1.le, abs_mul]; rcases hσ with e | e <;> simp [e, abs_of_pos hτ1]]
        at hmax ⊢
      rw [sub_sub_cancel] at hmax
      rw [hmax]
      ring
    rcases X.stateCurves_subset x h with (⟨τ, hτ, he⟩ | ⟨τ, hτ, he⟩) | ho
    · exact key 1 τ (Or.inl rfl) hτ he
    · exact key (-1) τ (Or.inr rfl) hτ he
    · exact absurd ho (X.disjoint_otherPart hp3)
  · intro h
    have hp : cornerPath s (1 - |p.1|) = p := by
      refine Prod.ext ?_ ?_
      · simp only [cornerPath, sub_sub_cancel]
        rw [max_eq_left (abs_nonneg p.1), habs]
        rcases hs with e | e <;> rw [e] <;> ring
      · simp only [cornerPath, hmax, h, cornerLine]
        ring
    rw [← hp]
    exact X.box_cornerPath_mem x hs ⟨by linarith, by linarith [abs_nonneg p.1]⟩

/-- The band over the first axis takes each height between those at lateral distance `0` and
`T`. -/
theorem exists_band_point (x : D.crossings) {δ u T z : ℝ} (hδ : 0 < δ) (hu : u ≠ 0)
    (hT : 0 ≤ T) (hsum : |u| + T ≤ 1) (hlo : bandHeight δ |u| T ≤ z)
    (hhi : z ≤ δ * profile u) :
    ∃ v, |v| ≤ T ∧ lift (X.box x (u, v)) z ∈
      band (X.box x) (fun s => δ * profile s) (fun s => -(δ * profile s)) := by
  have hup : 0 < |u| := abs_pos.2 hu
  have hcont : ContinuousOn (fun t => bandHeight δ |u| t) (Icc 0 T) :=
    (continuousOn_bandHeight δ).comp (f := fun t : ℝ => (|u|, t)) (by fun_prop) fun t ht =>
      show |u| + t ≠ 0 by linarith [ht.1]
  obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' hT hcont
    (show z ∈ Icc (bandHeight δ |u| T) (bandHeight δ |u| 0) from
      ⟨hlo, by rw [bandHeight_zero hup, profile_abs]; exact hhi⟩)
  have hvabs : |if 0 ≤ u then -t else t| = t := by
    split_ifs <;> simp [abs_of_nonneg ht.1]
  refine ⟨if 0 ≤ u then -t else t, by rw [hvabs]; exact ht.2,
    (X.mem_band_iff hδ x ?_ z).2 (Or.inr ⟨fun h => hu (congrArg Prod.fst h), ?_, ?_, ?_⟩)⟩
  · have a := hvabs ▸ ht.2
    exact ⟨abs_le.1 (by linarith), abs_le.1 (by linarith [abs_nonneg u])⟩
  · simp only []
    split_ifs with h <;> nlinarith [ht.1]
  · rw [hvabs]; linarith [ht.2]
  · rw [hvabs]; exact htz.symm

namespace StateDiscs

variable {X} (S : X.StateDiscs) {δ : ℝ}

/-- At the end of the overcrossing arc and beyond the surface is the band and the one disc through
the arc. -/
theorem exists_over_end (hδ : 0 < δ) (x : D.crossings) {u₀ : ℝ} (h1 : 1 ≤ |u₀|)
    (h2 : |u₀| < 3 / 2) :
    ∃ (s σ : ℝ) (j : Fin S.count) (c : ℝ), (s = 1 ∨ s = -1) ∧ s * u₀ = |u₀| ∧
      (σ = 1 ∨ σ = -1) ∧ 0 < c ∧
      (∀ᶠ p in 𝓝 ((u₀, 0) : ℝ × ℝ), (X.box x p ∈ S.disc j ↔ 0 ≤ σ * (p.2 - cornerLine s p.1)) ∧
        (S.depth j (X.box x p) = 0 → X.box x p ∈ S.disc j → p.2 = cornerLine s p.1) ∧
        (p.2 = cornerLine s p.1 → S.depth j (X.box x p) = 0)) ∧
      (∀ᶠ p in 𝓝 ((u₀, 0, 0) : ℝ × ℝ × ℝ), 0 ≤ σ * (p.2.1 - cornerLine s p.1) →
        σ * p.2.1 < σ * p.2.2 →
          S.depth j (X.box x (p.1, p.2.1)) + c * |p.2.2 - p.2.1| ≤
            S.depth j (X.box x (p.1, p.2.2))) ∧
      ∀ᶠ p in 𝓝 ((u₀, 0, 0) : ℝ × ℝ × ℝ),
        (lift (X.box x (p.1, p.2.1)) p.2.2 ∈ S.surface δ ↔
          (X.box x (p.1, p.2.1) ∈ S.disc j ∧ p.2.2 = -S.depth j (X.box x (p.1, p.2.1))) ∨
          (p.1 * p.2.1 ≤ 0 ∧ |p.1| + |p.2.1| ≤ 1 ∧ p.2.2 = bandHeight δ |p.1| |p.2.1|)) := by
  obtain ⟨s, hs, hsu⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * u₀ = |u₀| := by
    rcases le_total 0 u₀ with h | h
    · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, abs_of_nonpos h]⟩
  have hg0 : cornerLine s u₀ = 0 := by
    rw [cornerLine, min_eq_right (by linarith), mul_zero]
  have hw : ((u₀, 0) : ℝ × ℝ) ∈ wide :=
    ⟨⟨by linarith [neg_abs_le u₀], by linarith [le_abs_self u₀]⟩, by norm_num, by norm_num⟩
  have hcur := X.eventually_stateCurves_over x h1 h2 hs hsu
  have hq : X.box x (u₀, 0) ∈ X.stateCurves := hcur.self_of_nhds.2 hg0.symm
  rw [← S.iUnion_eq] at hq
  obtain ⟨j, hj⟩ := mem_iUnion.1 hq
  obtain ⟨A, hA⟩ := X.exists_box_deriv x hw
  obtain ⟨σ, hσ, hside, c, hc, hslope⟩ :=
    S.exists_side (j := j) (g := cornerLine s) (t₀ := u₀) (by rw [hg0]; exact hA)
      (lipschitzWith_cornerLine hs) (by rw [hg0]; exact hj) (by rw [hg0]; exact hcur)
  rw [hg0] at hside hslope
  refine ⟨s, σ, j, c, hs, hsu, hσ, hc, hside.mono fun p hp => ⟨hp.1, fun h0 hmem => hp.2.1 ?_,
    fun he => S.depth_eq_zero (hp.2.2 he)⟩, hslope, ?_⟩
  · exact ((Set.ext_iff.1 (S.disc_eq j) _).1 hmem).resolve_left
      fun ho => (S.depth_pos ho).ne' h0
  have hc3 : Continuous fun p : ℝ × ℝ × ℝ => (X.box x (p.1, p.2.1), p.2.2) :=
    ((X.continuous_box x).comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)
  have hoff : ∀ᶠ p in 𝓝 ((u₀, 0, 0) : ℝ × ℝ × ℝ), ∀ k, k ≠ j →
      X.box x (p.1, p.2.1) ∈ S.disc k → p.2.2 ≠ -S.depth k (X.box x (p.1, p.2.1)) :=
    eventually_all.2 fun k => by
      by_cases hk : k = j
      · exact Eventually.of_forall fun p h => absurd hk h
      refine ((hc3.tendsto (u₀, 0, 0)).eventually
        (S.eventually_off_disc k (q := X.box x (u₀, 0)) (z := 0) fun hm => ?_)).mono
        fun p hp _ => hp
      have ho := ((Set.ext_iff.1 (S.disc_eq k) _).1 hm).resolve_right
        (disjoint_left.1 (S.disjoint (Ne.symm hk)) hj)
      linarith [S.depth_pos ho]
  have hwide : ∀ᶠ q in 𝓝 ((u₀, 0) : ℝ × ℝ), q ∈ wide :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      (show ((u₀, 0) : ℝ × ℝ) ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 from
        ⟨abs_lt.1 (by linarith), by norm_num, by norm_num⟩))
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hnear : ∀ᶠ p in 𝓝 ((u₀, 0, 0) : ℝ × ℝ × ℝ), (p.1, p.2.1) ∈ wide ∧ p.1 ≠ 0 :=
    (((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto
      (u₀, (0 : ℝ), (0 : ℝ))).eventually hwide).and
      ((continuous_fst.continuousAt (x := ((u₀, 0, 0) : ℝ × ℝ × ℝ))).eventually_ne
        fun (h : u₀ = 0) => by rw [h, abs_zero] at h1; linarith)
  filter_upwards [hoff, hnear] with p hk ⟨hpw, hp0⟩
  have hp00 : (p.1, p.2.1) ≠ ((0, 0) : ℝ × ℝ) := fun h => hp0 (congrArg Prod.fst h)
  rw [S.mem_surface_iff x hpw, X.mem_band_iff hδ x hpw]
  refine or_congr ⟨fun ⟨k, hm, hz⟩ => ?_, fun h => ⟨j, h⟩⟩
    ⟨fun h => (h.resolve_left fun h' => hp00 h'.1).2, fun h => Or.inr ⟨hp00, h⟩⟩
  by_cases hkj : k = j
  · exact hkj ▸ ⟨hm, hz⟩
  · exact absurd hz (hk k hkj hm)

/-- Inside the box the surface near the overcrossing arc is the band. -/
theorem eventually_mem_over (hδ : 0 < δ) (x : D.crossings) {u₀ : ℝ} (h1 : |u₀| < 1) :
    ∀ᶠ p in 𝓝 ((u₀, 0, δ * profile u₀) : ℝ × ℝ × ℝ),
      0 < p.2.2 ∧ (lift (X.box x (p.1, p.2.1)) p.2.2 ∈ S.surface δ ↔
        (p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2 ≤ δ * profile 0) ∨ (p.1 * p.2.1 ≤ 0 ∧
          |p.1| + |p.2.1| ≤ 1 ∧ |p.2.1| < |p.1| ∧ p.2.2 = bandHeight δ |p.1| |p.2.1|)) := by
  have hz : (0 : ℝ) < δ * profile u₀ := mul_pos hδ (profile_pos h1)
  have hnear : ∀ᶠ p in 𝓝 ((u₀, 0, δ * profile u₀) : ℝ × ℝ × ℝ),
      0 < p.2.2 ∧ (p.1, p.2.1) ∈ wide := by
    have hwide : ∀ᶠ q in 𝓝 ((u₀, 0) : ℝ × ℝ), q ∈ wide :=
      mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        (show ((u₀, 0) : ℝ × ℝ) ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 from
          ⟨abs_lt.1 (by linarith), by norm_num, by norm_num⟩))
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    exact (((continuous_snd.comp continuous_snd).tendsto
      (u₀, (0 : ℝ), δ * profile u₀)).eventually_const_lt hz).and
      (((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto
        (u₀, (0 : ℝ), δ * profile u₀)).eventually hwide)
  filter_upwards [hnear] with p ⟨hz0, hpw⟩
  refine ⟨hz0, ?_⟩
  rw [S.mem_surface_iff x hpw, X.mem_band_iff hδ x hpw]
  constructor
  · rintro (⟨k, -, hzk⟩ | ⟨he, hle⟩ | ⟨hne, hprod, hle, hzb⟩)
    · linarith [S.depth_nonneg k (X.box x (p.1, p.2.1))]
    · simp only [Prod.mk.injEq] at he
      exact Or.inl ⟨he.1, he.2, (abs_le.1 hle).2⟩
    · refine Or.inr ⟨hprod, hle, not_le.1 fun hc => ?_, hzb⟩
      rw [hzb] at hz0
      exact hz0.not_ge (bandHeight_nonpos hδ (abs_nonneg _) hc)
  · rintro (⟨he1, he2, hle⟩ | ⟨hprod, hle, hlt, hzb⟩)
    · exact Or.inr (Or.inl ⟨Prod.ext he1 he2, abs_le.2 ⟨by linarith [hle], hle⟩⟩)
    · refine Or.inr (Or.inr ⟨fun h => ?_, hprod, hle, hzb⟩)
      simp only [Prod.mk.injEq] at h
      rw [h.1, h.2] at hlt
      exact lt_irrefl _ hlt

/-- Near the overcrossing arc the surface is below it. -/
theorem eventually_le_over (hδ : 0 < δ) (x : D.crossings) {u₀ : ℝ} (h2 : |u₀| < 3 / 2) :
    ∀ᶠ p in 𝓝 ((u₀, 0, δ * profile u₀) : ℝ × ℝ × ℝ),
      lift (X.box x (p.1, p.2.1)) p.2.2 ∈ S.surface δ → p.2.2 ≤ δ * profile p.1 := by
  rcases lt_or_ge |u₀| 1 with h1 | h1
  · filter_upwards [S.eventually_mem_over hδ x h1] with p ⟨_, hiff⟩ hmem
    rcases hiff.1 hmem with ⟨h0, -, hle⟩ | ⟨-, -, hlt, hz⟩
    · rwa [h0]
    · rw [hz, ← profile_abs p.1]
      exact bandHeight_le hδ (abs_nonneg _) (abs_nonneg _)
        (by linarith [abs_nonneg p.1, abs_nonneg p.2.1])
  · obtain ⟨s, σ, j, c, -, -, -, -, -, -, hiff⟩ := S.exists_over_end hδ x h1 h2
    rw [profile_eq_zero h1, mul_zero]
    filter_upwards [hiff, continuous_fst.continuousAt.eventually_ne
      (show ((u₀, 0, 0) : ℝ × ℝ × ℝ).1 ≠ 0 from fun h => by
        rw [show u₀ = 0 from h, abs_zero] at h1; linarith)] with p hp hp0 hmem
    rcases hp.1 hmem with ⟨-, hz⟩ | ⟨-, -, hz⟩
    · rw [hz]
      nlinarith [S.depth_nonneg j (X.box x (p.1, p.2.1)), mul_nonneg hδ.le (profile_nonneg p.1)]
    · rw [hz, ← profile_abs p.1]
      exact bandHeight_le hδ (abs_nonneg _) (abs_nonneg _)
        (by linarith [abs_pos.2 hp0, abs_nonneg p.2.1])

/-- Near the overcrossing arc the surface has at most one point on each lateral line. -/
theorem eventually_eq_over (hδ : 0 < δ) (x : D.crossings) {u₀ : ℝ} (h2 : |u₀| < 3 / 2) :
    ∀ᶠ p in 𝓝 ((u₀, 0, 0, δ * profile u₀) : ℝ × ℝ × ℝ × ℝ),
      lift (X.box x (p.1, p.2.1)) p.2.2.2 ∈ S.surface δ →
        lift (X.box x (p.1, p.2.2.1)) p.2.2.2 ∈ S.surface δ → p.2.1 = p.2.2.1 := by
  have hband : ∀ u v v' : ℝ, u * v ≤ 0 → u * v' ≤ 0 → |u| + |v| ≤ 1 → |u| + |v'| ≤ 1 →
      |v| ≤ |u| → |v'| ≤ |u| → u ≠ 0 → bandHeight δ |u| |v| = bandHeight δ |u| |v'| → v = v' := by
    intro u v v' hv hv' hs hs' hl hl' hu he
    have habs : |v| = |v'| := by
      rcases lt_trichotomy |v| |v'| with h | h | h
      · exact absurd he (bandHeight_strictAnti hδ (abs_nonneg v) h hl' hs').ne'
      · exact h
      · exact absurd he (bandHeight_strictAnti hδ (abs_nonneg v') h hl hs).ne
    rcases abs_eq_abs.1 habs with h | h
    · exact h
    · rcases lt_or_gt_of_ne hu with hu | hu <;> nlinarith
  rcases lt_or_ge |u₀| 1 with h1 | h1
  · have hca : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2.2))
        (u₀, 0, 0, δ * profile u₀) := by fun_prop
    have hcb : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.2.1, p.2.2.2))
        (u₀, 0, 0, δ * profile u₀) := by fun_prop
    filter_upwards [hca.eventually (S.eventually_mem_over hδ x h1),
      hcb.eventually (S.eventually_mem_over hδ x h1)] with p ⟨_, hi⟩ ⟨_, hi'⟩ hm hm'
    rcases hi.1 hm with ⟨h0, hv, -⟩ | ⟨hv, hs, hl, hz⟩ <;>
      rcases hi'.1 hm' with ⟨h0', hv', -⟩ | ⟨hv', hs', hl', hz'⟩
    · exact hv.trans hv'.symm
    · rw [h0, abs_zero] at hl'; exact absurd hl' (abs_nonneg _).not_gt
    · rw [h0', abs_zero] at hl; exact absurd hl (abs_nonneg _).not_gt
    · refine hband _ _ _ hv hv' hs hs' hl.le hl'.le (fun h => ?_) (hz.symm.trans hz')
      rw [h, abs_zero] at hl
      exact absurd hl (abs_nonneg _).not_gt
  · obtain ⟨s, σ, j, c, hs, hsu, hσ, hc, hside, hslope, hiff⟩ := S.exists_over_end hδ x h1 h2
    rw [profile_eq_zero h1, mul_zero]
    have hca : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2.2))
        (u₀, 0, 0, 0) := by fun_prop
    have hcb : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.2.1, p.2.2.2))
        (u₀, 0, 0, 0) := by fun_prop
    have ha2 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1)) (u₀, 0, 0, 0) := by fun_prop
    have hb2 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.2.1)) (u₀, 0, 0, 0) := by fun_prop
    have hab : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2.1)) (u₀, 0, 0, 0) := by
      fun_prop
    have hba : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.2.1, p.2.1)) (u₀, 0, 0, 0) := by
      fun_prop
    have hbig : ∀ᶠ p in 𝓝 ((u₀, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ),
        |p.2.1| < s * p.1 ∧ |p.2.2.1| < s * p.1 := by
      refine ((by fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ => |p.2.1|).continuousAt.eventually_lt
        (by fun_prop) (by simp only [abs_zero]; linarith)).and
        ((by fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ => |p.2.2.1|).continuousAt.eventually_lt
        (by fun_prop) (by simp only [abs_zero]; linarith))
    filter_upwards [hca.eventually hiff, hcb.eventually hiff, ha2.eventually hside,
      hb2.eventually hside, hab.eventually hslope, hba.eventually hslope, hbig]
      with p hi hi' ⟨hd, hd0, _⟩ ⟨hd', hd0', _⟩ hsl hsl' ⟨hl, hl'⟩ hm hm'
    have hu : 0 < s * p.1 := lt_of_le_of_lt (abs_nonneg _) hl
    have habs : |p.1| = s * p.1 := by
      rcases hs with e | e <;> rw [e] at hu ⊢
      · rw [one_mul, abs_of_pos (by linarith)]
      · rw [neg_one_mul, abs_of_neg (by linarith)]
    rw [← habs] at hl hl'
    -- band points at height zero are on the line of the corner
    have hline : ∀ v, p.1 * v ≤ 0 → |p.1| + |v| ≤ 1 → |v| < |p.1| →
        bandHeight δ |p.1| |v| = 0 → v = cornerLine s p.1 := by
      intro v hv hs1 hlv hb
      have hsum : |p.1| + |v| = 1 := by
        by_contra hne
        exact (bandHeight_pos hδ (abs_nonneg v) hlv (lt_of_le_of_ne hs1 hne)).ne' hb
      rw [cornerLine, min_eq_left (by linarith [abs_nonneg v])]
      rcases hs with e | e <;> rw [e] at habs ⊢ <;>
        rcases abs_cases v with ⟨ev, hv0⟩ | ⟨ev, hv0⟩ <;> rw [ev, habs] at hsum <;>
          simp only [one_mul, neg_one_mul] at habs hsum ⊢ <;> nlinarith
    rcases hi.1 hm with ⟨hmd, hz⟩ | ⟨hv, hs1, hz⟩ <;>
      rcases hi'.1 hm' with ⟨hmd', hz'⟩ | ⟨hv', hs1', hz'⟩
    · rcases lt_trichotomy (σ * p.2.1) (σ * p.2.2.1) with h | h | h
      · have hne : p.2.1 ≠ p.2.2.1 := fun e => h.ne (by rw [e])
        nlinarith [hsl (hd.1 hmd) h, abs_pos.2 (sub_ne_zero.2 hne.symm)]
      · exact mul_left_cancel₀ (by rcases hσ with e | e <;> norm_num [e]) h
      · have hne : p.2.1 ≠ p.2.2.1 := fun e => h.ne' (by rw [e])
        nlinarith [hsl' (hd'.1 hmd') h, abs_pos.2 (sub_ne_zero.2 hne)]
    · have hnn := bandHeight_nonneg hδ (abs_nonneg p.2.2.1) hl'.le
      have hdep := S.depth_nonneg j (X.box x (p.1, p.2.1))
      rw [hd0 (by linarith) hmd, hline _ hv' hs1' hl' (by linarith)]
    · have hnn := bandHeight_nonneg hδ (abs_nonneg p.2.1) hl.le
      have hdep := S.depth_nonneg j (X.box x (p.1, p.2.2.1))
      rw [hd0' (by linarith) hmd', hline _ hv hs1 hl (by linarith)]
    · exact hband _ _ _ hv hv' hs1 hs1' hl.le hl'.le (fun h => by
        rw [h, mul_zero] at hu; exact lt_irrefl _ hu) (hz.symm.trans hz')

/-- Below the overcrossing arc each short lateral line meets the surface. -/
theorem eventually_exists_over (hδ : 0 < δ) (x : D.crossings) {u₀ : ℝ} (h2 : |u₀| < 3 / 2)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ p in 𝓝 ((u₀, 0) : ℝ × ℝ), 0 ≤ p.2 → ∃ v, |v| ≤ ρ ∧
      lift (X.box x (p.1, v)) (δ * profile p.1 - p.2) ∈ S.surface δ := by
  have hmem : ∀ {q z}, lift (X.box x q) z ∈
      band (X.box x) (fun s => δ * profile s) (fun s => -(δ * profile s)) →
        lift (X.box x q) z ∈ S.surface δ := fun h => Or.inr (mem_iUnion.2 ⟨x, h⟩)
  have hcp : Continuous profile := contDiff_profile.continuous
  rcases eq_or_ne u₀ 0 with rfl | hu₀
  · have hp0 : 0 < δ * profile 0 := mul_pos hδ (profile_pos (by simp))
    have hev : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ),
        |p.1| < min ρ (1 / 2) ∧ 0 < δ * profile p.1 - p.2 ∧ p.2 ≤ δ * profile 0 :=
      ((continuous_abs.comp continuous_fst).continuousAt.eventually_lt_const
        (by simp only [Function.comp_apply, abs_zero]; exact lt_min hρ (by norm_num))).and
        (((by fun_prop : Continuous fun p : ℝ × ℝ => δ * profile p.1 - p.2).continuousAt
          |>.eventually_const_lt (by simpa using hp0)).and
          (((continuous_snd.tendsto ((0 : ℝ), (0 : ℝ))).eventually_lt_const hp0).mono
            fun p h => h.le))
    filter_upwards [hev] with p ⟨hu, hz, hr⟩ hr0
    by_cases h0 : p.1 = 0
    · refine ⟨0, by rw [abs_zero]; exact hρ.le, hmem ((X.mem_band_iff hδ x ?_ _).2
        (Or.inl ⟨by rw [h0], ?_⟩))⟩
      · rw [h0]; exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
      · rw [h0, abs_le]; constructor <;> linarith
    · obtain ⟨v, hv, hv'⟩ := X.exists_band_point x hδ (u := p.1) (T := |p.1|)
        (z := δ * profile p.1 - p.2) h0 (abs_nonneg _)
        (by linarith [hu, min_le_right ρ (1 / 2)]) (by rw [bandHeight_self]; exact hz.le)
        (by linarith)
      exact ⟨v, hv.trans (by linarith [hu, min_le_left ρ (1 / 2)]), hmem hv'⟩
  rcases lt_or_ge |u₀| 1 with h1 | h1
  · set T := min ρ (min (|u₀| / 2) ((1 - |u₀|) / 2))
    have hu₀' : 0 < |u₀| := abs_pos.2 hu₀
    have hT : 0 < T := lt_min hρ (lt_min (by linarith) (by linarith))
    have hTu : T ≤ |u₀| / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hT1 : T ≤ (1 - |u₀|) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hlt : bandHeight δ |u₀| T < δ * profile u₀ := by
      rw [← profile_abs u₀, ← bandHeight_zero hu₀']
      exact bandHeight_strictAnti hδ le_rfl hT (by linarith) (by linarith)
    have hop : IsOpen {q : ℝ × ℝ | q.1 + q.2 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
    have hca : ContinuousAt (fun p : ℝ × ℝ => bandHeight δ |p.1| T) (u₀, 0) := by
      have h1 : ContinuousAt (fun q : ℝ × ℝ => bandHeight δ q.1 q.2) (|u₀|, T) :=
        (continuousOn_bandHeight δ).continuousAt
          (hop.mem_nhds (show |u₀| + T ≠ 0 by linarith))
      exact h1.comp (f := fun p : ℝ × ℝ => (|p.1|, T)) (x := (u₀, (0 : ℝ))) (by fun_prop)
    have hev : ∀ᶠ p in 𝓝 ((u₀, 0) : ℝ × ℝ),
        bandHeight δ |p.1| T < δ * profile p.1 - p.2 ∧ T < |p.1| ∧ |p.1| < 1 - T :=
      (hca.eventually_lt (by fun_prop) (by simpa using hlt)).and
        (((continuous_abs.comp continuous_fst).continuousAt.eventually_const_lt
          (by simp only [Function.comp_apply]; linarith)).and
        ((continuous_abs.comp continuous_fst).continuousAt.eventually_lt_const
          (by simp only [Function.comp_apply]; linarith)))
    filter_upwards [hev] with p ⟨hlo, hTp, hp1⟩ hr0
    obtain ⟨v, hv, hv'⟩ := X.exists_band_point x hδ (u := p.1) (T := T)
      (z := δ * profile p.1 - p.2)
      (fun h => by rw [h, abs_zero] at hTp; linarith) hT.le (by linarith) hlo.le (by linarith)
    exact ⟨v, hv.trans (min_le_left _ _), hmem hv'⟩
  · obtain ⟨s, σ, j, c, hs, hsu, hσ, hc, hside, hslope, -⟩ := S.exists_over_end hδ x h1 h2
    have hg0 : cornerLine s u₀ = 0 := by rw [cornerLine, min_eq_right (by linarith), mul_zero]
    have hgc : Continuous (cornerLine s) := (lipschitzWith_cornerLine hs).continuous
    obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hside
    obtain ⟨ε', hε', hεsl⟩ := Metric.eventually_nhds_iff.1 hslope
    set W := min (ρ / 2) (min ε ε' / 4) with hWdef
    have hW : 0 < W := lt_min (by linarith) (by linarith [lt_min hε hε'])
    have hWε : 4 * W ≤ ε ∧ 4 * W ≤ ε' := by
      have h := min_le_right (ρ / 2) (min ε ε' / 4)
      exact ⟨by linarith [min_le_left ε ε'], by linarith [min_le_right ε ε']⟩
    have hev : ∀ᶠ p in 𝓝 ((u₀, 0) : ℝ × ℝ), dist p.1 u₀ < W ∧ |cornerLine s p.1| < W ∧
        p.2 < c * W ∧ 1 - |p.1| < min ρ (1 / 2) := by
      refine ((continuous_fst.dist continuous_const).continuousAt.eventually_lt_const
        (by simpa using hW)).and (((hgc.comp continuous_fst).abs.continuousAt.eventually_lt_const
          (by simpa [hg0] using hW)).and
            (((continuous_snd.tendsto (u₀, (0 : ℝ))).eventually_lt_const (mul_pos hc hW)).and ?_))
      exact (continuous_const.sub (continuous_abs.comp continuous_fst)).continuousAt
        |>.eventually_lt_const (lt_of_le_of_lt (show 1 - |u₀| ≤ 0 by linarith)
          (lt_min hρ (by norm_num)))
    filter_upwards [hev] with p ⟨hd, hg, hr, hu⟩ hr0
    by_cases hband : |p.1| ≤ 1 ∧ 0 ≤ δ * profile p.1 - p.2
    · obtain ⟨v, hv, hv'⟩ := X.exists_band_point x hδ (u := p.1) (T := 1 - |p.1|)
        (z := δ * profile p.1 - p.2)
        (fun h => by rw [h, abs_zero] at hu; linarith [min_le_right ρ (1 / 2)])
        (by linarith [hband.1]) (by linarith)
        (by rw [bandHeight_eq_zero (by ring)]; exact hband.2) (by linarith)
      exact ⟨v, hv.trans (by linarith [min_le_left ρ (1 / 2)]), hmem hv'⟩
    · set z := δ * profile p.1 - p.2 with hz
      have hz0 : z ≤ 0 := by
        by_contra hc0
        refine hband ⟨le_of_not_gt fun hlt => ?_, le_of_not_ge hc0⟩
        rw [hz, profile_eq_zero hlt.le, mul_zero] at hc0
        linarith
      have hz1 : -(c * W) ≤ z := by linarith [mul_nonneg hδ.le (profile_nonneg p.1)]
      set g := cornerLine s p.1
      have hσa : |σ| = 1 := by rcases hσ with e | e <;> simp [e]
      have hσσ : σ * σ = 1 := by rcases hσ with e | e <;> simp [e]
      have hat : ∀ w, |w| ≤ W → |g + σ * w| < 3 * W := fun w hw => by
        have := abs_add_le g (σ * w)
        rw [abs_mul, hσa, one_mul] at this
        linarith
      have h2d : ∀ w, |w| ≤ W → dist (p.1, g + σ * w) (u₀, (0 : ℝ)) < ε := fun w hw => by
        rw [Prod.dist_eq, Real.dist_0_eq_abs]
        exact max_lt (by linarith [hWε.1]) (by linarith [hat w hw, hWε.1])
      have hup : c * W ≤ S.depth j (X.box x (p.1, g + σ * W)) := by
        have h3 : dist ((p.1, g, g + σ * W) : ℝ × ℝ × ℝ) (u₀, 0, 0) < ε' := by
          rw [Prod.dist_eq, Prod.dist_eq, Real.dist_0_eq_abs, Real.dist_0_eq_abs]
          exact max_lt (by linarith [hWε.2]) (max_lt (by linarith [hWε.2])
            (by linarith [hat W (by rw [abs_of_pos hW]), hWε.2]))
        have h4 := hεsl h3 (by simp [g]) (by
          simp only [mul_add, ← mul_assoc, hσσ, one_mul]; linarith)
        rw [show |g + σ * W - g| = W by rw [add_sub_cancel_left, abs_mul, hσa, one_mul,
          abs_of_pos hW]] at h4
        linarith [S.depth_nonneg j (X.box x (p.1, g))]
      have hlo : S.depth j (X.box x (p.1, g)) = 0 := by
        have := (hεs (h2d 0 (by rw [abs_zero]; exact hW.le))).2.2
        simpa [g] using this
      have hcd : Continuous fun w => S.depth j (X.box x (p.1, g + σ * w)) :=
        (S.continuous_depth j).comp ((X.continuous_box x).comp
          (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id))))
      obtain ⟨w, hw, hwz⟩ := intermediate_value_Icc hW.le hcd.continuousOn
        (show -z ∈ Icc _ _ from ⟨by simpa [hlo] using hz0, by linarith⟩)
      have hwW : |w| ≤ W := by rw [abs_of_nonneg hw.1]; exact hw.2
      refine ⟨g + σ * w, ?_, Or.inl (mem_iUnion.2 ⟨j, ?_⟩)⟩
      · have := abs_add_le g (σ * w)
        rw [abs_mul, hσa, one_mul] at this
        linarith [min_le_left (ρ / 2) (min ε ε' / 4)]
      · obtain ⟨y, hy, hyq⟩ := (hεs (h2d w hwW)).1.2 (by
          simp only [g, add_sub_cancel_left, ← mul_assoc, hσσ, one_mul]; exact hw.1)
        exact ⟨⟨y, hy⟩, lift_inj.2 ⟨hyq, by
          show -S.depth j (S.param j y) = z
          rw [hyq]; linarith⟩⟩

end StateDiscs

end BoxSystem

end SkeinStructure.StateSurface
