import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Separation.Profinite
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Meshes of hierarchical cuts

A member of a family of bordisms over a closed box is a compact space with a time map to `ℝⁿ`
and, for each direction `j`, a closed set of points where the times from `j` on are critical.
When the fibres of the times are totally disconnected and the critical values on each line have
empty interior, the part over a small box splits along a given cover by two open sets, and there
are mesh sizes `δ`, starting at any given one, so fine that over a box smaller than `δ (j + 1)` in
the directions after `j` regular cuts in direction `j` lie at every distance a given fraction of
`δ j`.

## Main definitions

* `CobordismLow.Tower.Split`: the part over a box splits along two open sets.
* `CobordismLow.Tower.HasRegularGaps`: regular cuts in one direction at a given spacing.

## Main results

* `CobordismLow.Tower.exists_mesh`: the mesh sizes.
* `CobordismLow.Tower.exists_spaced_cuts`: finitely many cuts of one width at that spacing.
-/

open Set Filter
open scoped Topology

namespace CobordismLow.Tower

variable {X : Type*} {n : ℕ}

/-- The part over the closed box `[lo, hi]` lies in two disjoint open sets, the first inside `U`
and the second inside `V`. -/
def Split [TopologicalSpace X] (t : X → Fin n → ℝ) (U V : Set X) (lo hi : Fin n → ℝ) : Prop :=
  ∃ O W : Set X, IsOpen O ∧ IsOpen W ∧ Disjoint O W ∧ O ⊆ U ∧ W ⊆ V ∧ t ⁻¹' Icc lo hi ⊆ O ∪ W

/-- Over the box given by `lo` and `hi` in the directions after `j`, every interval of length `d`
in direction `j` contains a rational closed interval without critical values. -/
def HasRegularGaps (t : X → Fin n → ℝ) (C : Set X) (j : Fin n) (lo hi : Fin n → ℝ) (d : ℝ) :
    Prop :=
  ∀ a : ℝ, ∃ p q : ℚ, a ≤ p ∧ p < q ∧ (q : ℝ) ≤ a + d ∧
    ∀ x ∈ C, t x j ∈ Icc (p : ℝ) q → ¬ ∀ i, j < i → t x i ∈ Icc (lo i) (hi i)

variable [TopologicalSpace X] [CompactSpace X] [T2Space X] {t : X → Fin n → ℝ}

/-- Over small boxes the part splits along a cover by two open sets, the fibres being totally
disconnected. -/
theorem exists_split (ht : Continuous t) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcov : U ∪ V = univ) (hF : ∀ y, IsTotallyDisconnected (t ⁻¹' {y})) :
    ∃ δ, 0 < δ ∧ ∀ lo hi : Fin n → ℝ, (∀ i, hi i - lo i ≤ δ) → Split t U V lo hi := by
  have key : ∀ y : range t, ∃ r > 0, ∃ O W : Set X, IsOpen O ∧ IsOpen W ∧ Disjoint O W ∧ O ⊆ U ∧
      W ⊆ V ∧ t ⁻¹' Metric.ball y.1 r ⊆ O ∪ W := by
    intro y
    set F : Set X := t ⁻¹' {y.1}
    have hFc : IsClosed F := isClosed_singleton.preimage ht
    have : CompactSpace F := isCompact_iff_compactSpace.1 hFc.isCompact
    have : TotallyDisconnectedSpace F := totallyDisconnectedSpace_subtype_iff.2 (hF _)
    -- split the fibre by a clopen set
    have hp : ∀ x : {x : F // x.1 ∈ U}, ∃ P : Set F, IsClopen P ∧ x.1 ∈ P ∧
        P ⊆ Subtype.val ⁻¹' U := fun x =>
      compact_exists_isClopen_in_isOpen (hU.preimage continuous_subtype_val) x.2
    choose P hPc hxP hPU using hp
    have hVc : IsCompact (Subtype.val ⁻¹' Vᶜ : Set F) :=
      (hV.isClosed_compl.preimage continuous_subtype_val).isCompact
    obtain ⟨s, hs⟩ := hVc.elim_finite_subcover P (fun x => (hPc x).2) fun x hx =>
      mem_iUnion.2 ⟨⟨x, (hcov.ge (mem_univ x.1)).resolve_right hx⟩, hxP _⟩
    set A : Set F := ⋃ x ∈ s, P x
    have hA : IsClopen A := s.finite_toSet.isClopen_biUnion fun x _ => hPc x
    have h₁ : IsCompact (Subtype.val '' A) := hA.1.isCompact.image continuous_subtype_val
    have h₂ : IsCompact (Subtype.val '' Aᶜ) :=
      hA.compl.1.isCompact.image continuous_subtype_val
    obtain ⟨O, W, hO, hW, hAO, hAW, hOW⟩ :=
      SeparatedNhds.of_isCompact_isCompact h₁ h₂
        (disjoint_image_of_injective Subtype.val_injective disjoint_compl_right)
    have hFcov : F ⊆ (O ∩ U) ∪ (W ∩ V) := by
      intro x hx
      by_cases h : (⟨x, hx⟩ : F) ∈ A
      · refine Or.inl ⟨hAO ⟨_, h, rfl⟩, ?_⟩
        obtain ⟨z, -, hz⟩ := mem_iUnion₂.1 h
        exact hPU z hz
      · exact Or.inr ⟨hAW ⟨_, h, rfl⟩, not_not.1 fun hV' => h (hs hV')⟩
    have hopen : IsOpen (O ∩ U ∪ W ∩ V) := (hO.inter hU).union (hW.inter hV)
    have hev := ht.isClosedMap.eventually_nhds_fiber (p := fun x => x ∈ O ∩ U ∪ W ∩ V) y.1
      fun x hx => hopen.eventually_mem (hFcov hx)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨r, hr, O ∩ U, W ∩ V, hO.inter hU, hW.inter hV,
      hOW.mono inter_subset_left inter_subset_left, inter_subset_right, inter_subset_right,
      fun x hx => hball hx x rfl⟩
  choose r hr O W hO hW hOW hOU hWV hball using key
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_range ht)
    (c := fun y : range t => Metric.ball y.1 (r y)) (fun _ => Metric.isOpen_ball)
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hr _)⟩
  refine ⟨δ / 2, half_pos hδ, fun lo hi hd => ?_⟩
  by_cases hne : (t ⁻¹' Icc lo hi).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨y, hy⟩ := hleb _ (mem_range_self x₀)
    refine ⟨O y, W y, hO y, hW y, hOW y, hOU y, hWV y, fun x hx => hball y (hy ?_)⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hd i, hx.1 i, hx.2 i, hx₀.1 i, hx₀.2 i]
  · exact ⟨∅, ∅, isOpen_empty, isOpen_empty, disjoint_empty _, empty_subset _, empty_subset _,
      fun x hx => absurd ⟨x, hx⟩ hne⟩

omit [T2Space X] in
/-- When the critical values on each line have empty interior, over boxes that are small after
direction `j` regular cuts in direction `j` lie at every given spacing. -/
theorem exists_hasRegularGaps (ht : Continuous t) {C : Set X} (hCc : IsClosed C) (j : Fin n)
    (hC : ∀ y : Fin n → ℝ,
      interior ((fun x => t x j) '' (C ∩ {x | ∀ i, j < i → t x i = y i})) = ∅)
    {d : ℝ} (hd : 0 < d) :
    ∃ δ, 0 < δ ∧ ∀ lo hi : Fin n → ℝ, (∀ i, j < i → hi i - lo i ≤ δ) →
      HasRegularGaps t C j lo hi d := by
  let π : (Fin n → ℝ) → Fin n → ℝ := fun y i => if j < i then y i else 0
  have hπ : Continuous π :=
    continuous_pi fun i => by
      by_cases h : j < i <;> simp only [π, h, if_true, if_false] <;> fun_prop
  let Y : Set (Fin n → ℝ) := range (π ∘ t)
  have key : ∀ ya : Y × ℝ, ∃ r > 0, ∃ p q : ℚ, ya.2 + r ≤ p ∧ p < q ∧
      (q : ℝ) ≤ ya.2 - r + d ∧
      ∀ x ∈ C, t x j ∈ Icc (p : ℝ) q → r ≤ dist (π (t x)) ya.1.1 := by
    rintro ⟨⟨y, hy⟩, a⟩
    let K : Set ℝ := (fun x => t x j) '' (C ∩ {x | ∀ i, j < i → t x i = y i})
    have hKc : IsClosed K := by
      refine ((hCc.inter ?_).isCompact.image ((continuous_apply j).comp ht)).isClosed
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply i).comp ht) continuous_const
    have hne : (Ioo a (a + d) ∩ Kᶜ).Nonempty := by
      by_contra h
      have hsub : Ioo a (a + d) ⊆ interior K :=
        interior_maximal (fun x hx => not_not.1 fun hx' => h ⟨x, hx, hx'⟩) isOpen_Ioo
      rw [hC y] at hsub
      exact hsub (show a + d / 2 ∈ Ioo a (a + d) by constructor <;> linarith)
    obtain ⟨z, hz⟩ := hne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.inter hKc.isOpen_compl) z hz
    obtain ⟨p, hp₁, hp₂⟩ := exists_rat_btwn (show z - ε < z by linarith)
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show z < z + ε by linarith)
    have hpq : Icc (p : ℝ) q ⊆ Ioo a (a + d) ∩ Kᶜ := fun w hw => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hw.1, hw.2])
    have hpq' : (p : ℝ) < q := hp₂.trans hq₁
    have hbad : IsCompact ((π ∘ t) '' (C ∩ {x | t x j ∈ Icc (p : ℝ) q})) :=
      (hCc.inter (isClosed_Icc.preimage ((continuous_apply j).comp ht))).isCompact.image
        (hπ.comp ht)
    have hyn : y ∉ (π ∘ t) '' (C ∩ {x | t x j ∈ Icc (p : ℝ) q}) := by
      rintro ⟨x, ⟨hxC, hxj⟩, hxy⟩
      refine (hpq hxj).2 ⟨x, ⟨hxC, fun i hi => ?_⟩, rfl⟩
      simpa [π, hi] using congrFun hxy i
    obtain ⟨ρ, hρ, hρball⟩ := Metric.isOpen_iff.1 hbad.isClosed.isOpen_compl y hyn
    have hpa := (hpq (left_mem_Icc.2 hpq'.le)).1.1
    have hqa := (hpq (right_mem_Icc.2 hpq'.le)).1.2
    refine ⟨min ρ (min ((p : ℝ) - a) (a + d - q)), lt_min hρ (lt_min (by linarith) (by linarith)),
      p, q, ?_, by exact_mod_cast hpq', ?_, fun x hx hxj => le_of_not_gt fun h => ?_⟩
    · linarith [min_le_right ρ (min ((p : ℝ) - a) (a + d - q)),
        min_le_left ((p : ℝ) - a) (a + d - q)]
    · linarith [min_le_right ρ (min ((p : ℝ) - a) (a + d - q)),
        min_le_right ((p : ℝ) - a) (a + d - q)]
    · exact hρball (h.trans_le (min_le_left _ _)) ⟨x, ⟨hx, hxj⟩, rfl⟩
  choose r hr p q hap hpq hqa hbad using key
  obtain ⟨R, hR⟩ := (isCompact_range ((continuous_apply j).comp ht)).isBounded.subset_closedBall 0
  have hK : IsCompact (Y ×ˢ Icc (-R - d) R) :=
    (isCompact_range (hπ.comp ht)).prod isCompact_Icc
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun ya : Y × ℝ => Metric.ball (ya.1.1, ya.2) (r ya)) (fun _ => Metric.isOpen_ball)
    fun z hz => mem_iUnion.2 ⟨(⟨z.1, hz.1⟩, z.2), Metric.mem_ball_self (hr _)⟩
  refine ⟨δ / 2, half_pos hδ, fun lo hi hbox a => ?_⟩
  by_cases hne : ∃ x₀, (∀ i, j < i → t x₀ i ∈ Icc (lo i) (hi i)) ∧ a ∈ Icc (-R - d) R
  · obtain ⟨x₀, hx₀, ha⟩ := hne
    obtain ⟨ya, hya⟩ := hleb (π (t x₀), a) ⟨mem_range_self x₀, ha⟩
    have hdist : dist a ya.2 < r ya :=
      (le_max_right _ _).trans_lt (hya (Metric.mem_ball_self hδ))
    rw [Real.dist_eq, abs_lt] at hdist
    refine ⟨p ya, q ya, by linarith [hap ya], hpq ya, by linarith [hqa ya],
      fun x hx hxj hxbox => ?_⟩
    refine ((hbad ya x hx hxj).trans (le_max_left _ (dist a ya.2))).not_gt
      (hya (show (π (t x), a) ∈ Metric.ball (π (t x₀), a) δ from ?_))
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff]
    refine ⟨(dist_pi_lt_iff hδ).2 fun i => ?_, hδ⟩
    by_cases hi : j < i
    · simp only [π, hi, if_true, Real.dist_eq, abs_lt]
      constructor <;>
        linarith [hbox i hi, (hxbox i hi).1, (hxbox i hi).2, (hx₀ i hi).1, (hx₀ i hi).2]
    · simp [π, hi, hδ]
  · -- no point over the box has its time near the interval
    obtain ⟨p, hp₁, hp₂⟩ := exists_rat_btwn (show a < a + d by linarith)
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hp₂
    refine ⟨p, q, hp₁.le, by exact_mod_cast hq₁, hq₂.le,
      fun x _ hxj hxbox => hne ⟨x, hxbox, ?_⟩⟩
    have := hR (mem_range_self x)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at this
    simp only [Function.comp_apply] at this
    constructor <;> linarith [hxj.1, hxj.2, this.1, this.2]

omit [T2Space X] in
/-- **Meshes.** With nowhere dense critical values on the lines there are decreasing mesh sizes
`δ` below a given one: over a box smaller than `δ (j + 1)` after direction `j` there are regular
cuts in direction `j` in every interval of length `δ j / K j`, for given factors `K`. -/
theorem exists_mesh (ht : Continuous t) {C : Fin n → Set X} (hCc : ∀ j, IsClosed (C j))
    (hC : ∀ (j : Fin n) (y : Fin n → ℝ),
      interior ((fun x => t x j) '' (C j ∩ {x | ∀ i, j < i → t x i = y i})) = ∅)
    {K : Fin n → ℝ} (hK : ∀ j, 0 < K j) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ : Fin (n + 1) → ℝ, (∀ j, 0 < δ j) ∧ Antitone δ ∧ δ 0 = δ₀ ∧
      ∀ (j : Fin n) (lo hi : Fin n → ℝ), (∀ i, j < i → hi i - lo i ≤ δ j.succ) →
        HasRegularGaps t (C j) j lo hi (δ j.castSucc / K j) := by
  choose ρ hρ hgaps using fun (j : Fin n) (d : {d : ℝ // 0 < d}) =>
    exists_hasRegularGaps ht (hCc j) j (hC j) (div_pos d.2 (hK j))
  let δ' : Fin (n + 1) → {d : ℝ // 0 < d} := Fin.induction ⟨δ₀, hδ₀⟩ fun j d =>
    ⟨min d.1 (ρ j d), lt_min d.2 (hρ j d)⟩
  have hs : ∀ j : Fin n, (δ' j.succ).1 = min (δ' j.castSucc).1 (ρ j (δ' j.castSucc)) :=
    fun j => by simp [δ']
  refine ⟨fun j => (δ' j).1, fun j => (δ' j).2,
    Fin.antitone_iff_succ_le.2 fun j => (hs j).trans_le (min_le_left _ _), by simp [δ'],
    fun j lo hi h => hgaps j (δ' j.castSucc) lo hi fun i hi =>
      (h i hi).trans ((hs j).trans_le (min_le_right _ _))⟩

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] in
/-- Regular gaps give finitely many disjoint regular cuts of one rational width, strictly inside
a range and off a forbidden set, one in each stretch of twice the spacing which misses that
set. -/
theorem exists_spaced_cuts {C : Set X} {j : Fin n} {lo hi : Fin n → ℝ} {d : ℝ}
    (h : HasRegularGaps t C j lo hi d) (hd : 0 < d) (α β : ℝ) (F : Set ℝ) :
    ∃ (S : Finset ℚ) (w : ℚ), 0 < w ∧
      (∀ c ∈ S, α < (c : ℝ) ∧ (c : ℝ) + w < β ∧ Disjoint (Icc (c : ℝ) (c + w)) F ∧
        ∀ x ∈ C, t x j ∈ Icc (c : ℝ) (c + w) → ¬ ∀ i, j < i → t x i ∈ Icc (lo i) (hi i)) ∧
      (∀ c ∈ S, ∀ c' ∈ S, c < c' → c + w < c') ∧
      ∀ x, α ≤ x → x + 2 * d ≤ β → Disjoint (Icc x (x + 2 * d)) F →
        ∃ c ∈ S, x < (c : ℝ) ∧ (c : ℝ) + w < x + 2 * d := by
  classical
  choose p q hap hpq hqa hreg using fun k : ℕ => h (α + k * d)
  let T : Finset ℕ := (Finset.range (⌈(β - α) / d⌉₊ + 1)).filter fun k =>
    α + k * d + d ≤ β ∧ Disjoint (Icc (α + k * d) (α + k * d + d)) F
  obtain ⟨w, hw⟩ : ∃ w : ℚ, 0 < w ∧ ∀ k ∈ T, w ≤ (q k - p k) / 3 := by
    rcases T.eq_empty_or_nonempty with hT | hT
    · exact ⟨1, one_pos, by simp [hT]⟩
    · exact ⟨T.inf' hT fun k => (q k - p k) / 3,
        (Finset.lt_inf'_iff hT).2 fun k _ => by linarith [hpq k],
        fun k hk => Finset.inf'_le _ hk⟩
  have hc : ∀ k ∈ T, (p k : ℝ) < ((p k + w : ℚ) : ℝ) ∧ ((p k + w : ℚ) : ℝ) + w < q k := by
    intro k hk
    have h₁ : (w : ℝ) ≤ ((q k : ℝ) - p k) / 3 := by exact_mod_cast hw.2 k hk
    have h₂ : (0 : ℝ) < w := by exact_mod_cast hw.1
    push_cast
    constructor <;> linarith
  have hsub : ∀ k ∈ T, Icc ((p k + w : ℚ) : ℝ) (((p k + w : ℚ) : ℝ) + w) ⊆
      Icc (p k : ℝ) (q k) := fun k hk =>
    Icc_subset_Icc (hc k hk).1.le (hc k hk).2.le
  refine ⟨T.image fun k => p k + w, w, hw.1, fun c hcS => ?_, fun c hcS c' hcS' hlt => ?_,
    fun x hαx hxβ hxF => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hcS
    obtain ⟨-, hkβ, hkF⟩ := Finset.mem_filter.1 hk
    have h0 : (0 : ℝ) ≤ k * d := mul_nonneg k.cast_nonneg hd.le
    refine ⟨by linarith [(hc k hk).1, hap k], by linarith [(hc k hk).2, hqa k], ?_,
      fun z hz hzj => hreg k z hz (hsub k hk hzj)⟩
    exact hkF.mono_left ((hsub k hk).trans (Icc_subset_Icc (hap k) (hqa k)))
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hcS
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hcS'
    rcases lt_trichotomy k k' with hkk | rfl | hkk
    · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hkk
      have : ((p k + w + w : ℚ) : ℝ) < ((p k' + w : ℚ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right this hd.le
        have h₁ := (hc k hk).2
        have h₂ := (hc k' hk').1
        push_cast at h₁ h₂ ⊢
        linarith [hqa k, hap k']
      exact_mod_cast this
    · exact absurd hlt (lt_irrefl _)
    · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast hkk
      have := mul_le_mul_of_nonneg_right this hd.le
      have hlt' : ((p k + w : ℚ) : ℝ) < ((p k' + w : ℚ) : ℝ) := by exact_mod_cast hlt
      linarith [(hc k hk).1, (hc k' hk').2, hap k, hqa k', show (0 : ℝ) < w by exact_mod_cast hw.1]
  · let k := ⌈(x - α) / d⌉₊
    have h₁ : x ≤ α + k * d := by
      have := Nat.le_ceil ((x - α) / d)
      rw [div_le_iff₀ hd] at this
      linarith
    have h₂ : α + k * d < x + d := by
      have := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.2 hαx) hd.le)
      have := mul_lt_mul_of_pos_right this hd
      rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at this
      linarith
    have hkT : k ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le
      (Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hd.le))), by linarith,
      hxF.mono_left (Icc_subset_Icc h₁ (by linarith))⟩
    refine ⟨p k + w, Finset.mem_image_of_mem _ hkT, ?_, ?_⟩
    · linarith [(hc k hkT).1, hap k]
    · linarith [(hc k hkT).2, hqa k]

end CobordismLow.Tower
