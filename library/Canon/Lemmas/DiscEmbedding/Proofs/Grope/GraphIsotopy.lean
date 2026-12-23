/-
Arcs follow homotopies by ambient isotopy in dimension at least four.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.GraphIsotopy.Move
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Isotopy of finite graphs along homotopies

In a manifold of dimension at least four, finitely many embedded arcs, loops allowed, with
interiors in an open set `W` and meeting only at their ends, are moved by an ambient isotopy with
compact support in `W` into any open set which receives them by homotopies rel ends, through maps
carrying the interior of the interval into `W`; their ends stay in place.  The square of each homotopy is cut into cells
carried into convex parts of charts, and the arc is swept over one cell at a time by
`DiscEmbedding.exists_move`.

## Main results

* `DiscEmbedding.IsGoodArc.exists_isotopy_mapsTo`: one arc, moved off given curves.
* `DiscEmbedding.exists_isotopy_mapsTo`: finitely many arcs.
-/

open Set Function Filter Metric Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- Near a compact subset of an open set a continuous map is uniformly continuous. -/
private theorem exists_forall_dist_lt {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K O : Set X} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) {f : X → Y}
    (hf : ContinuousOn f O) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ y ∈ K, ∀ z, dist z y < η → z ∈ O ∧ dist (f z) (f y) < ε := by
  obtain ⟨η₁, hη₁, h₁⟩ := hK.exists_thickening_subset_open hO hKO
  obtain ⟨η₂, hη₂, h₂⟩ := Metric.mem_uniformity_dist.1
    (hK.uniformContinuousAt_of_continuousAt f
      (fun a ha => hf.continuousAt (hO.mem_nhds (hKO ha))) (Metric.dist_mem_uniformity hε))
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun y hy z hz => ⟨h₁ (mem_thickening_iff.2
    ⟨y, hy, hz.trans_le (min_le_left _ _)⟩), ?_⟩⟩
  rw [dist_comm] at hz ⊢
  exact h₂ (hz.trans_le (min_le_right _ _)) hy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] {W : Set M}

/-- **One arc.**  A good arc follows a homotopy rel ends into an open set `B` which receives the
last map of the homotopy, by an ambient isotopy supported in `W` off the given curves. -/
theorem IsGoodArc.exists_isotopy_mapsTo (hdim : 3 < finrank ℝ E) (hW : IsOpen W)
    {κ : Type*} [Finite κ] {c : κ → ℝ → M} (hc : ∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ (c j))
    {γ : ℝ → M} (hγ : IsGoodArc (E := E) W (⋃ j, c j '' Icc 0 1) γ) {H : ℝ × ℝ → M}
    (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hH0 : ∀ s ∈ Icc (0 : ℝ) 1, H (0, s) = γ s)
    (hrel : ∀ t ∈ Icc (0 : ℝ) 1, H (t, 0) = γ 0 ∧ H (t, 1) = γ 1)
    (hHW : MapsTo H (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) W) {B : Set M} (hB : IsOpen B)
    (hend : ∀ s ∈ Icc (0 : ℝ) 1, H (1, s) ∈ B) :
    ∃ h, Canon.IsIsotopicToIdIn 𝓘(ℝ, E) (W \ ⋃ j, c j '' Icc 0 1) h ∧
      MapsTo (h ∘ γ) (Icc 0 1) B ∧ h (γ 0) = γ 0 ∧ h (γ 1) = γ 1 := by
  classical
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace 𝓘(ℝ, E) M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  set L : Set M := ⋃ j, c j '' Icc 0 1
  let cl : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hcl : ∀ x, cl x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcleq : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → cl x = x := fun {x} hx => by
    simp only [cl, min_eq_right hx.2, max_eq_right hx.1]
  have hclc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  -- margins at the ends of the interval, sent into `B` by the whole homotopy
  have hE : ∃ e > 0, e ≤ 1 / 4 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      (s ≤ 2 * e ∨ 1 - 2 * e ≤ s) → H (t, s) ∈ B := by
    have hG : Continuous fun p : ℝ × ℝ => H (cl p.1, cl p.2) :=
      hH.comp_continuous ((hclc.comp continuous_fst).prodMk (hclc.comp continuous_snd))
        fun p => ⟨hcl _, hcl _⟩
    have hpair : IsCompact (Icc (0 : ℝ) 1 ×ˢ ({0, 1} : Set ℝ)) :=
      isCompact_Icc.prod (Set.toFinite _).isCompact
    obtain ⟨r, hr, hsub⟩ := hpair.exists_thickening_subset_open (hB.preimage hG) (by
      rintro ⟨t, s⟩ ⟨ht, hs⟩
      rcases hs with rfl | rfl
      · show H (cl t, cl 0) ∈ B
        rw [hcleq (left_mem_Icc.2 zero_le_one), (hrel _ (hcl t)).1,
          ← (hrel 1 (right_mem_Icc.2 zero_le_one)).1]
        exact hend 0 (left_mem_Icc.2 zero_le_one)
      · show H (cl t, cl 1) ∈ B
        rw [hcleq (right_mem_Icc.2 zero_le_one), (hrel _ (hcl t)).2,
          ← (hrel 1 (right_mem_Icc.2 zero_le_one)).2]
        exact hend 1 (right_mem_Icc.2 zero_le_one))
    refine ⟨min (r / 3) (1 / 4), lt_min (by linarith) (by norm_num), min_le_right _ _,
      fun t ht s hs hor => ?_⟩
    have hm := min_le_left (r / 3) (1 / 4 : ℝ)
    rw [← hcleq ht, ← hcleq hs]
    refine (show (t, s) ∈ (fun p : ℝ × ℝ => H (cl p.1, cl p.2)) ⁻¹' B from
      hsub (mem_thickening_iff.2 ?_))
    rcases hor with h | h
    · refine ⟨(t, 0), ⟨ht, Or.inl rfl⟩, ?_⟩
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact max_lt hr (by linarith)
    · refine ⟨(t, 1), ⟨ht, Or.inr rfl⟩, ?_⟩
      simp only [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hr (by rw [abs_of_nonpos (by linarith [hs.2])]; linarith)
  obtain ⟨e, he, he4, heB⟩ := hE
  -- the homotopy made stationary in thinner margins
  let χ : ℝ → ℝ := fun s => cl (min (s / e - 1) ((1 - s) / e - 1))
  have hχ0 : ∀ s, (s ≤ e ∨ 1 - e ≤ s) → χ s = 0 := fun s hs => by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    rcases hs with h | h
    · exact (min_le_left _ _).trans (by rw [sub_nonpos, div_le_one he]; exact h)
    · exact (min_le_right _ _).trans (by rw [sub_nonpos, div_le_one he]; linarith)
  have hχ1 : ∀ s, 2 * e ≤ s → s ≤ 1 - 2 * e → χ s = 1 := fun s h h' => by
    have h1 : (1 : ℝ) ≤ min (s / e - 1) ((1 - s) / e - 1) :=
      le_min (by rw [le_sub_iff_add_le, le_div_iff₀ he]; linarith)
        (by rw [le_sub_iff_add_le, le_div_iff₀ he]; linarith)
    show max 0 (min 1 _) = 1
    rw [min_eq_left h1, max_eq_right zero_le_one]
  let K : ℝ × ℝ → M := fun p => H (cl p.1 * χ (cl p.2), cl p.2)
  have hprod : ∀ p : ℝ × ℝ, cl p.1 * χ (cl p.2) ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨mul_nonneg (hcl _).1 (hcl _).1, mul_le_one₀ (hcl _).2 (hcl _).1 (hcl _).2⟩
  have hKc : Continuous K := hH.comp_continuous
    (((hclc.comp continuous_fst).mul ((hclc.comp ((continuous_id.div_const e).sub continuous_const
      |>.min (((continuous_const.sub continuous_id).div_const e).sub continuous_const))).comp
        (hclc.comp continuous_snd))).prodMk (hclc.comp continuous_snd))
    fun p => ⟨hprod p, hcl _⟩
  have hK0 : ∀ s ∈ Icc (0 : ℝ) 1, K (0, s) = γ s := fun s hs => by
    simp only [K, hcleq (left_mem_Icc.2 (zero_le_one (α := ℝ))), zero_mul, hcleq hs, hH0 s hs]
  have hKstat : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (s ≤ e ∨ 1 - e ≤ s) → K (t, s) = γ s := fun t s hs hor => by
    simp only [K, hcleq hs, hχ0 s hor, mul_zero, hH0 s hs]
  have hK1 : ∀ s ∈ Icc (0 : ℝ) 1, K (1, s) ∈ B := fun s hs => by
    simp only [K, hcleq (right_mem_Icc.2 (zero_le_one (α := ℝ))), one_mul, hcleq hs]
    by_cases h : s ≤ 2 * e ∨ 1 - 2 * e ≤ s
    · exact heB _ (hcl _) s hs h
    · rw [not_or, not_le, not_le] at h
      rw [hχ1 s h.1.le h.2.le]
      exact hend s hs
  have hKW : ∀ t, ∀ s ∈ Ioo (0 : ℝ) 1, K (t, s) ∈ W := fun t s hs =>
    hHW ⟨hprod (t, s), by rw [hcleq (Ioo_subset_Icc_self hs)]; exact hs⟩
  -- cells
  let R : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (e / 2) (1 - e / 2)
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hcell : ∀ p : R, ∃ r > 0,
      ball (extChartAt 𝓘(ℝ, E) (K p) (K p)) r ⊆ (extChartAt 𝓘(ℝ, E) (K p)).target ∧
      MapsTo (extChartAt 𝓘(ℝ, E) (K p)).symm (ball (extChartAt 𝓘(ℝ, E) (K p) (K p)) r) W :=
    fun p => by
      set z := K p
      have hnhds := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) z).mem_nhds (mem_extChartAt_target z)
      have hsymm : ∀ᶠ y in 𝓝 (extChartAt 𝓘(ℝ, E) z z), (extChartAt 𝓘(ℝ, E) z).symm y ∈ W :=
        (continuousAt_extChartAt_symm z).preimage_mem_nhds (by
          rw [extChartAt_to_inv]
          exact hW.mem_nhds (hKW _ _ ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩))
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem hnhds hsymm)
      exact ⟨r, hr, fun y hy => (hsub hy).1, fun y hy => (hsub hy).2⟩
  choose r hr hrt hrW using hcell
  let U : R → Set M := fun p => (extChartAt 𝓘(ℝ, E) (K p)).source ∩
    extChartAt 𝓘(ℝ, E) (K p) ⁻¹' ball (extChartAt 𝓘(ℝ, E) (K p) (K p)) (r p / 2)
  have hU : ∀ p, IsOpen (U p) := fun p => isOpen_extChartAt_preimage' (K p) isOpen_ball
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hR (fun p => (hU p).preimage hKc)
    (fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, mem_extChartAt_source _, mem_ball_self (half_pos (hr _))⟩)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ + 2 / e)
  have h1δ : 0 < 1 / δ := by positivity
  have h2e : 0 < 2 / e := by positivity
  have hn0 : (0 : ℝ) < n := by linarith
  have hnδ : 1 / (n : ℝ) < δ := by
    rw [div_lt_comm₀ hn0 hδ]; linarith
  have hne : 1 / (n : ℝ) < e / 2 := by
    rw [div_lt_comm₀ hn0 (half_pos he), one_div_div]; linarith
  -- the sweep
  let node : ℝ → ℝ := fun x => e / 2 + (1 - e) * (x / n)
  let τ : ℕ → ℕ → ℝ → ℝ := fun k i s => (k + cl (i - n * ((s - e / 2) / (1 - e)))) / n
  have h1e : 0 < 1 - e := by linarith
  have hnode : ∀ x, (n : ℝ) * ((node x - e / 2) / (1 - e)) = x := fun x => by
    simp only [node]; field_simp; ring
  have hτwin : ∀ k i : ℕ, ∀ s, s ∉ Ioo (node ((i : ℝ) - 1)) (node (i + 1)) →
      τ k i s = τ k (i + 1) s := fun k i s hs => by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
    simp only [τ, cl]
    push_cast
    rcases hs with h | h
    · have h' : (n : ℝ) * ((s - e / 2) / (1 - e)) ≤ i - 1 := hnode ((i : ℝ) - 1) ▸ by gcongr
      rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    · have h' : (i : ℝ) + 1 ≤ n * ((s - e / 2) / (1 - e)) := hnode ((i : ℝ) + 1) ▸ by gcongr
      rw [max_eq_left ((min_le_right _ _).trans (by linarith)),
        max_eq_left ((min_le_right _ _).trans (by linarith))]
  suffices main : ∀ k, k ≤ n → ∀ ε > 0, ∃ h, Canon.IsIsotopicToIdIn 𝓘(ℝ, E) (W \ L) h ∧
      (h (γ 0) = γ 0 ∧ h (γ 1) = γ 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, dist (h (γ s)) (K ((k : ℝ) / n, s)) < ε by
    obtain ⟨ρ, hρ, hρB⟩ := (isCompact_Icc.image
      (hKc.comp (Continuous.prodMk continuous_const continuous_id))).exists_thickening_subset_open
        hB (by rintro _ ⟨s, hs, rfl⟩; exact hK1 s hs)
    obtain ⟨h, hh, hends, hclose⟩ := main n le_rfl ρ hρ
    refine ⟨h, hh, fun s hs => hρB (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hs, ?_⟩), hends⟩
    simpa [div_self hn0.ne'] using hclose s hs
  intro k
  induction k with
  | zero =>
    exact fun _ ε hε => ⟨id, Canon.IsIsotopicToIdIn.id, ⟨rfl, rfl⟩,
      fun s hs => by simpa [hK0 s hs] using hε⟩
  | succ k ihk =>
    intro hk
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    suffices inner : ∀ i, i ≤ n → ∀ ε > 0, ∃ h, Canon.IsIsotopicToIdIn 𝓘(ℝ, E) (W \ L) h ∧
        (h (γ 0) = γ 0 ∧ h (γ 1) = γ 1) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, dist (h (γ s)) (K (τ k i s, s)) < ε by
      intro ε hε
      obtain ⟨h, hh, hends, hclose⟩ := inner n le_rfl ε hε
      refine ⟨h, hh, hends, fun s hs => ?_⟩
      by_cases hs' : 1 - e ≤ s
      · have := hclose s hs
        rw [hKstat _ s hs (Or.inr hs')] at this ⊢
        exact this
      · have h' : (n : ℝ) * ((s - e / 2) / (1 - e)) ≤ n - 1 := by
          refine le_trans ?_ (hnode ((n : ℝ) - 1)).le
          gcongr
          have : (1 - e) * (1 / n) ≤ e / 2 :=
            (mul_le_of_le_one_left (by positivity) (by linarith)).trans hne.le
          simp only [node, sub_div, div_self hn0.ne']
          linarith [not_le.1 hs']
        have := hclose s hs
        rwa [show τ k n s = ((k + 1 : ℕ) : ℝ) / n by
          simp only [τ, cl]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]; push_cast; rfl]
          at this
    intro i
    induction i with
    | zero =>
      intro _ ε hε
      obtain ⟨h, hh, hends, hclose⟩ := ihk (Nat.le_of_succ_le hk) ε hε
      refine ⟨h, hh, hends, fun s hs => ?_⟩
      by_cases hs' : s ≤ e
      · have := hclose s hs
        rw [hKstat _ s hs (Or.inl hs')] at this ⊢
        exact this
      · have h' : 0 ≤ (n : ℝ) * ((s - e / 2) / (1 - e)) :=
          mul_nonneg hn0.le (div_nonneg (by linarith) h1e.le)
        have := hclose s hs
        rwa [show τ k 0 s = (k : ℝ) / n by
          simp only [τ, cl, Nat.cast_zero]
          rw [max_eq_left ((min_le_right _ _).trans (by linarith)), add_zero]]
    | succ i ihi =>
      intro hi ε hε
      have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
      set a := node ((i : ℝ) - 1) with ha'
      set b := node ((i : ℝ) + 1) with hb'
      have hwid : (1 - e) * (1 / n) ≤ 1 / n := mul_le_of_le_one_left (by positivity) (by linarith)
      have haeq : a = node i - (1 - e) * (1 / n) := by simp only [ha', node]; ring
      have hbeq : b = node i + (1 - e) * (1 / n) := by simp only [hb', node]; ring
      have hwpos : 0 < (1 - e) * (1 / (n : ℝ)) := by positivity
      have hni : node i ∈ Icc (e / 2) (1 - e / 2) := by
        have h0 : 0 ≤ (i : ℝ) / n := by positivity
        have h1 : (i : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; linarith
        simp only [node, mem_Icc]
        exact ⟨by nlinarith, by nlinarith⟩
      have hab : a < b := by linarith
      have ha : 0 < a := by linarith [hni.1]
      have hb : b < 1 := by linarith [hni.2]
      have hIcc : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.le hb.le
      have hp : ((k : ℝ) / n, node i) ∈ R :=
        ⟨⟨by positivity, by rw [div_le_one hn0]; linarith⟩, hni⟩
      obtain ⟨q, hq⟩ := hleb _ hp
      set z := K q
      set φ := extChartAt 𝓘(ℝ, E) z
      -- both profiles lie in the cell
      have hbox : ∀ j : ℕ, ∀ s ∈ Icc a b, K (τ k j s, s) ∈ U q := fun j s hs => by
        refine hq ?_
        rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        have hj := hcl ((j : ℝ) - n * ((s - e / 2) / (1 - e)))
        refine ⟨lt_of_le_of_lt ?_ hnδ, lt_of_le_of_lt ?_ hnδ⟩
        · simp only [τ]
          rw [← sub_div, add_sub_cancel_left, abs_div, abs_of_pos hn0, abs_of_nonneg hj.1]
          exact div_le_div_of_nonneg_right hj.2 hn0.le
        · rw [abs_le]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      -- the target curve in the chart
      set p₁ : ℝ → E := fun s => φ (K (τ k (i + 1) (max a (min b s)), max a (min b s))) with hp₁
      have hproj : ∀ s, max a (min b s) ∈ Icc a b := fun s =>
        ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
      have hprojeq : ∀ {s}, s ∈ Icc a b → max a (min b s) = s := fun {s} hs => by
        rw [min_eq_right hs.2, max_eq_right hs.1]
      have hτc : ∀ j, Continuous fun s => K (τ k j s, s) := fun j => hKc.comp
        (((continuous_const.add (hclc.comp (continuous_const.sub (continuous_const.mul
          ((continuous_id.sub continuous_const).div_const _))))).div_const _).prodMk continuous_id)
      have hp₁c : Continuous p₁ := (continuousOn_extChartAt z).comp_continuous
        ((hτc (i + 1)).comp (continuous_const.max (continuous_const.min continuous_id)))
        fun s => (hbox _ _ (hproj s)).1
      have hp₁V : ∀ s, p₁ s ∈ ball (φ z) (r q / 2) := fun s => (hbox _ _ (hproj s)).2
      obtain ⟨η₂, hη₂, hsymm⟩ := exists_forall_dist_lt
        ((isCompact_Icc (a := a) (b := b)).image hp₁c) (isOpen_extChartAt_target z)
        (by rintro _ ⟨s, -, rfl⟩; exact hrt q (ball_subset_ball (by linarith [hr q]) (hp₁V s)))
        (continuousOn_extChartAt_symm z) hε
      set ε' := min (η₂ / 2) (r q / 2)
      have hε' : 0 < ε' := lt_min (half_pos hη₂) (half_pos (hr q))
      obtain ⟨η₁, hη₁, hchart⟩ := exists_forall_dist_lt
        ((isCompact_Icc (a := a) (b := b)).image (hτc i)) (hU q)
        (by rintro _ ⟨s, hs, rfl⟩; exact hbox i s hs)
        ((continuousOn_extChartAt z).mono inter_subset_left) hε'
      obtain ⟨h, hh, hends, hclose⟩ := ihi (Nat.le_of_succ_le hi) (min ε η₁) (lt_min hε hη₁)
      have hin : ∀ s ∈ Icc a b, h (γ s) ∈ U q ∧
          dist (φ (h (γ s))) (φ (K (τ k i s, s))) < ε' := fun s hs =>
        hchart _ (mem_image_of_mem _ hs) _ ((hclose s (hIcc hs)).trans_le (min_le_right _ _))
      set A := φ (h (γ a)) - p₁ a with hA'
      set A' := φ (h (γ b)) - p₁ b with hA''
      set g : ℝ → E := fun s => p₁ s + (((b - s) / (b - a)) • A + ((s - a) / (b - a)) • A')
      have hend' : ∀ s ∈ ({a, b} : Set ℝ), p₁ s = φ (K (τ k i s, s)) := fun s hs => by
        have hsI : s ∈ Icc a b := by rcases hs with rfl | rfl <;> simp [hab.le]
        have hsn : s ∉ Ioo a b := by rcases hs with rfl | rfl <;> simp
        simp only [p₁, hprojeq hsI, hτwin k i s hsn]
      have hA : ‖A‖ ≤ ε' := by
        rw [hA', hend' a (mem_insert _ _), ← dist_eq_norm]; exact (hin a (left_mem_Icc.2 hab.le)).2.le
      have hA2 : ‖A'‖ ≤ ε' := by
        rw [hA'', hend' b (mem_insert_of_mem _ rfl), ← dist_eq_norm]
        exact (hin b (right_mem_Icc.2 hab.le)).2.le
      have hgp : ∀ s ∈ Icc a b, dist (g s) (p₁ s) ≤ ε' := fun s hs => by
        rw [dist_eq_norm, add_sub_cancel_left]
        refine mem_closedBall_zero_iff.1 ((convex_closedBall 0 ε') (mem_closedBall_zero_iff.2 hA)
          (mem_closedBall_zero_iff.2 hA2) (div_nonneg (by linarith [hs.2]) (by linarith))
          (div_nonneg (by linarith [hs.1]) (by linarith)) ?_)
        rw [← add_div, div_eq_one_iff_eq (by linarith)]; ring
      have hgV : ∀ s ∈ Icc a b, g s ∈ ball (φ z) (r q) := fun s hs => by
        rw [mem_ball]
        linarith [dist_triangle (g s) (p₁ s) (φ z), hgp s hs, mem_ball.1 (hp₁V s),
          min_le_right (η₂ / 2) (r q / 2)]
      obtain ⟨h', hh', hfix, hmove⟩ := exists_move hdim hW hc (hγ.comp hh) ha hab hb z isOpen_ball
        (convex_ball _ _) (hrt q) (hrW q) (fun s hs => ⟨(hin s hs).1.1,
          ball_subset_ball (by linarith [hr q]) (hin s hs).1.2⟩) (g := g)
        (hp₁c.add ((((continuous_const.sub continuous_id).div_const _).smul continuous_const).add
          (((continuous_id.sub continuous_const).div_const _).smul continuous_const))) hgV
        (by simp [g, hA', Function.comp_apply, φ, div_self (sub_ne_zero.2 hab.ne')])
        (by simp [g, hA'', Function.comp_apply, φ, div_self (sub_ne_zero.2 hab.ne')]) hε'
      simp only [Function.comp_apply] at hfix hmove
      refine ⟨h' ∘ h, hh'.comp hh, ⟨?_, ?_⟩, fun s hs => ?_⟩
      · exact (hfix 0 (left_mem_Icc.2 zero_le_one) fun hm => by linarith [hm.1]).trans hends.1
      · exact (hfix 1 (right_mem_Icc.2 zero_le_one) fun hm => by linarith [hm.2]).trans hends.2
      show dist (h' (h (γ s))) _ < ε
      by_cases hsab : s ∈ Ioo a b
      · have hs' := Ioo_subset_Icc_self hsab
        obtain ⟨hsrc, hd⟩ := hmove s hs'
        have hd' : dist (φ (h' (h (γ s)))) (p₁ s) < η₂ := by
          linarith [dist_triangle (φ (h' (h (γ s)))) (g s) (p₁ s), hgp s hs',
            min_le_left (η₂ / 2) (r q / 2)]
        have h2 := (hsymm _ (mem_image_of_mem _ hs') _ hd').2
        rwa [show p₁ s = φ (K (τ k (i + 1) s, s)) by simp only [p₁, hprojeq hs'],
          φ.left_inv hsrc, φ.left_inv (hbox _ s hs').1] at h2
      · rw [hfix s hs hsab, ← hτwin k i s hsab]
        exact (hclose s hs).trans_le (min_le_left _ _)

/-- **Finite graphs follow homotopies.**  In dimension at least four, finitely many arcs, loops
allowed, with disjoint interiors in `W`, go into an open set `B` by one ambient isotopy with
compact support in `W` if homotopies rel ends, running in `W` away from the ends, take them
there. -/
theorem exists_isotopy_mapsTo (hdim : 3 < finrank ℝ E) (hW : IsOpen W) {ι : Type*} [Finite ι]
    {γ : ι → ℝ → M} (hγ : ∀ i, IsGoodArc (E := E) W ∅ (γ i))
    (hdisj : Pairwise fun i j => Disjoint (γ i '' Ioo 0 1) (γ j '' Icc 0 1))
    {H : ι → ℝ × ℝ → M} (hH : ∀ i, ContinuousOn (H i) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hH0 : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, H i (0, s) = γ i s)
    (hrel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, H i (t, 0) = γ i 0 ∧ H i (t, 1) = γ i 1)
    (hHW : ∀ i, MapsTo (H i) (Icc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) W) {B : Set M} (hB : IsOpen B)
    (hend : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, H i (1, s) ∈ B) :
    ∃ h, Canon.IsIsotopicToIdIn 𝓘(ℝ, E) W h ∧ (∀ i, MapsTo (h ∘ γ i) (Icc 0 1) B) ∧
      ∀ i, h (γ i 0) = γ i 0 ∧ h (γ i 1) = γ i 1 := by
  classical
  cases nonempty_fintype ι
  suffices H' : ∀ S : Finset ι, ∃ h, Canon.IsIsotopicToIdIn 𝓘(ℝ, E) W h ∧
      (∀ i ∈ S, MapsTo (h ∘ γ i) (Icc 0 1) B ∧ h (γ i 0) = γ i 0 ∧ h (γ i 1) = γ i 1) ∧
      ∀ i ∉ S, ∀ s ∈ Icc (0 : ℝ) 1, h (γ i s) = γ i s by
    obtain ⟨h, hh, hin, -⟩ := H' Finset.univ
    exact ⟨h, hh, fun i => (hin i (Finset.mem_univ i)).1, fun i => (hin i (Finset.mem_univ i)).2⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨id, Canon.IsIsotopicToIdIn.id, by simp, fun _ _ _ _ => rfl⟩
  | insert i S hi ih =>
    obtain ⟨h, hh, hin, hout⟩ := ih
    let c : {j // j ≠ i} → ℝ → M := fun j => h ∘ γ j
    have hc : ∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ (c j) := fun j =>
      hh.contMDiff.comp (hγ j).contMDiff
    have hgood : IsGoodArc (E := E) W (⋃ j, c j '' Icc 0 1) (γ i) := by
      refine ⟨(hγ i).contMDiff, (hγ i).injective_mfderiv, (hγ i).eq_of_mem,
        fun s hs => ⟨((hγ i).mapsTo hs).1, fun hmem => ?_⟩⟩
      obtain ⟨⟨j, hj⟩, s', hs', e⟩ := mem_iUnion.1 hmem
      rw [← hout i hi s (Ioo_subset_Icc_self hs)] at e
      exact (hdisj hj.symm).le_bot
        ⟨mem_image_of_mem _ hs, ⟨s', hs', hh.bijective.1 e⟩⟩
    obtain ⟨h', hh', hB', he0, he1⟩ := hgood.exists_isotopy_mapsTo hdim hW hc (hH i) (hH0 i) (hrel i)
      (hHW i) hB (hend i)
    have hfix : ∀ j ≠ i, ∀ s ∈ Icc (0 : ℝ) 1, h' (h (γ j s)) = h (γ j s) := fun j hj s hs =>
      hh'.apply_of_notMem fun hmem => hmem.2 (mem_iUnion.2 ⟨⟨j, hj⟩, s, hs, rfl⟩)
    refine ⟨h' ∘ h, (hh'.mono sdiff_subset).comp hh, fun j hj => ?_, fun j hj s hs => ?_⟩
    · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
      simp only [MapsTo, comp_apply]
      rcases eq_or_ne j i with rfl | hji
      · exact ⟨fun s hs => by rw [hout j hi s hs]; exact hB' hs,
          by rw [hout j hi 0 h0]; exact he0, by rw [hout j hi 1 h1]; exact he1⟩
      · obtain ⟨hjB, hj0, hj1⟩ := hin j ((Finset.mem_insert.1 hj).resolve_left hji)
        exact ⟨fun s hs => by rw [hfix j hji s hs]; exact hjB hs,
          by rw [hfix j hji 0 h0, hj0], by rw [hfix j hji 1 h1, hj1]⟩
    · rw [Finset.mem_insert, not_or] at hj
      show h' (h (γ j s)) = γ j s
      rw [hfix j hj.1 s hs, hout j hj.2 s hs]

end DiscEmbedding
