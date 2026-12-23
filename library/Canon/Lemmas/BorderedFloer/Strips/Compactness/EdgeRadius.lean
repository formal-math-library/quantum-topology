/-
Points close to the edge at one are outside the discs moved with the levels.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LevelIndex
import Canon.Lemmas.BorderedFloer.Strips.East.Sheets

/-!
# Close to the edge

The discs about finitely many points inside, moved with levels drifting apart, leave a half disc
about each point of the edge at one free.  Where the ramification is zero all fibres are full;
where it is one, exactly one of them misses one point.

## Main results

* `BorderedFloer.Strips.IsSimpleCurve.ncard_eq_of_ramification_eq_zero`.
* `BorderedFloer.Strips.IsSimpleCurve.exists_of_ramification_eq_one`.
* `BorderedFloer.Strips.exists_edge_radius`: the free half disc.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis
open BorderedFloer.Strips.East (eastPoint eastPoint_re eastPoint_im continuous_eastPoint)

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H.Surface} {v : X → ℂ}

namespace IsSimpleCurve

/-- The ramification over a set of the closed strip is a finite sum over the deficient points. -/
theorem exists_ramification_eq_sum (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {S : Set ℂ}
    (hS : ∀ z ∈ S, z.re ∈ Icc (0 : ℝ) 1) :
    ∃ F : Finset ℂ, (∀ z, z ∈ F ↔ z ∈ S ∧ {q | q ∉ Pm ∪ Pp ∧ v q = z}.ncard ≠ H.genus) ∧
      ramification H Pm Pp v S = ∑ z ∈ F, (H.genus - {q | q ∉ Pm ∪ Pp ∧ v q = z}.ncard) := by
  obtain ⟨hle, -, hfin⟩ := h.fibre_bounds
  have hF : {z | z ∈ S ∧ {q | q ∉ Pm ∪ Pp ∧ v q = z}.ncard ≠ H.genus}.Finite :=
    hfin.subset fun z hz => ⟨hS z hz.1, hz.2⟩
  refine ⟨hF.toFinset, fun z => hF.mem_toFinset, finsum_mem_eq_sum_of_subset _ ?_ fun z hz =>
    (hF.mem_toFinset.1 hz).1⟩
  rintro z ⟨hz, hne⟩
  exact hF.mem_toFinset.2 ⟨hz, fun e => hne (show H.genus - _ = 0 by rw [e, Nat.sub_self])⟩

/-- **No ramification: full fibres.** -/
theorem ncard_eq_of_ramification_eq_zero (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {S : Set ℂ}
    (hS : ∀ z ∈ S, z.re ∈ Icc (0 : ℝ) 1) (h0 : ramification H Pm Pp v S = 0) {z : ℂ} (hz : z ∈ S) :
    {q | q ∉ Pm ∪ Pp ∧ v q = z}.ncard = H.genus := by
  obtain ⟨F, hF, he⟩ := h.exists_ramification_eq_sum hS
  by_contra hne
  have := (h.fibre_bounds.1 z (hS z hz)).2
  have := Finset.sum_eq_zero_iff.1 (he.symm.trans h0) z ((hF z).2 ⟨hz, hne⟩)
  omega

/-- **Ramification one: one point missing once.** -/
theorem exists_of_ramification_eq_one (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {S : Set ℂ}
    (hS : ∀ z ∈ S, z.re ∈ Icc (0 : ℝ) 1) (h1 : ramification H Pm Pp v S = 1) :
    ∃ z₀ ∈ S, {q | q ∉ Pm ∪ Pp ∧ v q = z₀}.ncard + 1 = H.genus ∧
      ∀ z ∈ S, z ≠ z₀ → {q | q ∉ Pm ∪ Pp ∧ v q = z}.ncard = H.genus := by
  obtain ⟨F, hF, he⟩ := h.exists_ramification_eq_sum hS
  have hpos : ∀ z ∈ F, 1 ≤ H.genus - {q | q ∉ Pm ∪ Pp ∧ v q = z}.ncard := fun z hz => by
    have := (h.fibre_bounds.1 z (hS z ((hF z).1 hz).1)).2
    have := ((hF z).1 hz).2
    omega
  have hcard : F.card = 1 := by
    refine le_antisymm ?_ (Finset.card_pos.2 (Finset.nonempty_of_sum_ne_zero (f := fun z =>
      H.genus - {q | q ∉ Pm ∪ Pp ∧ v q = z}.ncard) (by omega)))
    calc F.card = ∑ _z ∈ F, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum hpos
      _ = 1 := he.symm.trans h1
  obtain ⟨z₀, rfl⟩ := Finset.card_eq_one.1 hcard
  have hz₀ := (hF z₀).1 (Finset.mem_singleton_self _)
  rw [h1, Finset.sum_singleton] at he
  refine ⟨z₀, hz₀.1, ?_, fun z hz hne => by_contra fun hd =>
    hne (Finset.mem_singleton.1 ((hF z).2 ⟨hz, hd⟩))⟩
  have := (h.fibre_bounds.1 z₀ (hS z₀ hz₀.1)).2
  omega

end IsSimpleCurve

/-- **The free half disc.**  About each point of the edge at one of a level there is a half disc
that late misses the small discs about finitely many points inside moved with the levels. -/
theorem exists_edge_radius {L : ℕ} {c : ℕ → Fin L → ℝ}
    (hgap : ∀ i i', i < i' → Tendsto (fun j => c j i' - c j i) atTop atTop)
    (C : Fin L → Finset ℂ) (hC : ∀ l, ∀ d ∈ C l, d.re ∈ Ioo (0 : ℝ) 1) (i : Fin L) (T : ℝ) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop, ∀ ζ : ℂ, ‖ζ‖ < R → 0 < ζ.im →
      eastPoint (T + c j i) ζ ∈ {a : ℂ | a.re ∈ Ioo (0 : ℝ) 1} \ ⋃ l, ⋃ d ∈ C l,
        {a | a.re ∈ Ioo (0 : ℝ) 1 ∧ stripMap (a - c j l * Complex.I) ∈ ball (stripMap d) r} := by
  classical
  have hlt : ∀ l, ∀ d ∈ C l, ‖stripMap d‖ < 1 := fun l d hd =>
    norm_stripMap_lt (hC l d hd).1 (hC l d hd).2
  -- the point of the edge is at positive distance from the images of the points inside
  obtain ⟨δ, hδ, hd⟩ : ∃ δ > 0, ∀ d ∈ C i, 2 * δ < 1 - ‖stripMap d‖ := by
    have h2 : Tendsto (fun δ : ℝ => 2 * δ) (𝓝[>] 0) (𝓝 (2 * 0)) :=
      (continuous_const_mul 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [mul_zero] at h2
    exact ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((Finset.eventually_all (C i)).2 fun d hd =>
        h2.eventually_lt_const (sub_pos.2 (hlt i d hd)))).exists
  have h0 : (eastPoint T 0).re = 1 := by simp
  obtain ⟨R, hR, hclose⟩ := Metric.eventually_nhds_iff.1
    (((hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero
      (by rw [h0]; norm_num) h0.le)).continuousAt.comp
      (continuous_eastPoint T).continuousAt).eventually
        (ball_mem_nhds (stripMap (eastPoint T 0)) hδ))
  refine ⟨min R 1, lt_min hR one_pos, min_le_right _ _, ?_⟩
  have e1 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ l, ∀ d ∈ C l, closedBall (stripMap d) r ⊆ ball 0 1 :=
    eventually_all.2 fun l => (Finset.eventually_all _).2 fun d hd => eventually_closedBall_subset
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hlt l d hd)))
  filter_upwards [(e1.and (eventually_lt_nhds hδ)).filter_mono nhdsWithin_le_nhds]
    with r ⟨hball, hrδ⟩
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ, ∀ l, ∀ d ∈ C l, ∀ a ∈ closedBall (stripMap d) r,
      |(stripInv a).im| ≤ R' := by
    have hK : ∀ l, ∀ d ∈ C l, ∀ᶠ R' : ℝ in atTop, ∀ a ∈ closedBall (stripMap d) r,
        |(stripInv a).im| ≤ R' := fun l d hd => by
      obtain ⟨R₁, hR₁⟩ := (isCompact_closedBall (stripMap d) r).exists_bound_of_continuousOn
        (differentiableOn_stripInv.continuousOn.mono (hball l d hd))
      exact (eventually_ge_atTop R₁).mono fun R' hR' a ha =>
        ((Complex.abs_im_le_norm _).trans (hR₁ a ha)).trans hR'
    exact (eventually_all.2 fun l => (Finset.eventually_all (C l)).2 (hK l)).exists
  have hfar : ∀ᶠ j in atTop, ∀ l, l ≠ i → R' + 1 + |T| < |c j i - c j l| :=
    eventually_all.2 fun l => by
      rcases lt_trichotomy l i with hl | hl | hl
      · exact ((hgap l i hl).eventually (eventually_gt_atTop _)).mono fun j hj _ =>
          hj.trans_le (le_abs_self _)
      · exact .of_forall fun j h => absurd hl h
      · exact ((hgap i l hl).eventually (eventually_gt_atTop _)).mono fun j hj _ =>
          hj.trans_le (by rw [abs_sub_comm]; exact le_abs_self _)
  filter_upwards [hfar] with j hj ζ hζ hζi
  have h1 : ‖ζ‖ < 1 := hζ.trans_le (min_le_right _ _)
  have hi1 : ζ.im < 1 := (le_abs_self _).trans_lt ((Complex.abs_im_le_norm _).trans_lt h1)
  refine ⟨by simp only [mem_ofPred_eq, eastPoint_re, mem_Ioo]; constructor <;> linarith, ?_⟩
  simp only [mem_iUnion, not_exists]
  rintro l d hd' ⟨-, hmem⟩
  by_cases hl : l = i
  · subst hl
    have he : eastPoint (T + c j l) ζ - c j l * Complex.I = eastPoint T ζ :=
      Complex.ext (by simp) (by simp; ring)
    rw [he] at hmem
    have h2 : dist (stripMap (eastPoint T ζ)) (stripMap (eastPoint T 0)) < δ :=
      hclose (by rw [dist_zero_right]; exact hζ.trans_le (min_le_left _ _))
    have h3 : ‖stripMap (eastPoint T 0)‖ = 1 := norm_stripMap_of_re_eq_one h0
    have h4 : dist (stripMap (eastPoint T 0)) (stripMap d) < 2 * δ := by
      have := dist_triangle_left (stripMap (eastPoint T 0)) (stripMap d) (stripMap (eastPoint T ζ))
      have := mem_ball.1 hmem
      linarith
    rw [dist_eq_norm] at h4
    linarith [hd d hd', norm_sub_norm_le (stripMap (eastPoint T 0)) (stripMap d)]
  · have hb := hR' l d hd' _ (ball_subset_closedBall hmem)
    rw [stripInv_stripMap (by simp [eastPoint_re]; constructor <;> linarith)] at hb
    have hb' : |T + ζ.re + (c j i - c j l)| ≤ R' := by
      refine le_of_eq_of_le (congrArg _ ?_) hb
      simp; ring
    have h2 := abs_sub_abs_le_abs_sub (c j i - c j l) (-(T + ζ.re))
    rw [abs_neg, sub_neg_eq_add, add_comm (c j i - c j l)] at h2
    linarith [hj l hl, abs_add_le T ζ.re, Complex.abs_re_le_norm ζ]

end BorderedFloer.Strips

end
