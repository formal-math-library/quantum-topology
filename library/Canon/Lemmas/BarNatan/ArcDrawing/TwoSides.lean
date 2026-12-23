/-
The two sides of the strands of a picture.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Placing
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CurveSmoothing

/-!
# The two sides of a strand

Near each of its points a strand of a picture cuts the disc without the holes into two sides.

## Main definitions

* `RefinedNotions.AreSides S X z V₁ V₂`: the two sides of a curve `S` in the region `X`.

## Main results

* `RefinedNotions.exists_areSides`: a curve which is transverse to the circles about a point has two
  sides.
* `RefinedNotions.ArcPicture.exists_areSides_point`, `RefinedNotions.ArcPicture.exists_areSides`: the two
  sides of a strand.
-/

open Set Metric BarNatan CylinderCobordism Underlying
open scoped ContDiff Topology

noncomputable section

namespace RefinedNotions

/-- Near the point `z` the curve `S` cuts the region `X` into the connected sets `V₁` and `V₂`. -/
structure AreSides (S X : Set ℂ) (z : ℂ) (V₁ V₂ : Set ℂ) : Prop where
  subset_left : V₁ ⊆ X
  subset_right : V₂ ⊆ X
  isPreconnected_left : IsPreconnected V₁
  isPreconnected_right : IsPreconnected V₂
  mem_or_mem : ∀ᶠ y in 𝓝 z, y ∈ X → y ∈ V₁ ∨ y ∈ V₂
  mem_closure : ∀ᶠ y in 𝓝 z, y ∈ S → y ∈ closure V₁ ∧ y ∈ closure V₂

theorem AreSides.symm {S X V₁ V₂ : Set ℂ} {z : ℂ} (h : AreSides S X z V₁ V₂) :
    AreSides S X z V₂ V₁ where
  subset_left := h.subset_right
  subset_right := h.subset_left
  isPreconnected_left := h.isPreconnected_right
  isPreconnected_right := h.isPreconnected_left
  mem_or_mem := h.mem_or_mem.mono fun _ hy hX => (hy hX).symm
  mem_closure := h.mem_closure.mono fun _ hy hS => (hy hS).symm

/-- The case of a function which increases counterclockwise. -/
private theorem exists_areSides_of_pos {q z : ℂ} {U S X : Set ℂ} {R : Set ℝ} {g : ℂ → ℝ}
    (hU : IsOpen U) (hz : z ∈ U) (hzS : z ∈ S) (hR : R.OrdConnected) (hg : ContDiff ℝ ∞ g)
    (hd : 0 < fderiv ℝ g z ((z - q) * Complex.I))
    (hS : ∀ y ∈ U, y ∈ S ↔ ‖y - q‖ ∈ R ∧ g y = 0)
    (hX : ∀ y ∈ U, y ∈ X ↔ ‖y - q‖ ∈ R ∧ g y ≠ 0) :
    ∃ V₁ V₂, AreSides S X z V₁ V₂ ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      q + (z - q) * Complex.exp (t * Complex.I) ∈ V₁ ∧
        q + (z - q) * Complex.exp (-t * Complex.I) ∈ V₂ := by
  have hzq : z - q ≠ 0 := fun h => hd.ne' (by rw [h, zero_mul, map_zero])
  obtain ⟨hzR, hgz⟩ := (hS z hz).1 hzS
  set Φ : ℝ × ℝ → ℂ := fun x => q + (z - q) * (x.1 * Complex.exp (x.2 * Complex.I)) with hΦ
  have hΦc : Continuous Φ := by fun_prop
  have hΦ0 : Φ (1, 0) = z := by simp [hΦ]
  have hΦn {x : ℝ × ℝ} (hx : 0 ≤ x.1) : ‖Φ x - q‖ = ‖z - q‖ * x.1 := by
    simp only [hΦ, add_sub_cancel_left]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hx]
  -- the function increases along the circles
  set d : ℂ → ℝ := fun y => fderiv ℝ g y ((y - q) * Complex.I) with hdd
  have hdc : Continuous d := (hg.continuous_fderiv (by simp)).clm_apply (by fun_prop)
  have hder (ρ φ : ℝ) : HasDerivAt (fun t : ℝ => g (Φ (ρ, t))) (d (Φ (ρ, φ))) φ := by
    have h1 : HasDerivAt (fun t : ℝ => Φ (ρ, t)) ((Φ (ρ, φ) - q) * Complex.I) φ := by
      have h2 := (((((hasDerivAt_id φ).ofReal_comp).mul_const Complex.I).cexp.const_mul
        (ρ : ℂ)).const_mul (z - q)).const_add q
      refine h2.congr_deriv ?_
      simp only [hΦ, id, add_sub_cancel_left, Complex.ofReal_one]
      ring
    exact ((hg.differentiable (by simp)) (Φ (ρ, φ))).hasFDerivAt.comp_hasDerivAt φ h1
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ x : ℝ × ℝ, |x.1 - 1| ≤ ε → |x.2| ≤ ε →
      0 ≤ x.1 ∧ Φ x ∈ U ∧ 0 < d (Φ x) := by
    have h1 : ∀ᶠ x : ℝ × ℝ in 𝓝 (1, 0), 0 < x.1 ∧ Φ x ∈ U ∧ 0 < d (Φ x) :=
      (continuous_fst.continuousAt.eventually (lt_mem_nhds one_pos)).and
        ((hΦc.continuousAt.eventually (hΦ0.symm ▸ hU.mem_nhds hz)).and
          ((hdc.comp hΦc).continuousAt.eventually (lt_mem_nhds (by rwa [Function.comp, hΦ0]))))
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨ε / 2, half_pos hε, fun x h3 h4 => ?_⟩
    have h5 := h2 (y := x) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact (max_le h3 h4).trans_lt (half_lt_self hε))
    exact ⟨h5.1.le, h5.2⟩
  have hmono {ρ : ℝ} (hρ : |ρ - 1| ≤ ε) :
      StrictMonoOn (fun t : ℝ => g (Φ (ρ, t))) (Icc (-ε) ε) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hder ρ t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hder ρ t).deriv]
    exact (hεU (ρ, t) hρ (abs_le.2 ⟨ht.1.le, ht.2.le⟩)).2.2
  have hε0 : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
  have hεl : -ε ∈ Icc (-ε) ε := left_mem_Icc.2 (by linarith)
  have hεr : ε ∈ Icc (-ε) ε := right_mem_Icc.2 (by linarith)
  obtain ⟨δ, hδ, hδε, hδg⟩ : ∃ δ > 0, δ ≤ ε ∧ ∀ ρ : ℝ, |ρ - 1| < δ →
      g (Φ (ρ, -ε)) < 0 ∧ 0 < g (Φ (ρ, ε)) := by
    have h1 : |(1 : ℝ) - 1| ≤ ε := by simpa using hε.le
    have h2 := hmono h1 hεl hε0 (by linarith)
    have h3 := hmono h1 hε0 hεr hε
    simp only [hΦ0, hgz] at h2 h3
    have h4 (t : ℝ) : Continuous fun ρ : ℝ => g (Φ (ρ, t)) := hg.continuous.comp (by fun_prop)
    obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff.1
      (((h4 (-ε)).continuousAt.eventually (gt_mem_nhds h2)).and
        ((h4 ε).continuousAt.eventually (lt_mem_nhds h3)))
    exact ⟨min δ ε, lt_min hδ hε, min_le_right _ _, fun ρ hρ =>
      h5 (by rw [Real.dist_eq]; exact hρ.trans_le (min_le_left _ _))⟩
  set J : Set ℝ := {ρ | |ρ - 1| < δ ∧ ‖z - q‖ * ρ ∈ R} with hJ
  have hJ1 : (1 : ℝ) ∈ J := ⟨by simpa using hδ, by rwa [mul_one]⟩
  have hJc : IsPreconnected J := by
    refine OrdConnected.isPreconnected ⟨fun a ha b hb c hc => ⟨?_, hR.out ha.2 hb.2
      ⟨mul_le_mul_of_nonneg_left hc.1 (norm_nonneg _),
        mul_le_mul_of_nonneg_left hc.2 (norm_nonneg _)⟩⟩⟩
    have h1 := abs_lt.1 ha.1
    have h2 := abs_lt.1 hb.1
    exact abs_lt.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hJε {ρ : ℝ} (hρ : ρ ∈ J) : |ρ - 1| ≤ ε := hρ.1.le.trans hδε
  -- both sides are made up of arcs of circles
  have key (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      IsPreconnected {x : ℝ × ℝ | x.1 ∈ J ∧ x.2 ∈ Icc (-ε) ε ∧ 0 < σ * g (Φ x)} := by
    have hσε : σ * ε ∈ Icc (-ε) ε := by rcases hσ with rfl | rfl <;> simpa using hε.le
    have hend {ρ : ℝ} (hρ : ρ ∈ J) : 0 < σ * g (Φ (ρ, σ * ε)) := by
      have h1 := hδg ρ hρ.1
      rcases hσ with rfl | rfl
      · simpa using h1.2
      · simpa using h1.1
    refine isPreconnected_of_forall (1, σ * ε) fun x hx =>
      ⟨(fun t => (x.1, t)) '' uIcc x.2 (σ * ε) ∪ (fun ρ => (ρ, σ * ε)) '' J, ?_,
      Or.inr ⟨1, hJ1, rfl⟩, Or.inl ⟨x.2, left_mem_uIcc, rfl⟩,
      IsPreconnected.union (x.1, σ * ε) ⟨_, right_mem_uIcc, rfl⟩ ⟨_, hx.1, rfl⟩
        (isPreconnected_uIcc.image _ (by fun_prop)) (hJc.image _ (by fun_prop))⟩
    rintro _ (⟨t, ht, rfl⟩ | ⟨ρ, hρ, rfl⟩)
    · have ht' : t ∈ Icc (-ε) ε := uIcc_subset_Icc hx.2.1 hσε ht
      refine ⟨hx.1, ht', hx.2.2.trans_le ?_⟩
      rcases hσ with rfl | rfl
      · rw [one_mul, uIcc_of_le hx.2.1.2] at ht
        rw [one_mul, one_mul]
        exact (hmono (hJε hx.1)).monotoneOn hx.2.1 ht' ht.1
      · rw [neg_one_mul, uIcc_of_ge hx.2.1.1] at ht
        rw [neg_one_mul, neg_one_mul, neg_le_neg_iff]
        exact (hmono (hJε hx.1)).monotoneOn ht' hx.2.1 ht.2
    · exact ⟨hρ, hσε, hend hρ⟩
  set W : ℝ → Set (ℝ × ℝ) := fun σ => {x | x.1 ∈ J ∧ x.2 ∈ Icc (-ε) ε ∧ 0 < σ * g (Φ x)} with hW
  have hWX (σ : ℝ) : Φ '' W σ ⊆ X := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2, -⟩ := hεU x (hJε hx.1) (abs_le.2 hx.2.1)
    exact (hX _ h2).2 ⟨by rw [hΦn h1]; exact hx.1.2, fun h => by simpa [h] using hx.2.2⟩
  -- polar coordinates near `z`
  set ψ : ℂ → ℂ := fun y => (y - q) / (z - q) with hψ
  have hψc : Continuous ψ := (continuous_id.sub continuous_const).div_const _
  have hψz : ψ z = 1 := div_self hzq
  have hψΦ (y : ℂ) : Φ (‖ψ y‖, (ψ y).arg) = y := by
    simp only [hΦ]
    rw [Complex.norm_mul_exp_arg_mul_I, hψ, mul_div_cancel₀ _ hzq, add_sub_cancel]
  have hV : {y | |‖ψ y‖ - 1| < δ ∧ |(ψ y).arg| < ε} ∈ 𝓝 z := by
    have h1 : ContinuousAt (fun y => |‖ψ y‖ - 1|) z := by fun_prop
    have h2 : ContinuousAt (fun y => |(ψ y).arg|) z := (ContinuousAt.comp (g := Complex.arg)
      (hψz.symm ▸ Complex.continuousAt_arg Complex.one_mem_slitPlane) hψc.continuousAt).abs
    exact (h1.eventually (gt_mem_nhds (by simpa [hψz] using hδ))).and
      (h2.eventually (gt_mem_nhds (by simpa [hψz] using hε)))
  have hn (y : ℂ) : ‖y - q‖ = ‖z - q‖ * ‖ψ y‖ := by
    conv_lhs => rw [← hψΦ y]
    exact hΦn (norm_nonneg _)
  have hyU {y : ℂ} (hy : |‖ψ y‖ - 1| < δ ∧ |(ψ y).arg| < ε) : y ∈ U := by
    have h1 := (hεU (‖ψ y‖, (ψ y).arg) (hy.1.le.trans hδε) hy.2.le).2.1
    rwa [hψΦ] at h1
  refine ⟨Φ '' W 1, Φ '' W (-1), ⟨hWX 1, hWX (-1), (key 1 (Or.inl rfl)).image _ hΦc.continuousOn,
    (key (-1) (Or.inr rfl)).image _ hΦc.continuousOn, Filter.mem_of_superset hV fun y hy hyX => ?_,
    Filter.mem_of_superset hV fun y hy hyS => ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := (hX y (hyU hy)).1 hyX
    have h3 : ‖ψ y‖ ∈ J := ⟨hy.1, by rwa [← hn]⟩
    have h4 := abs_le.1 hy.2.le
    rcases h2.lt_or_gt with h5 | h5
    · exact Or.inr ⟨(‖ψ y‖, (ψ y).arg), ⟨h3, h4, by rw [hψΦ]; linarith⟩, hψΦ y⟩
    · exact Or.inl ⟨(‖ψ y‖, (ψ y).arg), ⟨h3, h4, by rw [hψΦ]; linarith⟩, hψΦ y⟩
  · obtain ⟨h1, h2⟩ := (hS y (hyU hy)).1 hyS
    have h3 : ‖ψ y‖ ∈ J := ⟨hy.1, by rwa [← hn]⟩
    obtain ⟨h4, h5⟩ := abs_lt.1 hy.2
    have h6 : g (Φ (‖ψ y‖, (ψ y).arg)) = 0 := by rw [hψΦ, h2]
    have hcont : Continuous fun t : ℝ => Φ (‖ψ y‖, t) := by fun_prop
    constructor
    · have h7 : (ψ y).arg ∈ closure (Ioo (ψ y).arg ε) := by
        rw [closure_Ioo h5.ne]
        exact left_mem_Icc.2 h5.le
      have h8 := image_closure_subset_closure_image hcont ⟨_, h7, rfl⟩
      simp only [hψΦ] at h8
      refine closure_mono ?_ h8
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨(‖ψ y‖, t), ⟨h3, ⟨by linarith [ht.1], ht.2.le⟩, ?_⟩, rfl⟩
      rw [one_mul, ← h6]
      exact hmono (hJε h3) ⟨h4.le, h5.le⟩ ⟨by linarith [ht.1], ht.2.le⟩ ht.1
    · have h7 : (ψ y).arg ∈ closure (Ioo (-ε) (ψ y).arg) := by
        rw [closure_Ioo h4.ne]
        exact right_mem_Icc.2 h4.le
      have h8 := image_closure_subset_closure_image hcont ⟨_, h7, rfl⟩
      simp only [hψΦ] at h8
      refine closure_mono ?_ h8
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨(‖ψ y‖, t), ⟨h3, ⟨ht.1.le, by linarith [ht.2]⟩, ?_⟩, rfl⟩
      have h9 := hmono (hJε h3) ⟨ht.1.le, by linarith [ht.2]⟩ ⟨h4.le, h5.le⟩ ht.2
      simp only [h6] at h9
      linarith
  · have h0 (t : ℝ) : q + (z - q) * Complex.exp (t * Complex.I) = Φ (1, t) := by simp [hΦ]
    have h1 : |(1 : ℝ) - 1| ≤ ε := by simpa using hε.le
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    have h2 := hmono h1 hε0 ⟨by linarith [ht.1], ht.2.le⟩ ht.1
    have h3 := hmono h1 (a := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hε0 (by linarith [ht.1])
    simp only [hΦ0, hgz] at h2 h3
    rw [h0, ← Complex.ofReal_neg, h0]
    exact ⟨⟨_, ⟨hJ1, ⟨by linarith [ht.1], ht.2.le⟩, by linarith⟩, rfl⟩,
      ⟨_, ⟨hJ1, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by linarith⟩, rfl⟩⟩

/-- **A curve `S` which crosses the circles about the point `q` near `z` has two sides** there, in a
region `X` bounded by such circles.  The first one lies on the counterclockwise side. -/
theorem exists_areSides {q z : ℂ} {U S X : Set ℂ} {R : Set ℝ} {g : ℂ → ℝ} (hU : IsOpen U)
    (hz : z ∈ U) (hzS : z ∈ S) (hR : R.OrdConnected) (hg : ContDiff ℝ ∞ g)
    (hd : fderiv ℝ g z ((z - q) * Complex.I) ≠ 0)
    (hS : ∀ y ∈ U, y ∈ S ↔ ‖y - q‖ ∈ R ∧ g y = 0)
    (hX : ∀ y ∈ U, y ∈ X ↔ ‖y - q‖ ∈ R ∧ g y ≠ 0) :
    ∃ V₁ V₂, AreSides S X z V₁ V₂ ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
      q + (z - q) * Complex.exp (t * Complex.I) ∈ V₁ ∧
        q + (z - q) * Complex.exp (-t * Complex.I) ∈ V₂ := by
  rcases hd.lt_or_gt with h | h
  · refine exists_areSides_of_pos (g := fun y => -g y) hU hz hzS hR hg.neg ?_ (by simpa) (by simpa)
    rw [fderiv_fun_neg, neg_apply]
    linarith
  · exact exists_areSides_of_pos hU hz hzS hR hg h hS hX

namespace ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p)

/-- The distance from the centre of a hole. -/
theorem norm_sub_center (i : Fin d) (y : ℂ) : ‖y - P.center i‖ = ‖P.axis i‖ * ‖P.coord i y‖ := by
  conv_lhs => rw [← P.hole_coord i y, hole, add_sub_cancel_left, norm_mul]

/-- The open holes. -/
theorem mem_image_hole_iff {i : Fin d} {r : ℝ} {y : ℂ} :
    y ∈ P.hole i '' ball 0 r ↔ ‖P.coord i y‖ < r := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [coord_hole, ← mem_ball_zero_iff]
  · exact fun h => ⟨_, mem_ball_zero_iff.2 h, P.hole_coord i y⟩

/-- Near a hole the field is the part outside the hole and off the strands. -/
theorem mem_field_iff_of_coord {i : Fin d} {y : ℂ} (hy : ‖P.coord i y‖ ≤ 3) :
    y ∈ P.field ↔ 2 ≤ ‖P.coord i y‖ ∧ y ∉ P.strands := by
  have h1 : ‖y‖ ≤ 1 := by
    rw [← P.hole_coord i y]
    exact (P.norm_hole_lt_one i hy).le
  rw [field, Set.mem_sdiff, mem_union, mem_closedBall_zero_iff, not_or, mem_iUnion, not_exists]
  refine ⟨fun h => ⟨not_lt.1 (P.mem_image_hole_iff.not.1 (h.2.2 i)), h.2.1⟩,
    fun h => ⟨h1, h.2, fun i' hi' => ?_⟩⟩
  have h2 := P.mem_image_hole_iff.1 hi'
  obtain rfl : i = i' := P.eq_of_hole_eq (w := P.coord i y) (v := P.coord i' y) hy (by linarith)
    (by rw [hole_coord, hole_coord])
  exact h.1.not_gt h2

/-- Outside the holes the strands have local equations. -/
theorem exists_equation {z : ℂ} (hz : z ∈ P.strands) (hzi : ∀ i, 2 < ‖P.coord i z‖) :
    ∃ (U : Set ℂ) (g : ℂ → ℝ), IsOpen U ∧ z ∈ U ∧ ContDiff ℝ ∞ g ∧
      (∃ v, IsTangentToDisc z v ∧ fderiv ℝ g z v ≠ 0) ∧
      (∀ y ∈ U, y ∈ P.strands ↔ ‖y‖ ≤ 1 ∧ g y = 0) ∧
        ∀ y ∈ U, y ∈ P.field ↔ ‖y‖ ≤ 1 ∧ g y ≠ 0 := by
  set C := ⋃ i, closedBall (P.center i) (2 * ‖P.axis i‖) with hC
  have hCc : IsClosed C := isClosed_iUnion_of_finite fun i => isClosed_closedBall
  have hmem {y : ℂ} : y ∈ C ↔ ∃ i, ‖P.coord i y‖ ≤ 2 := by
    rw [hC, mem_iUnion]
    refine exists_congr fun i => ?_
    rw [← P.hole_mem_closedBall i, hole_coord]
  have hzC : z ∉ C := fun h => by
    obtain ⟨i, hi⟩ := hmem.1 h
    exact (hzi i).not_ge hi
  obtain ⟨U, g, hU, hzU, hg, hd, hUS⟩ := P.isNeatCurve z ⟨hz, hzC⟩
  have hstr {y : ℂ} (hy : y ∈ U ∩ Cᶜ) : y ∈ P.strands ↔ ‖y‖ ≤ 1 ∧ g y = 0 := by
    have h1 := Set.ext_iff.1 hUS y
    refine ⟨fun h => ?_, fun h => (h1.2 ⟨hy.1, mem_closedBall_zero_iff.2 h.1, h.2⟩).1.1⟩
    obtain ⟨-, h2, h3⟩ := h1.1 ⟨⟨h, hy.2⟩, hy.1⟩
    exact ⟨mem_closedBall_zero_iff.1 h2, h3⟩
  refine ⟨U ∩ Cᶜ, g, hU.inter hCc.isOpen_compl, ⟨hzU, hzC⟩, hg, hd z hzU, fun y hy => hstr hy,
    fun y hy => ?_⟩
  have h1 : y ∉ ⋃ i, P.hole i '' ball 0 2 := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hy.2 (hmem.2 ⟨i, (P.mem_image_hole_iff.1 hi).le⟩)
  rw [field, Set.mem_sdiff, mem_union, hstr hy, mem_closedBall_zero_iff]
  tauto

/-- **The two sides of a strand at a marked point** contain the two sides of the circle. -/
theorem exists_areSides_point (x : ArcEnd (Fin d) ks k) :
    ∃ V₁ V₂, AreSides P.strands P.field (P.point x) V₁ V₂ ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, P.nextTo ε x ∈ V₁ ∧ P.nextTo (-ε) x ∈ V₂ := by
  rcases x with j | ⟨i, j⟩
  · have h1 : p j ∈ P.strands ∩ sphere 0 1 := P.strands_inter_sphere.symm ▸ mem_range_self j
    have h2 : ‖p j‖ = 1 := mem_sphere_zero_iff_norm.1 h1.2
    obtain ⟨U, g, hU, hpU, hg, ⟨v, hv, hvd⟩, hstr, hfield⟩ := P.exists_equation h1.1 fun i => by
      by_contra! h3
      have h4 := P.norm_hole_lt_one i (w := P.coord i (p j)) (by linarith)
      rw [hole_coord, h2] at h4
      exact lt_irrefl _ h4
    obtain ⟨V₁, V₂, hV, hV'⟩ := RefinedNotions.exists_areSides (q := 0) (R := Iic 1) hU hpU h1.1
      ordConnected_Iic hg (fun h3 => hvd (by
        rw [ComparisonTheorems.WehrliEmbedded.eq_smul_of_isTangentToDisc h2 hv, map_smul]
        rw [sub_zero] at h3
        rw [h3, smul_zero])) (by simpa using hstr) (by simpa using hfield)
    refine ⟨V₁, V₂, hV, hV'.mono fun ε hε => ?_⟩
    simpa [nextTo] using hε
  · set μ := markedPoint (ks i) j with hμ
    set z := P.point (Sum.inr ⟨i, j⟩) with hz
    have hμ0 : μ ≠ 0 := norm_ne_zero_iff.1 (by rw [hμ, norm_markedPoint]; exact one_ne_zero)
    have hz2 : P.coord i z = 2 * μ := P.coord_hole i _
    have hn2 : ‖P.coord i z‖ = 2 := by
      rw [hz2, norm_mul, hμ, norm_markedPoint, mul_one, RCLike.norm_ofNat]
    have hzs : z ∈ P.strands := by
      rw [← P.hole_coord i z, P.hole_mem_strands_iff i (by linarith), hz2]
      exact ⟨j, 2, le_rfl, by rw [hμ]; push_cast; rfl⟩
    -- the imaginary part of the coordinate vanishes on the ray
    set L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (P.axis i * μ)⁻¹ with hL
    have hLy (y : ℂ) : L (y - P.center i) = P.coord i y / μ := by
      have := P.axis_ne_zero i
      simp only [hL, ContinuousLinearMap.mul_apply', coord]
      field_simp
    have hF : (range (markedPoint (ks i)) \ {μ}).Finite := (finite_range _).sdiff
    set U : Set ℂ := {y | ‖P.coord i y‖ < 3 ∧ 0 < (P.coord i y / μ).re ∧
      shrink (P.coord i y) ∉ range (markedPoint (ks i)) \ {μ}} with hU
    have hR (y : ℂ) : ‖y - P.center i‖ ∈ Ici (2 * ‖P.axis i‖) ↔ 2 ≤ ‖P.coord i y‖ := by
      rw [P.norm_sub_center, mem_Ici, mul_comm, mul_le_mul_iff_right₀
        (norm_pos_iff.2 (P.axis_ne_zero i))]
    have hstr {y : ℂ} (hy : y ∈ U) : y ∈ P.strands ↔
        ‖y - P.center i‖ ∈ Ici (2 * ‖P.axis i‖) ∧ (L (y - P.center i)).im = 0 := by
      have key := P.hole_mem_strands_iff i hy.1.le
      rw [hole_coord] at key
      rw [key, hR, hLy]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h3 := two_le_norm_of_mem_spokes h
        have h4 : shrink (P.coord i y) = μ := by
          by_contra h4
          exact hy.2.2 ⟨(mem_spokes_iff h3).1 h, h4⟩
        have h5 : (‖P.coord i y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
        have h6 : P.coord i y / μ = ‖P.coord i y‖ := by
          rw [div_eq_iff hμ0, ← h4, shrink_of_ge h3, Complex.real_smul, Complex.ofReal_inv,
            mul_inv_cancel_left₀ h5]
        exact ⟨h3, by rw [h6, Complex.ofReal_im]⟩
      · have h3 : P.coord i y / μ = (P.coord i y / μ).re := Complex.ext rfl h.2
        have h4 : ‖P.coord i y‖ = (P.coord i y / μ).re := by
          have h5 := congrArg norm h3
          rwa [norm_div, hμ, norm_markedPoint, div_one, Complex.norm_real,
            Real.norm_of_nonneg hy.2.1.le] at h5
        exact ⟨j, ‖P.coord i y‖, h.1, by rw [h4, ← h3, div_mul_cancel₀ _ hμ0]⟩
    have hfield {y : ℂ} (hy : y ∈ U) : y ∈ P.field ↔
        ‖y - P.center i‖ ∈ Ici (2 * ‖P.axis i‖) ∧ (L (y - P.center i)).im ≠ 0 := by
      rw [P.mem_field_iff_of_coord hy.1.le, hstr hy, hR]
      tauto
    have hUo : IsOpen U := by
      have hc : Continuous (P.coord i) := (P.contDiff_coord i).continuous
      exact (isOpen_lt hc.norm continuous_const).inter
        ((isOpen_lt continuous_const (Complex.continuous_re.comp (hc.div_const μ))).inter
          (hF.isClosed.isOpen_compl.preimage (contDiff_shrink.continuous.comp hc)))
    have hzU : z ∈ U := by
      refine ⟨by linarith, ?_, fun h => h.2 ?_⟩
      · rw [hz2, mul_div_cancel_right₀ _ hμ0]
        norm_num
      · rw [mem_singleton_iff, shrink_of_ge hn2.ge, hn2, hz2, Complex.real_smul]
        push_cast
        ring
    have hd : fderiv ℝ (fun y => (L (y - P.center i)).im) z ((z - P.center i) * Complex.I) ≠ 0 := by
      have h3 : HasFDerivAt (fun y => (L (y - P.center i)).im) (Complex.imCLM.comp L) z :=
        Complex.imCLM.hasFDerivAt.comp z (L.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const _))
      have h4 : L ((z - P.center i) * Complex.I) = L (z - P.center i) * Complex.I := by
        simp only [hL, ContinuousLinearMap.mul_apply', mul_assoc]
      rw [h3.fderiv, ContinuousLinearMap.comp_apply, h4, hLy, hz2, mul_div_cancel_right₀ _ hμ0]
      simp
    obtain ⟨V₁, V₂, hV, hV'⟩ := RefinedNotions.exists_areSides hUo hzU hzs ordConnected_Ici
      (Complex.imCLM.contDiff.comp (L.contDiff.comp (contDiff_id.sub contDiff_const))) hd
      (fun y hy => hstr hy) fun y hy => hfield hy
    refine ⟨V₂, V₁, hV.symm, hV'.mono fun ε hε => ?_⟩
    have h3 (t : ℂ) : P.center i + (z - P.center i) * Complex.exp (t * Complex.I) =
        P.hole i (2 * μ * Complex.exp (t * Complex.I)) := by
      rw [hz, point, Sum.elim_inr, hole, hole, add_sub_cancel_left, mul_assoc]
    rw [h3, h3] at hε
    exact ⟨hε.2, by simpa [nextTo] using hε.1⟩

/-- **A strand has two sides** in the disc without the holes. -/
theorem exists_areSides {z : ℂ} (hz : z ∈ P.strands) :
    ∃ V₁ V₂, AreSides P.strands P.field z V₁ V₂ := by
  by_cases hzx : ∃ x, P.point x = z
  · obtain ⟨x, rfl⟩ := hzx
    obtain ⟨V₁, V₂, hV, -⟩ := P.exists_areSides_point x
    exact ⟨V₁, V₂, hV⟩
  · have hzi (i) : 2 < ‖P.coord i z‖ := by
      by_contra! hi
      have h1 : P.coord i z ∈ spokes (ks i) := by
        rwa [← P.hole_mem_strands_iff i (by linarith), hole_coord]
      obtain ⟨j, r, hr, hj⟩ := h1
      refine hzx ⟨Sum.inr ⟨i, j⟩, ?_⟩
      have h2 : r = 2 := by
        rw [hj, norm_mul, norm_markedPoint, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)] at hi
        linarith
      rw [← P.hole_coord i z, hj, h2]
      push_cast
      rfl
    obtain ⟨U, g, hU, hzU, hg, ⟨v, -, hvd⟩, hstr, hfield⟩ := P.exists_equation hz hzi
    have hz1 : ‖z‖ < 1 := by
      refine ((hstr z hzU).1 hz).1.lt_of_ne fun h1 => hzx ?_
      obtain ⟨j, hj⟩ : z ∈ range p := P.strands_inter_sphere ▸ ⟨hz, mem_sphere_zero_iff_norm.2 h1⟩
      exact ⟨Sum.inl j, hj⟩
    obtain ⟨V₁, V₂, hV, -⟩ := RefinedNotions.exists_areSides (q := z + v * Complex.I) (R := univ)
      (hU.inter isOpen_ball) ⟨hzU, mem_ball_zero_iff.2 hz1⟩ hz ordConnected_univ hg (by
        have h2 : (z - (z + v * Complex.I)) * Complex.I = v := by
          linear_combination -v * Complex.I_sq
        rwa [h2]) (fun y hy => by
        rw [hstr y hy.1]
        simp [(mem_ball_zero_iff.1 hy.2).le]) fun y hy => by
        rw [hfield y hy.1]
        simp [(mem_ball_zero_iff.1 hy.2).le]
    exact ⟨V₁, V₂, hV⟩

end ArcPicture

end RefinedNotions
