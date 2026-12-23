import Canon.CobordismGeneral.Generation.Proofs.Forms.Birth
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarScaleFactor
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarScaleProper

/-!
# Small scales confine the scaled points

At scale zero the scaled last time is a form which on the directions without times is definite.
So at small scales it leaves any window on a large sphere in these directions, over bounded rows,
and by its convexity there it stays outside beyond the sphere: the scaled points over a compact
set of rows and values are bounded.

## Main results

* `CobordismGeneral.Generation.IsAxisPatch.exists_confined`: the bound.
-/

open Set Filter Function Canon.Bordism CobordismLow CobordismLow.Sites
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

/-- A function convex along a ray which takes at least `K` at a point of it, and at most `K` at its
origin, takes at least `K` beyond the point. -/
theorem le_of_convex_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {b d : E} (hd : ∀ y, 0 ≤ fderiv ℝ (fderiv ℝ f) y d d) {K T t : ℝ}
    (hT : 0 < T) (h₀ : f b ≤ K) (h₁ : K ≤ f (b + T • d)) (ht : T ≤ t) :
    K ≤ f (b + t • d) := by
  have htan : ∀ r : ℝ, f (b + T • d) + (r - T) * fderiv ℝ f (b + T • d) d ≤ f (b + r • d) := by
    intro r
    have h := le_add_of_fderiv2_le convex_univ isOpen_univ hf.neg.contDiffOn (x := b + T • d)
      (y := b + r • d) trivial trivial (C := 0) fun u _ ↦ by
        have e₁ : fderiv ℝ (fun x ↦ -f x) = fun x ↦ -fderiv ℝ f x :=
          funext fun x ↦ fderiv_fun_neg
        change fderiv ℝ (fderiv ℝ fun x ↦ -f x) _ _ _ ≤ 0
        rw [e₁, fderiv_fun_neg, neg_apply, neg_apply, neg_nonpos,
          show b + r • d - (b + T • d) = (r - T) • d by module, map_smul, map_smul, smul_apply,
          smul_eq_mul, smul_eq_mul, ← mul_assoc]
        exact mul_nonneg (mul_self_nonneg _) (hd _)
    change -f (b + r • d) ≤ -f (b + T • d) + fderiv ℝ (fun x ↦ -f x) _ _ + 0 / 2 at h
    rw [fderiv_fun_neg, neg_apply, show b + r • d - (b + T • d) = (r - T) • d by module,
      map_smul, smul_eq_mul] at h
    linarith
  have h0 := htan 0
  rw [zero_smul, add_zero] at h0
  have hs : 0 ≤ fderiv ℝ f (b + T • d) d := by nlinarith
  nlinarith [htan t, mul_nonneg (sub_nonneg.2 ht) hs]

variable {j : ℕ}

/-- Off the rows the timed part of a vector is bounded by its rows. -/
theorem abs_le_norm_rowPart (p : Fin (j + 2)) (u : Coord (j + 2)) {i : Fin (j + 2)}
    (hi : IsTimedCoord (n := j + 1) p i) (hne : i ≠ p) : |u i| ≤ ‖rowPart p u‖ := by
  have h₁ : (i : ℕ) < p := lt_of_le_of_ne hi.1 fun e ↦ hne (Fin.ext e)
  have h₂ := hi.2
  have h := norm_le_pi_norm (rowPart p u) (⟨i + j - p, by omega⟩ : Fin (j + 2))
  rw [rowPart_apply p (show (i : ℕ) + j - p < j by omega)
    (show j ≤ (i : ℕ) + j - p + p by omega), Real.norm_eq_abs] at h
  exact (congrArg (fun i ↦ |u i|) (Fin.ext (show (i : ℕ) = i + j - p + p - j by omega))).trans_le h

variable {P : Type} [TopologicalSpace P] [CompactSpace P] {k : Fin (j + 2) → ℕ}

/-- The first times over the span before the last form a compact set. -/
theorem isCompact_axisSpan {D : MovingGrid P k} : IsCompact {z : ℝ × P |
    z.1 ∈
      Icc (D.lo (Fin.last j).castSucc 0 z.2) (D.hi (Fin.last j).castSucc (Fin.last _) z.2)} := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_univ |>.image
    ((continuous_spanPoint (D := D)).prodMk continuous_snd)).of_isClosed_subset
    ((isClosed_le (by fun_prop) continuous_fst).inter (isClosed_le continuous_fst (by fun_prop)))
    fun z hz ↦ ?_
  obtain ⟨t, ht, e⟩ := exists_spanPoint_eq hz
  exact ⟨(t, z.2), ⟨ht, trivial⟩, Prod.ext e rfl⟩

namespace IsAxisPatch

variable {p : Fin (j + 2)} {B D : MovingGrid P k} {dom : Set (Coord (j + 2) × P)}
  {T : Coord (j + 2) × P → Coord (j + 2)} {F : Coord (j + 2) × P → ℝ}
  (h : IsAxisPatch p B dom T F) (hD : IsAxisSqueeze p B D dom F)
include h

omit [CompactSpace P] in
/-- The rescaled functions with the sign which makes them positive and convex on the directions
without times. -/
theorem exists_sign : ∃ σ : ℝ, |σ| = 1 ∧
    (∀ (u : Coord (j + 2)) (s : P) (l : ℝ), axisCross p u ≠ 0 →
      (∀ i, IsTimedCoord (n := j + 1) p i → axisCross p u i = 0) →
        0 < σ * axisZoom p F (u, s, l)) ∧
    ∀ (X : ℝ) (s : P) (l : ℝ) (y d : Coord (j + 2)),
      (∀ i, IsTimedCoord (n := j + 1) p i → d i = 0) →
        0 ≤ fderiv ℝ (fderiv ℝ fun e ↦
          σ * CobordismLow.DimensionTwo.zoom (axisSlice p F) (e, (X, s), l)) y d d := by
  have hside : ∀ d : Coord (j + 2), (∀ i, IsTimedCoord (n := j + 1) p i → d i = 0) →
      rowPart p d = 0 := fun d hd ↦ funext fun r ↦ by
    by_cases hr : (r : ℕ) < j ∧ j ≤ (r : ℕ) + p
    · rw [rowPart_apply p hr.1 hr.2]
      refine hd _ ⟨?_, ?_⟩
      · change (r : ℕ) + p - j ≤ p
        omega
      · change (p : ℕ) + 1 ≤ j + 1 + (r + p - j)
        omega
    · exact rowPart_of_not p hr d
  have hdd : ∀ (σ : ℝ) (X : ℝ) (s : P) (l : ℝ) (y d : Coord (j + 2)),
      fderiv ℝ (fderiv ℝ fun e ↦
        σ * CobordismLow.DimensionTwo.zoom (axisSlice p F) (e, (X, s), l)) y d d =
      σ * fibreDeriv (fibreDeriv F) (Pi.single p X + axisCross p (l • y), s) (axisCross p d)
        (axisCross p d) := by
    intro σ X s l y d
    have hf := contDiff_zoom_axisSlice p h.smooth_func X s l
    have e₁ : fderiv ℝ (fun e ↦ σ * CobordismLow.DimensionTwo.zoom (axisSlice p F) (e, (X, s), l))
        = fun x ↦ σ • fderiv ℝ
          (fun e ↦ CobordismLow.DimensionTwo.zoom (axisSlice p F) (e, (X, s), l)) x :=
      funext fun x ↦ fderiv_const_mul ((hf.differentiable two_ne_zero) x) σ
    rw [e₁,
      fderiv_fun_const_smul (((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) y),
      smul_apply, smul_apply, smul_eq_mul,
      fderiv_fderiv_zoom_axisSlice p h.smooth_func h.isAxisFunction]
  rcases Nat.lt_or_ge j (p : ℕ) with hp | hp
  · refine ⟨-1, by simp, fun u s l hne _ ↦ ?_, fun X s l y d _ ↦ ?_⟩
    · have := axisZoom_neg p h.smooth_func h.isAxisFunction (u := u) (s := s) (c := l)
        (fun i hi ↦ by have := Fin.lt_def.1 hi; omega) hne
      linarith
    · rw [hdd, neg_one_mul, neg_nonneg]
      rcases eq_or_ne (axisCross p d) 0 with e | e
      · simp [e]
      · refine ((h.isAxisFunction s).neg _ _ e fun i hi ↦ ?_).le
        rcases hi.eq_or_lt with rfl | hi
        · simp
        · have := Fin.lt_def.1 hi
          omega
  · have hafter : ∀ d : Coord (j + 2), rowPart p d = 0 → ∀ i, i < p → d i = 0 := fun d hd ↦ by
      rcases before_or_after_of_rowPart_eq_zero p hd with hb | hb
      · exact hb
      intro i hi
      have hi' := Fin.lt_def.1 hi
      have e := congrFun hd (⟨i + j - p, by omega⟩ : Fin (j + 2))
      rw [rowPart_apply p (show (i : ℕ) + j - p < j by omega)
        (show j ≤ (i : ℕ) + j - p + p by omega), Pi.zero_apply] at e
      exact (congrArg d (Fin.ext (show (i : ℕ) + j - p + p - j = i by omega))).symm.trans e
    refine ⟨1, by simp, fun u s l hne hu ↦ ?_, fun X s l y d hd ↦ ?_⟩
    · have hc := hafter _ (hside _ hu)
      rw [one_mul]
      refine axisZoom_pos p h.smooth_func h.isAxisFunction (fun i hi ↦ ?_) hne
      have := hc i hi
      simpa [axisCross_apply, hi.ne] using this
    · rw [hdd, one_mul]
      rcases eq_or_ne (axisCross p d) 0 with e | e
      · simp [e]
      · refine ((h.isAxisFunction s).pos _ _ e fun i hi ↦ ?_).le
        rcases hi.eq_or_lt with rfl | hi
        · simp
        · simp [axisCross_apply, hafter d (hside d hd) i hi]

include hD

/-- The data of points with times of rows and scaled last time in the closed window are bounded. -/
theorem exists_bound_data : ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : Coord (j + 2)) (s : P) (l c : ℝ), 1 ≤ c →
    u p ∈ Icc (D.lo (Fin.last j).castSucc 0 s) (D.hi (Fin.last j).castSucc (Fin.last _) s) →
    (∀ r : Fin (j + 2), (r : ℕ) < j → j ≤ (r : ℕ) + p →
      rowPart p u r + T (Pi.single p (u p), s) r ∈ Icc (D.lo r 0 s) (D.hi r (Fin.last _) s)) →
    F (Pi.single p (u p), s) + c * axisZoom p F (u, s, l) ∈
      Icc (D.lo (Fin.last (j + 1)) 0 s) (D.hi (Fin.last (j + 1)) (Fin.last _) s) →
    |u p| ≤ M ∧ ‖rowPart p u‖ ≤ M ∧ |axisZoom p F (u, s, l)| ≤ M := by
  set G := {z : ℝ × P | z.1 ∈ Icc (D.lo (Fin.last j).castSucc 0 z.2)
    (D.hi (Fin.last j).castSucc (Fin.last _) z.2)}
  have hG : IsCompact G := isCompact_axisSpan
  have hax : Continuous fun z : ℝ × P ↦ ((Pi.single p z.1 : Coord (j + 2)), z.2) :=
    ((continuous_single (A := fun _ : Fin (j + 2) ↦ ℝ) p).comp continuous_fst).prodMk
      continuous_snd
  have hTc : ContinuousOn (fun z : ℝ × P ↦ T (Pi.single p z.1, z.2)) G :=
    h.smooth.continuousOn.comp hax.continuousOn fun z hz ↦ hD.axis_mem _ _ hz
  have hFc : Continuous fun z : ℝ × P ↦ F (Pi.single p z.1, z.2) :=
    (continuousOn_univ.1 h.smooth_func.continuousOn).comp hax
  obtain ⟨M₁, hM₁⟩ := hG.exists_bound_of_continuousOn (f := fun z : ℝ × P ↦ z.1) continuousOn_fst
  obtain ⟨M₂, hM₂⟩ := hG.exists_bound_of_continuousOn
    (f := fun z : ℝ × P ↦ fun r ↦ D.lo r 0 z.2 - T (Pi.single p z.1, z.2) r)
    (continuousOn_pi.2 fun r ↦ ((D.lo r 0).continuous.comp continuous_snd).continuousOn.sub
      (continuousOn_pi.1 hTc r))
  obtain ⟨M₃, hM₃⟩ := hG.exists_bound_of_continuousOn
    (f := fun z : ℝ × P ↦ fun r ↦ D.hi r (Fin.last _) z.2 - T (Pi.single p z.1, z.2) r)
    (continuousOn_pi.2 fun r ↦ ((D.hi r _).continuous.comp continuous_snd).continuousOn.sub
      (continuousOn_pi.1 hTc r))
  obtain ⟨M₄, hM₄⟩ := hG.exists_bound_of_continuousOn
    (f := fun z : ℝ × P ↦ D.lo (Fin.last (j + 1)) 0 z.2 - F (Pi.single p z.1, z.2))
    (((D.lo _ 0).continuous.comp continuous_snd).sub hFc).continuousOn
  obtain ⟨M₅, hM₅⟩ := hG.exists_bound_of_continuousOn
    (f := fun z : ℝ × P ↦ D.hi (Fin.last (j + 1)) (Fin.last _) z.2 - F (Pi.single p z.1, z.2))
    (((D.hi _ _).continuous.comp continuous_snd).sub hFc).continuousOn
  refine ⟨|M₁| + |M₂| + |M₃| + |M₄| + |M₅|, by positivity, fun u s l c hc hX hrows hlast ↦ ?_⟩
  have := abs_nonneg M₁
  have := abs_nonneg M₂
  have := abs_nonneg M₃
  have := abs_nonneg M₄
  have := abs_nonneg M₅
  refine ⟨?_, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun r ↦ ?_, ?_⟩
  · have e := (hM₁ (u p, s) hX).trans (le_abs_self M₁)
    rw [Real.norm_eq_abs] at e
    linarith
  · by_cases hr : (r : ℕ) < j ∧ j ≤ (r : ℕ) + p
    · have h₁ := hrows r hr.1 hr.2
      have e₁ := ((norm_le_pi_norm _ r).trans (hM₂ (u p, s) hX)).trans (le_abs_self M₂)
      have e₂ := ((norm_le_pi_norm _ r).trans (hM₃ (u p, s) hX)).trans (le_abs_self M₃)
      rw [Real.norm_eq_abs] at e₁ e₂ ⊢
      rw [abs_le] at e₁ e₂ ⊢
      simp only at e₁ e₂
      constructor <;> linarith [h₁.1, h₁.2]
    · rw [rowPart_of_not p hr, norm_zero]
      positivity
  · have e₁ := (hM₄ (u p, s) hX).trans (le_abs_self M₄)
    have e₂ := (hM₅ (u p, s) hX).trans (le_abs_self M₅)
    rw [Real.norm_eq_abs, abs_le] at e₁ e₂
    simp only at e₁ e₂
    have hc' : |c * axisZoom p F (u, s, l)| ≤ |M₁| + |M₂| + |M₃| + |M₄| + |M₅| :=
      abs_le.2 ⟨by linarith [hlast.1], by linarith [hlast.2]⟩
    refine le_trans ?_ hc'
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (hc.trans (le_abs_self c))

omit hD in
/-- Near the unit vectors without times the signed rescaled functions stay above a positive
bound. -/
theorem exists_form_bound {σ : ℝ}
    (hpos : ∀ (u : Coord (j + 2)) (s : P) (l : ℝ), axisCross p u ≠ 0 →
      (∀ i, IsTimedCoord (n := j + 1) p i → axisCross p u i = 0) →
        0 < σ * axisZoom p F (u, s, l)) :
    ∃ μ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (b d : Coord (j + 2)) (l X : ℝ) (s : P), ‖b‖ < δ → |l| < δ →
      (∀ i, IsTimedCoord (n := j + 1) p i → d i = 0) → ‖d‖ = 1 →
      X ∈ Icc (D.lo (Fin.last j).castSucc 0 s) (D.hi (Fin.last j).castSucc (Fin.last _) s) →
      μ < σ * axisZoom p F (Pi.single p X + (b + d), s, l) := by
  set G := {z : ℝ × P | z.1 ∈ Icc (D.lo (Fin.last j).castSucc 0 z.2)
    (D.hi (Fin.last j).castSucc (Fin.last _) z.2)}
  set W := ({w : Coord (j + 2) | ∀ i, IsTimedCoord (n := j + 1) p i → w i = 0} ∩
    Metric.sphere 0 1) ×ˢ G
  have hW : IsCompact W := ((isCompact_sphere _ _).inter_left (by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply i) continuous_const)).prod isCompact_axisSpan
  have htp : IsTimedCoord (n := j + 1) p p :=
    ⟨le_rfl, show (p : ℕ) + 1 ≤ j + 1 + p by omega⟩
  have hs : Continuous fun z : (Coord (j + 2) × ℝ) × Coord (j + 2) × ℝ × P ↦
      (Pi.single p z.2.2.1 : Coord (j + 2)) :=
    (continuous_single (A := fun _ : Fin (j + 2) ↦ ℝ) p).comp
      (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hsum : Continuous fun z : (Coord (j + 2) × ℝ) × Coord (j + 2) × ℝ × P ↦
      (Pi.single p z.2.2.1 : Coord (j + 2)) + (z.1.1 + z.2.1) :=
    Continuous.add hs ((continuous_fst.comp continuous_fst).add
      (continuous_fst.comp continuous_snd))
  have hZ : Continuous (axisZoom p F) :=
    continuousOn_univ.1 (isSmoothAlongFibres_axisZoom p h.smooth_func).continuousOn
  have hsnd : Continuous fun z : (Coord (j + 2) × ℝ) × Coord (j + 2) × ℝ × P ↦
      (z.2.2.2, z.1.2) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst)
  have hZc : Continuous fun z : (Coord (j + 2) × ℝ) × Coord (j + 2) × ℝ × P ↦
      axisZoom p F (Pi.single p z.2.2.1 + (z.1.1 + z.2.1), z.2.2.2, z.1.2) :=
    hZ.comp (hsum.prodMk hsnd)
  obtain ⟨g, hg⟩ : ∃ g : (Coord (j + 2) × ℝ) × Coord (j + 2) × ℝ × P → ℝ, g = fun z ↦
      σ * axisZoom p F (Pi.single p z.2.2.1 + (z.1.1 + z.2.1), z.2.2.2, z.1.2) := ⟨_, rfl⟩
  have hcont : Continuous g := hg ▸ continuous_const.mul hZc
  have hgpos : ∀ z ∈ W, 0 < g ((0, 0), z) := fun z ⟨⟨hw, hw₁⟩, _⟩ ↦ by
    rw [hg]
    dsimp only
    rw [zero_add]
    refine hpos _ _ _ ?_ fun i hi ↦ ?_
    · rw [map_add, axisCross_single, zero_add, axisCross_eq_self p (hw p htp)]
      exact ne_zero_of_mem_unit_sphere ⟨z.1, hw₁⟩
    · rw [map_add, axisCross_single, zero_add, axisCross_eq_self p (hw p htp)]
      exact hw i hi
  have hin : Continuous fun z : Coord (j + 2) × ℝ × P ↦
      (((0 : Coord (j + 2)), (0 : ℝ)), z) := continuous_const.prodMk continuous_id
  obtain ⟨μ, hμ, hμW⟩ := hW.exists_forall_le' (hcont.comp hin).continuousOn hgpos
  obtain ⟨δ, hδ, hδW⟩ := Metric.eventually_nhds_iff.1
    (hW.eventually_forall_of_forall_eventually (x₀ := ((0 : Coord (j + 2)), (0 : ℝ)))
      (P := fun y z ↦ μ / 2 < g (y, z))
      fun z hz ↦ continuousAt_const.eventually_lt (hcont.continuousAt (x := ((0, 0), z)))
        ((half_lt_self hμ).trans_le (hμW z hz)))
  refine ⟨μ / 2, half_pos hμ, δ, hδ, fun b d l X s hb hl hd hd₁ hX ↦ ?_⟩
  have h' := hδW (y := (b, l)) (by
    rw [dist_eq_norm, Prod.norm_def]
    simpa [max_lt_iff, hb] using hl) (d, (X, s)) ⟨⟨hd, by simpa using hd₁⟩, hX⟩
  rw [hg] at h'
  exact h'

omit hD in
/-- The values over bounded rows are bounded. -/
theorem exists_bound_rows (M σ : ℝ) : ∃ K : ℝ, ∀ (b : Coord (j + 2)) (s : P) (l : ℝ),
    ‖axisCross p b‖ ≤ M →
    b p ∈ Icc (D.lo (Fin.last j).castSucc 0 s) (D.hi (Fin.last j).castSucc (Fin.last _) s) →
    l ∈ Icc (0 : ℝ) 1 → σ * axisZoom p F (b, s, l) ≤ K := by
  have hV := (isCompact_closedBall (0 : Coord (j + 2)) M).prod
    ((isCompact_axisSpan (D := D)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
  have hs : Continuous fun z : Coord (j + 2) × (ℝ × P) × ℝ ↦
      (Pi.single p z.2.1.1 : Coord (j + 2)) :=
    (continuous_single (A := fun _ : Fin (j + 2) ↦ ℝ) p).comp
      (continuous_fst.comp (continuous_fst.comp continuous_snd))
  have hsum : Continuous fun z : Coord (j + 2) × (ℝ × P) × ℝ ↦
      ((Pi.single p z.2.1.1 : Coord (j + 2)) + z.1, z.2.1.2, z.2.2) :=
    (Continuous.add hs continuous_fst).prodMk
      (((continuous_snd.comp (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  have hZ : Continuous (axisZoom p F) :=
    continuousOn_univ.1 (isSmoothAlongFibres_axisZoom p h.smooth_func).continuousOn
  have hZc : Continuous fun z : Coord (j + 2) × (ℝ × P) × ℝ ↦
      σ * axisZoom p F (Pi.single p z.2.1.1 + z.1, z.2.1.2, z.2.2) :=
    continuous_const.mul (hZ.comp hsum)
  obtain ⟨K, hK⟩ := hV.exists_bound_of_continuousOn hZc.continuousOn
  refine ⟨K, fun b s l hb hX hl ↦ ?_⟩
  have h' := hK (axisCross p b, (b p, s), l) ⟨mem_closedBall_zero_iff.2 hb, hX, hl⟩
  dsimp only at h'
  rw [single_add_axisCross, Real.norm_eq_abs] at h'
  exact (le_abs_self _).trans h'

/-- **Confinement**: at small scales, points with times of rows in the closed spans and the last
scaled time in the closed window are bounded. -/
theorem exists_confined : ∃ ε > (0 : ℝ), ∃ R : ℝ, ∀ (u : Coord (j + 2)) (s : P) (l c : ℝ),
    l ∈ Icc 0 ε → 1 ≤ c →
    u p ∈ Icc (D.lo (Fin.last j).castSucc 0 s) (D.hi (Fin.last j).castSucc (Fin.last _) s) →
    (∀ r : Fin (j + 2), (r : ℕ) < j → j ≤ (r : ℕ) + p →
      rowPart p u r + T (Pi.single p (u p), s) r ∈ Icc (D.lo r 0 s) (D.hi r (Fin.last _) s)) →
    F (Pi.single p (u p), s) + c * axisZoom p F (u, s, l) ∈
      Icc (D.lo (Fin.last (j + 1)) 0 s) (D.hi (Fin.last (j + 1)) (Fin.last _) s) →
    ‖u‖ ≤ R := by
  classical
  obtain ⟨σ, hσ, hpos, hconv⟩ := h.exists_sign
  obtain ⟨M, hM₀, hM⟩ := h.exists_bound_data hD
  obtain ⟨μ, hμ, δ, hδ, hδW⟩ := h.exists_form_bound (D := D) hpos
  obtain ⟨K₀, hK₀⟩ := h.exists_bound_rows (D := D) M σ
  set K := max (M + 1) K₀
  have htp : IsTimedCoord (n := j + 1) p p :=
    ⟨le_rfl, show (p : ℕ) + 1 ≤ j + 1 + p by omega⟩
  set T₀ := max 1 (max (2 * (M + 1) / δ) (K / μ))
  have hT₀ : 1 ≤ T₀ := le_max_left _ _
  have hT₀δ : M + 1 ≤ δ / 2 * T₀ := by
    have : 2 * (M + 1) / δ ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hδ] at this
    linarith
  have hT₀μ : K ≤ T₀ ^ 2 * μ := by
    have : K / μ ≤ T₀ := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hμ] at this
    nlinarith [mul_le_mul_of_nonneg_right hT₀ (mul_nonneg (zero_le_one.trans hT₀) hμ.le)]
  refine ⟨min 1 (δ / 2 / T₀), lt_min one_pos (by positivity), 2 * M + T₀,
    fun u s l c hl hc hX hrows hlast ↦ ?_⟩
  obtain ⟨hbX, hrow, hz'⟩ := hM u s l c hc hX hrows hlast
  have hz : σ * axisZoom p F (u, s, l) ≤ M := by
    refine (le_abs_self _).trans ?_
    rwa [abs_mul, hσ, one_mul]
  set f : Coord (j + 2) := fun i ↦ if IsTimedCoord (n := j + 1) p i then 0 else u i with hf
  set b := u - f
  have hfp : f p = 0 := if_pos htp
  have hbp : b p = u p := by simp [b, hfp]
  have hbr : ‖axisCross p b‖ ≤ M := (pi_norm_le_iff_of_nonneg hM₀).2 fun i ↦ by
    rcases eq_or_ne i p with rfl | hne
    · simpa using hM₀
    rw [axisCross_apply, if_neg hne, Real.norm_eq_abs]
    by_cases hi : IsTimedCoord (n := j + 1) p i
    · simpa [b, f, hi] using (abs_le_norm_rowPart p u hi hne).trans hrow
    · simpa [b, f, hi] using hM₀
  have hbn : ‖b‖ ≤ 2 * M := by
    rw [← single_add_axisCross p b, two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ hbr)
    rw [Pi.norm_single, Real.norm_eq_abs, hbp]
    exact hbX
  have hubound : ‖u‖ ≤ 2 * M + ‖f‖ := by
    calc ‖u‖ = ‖b + f‖ := by rw [sub_add_cancel]
      _ ≤ 2 * M + ‖f‖ := (norm_add_le _ _).trans (add_le_add_left hbn _)
  refine hubound.trans (add_le_add_right ?_ _)
  by_contra hlt
  rw [not_le] at hlt
  set d := ‖f‖⁻¹ • f
  have hfn : 0 < ‖f‖ := (zero_lt_one.trans_le hT₀).trans hlt
  have hd₁ : ‖d‖ = 1 := by simp [d, norm_smul, hfn.ne']
  have hdt : ∀ i, IsTimedCoord (n := j + 1) p i → d i = 0 := fun i hi ↦ by simp [d, f, hi]
  have hcd : axisCross p d = d := axisCross_eq_self p (hdt p htp)
  set g := fun e ↦ σ * CobordismLow.DimensionTwo.zoom (axisSlice p F) (e, (u p, s), l)
  have hg : ∀ v : Coord (j + 2), v p = u p → g v = σ * axisZoom p F (v, s, l) := fun v hv ↦ by
    simp [g, axisZoom, hv]
  have hl₁ : l ∈ Icc (0 : ℝ) 1 := ⟨hl.1, hl.2.trans (min_le_left _ _)⟩
  have h₀ : g b ≤ K := by
    rw [hg b hbp]
    exact (hK₀ b s l hbr (hbp.symm ▸ hX) hl₁).trans (le_max_right _ _)
  have h₁ : K ≤ g (b + T₀ • d) := by
    rw [hg _ (by simp [hbp, hdt p htp])]
    have e : b + T₀ • d = axisScale p T₀ (Pi.single p (u p) + (T₀⁻¹ • axisCross p b + d)) := by
      have e₂ : ((Pi.single p (u p) : Coord (j + 2)) + (T₀⁻¹ • axisCross p b + d)) p = u p := by
        simp [hdt p htp]
      rw [axisScale_apply, e₂, map_add, axisCross_single, zero_add, map_add, map_smul, hcd,
        axisCross_eq_self p (axisCross_self p b), smul_add, smul_inv_smul₀ (by positivity),
        ← add_assoc, ← hbp, single_add_axisCross]
    have hy := hδW (T₀⁻¹ • axisCross p b) d (l * T₀) (u p) s ?_ ?_ hdt hd₁ hX
    · rw [e, axisZoom_axisScale p h.smooth_func, mul_left_comm]
      exact hT₀μ.trans (mul_le_mul_of_nonneg_left hy.le (sq_nonneg T₀))
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg (zero_le_one.trans hT₀)]
      refine ((inv_mul_le_iff₀ (by positivity)).2 ?_).trans_lt (half_lt_self hδ)
      linarith
    · rw [abs_of_nonneg (mul_nonneg hl.1 (by positivity))]
      have := mul_le_mul_of_nonneg_right (hl.2.trans (min_le_right _ _)) (zero_le_one.trans hT₀)
      rw [div_mul_cancel₀ _ (by positivity)] at this
      linarith
  have hbig := le_of_convex_ray (f := g)
    (contDiff_const.mul (contDiff_zoom_axisSlice p h.smooth_func (u p) s l))
    (fun y ↦ hconv (u p) s l y d hdt) (zero_lt_one.trans_le hT₀) h₀ h₁ hlt.le
  have hu : b + ‖f‖ • d = u := by simp [d, b, smul_inv_smul₀ hfn.ne']
  rw [hu, hg u rfl] at hbig
  linarith [le_max_left (M + 1) K₀]

end IsAxisPatch

end CobordismGeneral.Generation
