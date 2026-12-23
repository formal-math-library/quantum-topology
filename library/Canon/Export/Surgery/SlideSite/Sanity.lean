/-
Tests of handleslide sites and slid systems.
-/
import Canon.Export.Surgery.SlideSite
import Canon.Lemmas.Export.Surgery.AnnulusSite
import Canon.Lemmas.Export.Surgery.LensPants
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Manifold3.HeegaardMove
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Tests for `Export.IsSlideSite` and `Export.IsSlidSystem`

The example: in the plane the circle of radius `1` slides over the concentric circle of radius
`e⁻³`, the map being polar coordinates of period one; small circles lie in the gap beside the
bridge.

* the example is a site, also with a line across both circles at half the period, or with a circle
  of the other family across the bridge; it is none with reversed orientation, a marked point on
  the bridge, too wide or empty bridge, the wrong circles, a circle crossing it along, a line
  through the bridge's end, a point on the bridge that is no line across it, a map that is only
  once differentiable, is two to one or is not periodic;
* the loop is closed and lies in the domain; its image has no double points and runs along parallels
  of the two circles;
* a slid circle meets no marked point and no circle of the family, not even the one it replaces;
  it bounds a pair of pants with the two circles, so the slide is one of Heegaard diagrams;
* the model slid system is one; the system before the slide is none, nor is one with another circle
  or the other family changed, or one at a map that is no site.
-/

namespace Export.SlideSiteTests

open Set Filter Topology Manifold3
open scoped Manifold ContDiff Real
open Export.PlaneModel

/-- The points of the slit at half the period are outside the domain. -/
theorem notMem_slideDomain {r : ℝ} (hr : r ≤ 1 / 4) {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1 / 25)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ slideDomain r) :
    annulusSite q ∉ range (slitCircle ρ) := fun h => by
  obtain ⟨h1, h2, h3⟩ := of_annulusSite_mem_slit hρ h
  rcases hq with hq | hq | ⟨n, hn⟩
  · linarith
  · linarith
  · linarith [h3 n]

/-- A line of the two half planes with abscissa `a`, each of whose points is a constant curve. -/
noncomputable def crossingLine (a : ℝ) (y : {y : ℝ // y < 1 ∨ 2 < y}) (_ : Circle) :
    EuclideanSpace ℝ (Fin 2) :=
  annulusSite !₂[a, y.1]

/-- Positive example: polar coordinates of period one are a site for sliding the circle of radius
`1` over that of radius `e⁻³`, avoiding the origin. -/
theorem isSlideSite_annulus :
    IsSlideSite (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => slitCircle (1 / 50)) rings
      {(0 : EuclideanSpace ℝ (Fin 2))} 0 1 (1 / 8) annulusSite where
  ne := by decide
  width_pos := by norm_num
  width_le := le_rfl
  contMDiffAt _ _ := contDiff_annulusSite.contMDiff.contMDiffAt
  periodic := annulusSite_periodic
  injective_mod _ _ _ _ h := annulusSite_injective_mod h
  preservesAt q _ := annulusSite_preservesAt q
  disjoint := disjoint_singleton_right.2 fun ⟨q, _, hq⟩ => annulusSite_ne_zero q hq
  mem_alpha_iff q hq := by
    rw [circleSet_const]
    refine iff_of_false (notMem_slideDomain (by norm_num) (by norm_num) hq) ?_
    rintro (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩) <;> have h := of_annulusSite_mem_slit (by norm_num) h <;>
      norm_num at h
    exact absurd (h.2.2 0) (by norm_num)
  notMem_alpha x _ := by
    rw [circleSet_const]
    constructor <;> intro h <;> have h := of_annulusSite_mem_slit (by norm_num) h <;>
      norm_num at h
  mem_beta_iff q hq :=
    annulusSite_mem_rings_iff (notMem_slideDomain (by norm_num) (by norm_num) hq)
  range_src := range_annulusSite_line 0
  range_over := range_annulusSite_line 3

/-- Positive example: a line at half the period may cross the two circles. -/
theorem isSlideSite_crossed :
    IsSlideSite (Manifold.Orientation.euclidean 2) (crossingLine (1 / 2)) rings
      {(0 : EuclideanSpace ℝ (Fin 2))} 0 1 (1 / 8) annulusSite := by
  have shift : ∀ (a x y : ℝ) (n : ℤ), x = a + n → annulusSite !₂[x, y] = annulusSite !₂[a, y] := by
    intro a x y n hx
    ext i
    fin_cases i
    · show Real.exp (-y) * Real.cos (2 * π * x) = Real.exp (-y) * Real.cos (2 * π * a)
      rw [hx, show 2 * π * (a + n) = 2 * π * a + n * (2 * π) by ring, Real.cos_add_int_mul_two_pi]
    · show Real.exp (-y) * Real.sin (2 * π * x) = Real.exp (-y) * Real.sin (2 * π * a)
      rw [hx, show 2 * π * (a + n) = 2 * π * a + n * (2 * π) by ring, Real.sin_add_int_mul_two_pi]
  have hmem : ∀ q : EuclideanSpace ℝ (Fin 2), annulusSite q ∈ circleSet (crossingLine (1 / 2)) ↔
      (q 1 < 1 ∨ 2 < q 1) ∧ ∃ n : ℤ, q 0 = 1 / 2 + n := by
    intro q
    rw [circleSet, mem_iUnion]
    constructor
    · rintro ⟨⟨y, hy⟩, _, h⟩
      obtain ⟨h1, n, hn⟩ := annulusSite_injective_mod h
      exact ⟨h1 ▸ hy, n, hn⟩
    · rintro ⟨hy, n, hn⟩
      refine ⟨⟨q 1, hy⟩, 1, (shift _ _ _ n hn).symm.trans (congrArg annulusSite ?_)⟩
      ext i; fin_cases i <;> rfl
  refine { isSlideSite_annulus with mem_alpha_iff := fun q _ => ?_, notMem_alpha := fun x hx => ?_ }
  · rw [hmem, hmem, hmem, hmem]
    simp [show (2 : ℝ) < 3 by norm_num]
    have h0 : ¬ ∃ n : ℤ, (0 : ℝ) = 2⁻¹ + n := fun ⟨n, hn⟩ => by
      have h : ((2 * n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_inj.1 h
      omega
    tauto
  · rw [hmem, hmem]
    have : ¬ ∃ n : ℤ, x = 1 / 2 + n := fun ⟨n, hn⟩ => by
      have hb := abs_lt.1 hx
      rcases lt_or_ge n 0 with h | h
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt h)
        linarith
      · have : (0 : ℝ) ≤ n := by exact_mod_cast h
        linarith
    exact ⟨fun h => this h.2, fun h => this h.2⟩

/-- Positive example: a circle of the other family may cross the bridge, here the concentric circle
of radius `e^(-3/2)`. -/
theorem isSlideSite_across :
    IsSlideSite (Manifold.Orientation.euclidean 2)
      (fun _ : Fin 1 => planeCircle (Real.exp (-(3 / 2)))) rings
      {(0 : EuclideanSpace ℝ (Fin 2))} 0 1 (1 / 8) annulusSite := by
  refine { isSlideSite_annulus with mem_alpha_iff := fun q _ => ?_, notMem_alpha := fun x _ => ?_ }
  · simp only [circleSet_const, annulusSite_mem_range_planeCircle_iff]
    refine ⟨fun hq => Or.inr (Or.inr ⟨⟨?_, ?_⟩, hq⟩), ?_⟩
    · linarith
    · linarith
    rintro (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩) <;> first | exact h | norm_num at h
  · simp only [circleSet_const, annulusSite_mem_range_planeCircle_iff]
    constructor <;> norm_num

/-- Non-example: on the bridge the family crossed consists of lines across it. -/
theorem not_isSlideSite_bridgePoint :
    ¬ IsSlideSite (Manifold.Orientation.euclidean 2)
      (fun (_ : Fin 1) (_ : Circle) => annulusSite !₂[(1 / 16 : ℝ), 3 / 2]) rings
      {(0 : EuclideanSpace ℝ (Fin 2))} 0 1 (1 / 8) annulusSite := fun h => by
  have h1 := (h.mem_alpha_iff !₂[(1 / 16 : ℝ), 3 / 2] (Or.inr (Or.inr ⟨0, by norm_num⟩))).1
    (mem_iUnion.2 ⟨0, 1, rfl⟩)
  rcases h1 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
  · norm_num at h1
  · norm_num at h1
  · obtain ⟨i, u, hu⟩ := mem_iUnion.1 h1
    obtain ⟨-, n, hn⟩ := annulusSite_injective_mod hu
    norm_num at hn
    have h2 : ((16 * n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_inj.1 h2
    omega

/-- Non-example: with the orientation of the plane reversed the map is negative. -/
theorem not_isSlideSite_neg :
    ¬ IsSlideSite (-Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => slitCircle (1 / 50)) rings
      {(0 : EuclideanSpace ℝ (Fin 2))} 0 1 (1 / 8) annulusSite := fun h =>
  (annulusSite_preservesAt 0).not_neg (h.preservesAt 0 (Or.inl (by simp)))

/-- Non-example: the bridge must avoid the marked points. -/
theorem not_isSlideSite_marked :
    ¬ IsSlideSite (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => slitCircle (1 / 50)) rings
      {annulusSite !₂[(0 : ℝ), 3 / 2]} 0 1 (1 / 8) annulusSite := fun h =>
  disjoint_singleton_right.1 h.disjoint
    ⟨!₂[(0 : ℝ), 3 / 2], Or.inr (Or.inr ⟨0, by norm_num⟩), rfl⟩

/-- Non-example: the bridge is at most an eighth of the period wide on each side. -/
theorem not_isSlideSite_wide :
    ¬ IsSlideSite (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => slitCircle (1 / 50)) rings
      {(0 : EuclideanSpace ℝ (Fin 2))} 0 1 (1 / 4) annulusSite := fun h =>
  absurd h.width_le (by norm_num)

/-- Non-example: there must be a bridge. -/
theorem not_isSlideSite_thin :
    ¬ IsSlideSite (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => slitCircle (1 / 50)) rings
      {(0 : EuclideanSpace ℝ (Fin 2))} 0 1 0 annulusSite := fun h =>
  lt_irrefl (0 : ℝ) h.width_pos

/-- Non-example: the circle slid must be the line `y = 0`. -/
theorem not_isSlideSite_src :
    ¬ IsSlideSite (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => slitCircle (1 / 50)) rings
      {(0 : EuclideanSpace ℝ (Fin 2))} 2 1 (1 / 8) annulusSite := fun h => by
  obtain ⟨u, hu⟩ := (Set.ext_iff.1 h.range_src (annulusSite !₂[(0 : ℝ), 0])).1 ⟨0, rfl⟩
  have := of_annulusSite_mem_slit (ρ := 1 / 25) (by norm_num) ⟨u, hu⟩
  norm_num at this

/-- Non-example: the circle slid over must be the line `y = 3`. -/
theorem not_isSlideSite_over :
    ¬ IsSlideSite (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => slitCircle (1 / 50)) rings
      {(0 : EuclideanSpace ℝ (Fin 2))} 0 2 (1 / 8) annulusSite := fun h => by
  obtain ⟨u, hu⟩ := (Set.ext_iff.1 h.range_over (annulusSite !₂[(0 : ℝ), 3])).1 ⟨0, rfl⟩
  have := of_annulusSite_mem_slit (ρ := 1 / 25) (by norm_num) ⟨u, hu⟩
  norm_num at this

/-- Non-example: no third circle of the family may meet the site. -/
theorem not_isSlideSite_third :
    ¬ IsSlideSite (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => slitCircle (1 / 50))
      ![planeCircle (Real.exp (-0)), planeCircle (Real.exp (-3)), planeCircle (Real.exp (-5))]
      {(0 : EuclideanSpace ℝ (Fin 2))} 0 1 (1 / 8) annulusSite := fun h => by
  have h1 := (h.mem_beta_iff !₂[(0 : ℝ), 5] (Or.inr (Or.inl (by norm_num)))).1
    (mem_iUnion.2 ⟨2, (annulusSite_mem_range_planeCircle_iff _ _).2 rfl⟩)
  norm_num at h1

/-- Non-example: the family crossed may not run along the site. -/
theorem not_isSlideSite_along :
    ¬ IsSlideSite (Manifold.Orientation.euclidean 2)
      (fun _ : Fin 1 => planeCircle (Real.exp (-(-1)))) rings
      {(0 : EuclideanSpace ℝ (Fin 2))} 0 1 (1 / 8) annulusSite := fun h => by
  have h1 := (h.mem_alpha_iff !₂[(0 : ℝ), -1] (Or.inl (by norm_num))).1
    (mem_iUnion.2 ⟨0, (annulusSite_mem_range_planeCircle_iff _ _).2 rfl⟩)
  rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨⟨h1, -⟩, -⟩
  · rw [circleSet_const, annulusSite_mem_range_planeCircle_iff] at h1
    norm_num at h1
  · norm_num at h1
  · norm_num at h1

/-- Non-example: no circle of the family crossed may pass through an end of the bridge. -/
theorem not_isSlideSite_end :
    ¬ IsSlideSite (Manifold.Orientation.euclidean 2) (crossingLine 0) rings
      {(0 : EuclideanSpace ℝ (Fin 2))} 0 1 (1 / 8) annulusSite := fun h =>
  (h.notMem_alpha 0 (by norm_num)).1 (mem_iUnion.2 ⟨⟨0, Or.inl one_pos⟩, 1, rfl⟩)

/-- Non-example: the map must be smooth. -/
theorem not_isSlideSite_bent :
    ¬ IsSlideSite (Manifold.Orientation.euclidean 2) (fun i : Fin 0 => i.elim0)
      ![planeCircle (Real.exp (-0)), planeCircle (Real.exp (-3))]
      {(0 : EuclideanSpace ℝ (Fin 2))} 0 1 (1 / 8) bentSite := fun h =>
  not_contDiffAt_bentSite_zero (h.contMDiffAt 0 (Or.inl (by simp))).contDiffAt

/-- Non-example: the map may not wrap twice round. -/
theorem not_isSlideSite_double :
    ¬ IsSlideSite (Manifold.Orientation.euclidean 2) (fun i : Fin 0 => i.elim0)
      ![planeCircle (Real.exp (-0)), planeCircle (Real.exp (-3))]
      {(0 : EuclideanSpace ℝ (Fin 2))} 0 1 (1 / 8)
      (fun q => annulusSite !₂[2 * q 0, q 1]) := fun h => by
  obtain ⟨-, n, hn⟩ := h.injective_mod !₂[(0 : ℝ), 0] (Or.inl (by norm_num))
    !₂[(1 / 2 : ℝ), 0] (Or.inl (by norm_num)) (by
      show annulusSite !₂[2 * (0 : ℝ), 0] = annulusSite !₂[2 * (1 / 2 : ℝ), 0]
      rw [← annulusSite_periodic (2 * (0 : ℝ)) 0]
      norm_num)
  simp at hn
  have h2 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_inj.1 h2
  omega

/-- Non-example: the map must have period one also outside the domain. -/
theorem not_isSlideSite_aperiodic :
    ¬ IsSlideSite (Manifold.Orientation.euclidean 2) (fun i : Fin 0 => i.elim0)
      ![planeCircle (Real.exp (-0)), planeCircle (Real.exp (-3))]
      {(0 : EuclideanSpace ℝ (Fin 2))} 0 1 (1 / 8)
      (Function.update annulusSite !₂[(1 / 2 : ℝ), 3 / 2] 0) := fun h => by
  have hp := h.periodic (1 / 2) (3 / 2)
  rw [Function.update_self, Function.update_of_ne] at hp
  · exact annulusSite_ne_zero _ hp
  · intro he
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) he
    norm_num at this

/-- The model of the slid circle is closed. -/
theorem slideLoop_periodic (r s : ℝ) : slideLoop r (s + 2 * π) = slideLoop r s := by
  simp [slideLoop]

/-- The model of the slid circle lies in the domain. -/
theorem slideLoop_mem {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 8) (s : ℝ) :
    slideLoop r s ∈ slideDomain r := by
  have h0 : slideLoop r s 0 = 1 / 2 - (1 / 2 - r / 4) * Real.cos s := rfl
  have h1 : slideLoop r s 1 =
      1 / 2 + 2 * Real.smoothTransition (2 * Real.sin s / r + 1 / 2) := rfl
  rcases le_or_gt (Real.sin s) (-(r / 4)) with hs | hs
  · refine Or.inl ?_
    rw [h1, Real.smoothTransition.zero_of_nonpos]
    · norm_num
    · rw [div_add_div _ _ hr.ne' two_ne_zero]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rcases le_or_gt (r / 4) (Real.sin s) with hs' | hs'
  · refine Or.inr (Or.inl ?_)
    rw [h1, Real.smoothTransition.one_of_one_le]
    · norm_num
    · rw [div_add_div _ _ hr.ne' two_ne_zero, one_le_div (by positivity)]
      linarith
  · have hc : 1 - r ^ 2 / 16 ≤ |Real.cos s| := by
      nlinarith [Real.sin_sq_add_cos_sq s, Real.abs_cos_le_one s, abs_nonneg (Real.cos s),
        sq_abs (Real.cos s)]
    rcases abs_choice (Real.cos s) with h | h <;> rw [h] at hc
    · refine Or.inr (Or.inr ⟨0, ?_⟩)
      rw [h0, abs_lt]
      push_cast
      constructor <;> nlinarith [Real.cos_le_one s]
    · refine Or.inr (Or.inr ⟨1, ?_⟩)
      rw [h0, abs_lt]
      push_cast
      constructor <;> nlinarith [Real.neg_one_le_cos s]

variable {S ι κ : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Manifold.Orientation (𝓡 2) S} {α α' : ι → Circle → S}
  {β β' : κ → Circle → S} {X : Set S} {src over : κ} {r : ℝ}
  {f : EuclideanSpace ℝ (Fin 2) → S}

/-- The slid circle misses all circles of the family, also the one that it replaces. -/
theorem disjoint_slid (h : IsSlidSystem o α β X src over r f α' β') :
    Disjoint (range (β' src)) (circleSet β) := by
  rw [h.range_slid]
  refine disjoint_left.2 ?_
  rintro _ ⟨s, rfl⟩ hm
  have h1 := (h.site.mem_beta_iff _ (slideLoop_mem h.site.width_pos h.site.width_le s)).1 hm
  change 1 / 2 + 2 * Real.smoothTransition (2 * Real.sin s / r + 1 / 2) = 0 ∨
    1 / 2 + 2 * Real.smoothTransition (2 * Real.sin s / r + 1 / 2) = 3 at h1
  rcases h1 with h1 | h1 <;>
    linarith [Real.smoothTransition.nonneg (2 * Real.sin s / r + 1 / 2),
      Real.smoothTransition.le_one (2 * Real.sin s / r + 1 / 2)]

/-- The slid circle misses the circle slid over. -/
theorem disjoint_slid_over (h : IsSlidSystem o α β X src over r f α' β') :
    Disjoint (range (β' src)) (range (β' over)) := by
  rw [h.range_beta _ h.site.ne.symm]
  exact (disjoint_slid h).mono_right (subset_iUnion (fun i => range (β i)) over)

/-- The slid circle meets no marked point. -/
theorem disjoint_slid_marked (h : IsSlidSystem o α β X src over r f α' β') :
    Disjoint (range (β' src)) X := by
  rw [h.range_slid]
  exact h.site.disjoint.mono_left <| range_subset_iff.2 fun s =>
    mem_image_of_mem f (slideLoop_mem h.site.width_pos h.site.width_le s)

/-- The slid circle runs along parallels of the two circles. -/
theorem mem_range_slid (h : IsSlidSystem o α β X src over r f α' β') {x : ℝ}
    (hx : x ∈ Icc (r / 2) (1 - r / 2)) :
    f !₂[x, 1 / 2] ∈ range (β' src) ∧ f !₂[x, 5 / 2] ∈ range (β' src) := by
  have hs := h.site
  have hr := hs.width_pos
  have hr' := hs.width_le
  obtain ⟨hx1, hx2⟩ := hx
  have hd : 0 < 1 / 2 - r / 4 := by linarith
  set c := (1 / 2 - x) / (1 / 2 - r / 4) with hc
  have hc1 : |c| ≤ 1 - r / 2 := by
    rw [hc, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
    constructor <;> nlinarith
  have hb := abs_le.1 hc1
  have hcs : Real.cos (Real.arccos c) = c := Real.cos_arccos (by linarith) (by linarith)
  have hsn : r / 4 ≤ Real.sin (Real.arccos c) := by
    rw [Real.sin_arccos]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_abs c, abs_nonneg c]
  have hx' : 1 / 2 - (1 / 2 - r / 4) * c = x := by
    rw [hc, mul_div_cancel₀ _ hd.ne']; ring
  rw [h.range_slid]
  refine ⟨⟨-Real.arccos c, congrArg f ?_⟩, ⟨Real.arccos c, congrArg f ?_⟩⟩
  · ext i
    fin_cases i
    · show 1 / 2 - (1 / 2 - r / 4) * Real.cos (-Real.arccos c) = x
      rw [Real.cos_neg, hcs, hx']
    · show 1 / 2 + 2 * Real.smoothTransition (2 * Real.sin (-Real.arccos c) / r + 1 / 2) = 1 / 2
      rw [Real.sin_neg, Real.smoothTransition.zero_of_nonpos, mul_zero, add_zero]
      rw [div_add_div _ _ hr.ne' two_ne_zero]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  · ext i
    fin_cases i
    · show 1 / 2 - (1 / 2 - r / 4) * Real.cos (Real.arccos c) = x
      rw [hcs, hx']
    · show 1 / 2 + 2 * Real.smoothTransition (2 * Real.sin (Real.arccos c) / r + 1 / 2) = 5 / 2
      rw [Real.smoothTransition.one_of_one_le]
      · norm_num
      · rw [div_add_div _ _ hr.ne' two_ne_zero, one_le_div (by positivity)]
        linarith

/-- The image of the model has no double points. -/
theorem cos_eq_and_sin_eq_of_slideLoop (hs : IsSlideSite o α β X src over r f) {s t : ℝ}
    (h : f (slideLoop r s) = f (slideLoop r t)) :
    Real.cos s = Real.cos t ∧ Real.sin s = Real.sin t := by
  have hr := hs.width_pos
  have hr' := hs.width_le
  obtain ⟨hy, n, hn⟩ := hs.injective_mod _ (slideLoop_mem hr hr' s) _ (slideLoop_mem hr hr' t) h
  change 1 / 2 + 2 * Real.smoothTransition (2 * Real.sin s / r + 1 / 2) =
    1 / 2 + 2 * Real.smoothTransition (2 * Real.sin t / r + 1 / 2) at hy
  change 1 / 2 - (1 / 2 - r / 4) * Real.cos t =
    1 / 2 - (1 / 2 - r / 4) * Real.cos s + n at hn
  have hn0 : n = 0 := by
    have hlt : |(n : ℝ)| < 1 := abs_lt.2 (by
      constructor <;> nlinarith [Real.cos_le_one s, Real.cos_le_one t, Real.neg_one_le_cos s,
        Real.neg_one_le_cos t])
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  subst hn0
  have hcos : Real.cos s = Real.cos t :=
    mul_left_cancel₀ (show (1 / 2 - r / 4) ≠ 0 by linarith) (by push_cast at hn; linarith)
  refine ⟨hcos, ?_⟩
  have hsq : Real.sin s ^ 2 = Real.sin t ^ 2 := by rw [Real.sin_sq, Real.sin_sq, hcos]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h' | h'
  · exact h'
  have ht := mul_left_cancel₀ two_ne_zero (add_left_cancel hy)
  rw [show 2 * Real.sin t / r + 1 / 2 = 1 - (2 * Real.sin s / r + 1 / 2) by rw [h']; ring,
    Real.smoothTransition_one_sub] at ht
  have h2 := Real.smoothTransition_eq_half_iff.1
    (by linarith : Real.smoothTransition (2 * Real.sin s / r + 1 / 2) = 1 / 2)
  have hs0 : Real.sin s = 0 := by simpa [hr.ne'] using h2
  linarith

/-- **The three circles bound a pair of pants**, which meets no marked point and no further circle
of the family. -/
theorem exists_pants [T2Space S] (h : IsSlidSystem o α β X src over r f α' β') :
    ∃ P : C(discWithHoles 2, S), IsEmbedding P ∧ Disjoint (range P) X ∧
      range P ∩ circleSet β ⊆ range (β src) ∪ range (β over) ∧
      P '' {z | ‖(z : ℂ)‖ = 3} = range (β over) ∧
      P '' {z | ‖(z : ℂ)‖ = 1 / 4} = range (β src) ∧
      P '' {z | ‖(z : ℂ) - 1‖ = 1 / 4} = range (β' src) := by
  have hs := h.site
  obtain ⟨P, hP, hPD, h3, h0, h1⟩ := exists_slidePants hs.width_pos hs.width_le
    (fun q hq => (hs.contMDiffAt q hq).continuousAt.continuousWithinAt) hs.periodic hs.injective_mod
  refine ⟨P, hP, hs.disjoint.mono_left hPD, ?_, h3.trans hs.range_over, h0.trans hs.range_src,
    h1.trans h.range_slid.symm⟩
  rintro _ ⟨hx, hβ⟩
  obtain ⟨q, hq, rfl⟩ := hPD hx
  have he : ∀ y : ℝ, q 1 = y → !₂[q 0, y] = q := fun y hy => by
    ext i
    fin_cases i
    exacts [rfl, hy.symm]
  rcases (hs.mem_beta_iff q hq).1 hβ with hy | hy
  · exact Or.inl (hs.range_src ▸ ⟨q 0, congrArg f (he _ hy)⟩)
  · exact Or.inr (hs.range_over ▸ ⟨q 0, congrArg f (he _ hy)⟩)

/-- A slide is a handleslide of Heegaard diagrams off the marked points. -/
theorem isCircleHandleslide [T2Space S] {n : ℕ} {β β' : Fin n → Circle → S} {src over : Fin n}
    (h : IsSlidSystem o α β X src over r f α' β')
    (hβ : Pairwise fun i j => Disjoint (range (β i)) (range (β j))) :
    IsCircleHandleslide univ X β β' := by
  obtain ⟨P, hP, hX, hβP, h3, h0, h1⟩ := exists_pants h
  refine ⟨over, src, h.site.ne.symm, h.range_beta, P, hP, fun x hx =>
    ⟨mem_univ x, disjoint_left.1 hX hx⟩, fun l ho hs => disjoint_left.2 fun x hx hl => ?_, ?_⟩
  · rcases hβP ⟨hx, mem_iUnion.2 ⟨l, hl⟩⟩ with h | h
    · exact disjoint_left.1 (hβ hs) hl h
    · exact disjoint_left.1 (hβ ho) hl h
  · rw [h3, h0, h1]

/-- Non-example: the system before the slide is not the slid system. -/
theorem not_isSlidSystem_self : ¬ IsSlidSystem o α β X src over r f α β := fun h =>
  disjoint_left.1 (disjoint_slid h) (mem_range_self 1) (mem_iUnion.2 ⟨src, mem_range_self 1⟩)

/-- Positive example: the circles, with the image of the model in the place of the one slid. -/
theorem isSlidSystem_annulus :
    IsSlidSystem (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => slitCircle (1 / 50)) rings
      {(0 : EuclideanSpace ℝ (Fin 2))} 0 1 (1 / 8) annulusSite
      (fun _ : Fin 1 => slitCircle (1 / 50))
      (Function.update rings 0 fun u : Circle =>
        annulusSite (slideLoop (1 / 8) (Complex.arg u))) where
  site := isSlideSite_annulus
  range_alpha _ := rfl
  range_beta i hi := by rw [Function.update_of_ne hi]
  range_slid := by
    rw [Function.update_self]
    refine Subset.antisymm (range_subset_iff.2 fun u => ⟨_, rfl⟩) (range_subset_iff.2 fun s => ?_)
    refine ⟨Circle.exp s, congrArg annulusSite ?_⟩
    have hc : Real.cos (Complex.arg (Circle.exp s : ℂ)) = Real.cos s := by
      rw [Complex.cos_arg (Circle.coe_ne_zero _), Circle.norm_coe, div_one, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re]
    have hsin : Real.sin (Complex.arg (Circle.exp s : ℂ)) = Real.sin s := by
      rw [Complex.sin_arg, Circle.norm_coe, div_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rw [slideLoop, slideLoop, hc, hsin]

/-- Non-example: the slide takes place at a site, so not at too wide a bridge. -/
theorem not_isSlidSystem_wide :
    ¬ IsSlidSystem (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => slitCircle (1 / 50)) rings
      {(0 : EuclideanSpace ℝ (Fin 2))} 0 1 (1 / 4) annulusSite
      (fun _ : Fin 1 => slitCircle (1 / 50))
      (Function.update rings 0 fun u : Circle =>
        annulusSite (slideLoop (1 / 4) (Complex.arg u))) := fun h =>
  not_isSlideSite_wide h.site

/-- Non-example: the other circles of the family are kept. -/
theorem not_isSlidSystem_other :
    ¬ IsSlidSystem (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => slitCircle (1 / 50)) rings
      {(0 : EuclideanSpace ℝ (Fin 2))} 0 1 (1 / 8) annulusSite
      (fun _ : Fin 1 => slitCircle (1 / 50))
      (Function.update (Function.update rings 1 (slitCircle (1 / 50))) 0 fun u : Circle =>
        annulusSite (slideLoop (1 / 8) (Complex.arg u))) := fun h => by
  have h1 := h.range_beta 1 (by decide)
  rw [Function.update_of_ne (by decide), Function.update_self] at h1
  obtain ⟨u, hu⟩ := h1.symm ▸ mem_range_self (f := rings 1) 1
  have h2 := slitCircle_sq_mem (ρ := 1 / 50) (by norm_num) u
  rw [hu] at h2
  have h3 : rings 1 1 0 = Real.exp (-3) * ((1 : Circle) : ℂ).re := rfl
  rw [h3] at h2
  simp at h2
  linarith [h2.2.2, Real.exp_pos (-3)]

/-- Non-example: the family crossed is kept. -/
theorem not_isSlidSystem_alpha :
    ¬ IsSlidSystem (Manifold.Orientation.euclidean 2) (fun _ : Fin 1 => slitCircle (1 / 50)) rings
      {(0 : EuclideanSpace ℝ (Fin 2))} 0 1 (1 / 8) annulusSite
      (fun _ : Fin 1 => slitCircle (1 / 25))
      (Function.update rings 0 fun u : Circle =>
        annulusSite (slideLoop (1 / 8) (Complex.arg u))) := fun h => by
  obtain ⟨u, hu⟩ := (h.range_alpha 0) ▸ mem_range_self (f := slitCircle (1 / 25)) 1
  have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hu
  change -1 / 4 + 1 / 50 * (u : ℂ).re = -1 / 4 + 1 / 25 * ((1 : Circle) : ℂ).re at h2
  simp at h2
  nlinarith [re_sq_add_im_sq u]

end Export.SlideSiteTests
