/-
Tests for annular Temperley–Lieb tangles as curves in the plane.
-/
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle
import Canon.Lemmas.Homfly.Rectangle
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle.Witnesses.Corners
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle.Witnesses.FullTwist
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle.Witnesses.HalfTurn
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle.Witnesses.Network
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests: annular Temperley–Lieb tangles as curves in the plane

* Examples of tangles: the radial tangles of `A_{k,k}`, a vertical segment in `A_{0,1}`, a circle
  round the hole of `A_{0,0}`, an arc round the right end of the hole of `A_{1,1}` with a segment.
* Non-examples: a circle round the hole between regions of the same shading, the arc round the left
  end of the hole (the warning of the source), curves that touch the boundary, a square, the empty
  set when there are marked points.
* Properties: the number of points on the boundary and the uniqueness of the shading; the tangles
  are the annular tangles that planar networks without boxes cut out, up to the choice of a shading.
* Isotopy: it is an equivalence relation; isotopic tangles are homeomorphic and join the same marked
  points.  A circle above the hole is isotopic to one below it.  Not isotopic are the radial tangle
  and its image under the full twist, two circles round the hole and two circles next to it, one
  circle and two.  Turning a disc and a deformation to the map `x ↦ x ^ 3` are no isotopies that fix
  the boundary.
-/

namespace ComparisonTheorems.AnnularIsotopy.GeometricTangleTests

open Set Metric AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB Examples
open scoped ContDiff Topology

/-! ### Examples of tangles -/

/-- Example. A vertical segment on the right of the hole joins the two marked points of the
outer rectangle of `A_{0,1}`. -/
theorem exists_segment : ∃ T : GeometricTangle (.empty false) (.marked 1),
    T.curve = {z | z.re = 3 / 2 ∧ z.im ∈ Icc (-(1 / 2) : ℝ) (3 / 2)} := by
  have h1 : ∀ p, fderiv ℝ (fun z : ℂ => z.re - 3 / 2) p = Complex.reCLM := fun p =>
    (Complex.reCLM.hasFDerivAt.sub_const _).fderiv
  have hA : ∀ {z : ℂ}, z ∈ annulus 0 1 ↔ _ := fun {z} =>
    mem_annulus' (a := 7 / 2) (b := 3 / 2) (d := 1) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ofZeros (a := .empty false) (b := .marked 1) (fun z => z.re - 3 / 2)
    (Complex.reCLM.contDiff.sub contDiff_const) (fun p hp => ?_) (fun p _ _ => ?_) ?_ ?_, ?_⟩
  · have hp' : p ∈ frontier (annulus 0 1) := hp
    rw [mem_frontier_annulus' (a := 7 / 2) (b := 3 / 2) (d := 1) (by norm_num) (by norm_num)
      (by norm_num)] at hp'
    change _ ↔ p ∈ annulusMarks 0 1
    rw [mem_annulusMarks]
    constructor
    · intro h
      rcases hp' with ⟨-, -, h2 | h2 | h2 | h2⟩ | ⟨h2, -⟩
      · linarith
      · linarith
      · exact Or.inr ⟨⟨1, le_rfl, le_rfl, by push_cast; linarith⟩, Or.inl h2⟩
      · exact Or.inr ⟨⟨1, le_rfl, le_rfl, by push_cast; linarith⟩, Or.inr (by rw [h2]; norm_num)⟩
      · linarith [h2.2]
    · rintro (⟨⟨i, h2, h3, -⟩, -⟩ | ⟨⟨i, h2, h3, h4⟩, -⟩)
      · omega
      · obtain rfl : i = 1 := le_antisymm h3 h2
        rw [h4]
        norm_num
  · rw [h1]
    refine ⟨fun h => ?_, fun _ => by simp⟩
    simpa using congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h
  · norm_num [markShade]
  · norm_num [markShade]
  · ext z
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨sub_eq_zero.1 h3, (hA.1 h2).1.2⟩
    · rintro ⟨h2, h3⟩
      refine ⟨hA.2 ⟨⟨by rw [h2]; norm_num, h3⟩, fun h => ?_⟩, sub_eq_zero.2 h2⟩
      linarith [h.1.2]

/-- Example. A circle round the hole of `A_{0,0}` is a tangle when the region next to the hole is
shaded and the region next to the outer rectangle is not. -/
theorem exists_circle : ∃ T : GeometricTangle (.empty true) (.empty false),
    T.curve = sphere ⟨1 / 2, 1 / 2⟩ (4 / 5) := by
  refine exists_curve_eq_sphere (by norm_num) (fun z hz => mem_annulus_of_normSq_sub ?_) ?_ ?_
  · rw [mem_sphere, Complex.dist_eq] at hz
    rw [← Complex.sq_norm, hz]
    norm_num
  · refine iff_of_true ?_ rfl
    rw [Complex.dist_eq, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm,
      Complex.normSq_apply]
    norm_num
  · refine iff_of_false ?_ (by decide)
    rw [Complex.dist_eq, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm,
      Complex.normSq_apply]
    norm_num

/-- Non-example. A circle round the hole of `A_{0,0}` is no tangle when the regions next to both
rectangles are unshaded: the shading changes across the circle. -/
theorem not_exists_circle : ¬∃ T : GeometricTangle (.empty false) (.empty false),
    T.curve = sphere ⟨1 / 2, 1 / 2⟩ (4 / 5) := by
  rintro ⟨T, hT⟩
  obtain ⟨T', hT'⟩ := exists_circle
  obtain ⟨s, hs, h0, h1⟩ := T.shaded
  obtain ⟨s', hs', h0', h1'⟩ := T'.shaded
  have hs'' : IsShading (annulus 0 0) T.curve s' := by
    rw [hT, ← hT']
    exact hs'
  have hmem : ∀ z : ℂ, z ∈ frontier (annulus 0 0) → z ∈ annulus 0 0 \ T.curve := fun z hz => by
    refine ⟨(isClosed_annulus 0 0).frontier_subset hz, fun hz' => ?_⟩
    have h2 : z ∈ annulusMarks 0 0 := (curve_inter_frontier T).subset ⟨hz', hz⟩
    rw [annulusMarks_zero_zero] at h2
    exact notMem_empty z h2
  have h2 : (0 : ℂ) ∈ frontier (annulus 0 0) := by
    rw [mem_frontier_annulus]
    norm_num
  have h3 : (⟨-1 / 2, -1 / 2⟩ : ℂ) ∈ frontier (annulus 0 0) := by
    rw [mem_frontier_annulus]
    norm_num
  rcases shading_eq_or_ne T hs hs'' with h | h
  · have := h 0 (hmem 0 h2)
    rw [h0, h0'] at this
    exact absurd this (by decide)
  · exact h _ (hmem _ h3) (h1.trans h1'.symm)

/-- Non-example. A circle that touches the outer rectangle of `A_{0,0}` is no tangle. -/
theorem not_exists_touching_circle : ¬∃ T : GeometricTangle (.empty true) (.empty false),
    T.curve = sphere ⟨1 / 2, 1 / 2⟩ 1 := by
  rintro ⟨T, hT⟩
  have h1 : (⟨1 / 2, 3 / 2⟩ : ℂ) ∈ T.curve := by
    rw [hT, mem_sphere, Complex.dist_eq, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_apply]
    norm_num
  have h2 : (⟨1 / 2, 3 / 2⟩ : ℂ) ∈ frontier (annulus 0 0) := by
    rw [mem_frontier_annulus]
    norm_num
  have h3 : (⟨1 / 2, 3 / 2⟩ : ℂ) ∈ annulusMarks 0 0 := (curve_inter_frontier T).subset ⟨h1, h2⟩
  rw [annulusMarks_zero_zero] at h3
  exact notMem_empty _ h3

/-- Non-example. An ellipse that meets the outer rectangle of `A_{0,1}` exactly in the two marked
points, but touches it there, is no tangle: a tangle crosses the boundary. -/
theorem not_exists_touching_ellipse : ¬∃ T : GeometricTangle (.empty false) (.marked 1),
    T.curve = {z | 16 * (z.re - 3 / 2) ^ 2 + (z.im - 1 / 2) ^ 2 = 1} := by
  rintro ⟨T, hT⟩
  let γ : ℝ → ℂ := fun t => ⟨3 / 2 + 1 / 4 * Real.sin t, 1 / 2 + Real.cos t⟩
  have hγT : ∀ t, γ t ∈ T.curve := fun t => by
    rw [hT]
    have := Real.sin_sq_add_cos_sq t
    change 16 * (3 / 2 + 1 / 4 * Real.sin t - 3 / 2) ^ 2 + (1 / 2 + Real.cos t - 1 / 2) ^ 2 = 1
    linear_combination this
  have hγ0 : γ 0 = ⟨3 / 2, 3 / 2⟩ := by
    simp only [γ, Real.sin_zero, Real.cos_zero]
    norm_num
  have hγ : HasDerivAt γ (1 / 4) 0 := by
    have h1 : γ = fun t => ((3 / 2 + 1 / 4 * Real.sin t : ℝ) : ℂ) +
        ((1 / 2 + Real.cos t : ℝ) : ℂ) * Complex.I := funext fun t => Complex.mk_eq_add_mul_I _ _
    have h2 := ((Real.hasDerivAt_sin 0).const_mul (1 / 4)).const_add (3 / 2)
    have h3 := (Real.hasDerivAt_cos 0).const_add (1 / 2)
    rw [h1]
    exact (h2.ofReal_comp.fun_add (h3.ofReal_comp.mul_const Complex.I)).congr_deriv (by simp)
  have hm : γ 0 ∈ annulusMarks 0 1 := by
    rw [hγ0, mem_annulusMarks]
    exact Or.inr ⟨⟨1, le_rfl, le_rfl, by norm_num⟩, Or.inr (by norm_num)⟩
  obtain ⟨g, hg, -, hgm, hgT⟩ := exists_equation T (hγT 0)
  have h1 := ((hg.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [hγ.continuousAt.eventually hgT] with t ht using (ht.1 (hγT t)).2))
  have h2 : fderiv ℝ g (γ 0) 1 = 4 * fderiv ℝ g (γ 0) (1 / 4) := by
    rw [← smul_eq_mul, ← map_smul]
    norm_num
  exact hgm hm (by rw [h2, h1, mul_zero])

/-- Non-example. A square round the hole of `A_{0,0}` is no tangle: it has corners. -/
theorem not_exists_square : ¬∃ T : GeometricTangle (.empty true) (.empty false),
    T.curve = {z | max |z.re - 1 / 2| |z.im - 1 / 2| = 3 / 4} := by
  rintro ⟨T, hT⟩
  have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, |(5 / 4 - t) - 1 / 2| ≤ 3 / 4 := fun t ht =>
    abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h2 : |(5 / 4 : ℝ) - 1 / 2| = 3 / 4 := by norm_num
  have hp : (⟨5 / 4, 5 / 4⟩ : ℂ) ∈ T.curve := by
    rw [hT]
    change max |(5 / 4 : ℝ) - 1 / 2| |(5 / 4 : ℝ) - 1 / 2| = 3 / 4
    rw [h2, max_self]
  have hre : ∀ t ∈ Ioo (0 : ℝ) 1, (⟨5 / 4, 5 / 4⟩ : ℂ) + t • (-1) ∈ T.curve := fun t ht => by
    have h3 : (⟨5 / 4, 5 / 4⟩ : ℂ) + t • (-1) = ⟨5 / 4 - t, 5 / 4⟩ := by
      apply Complex.ext <;> simp [sub_eq_add_neg]
    rw [hT, h3]
    change max |5 / 4 - t - 1 / 2| |(5 / 4 : ℝ) - 1 / 2| = 3 / 4
    rw [h2, max_eq_right (h1 t ht)]
  have him : ∀ t ∈ Ioo (0 : ℝ) 1, (⟨5 / 4, 5 / 4⟩ : ℂ) + t • (-Complex.I) ∈ T.curve := by
    intro t ht
    have h3 : (⟨5 / 4, 5 / 4⟩ : ℂ) + t • (-Complex.I) = ⟨5 / 4, 5 / 4 - t⟩ := by
      apply Complex.ext <;> simp [sub_eq_add_neg]
    rw [hT, h3]
    change max |(5 / 4 : ℝ) - 1 / 2| |5 / 4 - t - 1 / 2| = 3 / 4
    rw [h2, max_eq_left (h1 t ht)]
  obtain ⟨g, hg, hd, -, hgT⟩ := exists_equation T hp
  have key : ∀ v : ℂ, (∀ t ∈ Ioo (0 : ℝ) 1, (⟨5 / 4, 5 / 4⟩ : ℂ) + t • v ∈ T.curve) →
      fderiv ℝ g ⟨5 / 4, 5 / 4⟩ v = 0 := fun v hv => by
    refine fderiv_apply_eq_zero (hg.differentiable (by simp) _) (hgT.self_of_nhds.1 hp).2 ?_
    have h3 : Filter.Tendsto (fun t : ℝ => (⟨5 / 4, 5 / 4⟩ : ℂ) + t • v) (𝓝[>] 0)
        (𝓝 ⟨5 / 4, 5 / 4⟩) := by
      have : Continuous fun t : ℝ => (⟨5 / 4, 5 / 4⟩ : ℂ) + t • v := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [h3.eventually hgT, Ioo_mem_nhdsGT zero_lt_one] with t ht ht'
    exact (ht.1 (hv t ht')).2
  refine hd (ContinuousLinearMap.ext fun w => ?_)
  have hw : w = (-w.re) • (-1 : ℂ) + (-w.im) • (-Complex.I) := by
    apply Complex.ext <;> simp
  rw [hw, map_add, map_smul, map_smul, key _ hre, key _ him]
  simp

/-- Non-example. The empty set is no tangle when there are marked points. -/
theorem not_exists_empty : ¬∃ T : GeometricTangle (.empty false) (.marked 1), T.curve = ∅ := by
  rintro ⟨T, hT⟩
  have hm : (⟨3 / 2, 3 / 2⟩ : ℂ) ∈ annulusMarks 0 1 := by
    rw [mem_annulusMarks]
    exact Or.inr ⟨⟨1, le_rfl, le_rfl, by norm_num⟩, Or.inr (by norm_num)⟩
  have h := ((curve_inter_frontier T).superset hm).1
  rw [hT] at h
  exact notMem_empty _ h

/-- Value. Without marked points the empty set is a tangle exactly when the regions next to both
rectangles are shaded in the same way. -/
theorem exists_empty_iff (s t : Bool) :
    (∃ T : GeometricTangle (.empty s) (.empty t), T.curve = ∅) ↔ s = t := by
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨σ, hσ, h0, h1⟩ := T.shaded
    have hτ : IsShading (annulus 0 0) T.curve fun _ => true := by
      rw [hT]
      exact ⟨continuousOn_const, fun p hp => (notMem_empty p hp).elim⟩
    have h2 : (0 : ℂ) ∈ annulus 0 0 \ T.curve := by
      rw [hT, sdiff_empty, mem_annulus' (a := 3 / 2) (b := 3 / 2) (d := 1) (by norm_num)
        (by norm_num) (by norm_num)]
      norm_num
    have h3 : (⟨-1 / 2, -1 / 2⟩ : ℂ) ∈ annulus 0 0 \ T.curve := by
      rw [hT, sdiff_empty, mem_annulus' (a := 3 / 2) (b := 3 / 2) (d := 1) (by norm_num)
        (by norm_num) (by norm_num)]
      norm_num
    have h0' : σ 0 = s := h0
    have h1' : σ ⟨-1 / 2, -1 / 2⟩ = t := h1
    rcases shading_eq_or_ne T hσ hτ with h | h
    · rw [← h0', ← h1', h _ h2, h _ h3]
    · have h4 := h _ h2
      have h5 := h _ h3
      rw [h0', ne_eq, Bool.not_eq_true] at h4
      rw [h1', ne_eq, Bool.not_eq_true] at h5
      rw [h4, h5]
  · rintro rfl
    refine ⟨⟨∅, ⟨∅, fun p hp => (notMem_empty p hp).elim, empty_inter _, ?_, ?_⟩,
      ⟨fun _ => s, ⟨continuousOn_const, fun p hp => (notMem_empty p hp).elim⟩, rfl, rfl⟩,
      isCompact_empty⟩, rfl⟩
    · exact (empty_inter _).trans annulusMarks_zero_zero.symm
    · change ∀ p ∈ annulusMarks 0 0, _
      rw [annulusMarks_zero_zero]
      exact fun p hp => (notMem_empty p hp).elim

/-- Example. The radial tangle of `A_{k,k}`: the straight segments that join the marked points of
the inner rectangle to the corresponding ones of the outer rectangle. -/
theorem exists_radial (k : ℕ+) : ∃ T : GeometricTangle (.marked k) (.marked k), T.curve =
    {z | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧
      (z ∈ segment ℝ (⟨i, 1⟩ : ℂ) ⟨(k + 2) * i - 1 / 2, k + 3 / 2⟩ ∨
        z ∈ segment ℝ (⟨i, 0⟩ : ℂ) ⟨(k + 2) * i - 1 / 2, -1 / 2⟩)} :=
  ⟨radial k, radial_curve_eq k⟩

/-- Example. In `A_{1,1}` an arc joins the marked points of the inner rectangle round the right end
of the hole, and a segment on the right of it joins those of the outer rectangle.  This is a
tangle. -/
theorem exists_right_arc : ∃ T : GeometricTangle (.marked 1) (.marked 1), T.curve =
    annulus 1 1 ∩ ({z | z.re = 5 / 2} ∪ sphere ⟨61 / 40, 1 / 2⟩ (29 / 40)) := by
  refine ⟨ofZeros (a := .marked 1) (b := .marked 1) (cornerEq 1) (contDiff_cornerEq 1)
    (fun p hp => cornerEq_frontier (Or.inl rfl) hp)
    (fun p _ h0 => fderiv_cornerEq_ne_zero (Or.inl rfl) h0) ?_ ?_, ?_⟩
  · norm_num [cornerEq, markShade]
  · norm_num [cornerEq, markShade]
  · refine (setOf_cornerEq 1).trans ?_
    norm_num

/-- Non-example. With the arc round the left end of the hole it is no tangle, as in the warning
after the definition in the source: one string separates the regions at the lower left corners of
the two rectangles, but both must be unshaded. -/
theorem not_exists_left_arc : ¬∃ T : GeometricTangle (.marked 1) (.marked 1), T.curve =
    annulus 1 1 ∩ ({z | z.re = 5 / 2} ∪ sphere ⟨19 / 40, 1 / 2⟩ (29 / 40)) := by
  rintro ⟨T, hT⟩
  rw [show (19 / 40 : ℝ) = 1 + -1 * (21 / 40) by norm_num, ← setOf_cornerEq] at hT
  obtain ⟨s, hs, h0, h1⟩ := T.shaded
  have hs' := isShading_cornerEq (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)
  rw [← hT] at hs'
  have h2 : (0 : ℂ) ∈ annulus 1 1 \ T.curve := by
    rw [hT, mem_sdiff, mem_annulus' (a := 11 / 2) (b := 5 / 2) (d := 2) (by norm_num) (by norm_num)
      (by norm_num)]
    norm_num [cornerEq]
  have h3 : (⟨-1 / 2, -1 / 2⟩ : ℂ) ∈ annulus 1 1 \ T.curve := by
    rw [hT, mem_sdiff, mem_annulus' (a := 11 / 2) (b := 5 / 2) (d := 2) (by norm_num) (by norm_num)
      (by norm_num)]
    norm_num [cornerEq]
  rcases shading_eq_or_ne T hs hs' with h | h
  · have h4 := h _ h2
    rw [h0] at h4
    norm_num [cornerEq, markShade] at h4
  · have h4 := h _ h3
    rw [h1] at h4
    norm_num [cornerEq, markShade] at h4

/-! ### Properties of tangles -/

variable {a b : ShadedObj}

/-- Property. A tangle meets the boundary of the annulus in `2 j + 2 k` points. -/
theorem ncard_curve_inter_frontier (T : GeometricTangle a b) :
    (T.curve ∩ frontier (annulus a.weight b.weight)).ncard = 2 * a.weight + 2 * b.weight := by
  have hj : ((a.weight : ℝ) + 2) ≠ 0 := by positivity
  have h1 : ∀ {n : ℕ} {f : Fin n → ℂ}, Function.Injective f → (range f).ncard = n := fun hf => by
    rw [← image_univ, ncard_image_of_injective _ hf, ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have h2 : Function.Injective (annulusOuterMark a.weight b.weight) := fun i i' h =>
    standardBoxMark_injective _ (smul_right_injective ℂ hj (sub_left_injective h))
  rw [curve_inter_frontier, annulusMarks, ncard_union_eq _ (finite_range _) (finite_range _),
    h1 (standardBoxMark_injective _), h1 h2]
  refine disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨i, rfl⟩ := hz'
  have h3 := (mem_range_standardBoxMark.1 hz).2
  have h4 := (mem_range_standardBoxMark.1 (mem_range_self (f := standardBoxMark b.weight) i)).2
  rw [annulusOuterMark, Complex.sub_im, Complex.smul_im, smul_eq_mul] at h3
  have hj' : (0 : ℝ) ≤ a.weight := Nat.cast_nonneg _
  rcases h4 with h4 | h4 <;> rw [h4] at h3 <;> rcases h3 with h3 | h3 <;> linarith

/-- Property. The shading of a tangle is unique up to exchanging shaded and unshaded regions. -/
theorem isShading_eq_or_eq_not (T : GeometricTangle a b) {s s' : ℂ → Bool}
    (hs : IsShading (annulus a.weight b.weight) T.curve s)
    (hs' : IsShading (annulus a.weight b.weight) T.curve s') :
    EqOn s s' (annulus a.weight b.weight \ T.curve) ∨
      EqOn s (fun z => !s' z) (annulus a.weight b.weight \ T.curve) :=
  (shading_eq_or_ne T hs hs').imp id fun h z hz => Bool.eq_not_of_ne (h z hz)

/-- Property. When the regions at both corners are unshaded, the curves of tangles are exactly the
annular tangles, in the sense of the source, that planar networks without boxes cut out of the
annulus. -/
theorem exists_curve_eq_iff_isAnnularTangle (ha : markShade a = false) (hb : markShade b = false)
    {S : Set ℂ} : (∃ T : GeometricTangle a b, T.curve = S) ↔
      ∃ N : PlanarNetwork, N.b = 0 ∧ N.IsAnnularTangle a.weight b.weight S :=
  Network.exists_curve_eq_iff ha hb

/-! ### Isotopy -/

/-- Property. Isotopy is an equivalence relation. -/
theorem equivalence_isIsotopic :
    Equivalence (GeometricTangle.IsIsotopic : GeometricTangle a b → GeometricTangle a b → Prop) :=
  ⟨isIsotopic_refl, isIsotopic_symm, isIsotopic_trans⟩

/-- Property. Isotopic tangles are homeomorphic. -/
theorem nonempty_homeomorph_of_isIsotopic {T T' : GeometricTangle a b} (h : T.IsIsotopic T') :
    Nonempty (T.curve ≃ₜ T'.curve) := by
  obtain ⟨H, hH, h1⟩ := h
  have h2 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hb : BijOn (H 1) T.curve T'.curve := by
    rw [← h1]
    exact ((hH.2.2 1 h2).1.injOn.mono (curve_subset_annulus T)).bijOn_image
  have : CompactSpace T.curve := isCompact_iff_compactSpace.1 T.isCompact
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := hb.equiv (H 1)) ?_⟩
  exact (continuousOn_iff_continuous_domRestrict.1 ((contDiffOn_stage hH h2).continuousOn.mono
    (curve_subset_annulus T))).subtype_mk _

/-- Property. The strings of isotopic tangles join the same marked points. -/
theorem mem_connectedComponentIn_iff_of_isIsotopic {T T' : GeometricTangle a b}
    (h : T.IsIsotopic T') {p q : ℂ} (hp : p ∈ annulusMarks a.weight b.weight)
    (hq : q ∈ annulusMarks a.weight b.weight) :
    q ∈ connectedComponentIn T.curve p ↔ q ∈ connectedComponentIn T'.curve p := by
  have key : ∀ {T T' : GeometricTangle a b}, T.IsIsotopic T' →
      q ∈ connectedComponentIn T.curve p → q ∈ connectedComponentIn T'.curve p := by
    rintro T T' ⟨H, hH, h1⟩ h
    have h2 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hfix : ∀ z ∈ annulusMarks a.weight b.weight, H 1 z = z := fun z hz =>
      (hH.2.2 1 h2).2.2 (annulusMarks_subset_frontier hz)
    have hpT : p ∈ T.curve := ((curve_inter_frontier T).superset hp).1
    have h3 := isPreconnected_connectedComponentIn.image (H 1)
      ((contDiffOn_stage hH h2).continuousOn.mono
        ((connectedComponentIn_subset T.curve p).trans (curve_subset_annulus T)))
    refine h3.subset_connectedComponentIn ⟨p, mem_connectedComponentIn hpT, hfix p hp⟩ ?_
      ⟨q, h, hfix q hq⟩
    rw [← h1]
    exact image_mono (connectedComponentIn_subset _ _)
  exact ⟨key h, key (isIsotopic_symm h)⟩

/-- Example. In `A_{0,0}` a small circle above the hole is isotopic to one below the hole. -/
theorem exists_isIsotopic_circles : ∃ T T' : GeometricTangle (.empty false) (.empty false),
    T.curve = sphere ⟨1 / 2, 27 / 20⟩ (1 / 10) ∧ T'.curve = sphere ⟨1 / 2, -7 / 20⟩ (1 / 10) ∧
      T.IsIsotopic T' := by
  have hR : ∀ z ∈ sphere (⟨1 / 2, 27 / 20⟩ : ℂ) (1 / 10),
      Complex.normSq (z - ⟨1 / 2, 1 / 2⟩) ∈ Icc (9 / 16 : ℝ) (15 / 16) := fun z hz => by
    rw [mem_sphere, Complex.dist_eq, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hz
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    have h1 := abs_le_of_sq_le_sq' (a := z.im - 27 / 20) (b := 1 / 10)
      (by nlinarith [sq_nonneg (z.re - 1 / 2)]) (by norm_num)
    constructor <;> nlinarith [h1.1, h1.2]
  obtain ⟨T, hT⟩ := exists_curve_eq_sphere (c := ⟨1 / 2, 27 / 20⟩) (r := 1 / 10) (s := false)
    (t := false) (by norm_num)
    (fun z hz => mem_annulus_of_normSq_sub ⟨by linarith [(hR z hz).1], by linarith [(hR z hz).2]⟩)
    (iff_of_false (fun h => by
      rw [Complex.dist_eq, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm,
        Complex.normSq_apply] at h
      norm_num at h) (by decide))
    (iff_of_false (fun h => by
      rw [Complex.dist_eq, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm,
        Complex.normSq_apply] at h
      norm_num at h) (by decide))
  obtain ⟨T', hT', h⟩ := exists_isIsotopic_reflection T (by rwa [hT])
  refine ⟨T, T', hT, ?_, h⟩
  rw [hT', hT]
  have h1 : ∀ z : ℂ, dist (1 + Complex.I - z) ⟨1 / 2, -7 / 20⟩ = dist z ⟨1 / 2, 27 / 20⟩ := by
    intro z
    have h2 : 1 + Complex.I - z - ⟨1 / 2, -7 / 20⟩ = -(z - ⟨1 / 2, 27 / 20⟩) := by
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.I_re, Complex.neg_re]
        ring
      · simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.I_im, Complex.neg_im]
        ring
    rw [Complex.dist_eq, h2, norm_neg, Complex.dist_eq]
  ext z
  rw [mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [mem_sphere, h1]
  · exact fun hz => ⟨1 + Complex.I - z, by rwa [mem_sphere, ← h1, sub_sub_cancel],
      sub_sub_cancel _ _⟩

/-- Non-example. A diffeomorphism of the plane that preserves the annulus and fixes its boundary
may carry a tangle to one that is not isotopic to it: the full twist about the hole. -/
theorem exists_not_isIsotopic_image : ∃ (T T' : GeometricTangle (.marked 1) (.marked 1))
    (Φ Ψ : ℂ → ℂ), ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧ Function.LeftInverse Ψ Φ ∧
      Function.RightInverse Ψ Φ ∧ MapsTo Φ (annulus 1 1) (annulus 1 1) ∧
      MapsTo Ψ (annulus 1 1) (annulus 1 1) ∧ EqOn Φ id (frontier (annulus 1 1)) ∧
      T'.curve = Φ '' T.curve ∧ ¬T.IsIsotopic T' :=
  ⟨radial 1, map (a := .marked 1) (b := .marked 1) isDiffeoRelBoundary_fullTwist (radial 1),
    fullTwist, fullTwistInv, isDiffeoRelBoundary_fullTwist.contDiff,
    isDiffeoRelBoundary_fullTwist.contDiff_inv, isDiffeoRelBoundary_fullTwist.left_inv,
    isDiffeoRelBoundary_fullTwist.right_inv, isDiffeoRelBoundary_fullTwist.mapsTo,
    isDiffeoRelBoundary_fullTwist.mapsTo_inv, isDiffeoRelBoundary_fullTwist.eqOn, rfl,
    not_isIsotopic_fullTwist⟩

/-- Non-example. Two concentric circles round the hole of `A_{0,0}` are not isotopic to two
concentric circles next to the hole: an isotopy of the annulus does not cross the hole. -/
theorem exists_not_isIsotopic_concentric : ∃ T T' : GeometricTangle (.empty true) (.empty true),
    T.curve = sphere ⟨1 / 2, 1 / 2⟩ (3 / 4) ∪ sphere ⟨1 / 2, 1 / 2⟩ (9 / 10) ∧
      T'.curve = sphere ⟨1 / 2, 27 / 20⟩ (1 / 10) ∪ sphere ⟨1 / 2, 27 / 20⟩ (3 / 25) ∧
        ¬T.IsIsotopic T' := by
  have hlt : ∀ {z c : ℂ} {r : ℝ}, 0 < r → (dist z c < r ↔
      (z.re - c.re) * (z.re - c.re) + (z.im - c.im) * (z.im - c.im) < r ^ 2) := fun hr => by
    rw [Complex.dist_eq, ← sq_lt_sq₀ (norm_nonneg _) hr.le, Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im]
  have hgt : ∀ {z c : ℂ} {r : ℝ}, 0 < r → (r < dist z c ↔
      r ^ 2 < (z.re - c.re) * (z.re - c.re) + (z.im - c.im) * (z.im - c.im)) := fun hr => by
    rw [Complex.dist_eq, ← sq_lt_sq₀ hr.le (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im]
  have heq : ∀ {z c : ℂ} {r : ℝ}, 0 < r → (z ∈ sphere c r ↔
      (z.re - c.re) * (z.re - c.re) + (z.im - c.im) * (z.im - c.im) = r ^ 2) := fun hr => by
    rw [mem_sphere, Complex.dist_eq, ← sq_eq_sq₀ (norm_nonneg _) hr.le, Complex.sq_norm,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  obtain ⟨T, hT⟩ := exists_curve_eq_spheres (c := ⟨1 / 2, 1 / 2⟩) (r := 3 / 4) (r' := 9 / 10)
    (by norm_num) (by norm_num) (by
      rintro z (hz | hz) <;> refine mem_annulus_of_normSq_sub ?_ <;>
      · rw [heq (by norm_num)] at hz
        rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hz]
        norm_num)
    (Or.inl (by rw [hlt (by norm_num)]; norm_num)) (Or.inr (by rw [hgt (by norm_num)]; norm_num))
  obtain ⟨T', hT'⟩ := exists_curve_eq_spheres (c := ⟨1 / 2, 27 / 20⟩) (r := 1 / 10) (r' := 3 / 25)
    (by norm_num) (by norm_num) (by
      rintro z (hz | hz) <;> refine mem_annulus_of_normSq_sub ?_ <;>
      · rw [heq (by norm_num)] at hz
        simp only at hz
        rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        have h1 := abs_le_of_sq_le_sq' (a := z.im - 27 / 20) (b := 3 / 25)
          (by nlinarith [sq_nonneg (z.re - 1 / 2)]) (by norm_num)
        constructor <;> nlinarith [h1.1, h1.2])
    (Or.inr (by rw [hgt (by norm_num)]; norm_num)) (Or.inr (by rw [hgt (by norm_num)]; norm_num))
  refine ⟨T, T', hT, hT', ?_⟩
  rintro ⟨H, hH, h1⟩
  obtain ⟨hb, ⟨K, hK, hl⟩, hf⟩ := hH.2.2 1 ⟨zero_le_one, le_rfl⟩
  have hA : ∀ {z : ℂ}, z ∈ annulus 0 0 ↔ _ := fun {z} =>
    mem_annulus' (a := 3 / 2) (b := 3 / 2) (d := 1) (by norm_num) (by norm_num) (by norm_num)
  have hfix : ∀ z ∈ frontier (annulus 0 0), K z = z := fun z hz => by
    have h2 : H 1 z = z := hf hz
    have h3 := hl ((isClosed_annulus 0 0).frontier_subset hz)
    rwa [h2] at h3
  -- the segment between the corners, which avoids the second tangle
  have hS : ∀ z ∈ segment ℝ (0 : ℂ) ⟨-1 / 2, -1 / 2⟩, z ∈ annulus 0 0 \ T'.curve := by
    rw [segment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    have h2 : (0 : ℂ) + t • (⟨-1 / 2, -1 / 2⟩ - 0) = ⟨-(t / 2), -(t / 2)⟩ := by
      apply Complex.ext <;>
      · simp only [zero_add, sub_zero, Complex.real_smul, Complex.re_ofReal_mul,
          Complex.im_ofReal_mul]
        ring
    simp only [h2]
    rw [hT']
    refine ⟨hA.2 ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun h => ?_⟩, ?_⟩
    · linarith [ht.2]
    · linarith [ht.1]
    · linarith [ht.2]
    · linarith [ht.1]
    · linarith [h.1.1, ht.1]
    · rintro (h | h) <;> rw [heq (by norm_num)] at h <;> nlinarith [ht.1, ht.2]
  have hcont : ContinuousOn (fun z => dist (K z) ⟨1 / 2, 1 / 2⟩)
      (segment ℝ (0 : ℂ) ⟨-1 / 2, -1 / 2⟩) :=
    continuous_dist.comp_continuousOn
      ((hK.continuousOn.mono fun z hz => (hS z hz).1).prodMk continuousOn_const)
  obtain ⟨z, hz, hz'⟩ := (convex_segment (0 : ℂ) ⟨-1 / 2, -1 / 2⟩).isPreconnected.intermediate_value
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) hcont (show (3 / 4 : ℝ) ∈ Icc _ _ by
      rw [hfix 0 (by rw [mem_frontier_annulus]; norm_num),
        hfix ⟨-1 / 2, -1 / 2⟩ (by rw [mem_frontier_annulus]; norm_num)]
      exact ⟨((hlt (by norm_num)).2 (by norm_num)).le, ((hgt (by norm_num)).2 (by norm_num)).le⟩)
  obtain ⟨w, hw, rfl⟩ := hb.surjOn (hS z hz).1
  simp only [hl hw] at hz'
  refine (hS _ hz).2 (h1 ▸ mem_image_of_mem _ ?_)
  rw [hT]
  exact Or.inl hz'

/-- Non-example. One circle is not isotopic to two. -/
theorem exists_not_isIsotopic_two_circles : ∃ T T' : GeometricTangle (.empty true) (.empty true),
    T.curve = sphere ⟨1 / 2, 27 / 20⟩ (3 / 25) ∧
      T'.curve = sphere ⟨1 / 2, 27 / 20⟩ (1 / 10) ∪ sphere ⟨1 / 2, 27 / 20⟩ (3 / 25) ∧
        ¬T.IsIsotopic T' ∧ ¬T'.IsIsotopic T := by
  have hout : ∀ {z : ℂ}, z.im ≤ 0 → ¬dist z ⟨1 / 2, 27 / 20⟩ < 3 / 25 := fun {z} hz h => by
    rw [Complex.dist_eq] at h
    have h1 := (Complex.abs_im_le_norm (z - ⟨1 / 2, 27 / 20⟩)).trans_lt h
    rw [Complex.sub_im, abs_lt] at h1
    norm_num at h1
    linarith [h1.1]
  obtain ⟨-, T', -, hT', -⟩ := exists_not_isIsotopic_concentric
  have hT'' : sphere (⟨1 / 2, 27 / 20⟩ : ℂ) (3 / 25) ⊆ annulus 0 0 \ frontier (annulus 0 0) := by
    have h1 : T'.curve ∩ frontier (annulus 0 0) = ∅ :=
      (curve_inter_frontier T').trans annulusMarks_zero_zero
    intro z hz
    have hz' : z ∈ T'.curve := hT' ▸ Or.inr hz
    exact ⟨curve_subset_annulus T' hz', fun hf => (h1 ▸ ⟨hz', hf⟩ : z ∈ (∅ : Set ℂ))⟩
  obtain ⟨T, hT⟩ := exists_curve_eq_sphere (s := false) (t := false) (by norm_num) hT''
    (iff_of_false (hout le_rfl) (by decide)) (iff_of_false (hout (by norm_num)) (by decide))
  have key : ¬T'.IsIsotopic (swap T) := fun h => by
    obtain ⟨e⟩ := nonempty_homeomorph_of_isIsotopic h
    have h1 : IsPreconnected (swap T).curve := by
      rw [show (swap T).curve = T.curve from rfl, hT]
      exact isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) _ _
    have h2 : IsPreconnected T'.curve := by
      have := isPreconnected_iff_preconnectedSpace.1 h1
      have h3 := isPreconnected_range (continuous_subtype_val.comp e.symm.continuous)
      rwa [range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_coe] at h3
    have hd : ∀ r : ℝ, 0 < r → dist (⟨1 / 2 + r, 27 / 20⟩ : ℂ) ⟨1 / 2, 27 / 20⟩ = r := by
      intro r hr
      rw [Complex.dist_eq, ← sq_eq_sq₀ (norm_nonneg _) hr.le, Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have h3 := h2.intermediate_value (f := fun z => dist z ⟨1 / 2, 27 / 20⟩)
      (a := ⟨1 / 2 + 1 / 10, 27 / 20⟩) (b := ⟨1 / 2 + 3 / 25, 27 / 20⟩)
      (hT' ▸ Or.inl (hd _ (by norm_num))) (hT' ▸ Or.inr (hd _ (by norm_num))) (by fun_prop)
    simp only [hd (1 / 10) (by norm_num), hd (3 / 25) (by norm_num)] at h3
    obtain ⟨z, hz, hz'⟩ := h3 (show (11 / 100 : ℝ) ∈ Icc _ _ by norm_num)
    simp only at hz'
    rw [hT', mem_union, mem_sphere, mem_sphere, hz'] at hz
    norm_num at hz
  exact ⟨swap T, T', hT, hT', fun h => key (isIsotopic_symm h), key⟩

/-- Non-example. Turning a disc about its centre moves its boundary. -/
theorem not_isIsotopyRelBoundary_rotation :
    ¬IsIsotopyRelBoundary (closedBall 0 1) fun t z => Complex.exp (t * Complex.I) * z := fun h => by
  have h1 : Complex.exp ((1 : ℝ) * Complex.I) * 1 = 1 :=
    (h.2.2 1 ⟨zero_le_one, le_rfl⟩).2.2 (x := 1) (by
      rw [frontier_closedBall _ one_ne_zero]
      simp)
  have h2 := congrArg Complex.im h1
  rw [mul_one, Complex.exp_ofReal_mul_I_im, Complex.one_im] at h2
  exact (Real.sin_pos_of_pos_of_le_one one_pos le_rfl).ne' h2

/-- Non-example. Deforming the identity to the map `x ↦ x ^ 3` in the first coordinate is no isotopy
of the plane: the inverse of this map is not smooth. -/
theorem not_isIsotopyRelBoundary_cube :
    ¬IsIsotopyRelBoundary univ fun t z => ⟨(1 - t) * z.re + t * z.re ^ 3, z.im⟩ := fun h => by
  obtain ⟨-, ⟨K, hK, hl⟩, -⟩ := h.2.2 1 ⟨zero_le_one, le_rfl⟩
  have h1 : ∀ x : ℝ, K ((x ^ 3 : ℝ) : ℂ) = x := fun x => by
    have h2 := hl (mem_univ (x : ℂ))
    simp only [sub_self, zero_mul, zero_add, one_mul, Complex.ofReal_re, Complex.ofReal_im] at h2
    exact h2
  have h2 : HasDerivAt (fun x : ℝ => ((x ^ 3 : ℝ) : ℂ)) 0 0 := by
    simpa using (hasDerivAt_pow 3 (0 : ℝ)).ofReal_comp
  have h3 : DifferentiableAt ℝ K (((0 : ℝ) ^ 3 : ℝ) : ℂ) :=
    (contDiffOn_univ.1 hK).differentiable (by simp) _
  have h4 := h3.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => ((x ^ 3 : ℝ) : ℂ)) (0 : ℝ) h2
  rw [map_zero, Function.comp_def, funext h1] at h4
  exact one_ne_zero ((Complex.ofRealCLM.hasDerivAt (x := 0)).unique h4)

end ComparisonTheorems.AnnularIsotopy.GeometricTangleTests
