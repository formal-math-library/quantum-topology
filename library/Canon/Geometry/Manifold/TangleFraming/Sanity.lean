import Canon.Geometry.Manifold.TangleFraming
import Canon.Geometry.Manifold.Bordism.TwoBordism.Core
import Canon.Lemmas.Manifold.StrandFraming
import Canon.Lemmas.Manifold.QuadrantSheet
import Canon.Lemmas.VectorBundle.FramingOrientation

/-!
# Tests for framings of tangles

* Tangles.  A straight segment in `ℝ^(1 + k)`, parametrised by the compact interval with its two
  corners, is a 1-tangle exactly when it is not reduced to a point, lies in the cube and has its
  two ends where the last coordinate is `0` or `1`.  So the vertical strand of the square is a
  1-tangle in 2 dimensions, a vertical strand of the cube is a 1-tangle in 3 dimensions, and a
  strand across the square, a strand that stops inside the square and a strand outside the
  square are not.  A curve with a stationary point is not a tangle.  A point of the cube is a
  0-tangle, and so are two distinct points of the cube, but not two points sent to the same
  point.
* A tangle of dimension two.  The sheet `(s, t) ↦ (s / (1 + s), t / (1 + t), 0)` of the quadrant
  `[0, ∞)²` is a 2-tangle in 3 dimensions: its edges lie where the last coordinate is `0` and
  its corner where the last two are.  A sheet of the same shape whose corner has second
  coordinate `a` is a tangle only for `a = 0` or `a = 1`: at a corner of codimension two each of
  the last two coordinates is `0` or `1`.
* Framings.  They are the homotopy classes of trivializations of the normal bundle, which has
  rank `k`.  Two trivializations in one class differ over every point by a linear automorphism
  of `ℝᵏ` of positive determinant, so a framing orients the normal spaces.  The vertical strand
  of the square has exactly two framings: the trivializations `(w, 0) ↦ s * w` with `s > 0` give
  one, those with `s < 0` the other.  A point of the interval has a framing.
-/

namespace Manifold.TangleFraming.Sanity

open Bundle Module Set

open scoped Manifold ContDiff Topology

/-! ### Tangles of dimension one -/

/-- The straight segment from `a` to `a + e` in `ℝ^(1 + k)`, parametrised by the interval
`[0, 1]`, is a 1-tangle in `1 + k` dimensions exactly when its two ends are distinct, they lie
in the cube, and the last coordinate of each of them is `0` or `1`.  The interval has the charts
`t ↦ t` and `t ↦ 1 - t` in `[0, ∞)`, so its corners of codimension one are its two ends. -/
theorem isTangle_segment_iff (k : ℕ) (a e : EuclideanSpace ℝ (Fin (1 + k))) :
    IsTangle 1 k (QuadrantArc.segment a e) ↔
      e ≠ 0 ∧ (∀ i, a i ∈ Icc (0 : ℝ) 1) ∧ (∀ i, (a + e) i ∈ Icc (0 : ℝ) 1) ∧
        ∀ i : Fin (1 + k), i.val = k →
          (a i = 0 ∨ a i = 1) ∧ ((a + e) i = 0 ∨ (a + e) i = 1) := by
  obtain ⟨p₀, p₁, h₀, h₁⟩ := QuadrantArc.exists_ne
  have e₀ : QuadrantArc.segment a e p₀ = a := by
    rw [QuadrantArc.segment_apply, h₀, zero_smul, add_zero]
  have e₁ : QuadrantArc.segment a e p₁ = a + e := by
    rw [QuadrantArc.segment_apply, h₁, one_smul]
  constructor
  · rintro ⟨-, -, himm, hcube, hcorner⟩
    have hc := (QuadrantArc.corner_iff _).1 hcorner
    refine ⟨(QuadrantArc.injective_mfderiv_segment_iff a e p₀).1 (himm p₀), fun i => ?_,
      fun i => ?_, fun i hi => ⟨?_, ?_⟩⟩
    · rw [← e₀]
      exact hcube p₀ i
    · rw [← e₁]
      exact hcube p₁ i
    · rw [← e₀]
      exact hc p₀ (Or.inl h₀) i hi
    · rw [← e₁]
      exact hc p₁ (Or.inr h₁) i hi
  · rintro ⟨he, ha, hae, hends⟩
    refine ⟨QuadrantArc.contMDiff_segment a e, QuadrantArc.isEmbedding_segment a he,
      fun p => (QuadrantArc.injective_mfderiv_segment_iff a e p).2 he, fun p i => ?_,
      (QuadrantArc.corner_iff _).2 fun p hp i hi => ?_⟩
    · have h0 := (QuadrantArc.toIcc p).2.1
      have h1 := (QuadrantArc.toIcc p).2.2
      have h2 := ha i
      have h3 : a i + e i ∈ Icc (0 : ℝ) 1 := hae i
      have hv : QuadrantArc.segment a e p i = a i + (QuadrantArc.toIcc p : ℝ) * e i := rfl
      rw [hv]
      constructor
      · nlinarith [h2.1, h3.1]
      · nlinarith [h2.2, h3.2]
    · rcases hp with hp | hp
      · have hv : QuadrantArc.segment a e p = a := by
          rw [QuadrantArc.segment_apply, hp, zero_smul, add_zero]
        rw [hv]
        exact (hends i hi).1
      · have hv : QuadrantArc.segment a e p = a + e := by
          rw [QuadrantArc.segment_apply, hp, one_smul]
        rw [hv]
        exact (hends i hi).2

/-- The vertical strand `t ↦ (c, t)`, `0 ≤ t ≤ 1`, is a 1-tangle in 2 dimensions exactly when
it lies in the unit square, that is, when `0 ≤ c ≤ 1`: its ends `(c, 0)` and `(c, 1)` are on
the bottom and top edges. -/
theorem isTangle_strand_iff (c : ℝ) : IsTangle 1 1 (QuadrantArc.strand c) ↔ c ∈ Icc (0 : ℝ) 1 := by
  unfold QuadrantArc.strand
  rw [isTangle_segment_iff]
  constructor
  · rintro ⟨-, h, -, -⟩
    simpa using h 0
  · intro hc
    refine ⟨QuadrantArc.direction_ne_zero, fun i => ?_, fun i => ?_, fun i hi => ?_⟩
    · fin_cases i
      · simpa using hc
      · simp
    · fin_cases i
      · simpa using hc
      · simp
    · obtain rfl : i = 1 := Fin.ext hi
      simp

/-- Example: the vertical strand `t ↦ (1/2, t)` through the middle of the unit square is a
1-tangle in 2 dimensions. -/
theorem isTangle_strand : IsTangle 1 1 (QuadrantArc.strand (1 / 2)) :=
  (isTangle_strand_iff _).2 ⟨by norm_num, by norm_num⟩

/-- Non-example: the vertical strand `t ↦ (2, t)` is not a tangle, because it is outside the
unit square. -/
theorem not_isTangle_strand_outside : ¬ IsTangle 1 1 (QuadrantArc.strand 2) := fun h => by
  have := ((isTangle_strand_iff _).1 h).2
  norm_num at this

/-- Example: the same strand run from the top edge to the bottom edge, `t ↦ (1/2, 1 - t)`, is a
1-tangle in 2 dimensions. -/
theorem isTangle_segment_down :
    IsTangle 1 1 (QuadrantArc.segment (!₂[1 / 2, 1] : EuclideanSpace ℝ (Fin (1 + 1)))
      !₂[0, -1]) := by
  rw [isTangle_segment_iff]
  refine ⟨fun h => ?_, fun i => ?_, fun i => ?_, fun i hi => ?_⟩
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (1 + 1)) => v 1) h
    simp at h1
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num
  · obtain rfl : i = 1 := Fin.ext hi
    simp

/-- Example: the vertical strand `t ↦ (1/2, 1/2, t)` of the unit cube is a 1-tangle in 3
dimensions, the kind of tangle of knot theory. -/
theorem isTangle_segment_cube :
    IsTangle 1 2 (QuadrantArc.segment (!₂[1 / 2, 1 / 2, 0] : EuclideanSpace ℝ (Fin (1 + 2)))
      !₂[0, 0, 1]) := by
  rw [isTangle_segment_iff]
  refine ⟨fun h => ?_, fun i => ?_, fun i => ?_, fun i hi => ?_⟩
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (1 + 2)) => v 2) h
    simp at h1
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num
  · obtain rfl : i = 2 := Fin.ext hi
    simp

/-- Non-example: the strand `t ↦ (t, 1/2)` across the unit square, from its left edge to its
right edge, is not a tangle: at its ends the first coordinate is `0` or `1`, but the condition
on corners of codimension one is on the last coordinate. -/
theorem not_isTangle_segment_across :
    ¬ IsTangle 1 1 (QuadrantArc.segment (!₂[0, 1 / 2] : EuclideanSpace ℝ (Fin (1 + 1)))
      !₂[1, 0]) := by
  rw [isTangle_segment_iff]
  rintro ⟨-, -, -, h⟩
  have h1 := (h 1 rfl).1
  norm_num at h1

/-- Non-example: the strand `t ↦ (1/2, t/2)`, which starts on the bottom edge of the unit square
and stops in the middle of the square, is not a tangle. -/
theorem not_isTangle_segment_short :
    ¬ IsTangle 1 1 (QuadrantArc.segment (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin (1 + 1)))
      !₂[0, 1 / 2]) := by
  rw [isTangle_segment_iff]
  rintro ⟨-, -, -, h⟩
  have h1 := (h 1 rfl).2
  norm_num at h1

/-- Non-example: a constant map of the interval, here to the point `(1/2, 0)` of the bottom
edge, is not a tangle: it is not an embedding. -/
theorem not_isTangle_segment_zero :
    ¬ IsTangle 1 1 (QuadrantArc.segment (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin (1 + 1))) 0) := by
  rw [isTangle_segment_iff]
  exact fun h => h.1 rfl

/-- Non-example: the curve `t ↦ (1/2, t²)` has the same image as the vertical strand and is a
smooth homeomorphism onto it, but it is not a tangle, because its differential vanishes at
`t = 0`. -/
theorem not_isTangle_curve_sq :
    ¬ IsTangle 1 1 (QuadrantArc.curve fun s : ℝ =>
      (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin (1 + 1))) + s ^ 2 • !₂[0, 1]) := by
  rintro ⟨-, -, himm, -, -⟩
  obtain ⟨p₀, -, h₀, -⟩ := QuadrantArc.exists_ne
  have hd : HasDerivAt (fun s : ℝ =>
      (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin (1 + 1))) + s ^ 2 • !₂[0, 1])
      (((2 : ℕ) * (QuadrantArc.toIcc p₀ : ℝ) ^ (2 - 1) * 1) •
        (!₂[0, 1] : EuclideanSpace ℝ (Fin (1 + 1)))) (QuadrantArc.toIcc p₀ : ℝ) :=
    (((hasDerivAt_id (QuadrantArc.toIcc p₀ : ℝ)).pow 2).smul_const _).const_add _
  have h := (QuadrantArc.injective_mfderiv_curve_iff hd.differentiableAt).1 (himm p₀)
  rw [hd.deriv, h₀] at h
  simp at h

/-! ### Tangles of dimension zero -/

/-- A point `c` of `ℝᵏ` is a 0-tangle in `k` dimensions exactly when it lies in the cube: a
point has no corners, so there is no other condition. -/
theorem isTangle_point_iff (k : ℕ) (c : EuclideanSpace ℝ (Fin (0 + k))) :
    IsTangle 0 k (fun _ : EuclideanQuadrant 0 => c) ↔ ∀ i, c i ∈ Icc (0 : ℝ) 1 := by
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun a b => by
    ext i
    exact i.elim0⟩
  have hq : Subsingleton (EuclideanQuadrant 0) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  constructor
  · rintro ⟨-, -, -, hcube, -⟩ i
    exact hcube ⟨0, fun i => i.elim0⟩ i
  · intro hc
    refine ⟨contMDiff_const, Topology.IsEmbedding.of_subsingleton _,
      fun p a b _ => hsub.elim a b, fun _ i => hc i, fun φ _ p _ i hi => ?_⟩
    have hi2 := i.2
    simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty] at hi
    omega

/-- Two points `a` and `b` of `ℝᵏ` form a 0-tangle in `k` dimensions, parametrised by a space of
two points, exactly when they are distinct and lie in the cube. -/
theorem isTangle_two_points_iff (k : ℕ) (a b : EuclideanSpace ℝ (Fin (0 + k))) :
    IsTangle 0 k
        (Sum.elim (fun _ : EuclideanQuadrant 0 => a) (fun _ : EuclideanQuadrant 0 => b)) ↔
      a ≠ b ∧ (∀ i, a i ∈ Icc (0 : ℝ) 1) ∧ ∀ i, b i ∈ Icc (0 : ℝ) 1 := by
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun a b => by
    ext i
    exact i.elim0⟩
  have hq : Subsingleton (EuclideanQuadrant 0) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  have hfin : Finite (EuclideanQuadrant 0) := Finite.of_subsingleton
  constructor
  · rintro ⟨-, hemb, -, hcube, -⟩
    refine ⟨fun hab => ?_, fun i => hcube (Sum.inl ⟨0, fun i => i.elim0⟩) i,
      fun i => hcube (Sum.inr ⟨0, fun i => i.elim0⟩) i⟩
    exact Sum.inl_ne_inr (hemb.injective (a₁ := Sum.inl ⟨0, fun i => i.elim0⟩)
      (a₂ := Sum.inr ⟨0, fun i => i.elim0⟩) hab)
  · rintro ⟨hab, ha, hb⟩
    refine ⟨contMDiff_const.sumElim contMDiff_const, ?_, fun p u v _ => hsub.elim u v, ?_,
      fun φ _ p _ i hi => ?_⟩
    · refine (Continuous.isClosedEmbedding (continuous_const.sumElim continuous_const)
        ?_).isEmbedding
      rintro (x | x) (y | y) h
      · rw [Subsingleton.elim x y]
      · exact absurd h hab
      · exact absurd h.symm hab
      · rw [Subsingleton.elim x y]
    · rintro (x | x) i
      · exact ha i
      · exact hb i
    · have hi2 := i.2
      simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty] at hi
      omega

/-- Non-example: two points sent to the same point of the interval are not a 0-tangle: the map
is smooth, its differentials are injective and its image lies in the interval, but it is not an
embedding. -/
theorem not_isTangle_two_points_same (c : EuclideanSpace ℝ (Fin (0 + 1))) :
    ¬ IsTangle 0 1
      (Sum.elim (fun _ : EuclideanQuadrant 0 => c) (fun _ : EuclideanQuadrant 0 => c)) :=
  fun h => ((isTangle_two_points_iff 1 c c).1 h).1 rfl

/-! ### A tangle of dimension two -/

/-- The number of vanishing coordinates of a point of the quadrant `[0, ∞)²` is at most two, and
it is two only at the corner. -/
theorem card_filter_quadrant_eq_two_iff (p : EuclideanQuadrant 2) :
    (Finset.univ.filter fun l : Fin 2 => p.1 l = 0).card = 2 ↔ p.1 0 = 0 ∧ p.1 1 = 0 := by
  constructor
  · intro h
    have h2 : (Finset.univ.filter fun l : Fin 2 => p.1 l = 0) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [h]; rfl)
    have hmem : ∀ l : Fin 2, l ∈ Finset.univ.filter fun l : Fin 2 => p.1 l = 0 := fun l => by
      rw [h2]
      exact Finset.mem_univ l
    exact ⟨(Finset.mem_filter.1 (hmem 0)).2, (Finset.mem_filter.1 (hmem 1)).2⟩
  · rintro ⟨h0, h1⟩
    have h2 : (Finset.univ.filter fun l : Fin 2 => p.1 l = 0) = Finset.univ :=
      Finset.filter_true_of_mem fun l _ => by fin_cases l <;> assumption
    rw [h2]
    rfl

/-- **A 2-tangle in 3 dimensions.**  The sheet `(s, t) ↦ (s / (1 + s), t / (1 + t), 0)` of the
quadrant `[0, ∞)²` is a 2-tangle in the cube: its two edges, the corners of codimension one, lie
where the last coordinate is `0`, and its corner of codimension two goes to the origin, where
the last two coordinates are `0`. -/
theorem isTangle_sheet : IsTangle 2 1 (QuadrantSheet.sheet 0 1) := by
  refine ⟨QuadrantSheet.contMDiff_sheet 0 1, QuadrantSheet.isEmbedding_sheet 0 one_ne_zero,
    QuadrantSheet.injective_mfderiv_sheet 0 one_ne_zero, fun p i => ?_, ?_⟩
  · have h0 := p.2 0
    have h1 := p.2 1
    have key : ∀ u : ℝ, 0 ≤ u → u / (1 + u) ∈ Icc (0 : ℝ) 1 := fun u hu =>
      ⟨div_nonneg hu (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    fin_cases i
    · exact key _ h0
    · change (0 : ℝ) + 1 * (p.1 1 / (1 + p.1 1)) ∈ Icc (0 : ℝ) 1
      rw [zero_add, one_mul]
      exact key _ h1
    · exact ⟨le_rfl, zero_le_one⟩
  · intro φ hφ p _ i hi
    obtain rfl := chartedSpaceSelf_atlas.1 hφ
    have hcard : (Finset.univ.filter fun l : Fin 2 => p.1 l = 0).card ≤ 2 :=
      (Finset.card_filter_le _ _).trans (by simp)
    fin_cases i
    · exact absurd hi (by simp only [OpenPartialHomeomorph.refl_apply, id_eq]; omega)
    · left
      have h2 : (Finset.univ.filter fun l : Fin 2 => p.1 l = 0).card = 2 := by
        simp only [OpenPartialHomeomorph.refl_apply, id_eq] at hi
        have : (1 : Fin (2 + 1)).val = 1 := rfl
        omega
      obtain ⟨-, h1⟩ := (card_filter_quadrant_eq_two_iff p).1 h2
      change (0 : ℝ) + 1 * (p.1 1 / (1 + p.1 1)) = 0
      rw [h1]
      norm_num
    · left
      rfl

/-- **The corner of codimension two.**  If a sheet `(s, t) ↦ (s / (1 + s), a + b t / (1 + t), 0)`
of the quadrant is a 2-tangle in 3 dimensions, then the second coordinate `a` of the image of
its corner is `0` or `1`: at a corner of codimension two each of the last two coordinates is `0`
or `1`, not only the last one. -/
theorem eq_zero_or_eq_one_of_isTangle_sheet (a b : ℝ)
    (h : IsTangle 2 1 (QuadrantSheet.sheet a b)) : a = 0 ∨ a = 1 := by
  obtain ⟨-, -, -, -, hcorner⟩ := h
  let o : EuclideanQuadrant 2 := ⟨0, fun _ => le_rfl⟩
  have h2 : (Finset.univ.filter fun l : Fin 2 => o.1 l = 0).card = 2 :=
    (card_filter_quadrant_eq_two_iff o).2 ⟨rfl, rfl⟩
  have h := hcorner _ (chartedSpaceSelf_atlas.2 rfl) o (mem_univ _) 1 (by
    simp only [OpenPartialHomeomorph.refl_apply, id_eq]
    rw [h2]
    rfl)
  have h1 : QuadrantSheet.sheet a b o 1 = a := by
    change a + b * ((0 : ℝ) / (1 + 0)) = a
    norm_num
  rwa [h1] at h

/-- The sheet whose corner goes to `(0, 1/3, 0)` is not a tangle, although all its boundary
points have last coordinate `0`. -/
theorem not_isTangle_sheet_third : ¬ IsTangle 2 1 (QuadrantSheet.sheet (1 / 3) (1 / 3)) :=
  fun h => by
    rcases eq_zero_or_eq_one_of_isTangle_sheet _ _ h with h | h <;> norm_num at h

/-! ### Framings -/

section General

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]
  [IsManifold (modelWithCornersEuclideanQuadrant n) ∞ M]
  {f : M → EuclideanSpace ℝ (Fin (n + k))}

/-- The corners of a tangle in terms of the depth of a point of a manifold with corners
(`ChartedSpace.cornerIndex`, the number of vanishing coordinates in the chart at the point): at
a point of depth `j` of a tangle, each of the last `j` coordinates is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_cornerIndex (hf : IsTangle n k f) (p : M) (i : Fin (n + k))
    (hi : n + k ≤ i.val + ChartedSpace.cornerIndex (m := n) p) : f p i = 0 ∨ f p i = 1 :=
  hf.2.2.2.2 _ (chart_mem_atlas (EuclideanQuadrant n) p) p (mem_chart_source _ p) i hi

/-- Every framing of a tangle is represented by a trivialization of its normal bundle. -/
theorem exists_mk_eq (hf : IsTangle n k f) (x : TangleFraming n k f hf) : ∃ φ, mk φ = x :=
  Quotient.exists_rep x

/-- Two trivializations of the normal bundle of a tangle represent the same framing exactly when
they are homotopic through trivializations (`Bundle.Framing.Homotopic`). -/
theorem mk_eq_mk_iff (hf : IsTangle n k f)
    (φ ψ : Bundle.Framing ℝ (EuclideanSpace ℝ (Fin k))
      (NormalBundle (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)))
        f)) :
    (mk φ : TangleFraming n k f hf) = mk ψ ↔
      Bundle.Framing.Homotopic ℝ (EuclideanSpace ℝ (Fin k))
        (NormalBundle (modelWithCornersEuclideanQuadrant n)
          𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) f) φ ψ :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

/-- **A framing orients the normal spaces.**  Two trivializations `φ`, `ψ` of the normal bundle
of a tangle that represent the same framing differ over every point `p` by a linear automorphism
`w ↦ ψ_p (φ_p⁻¹ w)` of `ℝᵏ` of positive determinant.  So a framing carries the standard
orientation of `ℝᵏ` to one orientation of each normal space, whichever trivialization represents
it; with the standard orientation of the cube this is the orientation of the tangle. -/
theorem exists_det_pos_of_mk_eq_mk (hf : IsTangle n k f)
    {φ ψ : Bundle.Framing ℝ (EuclideanSpace ℝ (Fin k))
      (NormalBundle (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)))
        f)}
    (h : (mk φ : TangleFraming n k f hf) = mk ψ) (p : M) :
    ∃ A : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k),
      (∀ w, A w =
        (ψ.toTrivialization (φ.toTrivialization.toOpenPartialHomeomorph.symm (p, w))).2) ∧
        0 < LinearMap.det (A : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) :=
  Bundle.Framing.exists_det_pos_of_homotopic (Quotient.exact h) p

/-- The normal bundle of an `n`-tangle in `n + k` dimensions has rank `k`: its fibres, the
normal spaces of the tangle, have dimension `k`. -/
theorem finrank_normalBundle (hf : IsTangle n k f) (p : M) :
    finrank ℝ (NormalBundle (modelWithCornersEuclideanQuadrant n)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) f p) = k := by
  obtain ⟨-, -, himm, -, -⟩ := hf
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + k)),
      L = mfderiv (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k))) f p :=
    ⟨_, rfl⟩
  have hinj : Function.Injective L := hL ▸ himm p
  have h := Submodule.finrank_add_finrank_orthogonal
    (LinearMap.range (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + k))))
  rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin] at h
  subst hL
  exact Nat.add_left_cancel h

end General

/-- Two of the trivializations `(w, 0) ↦ s * w` of the normal bundle of the vertical strand
`t ↦ (c, t)`, whose normal vectors are the horizontal vectors `(w, 0)`, represent the same
framing exactly when the factors `s` and `s'` have the same sign. -/
theorem mk_strandFraming_eq_iff (c : ℝ) (hf : IsTangle 1 1 (QuadrantArc.strand c)) {s s' : ℝ}
    (hs : s ≠ 0) (hs' : s' ≠ 0) :
    (mk (QuadrantArc.strandFraming c s hs) : TangleFraming 1 1 (QuadrantArc.strand c) hf) =
      mk (QuadrantArc.strandFraming c s' hs') ↔ 0 < s * s' := by
  rw [mk_eq_mk_iff]
  refine ⟨fun h => ?_, QuadrantArc.homotopic_strandFraming c hs hs'⟩
  by_contra hneg
  exact QuadrantArc.not_homotopic_strandFraming c hs hs'
    (lt_of_le_of_ne (not_lt.1 hneg) (mul_ne_zero hs hs')) h

/-- The trivialization `(w, 0) ↦ w` of the normal bundle of the strand `t ↦ (1/2, t)` and its
double `(w, 0) ↦ 2 w` are different trivializations that represent the same framing. -/
theorem mk_strandFraming_one_eq_two (hf : IsTangle 1 1 (QuadrantArc.strand (1 / 2))) :
    (mk (QuadrantArc.strandFraming (1 / 2) 1 one_ne_zero) :
      TangleFraming 1 1 (QuadrantArc.strand (1 / 2)) hf) =
      mk (QuadrantArc.strandFraming (1 / 2) 2 two_ne_zero) :=
  (mk_strandFraming_eq_iff _ hf _ _).2 (by norm_num)

/-- The trivialization `(w, 0) ↦ w` of the normal bundle of the strand `t ↦ (1/2, t)` and the
reflected one `(w, 0) ↦ -w` represent different framings. -/
theorem mk_strandFraming_one_ne_neg_one (hf : IsTangle 1 1 (QuadrantArc.strand (1 / 2))) :
    (mk (QuadrantArc.strandFraming (1 / 2) 1 one_ne_zero) :
      TangleFraming 1 1 (QuadrantArc.strand (1 / 2)) hf) ≠
      mk (QuadrantArc.strandFraming (1 / 2) (-1) (neg_ne_zero.2 one_ne_zero)) := fun h => by
  have := (mk_strandFraming_eq_iff _ hf _ _).1 h
  norm_num at this

/-- A framing of the vertical strand picks a side of it: every trivialization that represents
the framing of `(w, 0) ↦ w` is positive on the unit normal vector `(1, 0)`, at every point of
the strand.  With the orientation of the square, a side of the strand is an orientation of
it. -/
theorem pos_of_mk_eq_mk_strandFraming_one (c : ℝ) (hf : IsTangle 1 1 (QuadrantArc.strand c))
    (φ : Bundle.Framing ℝ (EuclideanSpace ℝ (Fin 1))
      (NormalBundle (modelWithCornersEuclideanQuadrant 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1)))
        (QuadrantArc.strand c)))
    (h : (mk φ : TangleFraming 1 1 (QuadrantArc.strand c) hf) =
      mk (QuadrantArc.strandFraming c 1 one_ne_zero)) (p : QuadrantArc) :
    0 < (φ.toTrivialization ⟨p, QuadrantArc.strandNormal c p⟩).2 0 := by
  rw [Bundle.Framing.snd_pos_iff_of_homotopic ((mk_eq_mk_iff hf _ _).1 h) p,
    QuadrantArc.strandFraming_strandNormal]
  exact one_pos

/-- The vertical strand has no other framing: every framing of it is the one of `(w, 0) ↦ w` or
the one of `(w, 0) ↦ -w`. -/
theorem eq_mk_strandFraming_one_or_neg_one (c : ℝ) (hf : IsTangle 1 1 (QuadrantArc.strand c))
    (x : TangleFraming 1 1 (QuadrantArc.strand c) hf) :
    x = mk (QuadrantArc.strandFraming c 1 one_ne_zero) ∨
      x = mk (QuadrantArc.strandFraming c (-1) (neg_ne_zero.2 one_ne_zero)) := by
  obtain ⟨φ, rfl⟩ := exists_mk_eq hf x
  rw [mk_eq_mk_iff, mk_eq_mk_iff]
  exact QuadrantArc.homotopic_strandFraming_one_or_neg_one c φ

/-- The vertical strand of the square has exactly two framings, one for each of its sides. -/
theorem card_tangleFraming_strand (c : ℝ) (hf : IsTangle 1 1 (QuadrantArc.strand c)) :
    Nat.card (TangleFraming 1 1 (QuadrantArc.strand c) hf) = 2 := by
  refine Nat.card_eq_two_iff.2 ⟨mk (QuadrantArc.strandFraming c 1 one_ne_zero),
    mk (QuadrantArc.strandFraming c (-1) (neg_ne_zero.2 one_ne_zero)), fun h => ?_, ?_⟩
  · have := (mk_strandFraming_eq_iff c hf _ _).1 h
    norm_num at this
  · refine Set.eq_univ_of_forall fun x => ?_
    rcases eq_mk_strandFraming_one_or_neg_one c hf x with h | h
    · exact Or.inl h
    · exact Or.inr h

/-- A point of the interval `[0, 1]` is a 0-tangle in 1 dimension whose normal bundle is the
line over the point, and it has a framing. -/
theorem nonempty_tangleFraming_point (c : EuclideanSpace ℝ (Fin (0 + 1)))
    (hf : IsTangle 0 1 (fun _ : EuclideanQuadrant 0 => c)) :
    Nonempty (TangleFraming 0 1 (fun _ : EuclideanQuadrant 0 => c) hf) :=
  ⟨mk (NormalBundle.framingOfConst c (ContinuousLinearEquiv.refl ℝ _))⟩

end Manifold.TangleFraming.Sanity
