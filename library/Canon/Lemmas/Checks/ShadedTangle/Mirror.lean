/-
Mirror images of shaded tangles and orientation-reversing diffeomorphisms.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Tangles
import Canon.PlanarAlgebra.Shaded.Dual

/-!
# Mirror images of shaded tangles

The mirror image `Picture.mirror` of a tangle in standard form is defined by a rule for lists of
slices, and a planar ∗-algebra has an involution that is compatible with it. In the sources the
mirror image is that of the picture, and the involution is compatible with all orientation-reversing
diffeomorphisms of tangles. Both agree.

## Main definitions

* `Checks.ShadedTangle.reflection`: the reflection of the plane in the vertical axis.
* `Checks.ShadedTangle.IsShadedMap`: a homeomorphism of the plane carries one drawing with its discs
  and their distinguished intervals onto another one.

## Main results

* `Checks.ShadedTangle.isRoundDrawing_reflection`: the reflection of a drawing of `T` is a drawing
  of `T.mirror`.
* `Checks.ShadedTangle.isotopic_iff_exists_isShadedMap`, `Checks.ShadedTangle.isotopic_mirror_iff`:
  two tangles, of any shading, are isotopic exactly when an orientation-preserving diffeomorphism
  carries the one onto the other; an orientation-reversing one carries `T` exactly to the tangles
  that are isotopic to `T.mirror`.
* `Checks.ShadedTangle.isotopic_mirror_iff_areReversed`: the same without chosen drawings.
* `Checks.ShadedTangle.isPlanarStarAlgebra_iff`: a planar ∗-algebra is a planar algebra with
  conjugate-linear involutions that are compatible with orientation-reversing diffeomorphisms.
-/

open Set Filter Topology Metric ShadedPlanar FurtherNotions.PlanarIsotopy
open PlanarAlgebra hiding Colour
open scoped ContDiff

noncomputable section

namespace Checks.ShadedTangle

variable {ι : Type} {X : ι → Colour} {v : ι → ℂ} {S : Set ℂ} {w : List (Slice ι)} {s t r : ℝ}
  {A B : Set ℝ} {z : ℂ} {n : ℕ}

/-- The reflection of the plane in the vertical axis. -/
def reflection : ℂ ≃ₜ ℂ :=
  Complex.conjCLE.toHomeomorph.trans (Homeomorph.neg ℂ)

/-- The reflection changes the sign of the real part. -/
@[simp]
theorem reflection_re (z : ℂ) : (reflection z).re = -z.re :=
  rfl

/-- The reflection keeps the imaginary part. -/
@[simp]
theorem reflection_im (z : ℂ) : (reflection z).im = z.im :=
  neg_neg z.im

/-- The reflection is an involution. -/
@[simp]
theorem reflection_reflection (z : ℂ) : reflection (reflection z) = z :=
  Complex.ext (by simp) (by simp)

/-- What holds near a point holds, after reflection, near its mirror image. -/
theorem eventually_reflection {P : ℂ → Prop} (h : ∀ᶠ w in 𝓝 z, P w) :
    ∀ᶠ w in 𝓝 (reflection z), P (reflection w) := by
  have h1 := reflection.continuous.tendsto (reflection z)
  rw [reflection_reflection] at h1
  exact h1.eventually h

/-- The mirror image of a regular point is regular. -/
theorem isRegularAt_reflection (h : IsRegularAt S z) :
    IsRegularAt (reflection ⁻¹' S) (reflection z) := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨fun y => -g y, hg.neg, ?_⟩
  filter_upwards [eventually_reflection h] with w hw
  rw [mem_preimage, hw, reflection_re, reflection_im, neg_eq_iff_eq_neg]

/-- The second derivative of `g (-x)` is that of `g` at `-x`. -/
theorem deriv_deriv_comp_neg (g : ℝ → ℝ) (x : ℝ) :
    deriv (deriv fun x => g (-x)) x = deriv (deriv g) (-x) := by
  have h : (deriv fun x => g (-x)) = fun x => -deriv g (-x) := funext fun x => deriv_comp_neg g x
  rw [h, deriv.fun_neg, deriv_comp_neg, neg_neg]

/-- The mirror image of a minimum is a minimum. -/
theorem isMinAt_reflection (h : IsMinAt S z) : IsMinAt (reflection ⁻¹' S) (reflection z) := by
  obtain ⟨g, hg, h1, h2, h⟩ := h
  refine ⟨fun x => g (-x), hg.comp contDiff_neg, ?_, ?_, ?_⟩
  · rw [deriv_comp_neg, reflection_re, neg_neg, h1, neg_zero]
  · rwa [deriv_deriv_comp_neg, reflection_re, neg_neg]
  · filter_upwards [eventually_reflection h] with w hw
    rw [mem_preimage, hw, reflection_re, reflection_im]

/-- The mirror image of a maximum is a maximum. -/
theorem isMaxAt_reflection (h : IsMaxAt S z) : IsMaxAt (reflection ⁻¹' S) (reflection z) := by
  obtain ⟨g, hg, h1, h2, h⟩ := h
  refine ⟨fun x => g (-x), hg.comp contDiff_neg, ?_, ?_, ?_⟩
  · rw [deriv_comp_neg, reflection_re, neg_neg, h1, neg_zero]
  · rwa [deriv_deriv_comp_neg, reflection_re, neg_neg]
  · filter_upwards [eventually_reflection h] with w hw
    rw [mem_preimage, hw, reflection_re, reflection_im]

/-- The reflection commutes with the multiplication by real numbers. -/
theorem reflection_ofReal_mul (u : ℝ) (z : ℂ) : reflection (u * z) = u * reflection z :=
  Complex.ext (by simp) (by simp)

/-- The directions of the marked points of a disc are symmetric. -/
theorem reflection_markDir {j : ℕ} (hj : j < n) :
    reflection (markDir n j) = markDir n (n - 1 - j) := by
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (3 * Real.pi / 4 - ((n - 1 - j : ℕ) + 1) / (n + 1) * (Real.pi / 2) : ℝ) =
      Real.pi - (3 * Real.pi / 4 - (j + 1) / (n + 1) * (Real.pi / 2)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    field_simp
    push_cast
    ring
  refine Complex.ext ?_ ?_
  · rw [reflection_re, markDir, markDir, h2, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub]
  · rw [reflection_im, markDir, markDir, h2, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub]

/-- The rays to the marked points of a disc are symmetric as a set. -/
theorem reflection_mem_cone : reflection z ∈ cone n ↔ z ∈ cone n := by
  have h : ∀ {z : ℂ}, z ∈ cone n → reflection z ∈ cone n := by
    rintro z (rfl | ⟨j, hj, u, hu, rfl⟩)
    · exact Or.inl (Complex.ext (by simp) (by simp))
    · exact Or.inr ⟨n - 1 - j, by omega, u, hu, by
        rw [reflection_ofReal_mul, reflection_markDir hj]⟩
  exact ⟨fun hz => by simpa using h hz, h⟩

/-- The mirror image of a vertex is a vertex. -/
theorem isVertexAt_reflection (h : IsVertexAt n S z) :
    IsVertexAt n (reflection ⁻¹' S) (reflection z) := by
  filter_upwards [eventually_reflection h] with w hw
  rw [mem_preimage, hw, ← reflection_mem_cone]
  congr! 1
  exact Complex.ext (by simp; ring) (by simp)

/-- The points on the left in the mirror image are those on the right. -/
theorem leftCount_reflection (hS : (row S z.im).Finite) (hz : z ∈ S) :
    leftCount (reflection ⁻¹' S) (reflection z) + leftCount S z + 1 = (row S z.im).ncard := by
  have h1 : row (reflection ⁻¹' S) (reflection z).im ∩ Iio (reflection z).re =
      Neg.neg '' (row S z.im ∩ Ioi z.re) := by
    rw [image_neg_eq_neg]
    ext a
    have h2 : reflection ⟨a, (reflection z).im⟩ = ⟨-a, z.im⟩ := Complex.ext (by simp) (by simp)
    show reflection ⟨a, (reflection z).im⟩ ∈ S ∧ a < (reflection z).re ↔
      (⟨-a, z.im⟩ : ℂ) ∈ S ∧ z.re < -a
    rw [h2, reflection_re, lt_neg]
  have h2 : row S z.im = insert z.re ((row S z.im ∩ Ioi z.re) ∪ (row S z.im ∩ Iio z.re)) := by
    ext a
    rcases lt_trichotomy a z.re with h | rfl | h
    · simp [h, h.ne, h.not_gt]
    · exact iff_of_true hz (mem_insert _ _)
    · simp [h, h.ne', h.not_gt]
  have h3 : Disjoint (row S z.im ∩ Ioi z.re) (row S z.im ∩ Iio z.re) :=
    disjoint_left.2 fun a ha hb => lt_asymm (mem_Ioi.1 ha.2) hb.2
  have h4 : (row S z.im ∩ Ioi z.re).Finite := hS.subset inter_subset_left
  have h5 : (row S z.im ∩ Iio z.re).Finite := hS.subset inter_subset_left
  rw [leftCount_eq, leftCount_eq, h1, ncard_image_of_injective _ neg_injective,
    ← ncard_union_eq h3 h4 h5, ← ncard_insert_of_notMem _ (h4.union h5), ← h2]
  simp

/-- An event with `c` strands below it, seen in the mirror image. -/
theorem isEvent_reflection {g : Slice ι} (h : IsEvent X v S g z) (hS : (row S z.im).Finite) {c : ℕ}
    (hc : c + 1 = (row S z.im).ncard + g.inp) :
    IsEvent X (fun i => reflection (v i)) (reflection ⁻¹' S) (g.mirror c) (reflection z) := by
  obtain ⟨hz, hp, h⟩ := h
  have h1 := leftCount_reflection hS hz
  refine ⟨by simpa using hz, ?_, ?_⟩
  · cases g with
    | min p => simp only [Slice.inp, Slice.mirror, Slice.pos] at *; omega
    | max p => simp only [Slice.inp, Slice.mirror, Slice.pos] at *; omega
    | disc p i => simp only [Slice.inp, Slice.mirror, Slice.pos] at *; omega
  · cases g with
    | min p => exact isMinAt_reflection h
    | max p => exact isMaxAt_reflection h
    | disc p i => exact ⟨congrArg reflection h.1, isVertexAt_reflection h.2⟩

/-- The number of strands below an event. -/
theorem exists_runs_event {z : ℕ → ℂ} (hD : IsDrawing X v s t r A w B S)
    (hz : HasEvents X v w S z) {k : ℕ} (hk : k < w.length) :
    ∃ c, Runs X A.ncard (w.take k) c ∧ c + 1 = (row S (z k).im).ncard + w[k].inp := by
  have hev := hz.event k hk
  obtain ⟨x, hx⟩ := hev.hasLegs_below
  obtain ⟨y, ⟨h1, h2⟩, h3⟩ := (((eventually_ncard_row hD.isClosed hD.abs_re_lt nhdsWithin_le_nhds
    (hD.finite_level _) hx (hz.regular_row hk) hev.1).and ((eventually_storey_near hz.im_lt
      hk).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  have h4 := hD.runs_take hz (h2.1 h3).1
  rw [(h2.1 h3).2] at h4
  exact ⟨_, h4, h1⟩

/-- The mirror image of a list of slices has the same length. -/
theorem length_mirrorWord (a : ℕ) : (mirrorWord X a w).length = w.length := by
  induction w generalizing a with
  | nil => rfl
  | cons g w ih => rw [mirrorWord, List.length_cons, List.length_cons, ih]

/-- A slice of the mirror image is the mirror image of the slice with the same number, which has `c`
strands below it. -/
theorem getElem_mirrorWord {a c k : ℕ} (h : Runs X a (w.take k) c) (hk : k < w.length)
    (hk' : k < (mirrorWord X a w).length) : (mirrorWord X a w)[k] = w[k].mirror c := by
  induction w generalizing a k with
  | nil => exact absurd hk (Nat.not_lt_zero k)
  | cons g w ih =>
    cases k with
    | zero =>
      obtain rfl : a = c := h
      rfl
    | succ k => exact ih h.2 (Nat.lt_of_succ_lt_succ hk) _

/-- **Mirror images of drawings.** -/
theorem isDrawing_reflection (h : IsDrawing X v s t r A w B S) :
    IsDrawing X (fun i => reflection (v i)) s t r (Neg.neg ⁻¹' A) (mirrorWord X A.ncard w)
      (Neg.neg ⁻¹' B) (reflection ⁻¹' S) where
  isClosed := h.isClosed.preimage reflection.continuous
  abs_re_lt z hz := by simpa using h.abs_re_lt _ hz
  below z hz := by
    rw [mem_preimage, h.below _ (by simpa using hz), reflection_re, mem_preimage]
  above z hz := by
    rw [mem_preimage, h.above _ (by simpa using hz), reflection_re, mem_preimage]
  events := by
    obtain ⟨z, hz⟩ := h.exists_hasEvents
    refine ⟨(List.range w.length).map fun k => reflection (z k), ?_, ?_, fun q hq => ?_⟩
    · rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem fun {i j} _ hj hij => ?_
      rw [reflection_im, reflection_im]
      exact hz.im_lt i j hij (List.mem_range.1 hj)
    · refine List.forall₂_iff_get.2 ⟨by rw [length_mirrorWord]; simp, fun k hk _ => ?_⟩
      have hk1 : k < w.length := by rwa [length_mirrorWord] at hk
      obtain ⟨c, hc, hc'⟩ := exists_runs_event h hz hk1
      have h1 := isEvent_reflection (hz.event k hk1) (h.finite_level _) hc'
      simpa [getElem_mirrorWord hc hk1 hk] using h1
    · by_cases hk : ∃ k < w.length, reflection q = z k
      · obtain ⟨k, hk, hqk⟩ := hk
        exact Or.inl (List.mem_map.2 ⟨k, List.mem_range.2 hk, by rw [← hqk, reflection_reflection]⟩)
      · push Not at hk
        have h1 := isRegularAt_reflection (hz.regular _ hq hk)
        rw [reflection_reflection] at h1
        exact Or.inr h1

/-! ### Discs -/

/-- The distance from the mirror image of a point is the distance of the point from the mirror
image. -/
theorem dist_reflection (z w : ℂ) : dist (reflection z) w = dist z (reflection w) := by
  rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im]
  simp only [reflection_re, reflection_im]
  ring_nf

/-- The image of a set under the reflection is its preimage. -/
theorem image_reflection (A : Set ℂ) : reflection '' A = reflection ⁻¹' A :=
  congrFun (image_eq_preimage_of_inverse reflection_reflection reflection_reflection) A

/-- The mirror image of a disc is the disc of the same radius about the mirror image of its
centre. -/
theorem preimage_closedBall (c : ℂ) : reflection ⁻¹' closedBall c r = closedBall (reflection c) r :=
  ext fun z => by rw [mem_preimage, mem_closedBall, dist_reflection, mem_closedBall]

/-- The places of the strings at the outer disc are symmetric. -/
theorem neg_preimage_ends (n : ℕ) : Neg.neg ⁻¹' ends n = ends n := by
  have h : ∀ {x : ℝ}, x ∈ ends n → -x ∈ ends n := by
    rintro x ⟨j, hj, rfl⟩
    refine ⟨n - 1 - j, by omega, ?_⟩
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    field_simp
    push_cast
    ring
  exact ext fun x => ⟨fun hx => by simpa using h hx, h⟩

variable {Y : Colour} {T T' : Picture X Y} {v' : ι → ℂ} {ρ ρ' : ι → ℝ} {S' : Set ℂ} {φ : ℂ ≃ₜ ℂ}

/-- **The mirror image of a tangle.** The mirror image of a drawing of `T` is a drawing of
`T.mirror`. -/
theorem isRoundDrawing_reflection (h : IsRoundDrawing T v ρ S) :
    IsRoundDrawing T.mirror (fun i => reflection (v i)) ρ (reflection ⁻¹' S) where
  pos := h.pos
  mem_iff i z hz := by
    rw [← preimage_closedBall] at hz
    rw [mem_preimage, h.mem_iff i _ hz, ← reflection_mem_cone]
    congr! 1
    exact Complex.ext (by simp; ring) (by simp)
  subset_ball i z hz := by
    rw [← preimage_closedBall] at hz
    have h1 := h.subset_ball i hz
    rw [mem_ball, dist_reflection] at h1
    have h2 : reflection 0 = 0 := Complex.ext (by simp) (by simp)
    rwa [h2] at h1
  disjoint i j hij := by
    show Disjoint (closedBall (reflection (v i)) _) (closedBall (reflection (v j)) _)
    rw [← preimage_closedBall, ← preimage_closedBall]
    exact (h.disjoint hij).preimage _
  isDrawing := by
    have h1 := isDrawing_reflection h.isDrawing
    rwa [ncard_empty, neg_preimage_ends, preimage_empty] at h1

/-! ### Diffeomorphisms of drawings -/

/-- A point of the upper half of a circle, on the left of all marked points, lies in the interval of
the lowest point of the circle. -/
theorem lowest_mem_connectedComponentIn {c z : ℂ} {r : ℝ} {M : Set ℂ} (hM : ∀ a ∈ M, c.im < a.im)
    (hr : 0 < r) (hz : z ∈ sphere c r \ M) (him : c.im < z.im) (h : ∀ a ∈ M, z.re ≤ a.re) :
    c - r * Complex.I ∈ connectedComponentIn (sphere c r \ M) z := by
  obtain ⟨θ, hθ, hθz⟩ : ∃ θ ∈ Ioo 0 Real.pi, c + r * Complex.exp (θ * Complex.I) = z := by
    have h1 : 0 < (z - c).im := by simpa using him
    have h2 : ‖z - c‖ = r := by rw [← dist_eq_norm]; exact hz.1
    refine ⟨Complex.arg (z - c), ⟨(Complex.arg_nonneg_iff.2 h1.le).lt_of_ne fun h3 => ?_,
      Complex.arg_lt_pi_iff.2 (Or.inr h1.ne')⟩, ?_⟩
    · exact h1.ne' (Complex.arg_eq_zero_iff.1 h3.symm).2
    · rw [← h2, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  have hpi := Real.pi_pos
  have hpre : IsPreconnected ((fun t : ℝ => c + r * Complex.exp (t * Complex.I)) ''
      Icc θ (3 * Real.pi / 2)) := isPreconnected_Icc.image _ (by fun_prop)
  refine hpre.subset_connectedComponentIn ⟨θ, ⟨le_rfl, by linarith [hθ.2]⟩, hθz⟩ ?_
    ⟨3 * Real.pi / 2, ⟨by linarith [hθ.2], le_rfl⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, fun ha => ?_⟩
    · simp [hr.le]
    · have h1 := hM _ ha
      have h2 := h _ ha
      rw [← hθz] at h2
      simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h1 h2
      have h3 : 0 < Real.sin t := pos_of_mul_pos_right ((lt_add_iff_pos_right _).1 h1) hr.le
      have h4 : t < Real.pi := by
        by_contra h5
        rw [not_lt] at h5
        have h6 := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 h5) (by linarith [ht.2])
        rw [Real.sin_sub_pi] at h6
        linarith
      have h5 : Real.cos θ ≤ Real.cos t :=
        le_of_mul_le_mul_left ((add_le_add_iff_left _).1 h2) hr
      have h6 : t ≤ θ := by
        by_contra h7
        exact h5.not_gt (Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le h4.le (not_le.1 h7))
      obtain rfl : t = θ := le_antisymm h6 ht.1
      exact hz.2 (hθz ▸ ha)
  · have h1 : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    have h2 : Complex.exp ((3 * Real.pi / 2 : ℝ) * Complex.I) = -Complex.I := by
      refine Complex.ext ?_ ?_
      · rw [Complex.exp_ofReal_mul_I_re, h1, Real.cos_add_pi, Real.cos_pi_div_two]
        simp
      · rw [Complex.exp_ofReal_mul_I_im, h1, Real.sin_add_pi, Real.sin_pi_div_two]
        simp
    show c + r * Complex.exp ((3 * Real.pi / 2 : ℝ) * Complex.I) = c - r * Complex.I
    rw [h2, mul_neg, sub_eq_add_neg]

/-- The star of a disc with a white region on the left is the interval of the lowest point. -/
theorem star_eq_lowest {R : PlanarTangle} {j : Fin (R.diagram.n + 1)} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : R.diagram.disc j = closedBall c r) (hM : ∀ a ∈ R.diagram.marks j, c.im < a.im)
    (hs : ∃ z ∈ R.star j, c.im < z.im ∧ {a ∈ R.diagram.marks j | a.re < z.re}.card = 0) :
    R.star j = connectedComponentIn (sphere c r \ R.diagram.marks j) (c - r * Complex.I) := by
  obtain ⟨z, hz, him, hcard⟩ := hs
  obtain ⟨h1, h2⟩ := star_eq R hz
  rw [IsSameDisc.image_sphere hr hd] at h1 h2
  rw [h2]
  refine connectedComponentIn_eq (lowest_mem_connectedComponentIn hM hr h1 him fun a ha => ?_)
  by_contra h3
  exact Finset.notMem_empty a (Finset.card_eq_zero.1 hcard ▸ Finset.mem_filter.2 ⟨ha, not_le.1 h3⟩)

/-- The interval of the lowest point determines the star of a disc with a white region on the left.
-/
theorem image_star_eq {R R' : PlanarTangle} {j : Fin (R.diagram.n + 1)}
    {j' : Fin (R'.diagram.n + 1)} {c c' : ℂ} {r r' : ℝ} (h : IsSameDisc R R' j j' c c' r r')
    (hM : ∀ a ∈ R.diagram.marks j, c.im < a.im) (hM' : ∀ a ∈ R'.diagram.marks j', c'.im < a.im)
    (hs : R.diagram.colour j ≠ 0 →
      ∃ z ∈ R.star j, c.im < z.im ∧ {a ∈ R.diagram.marks j | a.re < z.re}.card = 0)
    (hs' : R'.diagram.colour j' ≠ 0 →
      ∃ z ∈ R'.star j', c'.im < z.im ∧ {a ∈ R'.diagram.marks j' | a.re < z.re}.card = 0)
    (hm : φ '' ↑(R.diagram.marks j) = ↑(R'.diagram.marks j'))
    (hi : φ '' connectedComponentIn (sphere c r \ R.diagram.marks j) (c - r * Complex.I) =
      connectedComponentIn (sphere c' r' \ R'.diagram.marks j') (c' - r' * Complex.I)) :
    φ '' R.star j = R'.star j' := by
  have hcol := StarTensor.colour_eq_of_marks hm
  by_cases h0 : R.diagram.colour j = 0
  · rw [R.star_zero j h0, R'.star_zero j' (hcol ▸ h0), image_empty]
  · rw [star_eq_lowest h.pos h.disc_eq hM (hs h0), hi,
      star_eq_lowest h.pos' h.disc_eq' hM' (hs' (hcol ▸ h0))]

/-- The marked points and the star of a disc with a white region on its left. -/
theorem white_disc {n : ℕ} {e : ι ≃ Fin n} {R : PlanarTangle} (h : IsCutOut T e v ρ S R) {i : ι}
    (hi : (X i).1 = false) {j : Fin (R.diagram.n + 1)} (hj : (j : ℕ) = e i + 1) :
    (∀ a ∈ R.diagram.marks j, (v i).im < a.im) ∧ (R.diagram.colour j ≠ 0 →
      ∃ z ∈ R.star j, (v i).im < z.im ∧ {a ∈ R.diagram.marks j | a.re < z.re}.card = 0) := by
  constructor
  · intro a ha
    rw [← Finset.mem_coe, h.marks_eq hj, h.mem_inter_sphere_iff] at ha
    obtain ⟨k, hk, rfl⟩ := ha
    rw [Complex.add_im, Complex.im_ofReal_mul]
    exact lt_add_of_pos_right _ (mul_pos (h.pos i) (dir_im_pos (mark_mem hk).1 (mark_mem hk).2))
  · intro hc
    have h1 := R.diagram.card_marks j
    rw [← Set.ncard_coe_finset, h.marks_eq hj, h.ncard_inter_sphere] at h1
    obtain ⟨z, hz, him, hcard⟩ := h.star i j hj (by omega)
    exact ⟨z, hz, him, by rw [hcard, hi]; rfl⟩

/-- The marked points and the star of the unit disc, when there is a white region on its left. -/
theorem white_disc_zero {n : ℕ} {e : ι ≃ Fin n} {R : PlanarTangle} (h : IsCutOut T e v ρ S R)
    (hY : Y.1 = false) : (∀ a ∈ R.diagram.marks 0, (0 : ℂ).im < a.im) ∧ (R.diagram.colour 0 ≠ 0 →
      ∃ z ∈ R.star 0, (0 : ℂ).im < z.im ∧ {a ∈ R.diagram.marks 0 | a.re < z.re}.card = 0) := by
  constructor
  · intro a ha
    rw [← Finset.mem_coe, h.outer_marks_eq] at ha
    exact one_half_pos.trans_le ((h.mem_iff_of_mem_sphere ha.2).1 ha.1).1
  · intro hc
    have h1 := R.diagram.card_marks 0
    rw [← Set.ncard_coe_finset, h.outer_marks_eq, h.ncard_inter_unit_sphere] at h1
    obtain ⟨z, hz, him, hcard⟩ := h.outer_star (by omega)
    exact ⟨z, hz, him, by rw [hcard, hY]; rfl⟩

/-- A homeomorphism of the plane carries the component of a point in a set to that of its image in
the image of the set. -/
theorem image_component (φ : ℂ ≃ₜ ℂ) (F : Set ℂ) (x : ℂ) :
    φ '' connectedComponentIn F x = connectedComponentIn (φ '' F) (φ x) := by
  by_cases hx : x ∈ F
  · exact φ.image_connectedComponentIn hx
  · rw [connectedComponentIn_eq_empty hx, image_empty, connectedComponentIn_eq_empty]
    rwa [φ.injective.mem_set_image]

/-- The homeomorphism `φ` of the plane carries the shaded tangle with strings `S` and with round
discs about the points `v i` onto the one with strings `S'`: the discs onto the discs, the strings
onto the strings, and the distinguished interval of every boundary circle, the one with its lowest
point, onto the distinguished interval. -/
structure IsShadedMap (v : ι → ℂ) (ρ : ι → ℝ) (S : Set ℂ) (v' : ι → ℂ) (ρ' : ι → ℝ) (S' : Set ℂ)
    (φ : ℂ ≃ₜ ℂ) : Prop where
  image_closedBall : φ '' closedBall 0 1 = closedBall 0 1
  image_disc : ∀ i, φ '' closedBall (v i) (ρ i) = closedBall (v' i) (ρ' i)
  image_strings : φ '' (S ∩ holed v ρ) = S' ∩ holed v' ρ'
  outer_interval : φ '' connectedComponentIn (sphere 0 1 \ S) (-Complex.I) =
    connectedComponentIn (sphere 0 1 \ S') (-Complex.I)
  interval : ∀ i, φ '' connectedComponentIn (sphere (v i) (ρ i) \ S) (v i - ρ i * Complex.I) =
    connectedComponentIn (sphere (v' i) (ρ' i) \ S') (v' i - ρ' i * Complex.I)

namespace IsShadedMap

variable (hc : IsShadedMap v ρ S v' ρ' S' φ) (hφ : IsOrientedDiffeo φ) (h : IsRoundDrawing T v ρ S)
  (h' : IsRoundDrawing T' v' ρ' S')
include hc hφ h h'

/-- A marked point of a disc with a white region on its left is carried to the corresponding one,
and so is an interval between marked points. -/
theorem apply_of_white {i : ι} (hi : (X i).1 = false) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    (v i + ρ i * z ∈ S → φ (v i + ρ i * z) = v' i + ρ' i * z) ∧
      (v i + ρ i * z ∉ S → φ (v i + ρ i * z) ∈
        connectedComponentIn (sphere (v' i) (ρ' i) \ S') (v' i + ρ' i * z)) := by
  have := finite_of_picture T
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨R, hR⟩ := h.exists_isCutOut e
  obtain ⟨R', hR'⟩ := h'.exists_isCutOut e
  obtain ⟨j, hj⟩ : ∃ j : Fin (R.diagram.n + 1), (j : ℕ) = e i + 1 :=
    ⟨⟨e i + 1, by rw [hR.card_eq]; exact Nat.succ_lt_succ (e i).2⟩, rfl⟩
  obtain ⟨j', hj'⟩ : ∃ j : Fin (R'.diagram.n + 1), (j : ℕ) = e i + 1 :=
    ⟨⟨e i + 1, by rw [hR'.card_eq]; exact Nat.succ_lt_succ (e i).2⟩, rfl⟩
  have hsphere : φ '' sphere (v i) (ρ i) = sphere (v' i) (ρ' i) := by
    rw [← frontier_closedBall _ (h.pos i).ne', ← frontier_closedBall _ (h'.pos i).ne',
      ← hc.image_disc, φ.image_frontier]
  have hm : φ '' ↑(R.diagram.marks j) = ↑(R'.diagram.marks j') := by
    rw [hR.marks_eq hj, hR'.marks_eq hj', ← inter_eq_right.2 (IsCutOut.sphere_subset h i),
      ← inter_eq_right.2 (IsCutOut.sphere_subset h' i), ← inter_assoc, ← inter_assoc,
      image_inter φ.injective, hc.image_strings, hsphere]
  have hs : φ '' R.star j = R'.star j' := by
    obtain ⟨h1, h2⟩ := white_disc hR hi hj
    obtain ⟨h3, h4⟩ := white_disc hR' hi hj'
    refine image_star_eq (hR.isSameDisc hR' hj hj') h1 h3 h2 h4 hm ?_
    rw [hR.marks_eq hj, hR'.marks_eq hj', sdiff_inter_self_eq_sdiff, sdiff_inter_self_eq_sdiff,
      hc.interval]
  have hd : φ '' R.diagram.disc j = R'.diagram.disc j' := by
    rw [hR.disc_eq i j hj, hR'.disc_eq i j' hj', hc.image_disc]
  have hmem : v i + ρ i * z ∈ R.diagram.marks j ↔ v i + ρ i * z ∈ S := by
    rw [← Finset.mem_coe, hR.marks_eq hj]
    exact and_iff_left ((IsSameDisc.mem_sphere_iff (h.pos i)).2 hz)
  refine ⟨fun hzS => (hR.isSameDisc hR' hj hj').apply_mark hφ hd hm hs (hmem.2 hzS), fun hzS => ?_⟩
  have h1 := (hR.isSameDisc hR' hj hj').apply_gap hφ hd hm hs hz (mt hmem.1 hzS)
  rwa [hR'.marks_eq hj', sdiff_inter_self_eq_sdiff] at h1

/-- The same for the unit disc. -/
theorem apply_of_white_zero (hY : Y.1 = false) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    (z ∈ S → φ z = z) ∧ (z ∉ S → φ z ∈ connectedComponentIn (sphere 0 1 \ S') z) := by
  have := finite_of_picture T
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨R, hR⟩ := h.exists_isCutOut e
  obtain ⟨R', hR'⟩ := h'.exists_isCutOut e
  have hsphere : φ '' sphere 0 1 = sphere 0 1 := by
    rw [← frontier_closedBall (0 : ℂ) one_ne_zero, φ.image_frontier, hc.image_closedBall]
  have hsub : ∀ {T : Picture X Y} {v : ι → ℂ} {ρ : ι → ℝ} {S : Set ℂ}, IsRoundDrawing T v ρ S →
      sphere (0 : ℂ) 1 ⊆ holed v ρ := fun h z hz => by
    refine ⟨sphere_subset_closedBall hz, fun hz' => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz'
    have h2 := h.subset_ball i (closedBall_subset_closedBall (by linarith [h.pos i])
      (ball_subset_closedBall hi))
    exact (mem_ball_zero_iff.1 h2).ne (mem_sphere_zero_iff_norm.1 hz)
  have hm : φ '' ↑(R.diagram.marks 0) = ↑(R'.diagram.marks 0) := by
    rw [hR.outer_marks_eq, hR'.outer_marks_eq, ← inter_eq_right.2 (hsub h), ← inter_assoc,
      image_inter φ.injective, hc.image_strings, hsphere, inter_assoc, inter_eq_right.2 (hsub h'),
      inter_eq_right.2 (hsub h)]
  have hsame := hR.isSameDisc_zero hR'
  have hs : φ '' R.star 0 = R'.star 0 := by
    obtain ⟨h1, h2⟩ := white_disc_zero hR hY
    obtain ⟨h3, h4⟩ := white_disc_zero hR' hY
    refine image_star_eq hsame h1 h3 h2 h4 hm ?_
    rw [hR.outer_marks_eq, hR'.outer_marks_eq, sdiff_inter_self_eq_sdiff, sdiff_inter_self_eq_sdiff]
    simpa using hc.outer_interval
  have hd : φ '' R.diagram.disc 0 = R'.diagram.disc 0 := by
    rw [hsame.disc_eq, hsame.disc_eq', hc.image_closedBall]
  have h0 : (0 : ℂ) + (1 : ℝ) * z = z := by simp
  have hmem : (0 : ℂ) + (1 : ℝ) * z ∈ R.diagram.marks 0 ↔ z ∈ S := by
    rw [h0, ← Finset.mem_coe, hR.outer_marks_eq]
    exact and_iff_left hz
  refine ⟨fun hzS => ?_, fun hzS => ?_⟩
  · have h1 := hsame.apply_mark hφ hd hm hs (hmem.2 hzS)
    rwa [h0] at h1
  · have h1 := hsame.apply_gap hφ hd hm hs hz (mt hmem.1 hzS)
    rwa [hR'.outer_marks_eq, sdiff_inter_self_eq_sdiff, h0] at h1

end IsShadedMap

/-- A drawing of a tangle is a drawing of the tangle with the other shading. -/
theorem isRoundDrawing_flipShading (h : IsRoundDrawing T v ρ S) :
    IsRoundDrawing T.flipShading v ρ S where
  pos := h.pos
  mem_iff := h.mem_iff
  subset_ball := h.subset_ball
  disjoint := h.disjoint
  isDrawing := ⟨h.isDrawing.isClosed, h.isDrawing.abs_re_lt, h.isDrawing.below, h.isDrawing.above,
    h.isDrawing.events⟩

/-- A diffeomorphism that carries one drawing onto another one respects the marked points. -/
theorem IsShadedMap.isPictureMap (hc : IsShadedMap v ρ S v' ρ' S' φ) (hφ : IsOrientedDiffeo φ)
    (h : IsRoundDrawing T v ρ S) (h' : IsRoundDrawing T' v' ρ' S') :
    IsPictureMap v ρ S v' ρ' S' φ := by
  have hball : ∀ i, φ '' ball (v i) (ρ i) = ball (v' i) (ρ' i) := fun i => by
    rw [← interior_closedBall _ (h.pos i).ne', ← interior_closedBall _ (h'.pos i).ne',
      ← hc.image_disc, φ.image_interior]
  have hholed : φ '' holed v ρ = holed v' ρ' := by
    rw [holed, holed, image_sdiff φ.injective, hc.image_closedBall, image_iUnion]
    simp_rw [hball]
  have h0 : ∀ z ∈ sphere (0 : ℂ) 1,
      (z ∈ S → φ z = z) ∧ (z ∉ S → φ z ∈ connectedComponentIn (sphere 0 1 \ S') z) := fun z hz => by
    rcases hY : Y.1 with - | -
    · exact hc.apply_of_white_zero hφ h h' hY hz
    · exact hc.apply_of_white_zero hφ (isRoundDrawing_flipShading h) (isRoundDrawing_flipShading h')
        (by rw [Colour.flip, hY]; rfl) hz
  have h1 : ∀ i, ∀ z ∈ sphere (0 : ℂ) 1, (v i + ρ i * z ∈ S → φ (v i + ρ i * z) = v' i + ρ' i * z) ∧
      (v i + ρ i * z ∉ S → φ (v i + ρ i * z) ∈
        connectedComponentIn (sphere (v' i) (ρ' i) \ S') (v' i + ρ' i * z)) := fun i z hz => by
    rcases hX : (X i).1 with - | -
    · exact hc.apply_of_white hφ h h' hX hz
    · exact hc.apply_of_white hφ (isRoundDrawing_flipShading h) (isRoundDrawing_flipShading h')
        (by rw [Colour.flip, hX]; rfl) hz
  refine ⟨hc.image_closedBall, hc.image_disc, fun z hz => ?_, fun z hz => (h0 z hz).1,
    fun z hz => (h0 z hz).2, fun i z hz => (h1 i z hz).1, fun i z hz => (h1 i z hz).2⟩
  rw [← and_iff_left (a := z ∈ S) hz,
    ← and_iff_left (a := φ z ∈ S') (hholed ▸ mem_image_of_mem φ hz),
    ← mem_inter_iff, ← mem_inter_iff, ← hc.image_strings, φ.injective.mem_set_image]

/-- **Isotopy of tangles of both shadings.** Two tangles in standard form are isotopic exactly when
an orientation-preserving diffeomorphism of the plane carries a drawing of the one onto a drawing of
the other, with the discs and their distinguished intervals. -/
theorem isotopic_iff_exists_isShadedMap (h : IsRoundDrawing T v ρ S)
    (h' : IsRoundDrawing T' v' ρ' S') :
    Isotopic T T' ↔ ∃ φ, IsOrientedDiffeo φ ∧ IsShadedMap v ρ S v' ρ' S' φ := by
  constructor
  · intro hT
    obtain ⟨φ, hφ, hφ1, hS, hd⟩ := h.exists_image_eq_of_isotopic hT h'
    have hB : φ '' ball 0 1 = ball 0 1 := by
      ext p
      obtain ⟨p, rfl⟩ := φ.surjective p
      rw [φ.injective.mem_set_image, mem_ball_zero_iff, mem_ball_zero_iff, ← not_le, ← not_le]
      exact not_congr ⟨fun hp => by rwa [hφ1 p hp], fun hp => by
        rwa [φ.injective (hφ1 _ hp)] at hp⟩
    have hB' : φ '' closedBall 0 1 = closedBall 0 1 := by
      rw [← closure_ball (0 : ℂ) one_ne_zero, φ.image_closure, hB]
    have hball : ∀ i, φ '' ball (v i) (ρ i) = ball (v' i) (ρ' i) := fun i => by
      rw [← interior_closedBall _ (h.pos i).ne', ← interior_closedBall _ (h'.pos i).ne',
        ← (hd i).1, φ.image_interior]
    have hsphere : ∀ i, φ '' sphere (v i) (ρ i) = sphere (v' i) (ρ' i) := fun i => by
      rw [← frontier_closedBall _ (h.pos i).ne', ← frontier_closedBall _ (h'.pos i).ne',
        ← (hd i).1, φ.image_frontier]
    refine ⟨φ, hφ, hB', fun i => (hd i).1, ?_, ?_, fun i => ?_⟩
    · rw [image_inter φ.injective, hS, holed, holed, image_sdiff φ.injective, hB', image_iUnion]
      simp_rw [hball]
    · rw [image_component, image_sdiff φ.injective, hS, hφ1 _ (by simp),
        ← frontier_closedBall (0 : ℂ) one_ne_zero, φ.image_frontier, hB']
    · have h1 := (hd i).2 (-Complex.I) (by simp)
      rw [mul_neg, mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h1
      rw [image_component, image_sdiff φ.injective, hS, h1, hsphere]
  · rintro ⟨φ, hφ, hc⟩
    obtain ⟨r, hr, hr'⟩ := (hc.isPictureMap hφ h h').exists_carries h h'
    exact isotopic_iff.2 (isoIn_of_carries (valid_iff.1 T.valid).1 (valid_iff.1 T'.valid).1 T.nodup
      T'.nodup (fun i => iff_of_true (T.mem i) (T'.mem i)) hr hr')

/-! ### Orientation-reversing diffeomorphisms -/

/-- The homeomorphism `φ` of the plane is an orientation-reversing diffeomorphism. -/
def IsReversingDiffeo (φ : ℂ ≃ₜ ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ φ.symm ∧ ∀ z, LinearMap.det (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ) < 0

/-- The reflection as a linear map. -/
def reflectionCLM : ℂ →L[ℝ] ℂ :=
  -(Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-- The derivative of the reflection is the reflection as a linear map, at every point. -/
theorem fderiv_reflection (z : ℂ) : fderiv ℝ reflection z = reflectionCLM :=
  reflectionCLM.hasFDerivAt.fderiv

/-- The reflection has determinant `-1`. -/
theorem det_reflectionCLM : LinearMap.det (reflectionCLM : ℂ →ₗ[ℝ] ℂ) = -1 := by
  have h : (reflectionCLM : ℂ →ₗ[ℝ] ℂ) = (-1 : ℝ) • Complex.conjAe.toLinearMap :=
    LinearMap.ext fun z => (neg_one_smul ℝ _).symm
  rw [h, LinearMap.det_smul, Complex.det_conjAe, Complex.finrank_real_complex]
  norm_num

/-- The reflection is an orientation-reversing diffeomorphism. -/
theorem isReversingDiffeo_reflection : IsReversingDiffeo reflection := by
  have h : ⇑reflection.symm = reflection :=
    funext fun z => reflection.symm_apply_eq.2 (reflection_reflection z).symm
  refine ⟨reflectionCLM.contDiff, h ▸ reflectionCLM.contDiff, fun z => ?_⟩
  rw [fderiv_reflection, det_reflectionCLM]
  norm_num

/-- The Jacobian determinant of a composite is the product of those of its two maps. -/
theorem det_fderiv_trans {φ ψ : ℂ ≃ₜ ℂ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (z : ℂ) :
    LinearMap.det (fderiv ℝ (φ.trans ψ) z : ℂ →ₗ[ℝ] ℂ) =
      LinearMap.det (fderiv ℝ ψ (φ z) : ℂ →ₗ[ℝ] ℂ) * LinearMap.det (fderiv ℝ φ z : ℂ →ₗ[ℝ] ℂ) := by
  have h : fderiv ℝ (φ.trans ψ) z = (fderiv ℝ ψ (φ z)).comp (fderiv ℝ φ z) :=
    fderiv_comp z (hψ.differentiable (by simp) _) (hφ.differentiable (by simp) _)
  rw [h, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]

/-- If one homeomorphism carries a first drawing onto a second one and another carries the second
onto a third, then the composite carries the first onto the third. -/
theorem IsShadedMap.trans {v'' : ι → ℂ} {ρ'' : ι → ℝ} {S'' : Set ℂ} {ψ : ℂ ≃ₜ ℂ}
    (h : IsShadedMap v ρ S v' ρ' S' φ) (h' : IsShadedMap v' ρ' S' v'' ρ'' S'' ψ) :
    IsShadedMap v ρ S v'' ρ'' S'' (φ.trans ψ) := by
  have h1 : ∀ {A B C : Set ℂ}, φ '' A = B → ψ '' B = C → φ.trans ψ '' A = C := fun h h' => by
    rw [← h', ← h, ← image_comp]
    rfl
  exact ⟨h1 h.1 h'.1, fun i => h1 (h.2 i) (h'.2 i), h1 h.3 h'.3, h1 h.4 h'.4,
    fun i => h1 (h.5 i) (h'.5 i)⟩

/-- The reflection carries the mirror image of a drawing onto the drawing. -/
theorem isShadedMap_reflection :
    IsShadedMap (fun i => reflection (v i)) ρ (reflection ⁻¹' S) v ρ S reflection := by
  have h0 : reflection 0 = 0 := Complex.ext (by simp) (by simp)
  have hS : reflection '' (reflection ⁻¹' S) = S := image_preimage_eq _ reflection.surjective
  have hB : ∀ (c : ℂ) (r : ℝ), reflection '' closedBall (reflection c) r = closedBall c r :=
    fun c r => by rw [image_reflection, preimage_closedBall, reflection_reflection]
  have hb : ∀ (c : ℂ) (r : ℝ), reflection '' ball (reflection c) r = ball c r := fun c r => by
    ext z
    rw [image_reflection, mem_preimage, mem_ball, dist_reflection, reflection_reflection, mem_ball]
  have hs : ∀ (c : ℂ) (r : ℝ), reflection '' sphere (reflection c) r = sphere c r := fun c r => by
    ext z
    rw [image_reflection, mem_preimage, mem_sphere, dist_reflection, reflection_reflection,
      mem_sphere]
  have hB0 := hB 0 1
  have hs0 := hs 0 1
  rw [h0] at hB0 hs0
  refine ⟨hB0, fun i => hB _ _, ?_, ?_, fun i => ?_⟩
  · rw [image_inter reflection.injective, hS, holed, holed, image_sdiff reflection.injective, hB0,
      image_iUnion]
    simp_rw [hb]
  · rw [image_component, image_sdiff reflection.injective, hS, hs0]
    congr 1
    exact Complex.ext (by simp) (by simp)
  · rw [image_component, image_sdiff reflection.injective, hS, hs]
    congr 1
    exact Complex.ext (by simp) (by simp)

/-- **Mirror images and orientation-reversing diffeomorphisms.** A tangle is isotopic to the mirror
image of `T` exactly when an orientation-reversing diffeomorphism of the plane carries a drawing of
`T` onto a drawing of it, with the discs and their distinguished intervals. -/
theorem isotopic_mirror_iff (h : IsRoundDrawing T v ρ S) (h' : IsRoundDrawing T' v' ρ' S') :
    Isotopic T.mirror T' ↔ ∃ φ, IsReversingDiffeo φ ∧ IsShadedMap v ρ S v' ρ' S' φ := by
  rw [isotopic_iff_exists_isShadedMap (isRoundDrawing_reflection h) h']
  have hr := isReversingDiffeo_reflection
  constructor
  · rintro ⟨φ, hφ, hc⟩
    have h1 := isShadedMap_reflection (v := fun i => reflection (v i)) (ρ := ρ)
      (S := reflection ⁻¹' S)
    have h2 : reflection ⁻¹' (reflection ⁻¹' S) = S := ext fun z => by simp
    simp only [reflection_reflection, h2] at h1
    refine ⟨reflection.trans φ, ⟨hφ.1.comp hr.1, hr.2.1.comp hφ.2.1, fun z => ?_⟩, h1.trans hc⟩
    rw [det_fderiv_trans hr.1 hφ.1]
    exact mul_neg_of_pos_of_neg (hφ.2.2 _) (hr.2.2 _)
  · rintro ⟨φ, hφ, hc⟩
    refine ⟨reflection.trans φ, ⟨hφ.1.comp hr.1, hr.2.1.comp hφ.2.1, fun z => ?_⟩,
      isShadedMap_reflection.trans hc⟩
    rw [det_fderiv_trans hr.1 hφ.1]
    exact mul_pos_of_neg_of_neg (hφ.2.2 _) (hr.2.2 _)

/-! ### The involution of a planar ∗-algebra -/

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]

/-- An orientation-reversing diffeomorphism of the plane carries the tangle `T` onto the tangle
`T'`. -/
def AreReversed (T T' : Picture X Y) : Prop :=
  ∃ v ρ S v' ρ' S' φ, IsRoundDrawing T v ρ S ∧ IsRoundDrawing T' v' ρ' S' ∧ IsReversingDiffeo φ ∧
    IsShadedMap v ρ S v' ρ' S' φ

/-- **The mirror image of a tangle is its image under orientation-reversing diffeomorphisms**: these
carry `T` exactly onto the tangles that are isotopic to `T.mirror`. -/
theorem isotopic_mirror_iff_areReversed : Isotopic T.mirror T' ↔ AreReversed T T' := by
  constructor
  · intro hT
    obtain ⟨v, ρ, S, h⟩ := exists_isRoundDrawing T
    obtain ⟨v', ρ', S', h'⟩ := exists_isRoundDrawing T'
    obtain ⟨φ, hφ, hc⟩ := (isotopic_mirror_iff h h').1 hT
    exact ⟨v, ρ, S, v', ρ', S', φ, h, h', hφ, hc⟩
  · rintro ⟨v, ρ, S, v', ρ', S', φ, h, h', hφ, hc⟩
    exact (isotopic_mirror_iff h h').2 ⟨φ, hφ, hc⟩

/-- **Planar ∗-algebras.** A shaded planar ∗-algebra is a shaded planar algebra with a
conjugate-linear involution on every space which is compatible with the orientation-reversing
diffeomorphisms of tangles. -/
theorem isPlanarStarAlgebra_iff (O : Operations P) :
    IsPlanarStarAlgebra O ↔ IsPlanarAlgebra O ∧
      (∀ {c : Colour} (x : P c), O.star (O.star x) = x) ∧
      (∀ {c : Colour} (x y : P c), O.star (x + y) = O.star x + O.star y) ∧
      (∀ {c : Colour} (a : ℂ) (x : P c), O.star (a • x) = (starRingEnd ℂ) a • O.star x) ∧
      ∀ {ι : Type} {X : ι → Colour} {Y : Colour} {T T' : Picture X Y}, AreReversed T T' →
        ∀ x : ∀ i, P (X i), O.act T' (fun i => O.star (x i)) = O.star (O.act T x) := by
  constructor
  · intro h
    refine ⟨h.toIsPlanarAlgebra, h.star_star, h.star_add, h.star_smul, ?_⟩
    intro ι X Y T T' hT x
    rw [← h.isotopic (isotopic_mirror_iff_areReversed.2 hT), h.act_mirror]
  · rintro ⟨h, h1, h2, h3, h4⟩
    exact ⟨h, h1, h2, h3, fun T x => h4 (isotopic_mirror_iff_areReversed.1 (.refl _)) x⟩

end Checks.ShadedTangle
