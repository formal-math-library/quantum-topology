/-
Two pairs of parallel chords of the closed unit disc, exchanged by a quarter turn.
-/
import Canon.Lemmas.Links2.MarkedDiscBoundary
import Canon.Lemmas.SurfaceDiagram.HalfPlane
import Canon.Lemmas.SurfaceDiagram.SmoothArc

/-!
# Parallel chords of the disc

In the closed unit disc the two chords of slope `-1` through the points `1`, `i`, `-1`, `-i` of the
circle join `1` to `i` and `-1` to `-i`; the two chords of slope `1` join `1` to `-i` and `-1` to
`i`.  The quarter turn of the disc, which is reached from the identity by rotations, carries the
first pair of chords onto the second.  A homeomorphism that fixes `1` and `i` does not.

## Main results

* `ComplementaryLemmas.DiscChords.isArcAt_or_isEndAt`, `ComplementaryLemmas.DiscChords.isEndAt_iff`: each pair of
  chords is made of smooth arcs, which end at the four points.
* `ComplementaryLemmas.DiscChords.image_turn`: the rotation carries one pair of chords onto the other.
* `ComplementaryLemmas.DiscChords.image_ne_of_fixed`: a homeomorphism that fixes `1` and `i` does not.
-/

open Set Skein.SurfaceDiagram Published2 Published2.MarkedDisc
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.DiscChords

/-- The two chords of slope `-σ` between the four points `1`, `i`, `-1`, `-i`, for `σ = 1` and for
`σ = -1`. -/
def chords (σ : ℝ) : Set (ClosedBall 2) :=
  {x | |(coord x).re + σ * (coord x).im| = 1}

/-- The chord from `s` to `s σ i`, for `s = 1` and for `s = -1`. -/
def chord (σ s : ℝ) : Set (ClosedBall 2) :=
  {x | (coord x).re + σ * (coord x).im = s}

/-- The path along a chord. -/
def line (σ s t : ℝ) : ℂ :=
  s * (1 - t) + s * σ * t * Complex.I

variable {σ s : ℝ}

theorem line_re (σ s t : ℝ) : (line σ s t).re = s * (1 - t) := by
  simp [line, -Complex.ofReal_sub]

theorem line_im (σ s t : ℝ) : (line σ s t).im = s * σ * t := by
  simp [line]

theorem chords_eq (σ : ℝ) : chords σ = chord σ 1 ∪ chord σ (-1) :=
  Set.ext fun _ => abs_eq zero_le_one

theorem isClosed_chord (σ s : ℝ) : IsClosed (chord σ s) :=
  isClosed_eq ((Complex.continuous_re.comp contMDiff_coord.continuous).add
    (continuous_const.mul (Complex.continuous_im.comp contMDiff_coord.continuous))) continuous_const

theorem isCompact_chords (σ : ℝ) : IsCompact (chords σ) := by
  rw [chords_eq]
  exact ((isClosed_chord σ 1).union (isClosed_chord σ (-1))).isCompact

theorem disjoint_chord (σ : ℝ) (hs : s ≠ 0) : Disjoint (chord σ s) (chord σ (-s)) :=
  disjoint_left.2 fun x (h : _ = s) (h' : _ = -s) => hs (by linarith)

theorem normSq_line (hσ : σ ^ 2 = 1) (hs : s ^ 2 = 1) (t : ℝ) :
    ‖line σ s t‖ ^ 2 = 1 - 2 * (t * (1 - t)) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, line_re, line_im]
  linear_combination ((1 - t) ^ 2 + σ ^ 2 * t ^ 2) * hs + t ^ 2 * hσ

theorem norm_line_le (hσ : σ ^ 2 = 1) (hs : s ^ 2 = 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖line σ s t‖ ≤ 1 := fun t ht => by
  have := normSq_line hσ hs t
  have := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  nlinarith [norm_nonneg (line σ s t)]

theorem contDiff_line (σ s : ℝ) : ContDiff ℝ ∞ (line σ s) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
  exact (contDiff_const.mul (contDiff_const.sub h)).add ((contDiff_const.mul h).mul contDiff_const)

theorem deriv_line (σ s t : ℝ) : deriv (line σ s) t = s * (σ * Complex.I - 1) := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  refine (((h.const_sub 1).const_mul (s : ℂ)).add
    ((h.const_mul ((s : ℂ) * σ)).mul_const Complex.I)).deriv.trans ?_
  ring

/-- The path runs over the chord. -/
theorem image_path (hσ : σ ^ 2 = 1) (hs : s ^ 2 = 1) :
    path (line σ s) (norm_line_le hσ hs) '' Icc 0 1 = chord σ s := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    show (coord _).re + σ * (coord _).im = s
    rw [coord_path _ _ ht, line_re, line_im]
    linear_combination s * t * hσ
  · intro (hx : (coord x).re + σ * (coord x).im = s)
    have hn : (coord x).re ^ 2 + (coord x).im ^ 2 ≤ 1 := by
      have := norm_coord_le x
      rw [← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply] at this
      linarith
    have him : (coord x).im = σ * (s - (coord x).re) := by
      rw [← hx]
      linear_combination -(coord x).im * hσ
    have hq : (s * (coord x).re) ^ 2 ≤ s * (coord x).re := by
      rw [him] at hn
      nlinarith
    have ht : 1 - s * (coord x).re ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith, by nlinarith [sq_nonneg (s * (coord x).re)]⟩
    refine ⟨_, ht, coord_injective ((coord_path _ _ ht).trans (Complex.ext ?_ ?_))⟩
    · rw [line_re]
      linear_combination (coord x).re * hs
    · rw [line_im, him]
      linear_combination -σ * (coord x).re * hs

theorem injOn_path (hσ : σ ^ 2 = 1) (hs : s ^ 2 = 1) :
    InjOn (path (line σ s) (norm_line_le hσ hs)) (Icc 0 1) := fun t ht u hu h => by
  have h1 := congrArg (fun x => (coord x).re) h
  simp only [coord_path _ _ ht, coord_path _ _ hu, line_re] at h1
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs
  linarith [mul_left_cancel₀ hs0 h1]

/-- Inside the disc a chord is an arc, and at the circle it ends. -/
theorem isArcAt_or_isEndAt_chord (hσ : σ ^ 2 = 1) (hs : s ^ 2 = 1) {x : ClosedBall 2}
    (hx : x ∈ chord σ s) : IsArcAt (chord σ s) x ∨ IsEndAt (chord σ s) x := by
  have hf := contDiff_line σ s
  have hn := norm_line_le hσ hs
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs
  rw [← image_path hσ hs] at hx ⊢
  obtain ⟨t, ht, rfl⟩ := hx
  have hv := dcoord_path (line σ s) hf hn ht
  rw [deriv_line] at hv
  have hq := normSq_line hσ hs t
  rw [← coord_path _ hn ht] at hq
  by_cases h : t = 0 ∨ t = 1
  · have h1 : ‖coord (path (line σ s) hn t)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, hq]
      rcases h with rfl | rfl <;> norm_num
    refine .inr (isEndAt_image_Icc zero_lt_one (contMDiffOn_path _ hf hn) (injOn_path hσ hs) h
      ((isBoundaryPoint_iff _).2 h1) fun hm => ?_)
    have h0 := inner_eq_zero_of_mem_boundaryTangentSpace hm
    rw [hv, coord_path _ hn ht, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      line_re, line_im] at h0
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im] at h0
    rcases h with rfl | rfl
    · nlinarith
    · nlinarith
  · have h1 : t ∈ Ioo (0 : ℝ) 1 := by
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with h' | h' | h'
      · exact absurd (.inl h') h
      · exact absurd (.inr h') h
      · exact h'
    refine .inl (isArcAt_image_Icc (contMDiffOn_path _ hf hn) (injOn_path hσ hs) h1 (fun h0 => ?_)
      (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_))
    · have h2 := congrArg Complex.re (((congrArg _ (congrArg (fun L : ℝ →L[ℝ] _ => L 1) h0)).trans
        (map_zero _)).symm.trans hv)
      simp [hs0] at h2
    · rw [(isBoundaryPoint_iff _).1 hb] at hq
      nlinarith [mul_pos h1.1 (sub_pos.2 h1.2)]

theorem isArcAt_or_isEndAt (hσ : σ ^ 2 = 1) {x : ClosedBall 2} (hx : x ∈ chords σ) :
    IsArcAt (chords σ) x ∨ IsEndAt (chords σ) x := by
  have key : ∀ s : ℝ, s ^ 2 = 1 → x ∈ chord σ s →
      IsArcAt (chord σ s ∪ chord σ (-s)) x ∨ IsEndAt (chord σ s ∪ chord σ (-s)) x := by
    intro s hs hx
    have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs
    have hU : IsOpen (chord σ (-s))ᶜ := (isClosed_chord σ (-s)).isOpen_compl
    have hxU : x ∈ (chord σ (-s))ᶜ := disjoint_left.1 (disjoint_chord σ hs0) hx
    have he : chord σ s ∩ (chord σ (-s))ᶜ = (chord σ s ∪ chord σ (-s)) ∩ (chord σ (-s))ᶜ := by
      rw [union_inter_distrib_right, inter_compl_self, union_empty]
    rw [← isArcAt_congr hU hxU he, ← isEndAt_congr hU hxU he]
    exact isArcAt_or_isEndAt_chord hσ hs hx
  rw [chords_eq] at hx ⊢
  rcases hx with hx | hx
  · exact key 1 (by norm_num) hx
  · have h := key (-1) (by norm_num) hx
    rwa [neg_neg, union_comm] at h

/-- The chords end at the four points `1`, `i`, `-1`, `-i`. -/
theorem isEndAt_iff (hσ : σ ^ 2 = 1) {x : ClosedBall 2} : IsEndAt (chords σ) x ↔ x ∈ marked := by
  constructor
  · intro h
    have h1 := (isBoundaryPoint_iff x).1 (isBoundaryPoint_of_isEndAt h)
    have h2 : |(coord x).re + σ * (coord x).im| = 1 := h.mem
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply] at h1
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs] at h2
    have h3 : (coord x).re * (coord x).im = 0 := by
      linear_combination σ / 2 * h2 - σ / 2 * h1 - ((coord x).re * (coord x).im +
        σ * (coord x).im ^ 2 / 2) * hσ
    simp only [marked, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Complex.ext_iff]
    rcases mul_eq_zero.1 h3 with h0 | h0
    · rw [h0, zero_mul, zero_add, one_pow, mul_self_eq_one_iff] at h1
      rcases h1 with h1 | h1 <;> simp [h0, h1]
    · rw [h0, mul_zero, add_zero, one_pow, mul_self_eq_one_iff] at h1
      rcases h1 with h1 | h1 <;> simp [h0, h1]
  · intro h
    have h1 : ‖coord x‖ = 1 := norm_of_mem h
    have h2 : x ∈ chords σ := by
      have h3 : |σ| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hσ, one_pow]
      show |(coord x).re + σ * (coord x).im| = 1
      simp only [marked, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] at h
      rcases h with h | h | h | h <;> simp [h, h3]
    exact (isArcAt_or_isEndAt hσ h2).resolve_left fun h3 =>
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 (isInteriorPoint_of_isArcAt h3)
        ((isBoundaryPoint_iff x).2 h1)

/-- The rotations of the plane, by the angle `π t / 2` at the time `t`. -/
def spin (t : ℝ) : ℂ :=
  Complex.exp ((t * (Real.pi / 2) : ℝ) * Complex.I)

theorem norm_spin_mul (t : ℝ) (x : ClosedBall 2) : ‖spin t * coord x‖ ≤ 1 := by
  rw [norm_mul, spin, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_coord_le x

theorem spin_mul_spin_neg (t : ℝ) : spin t * spin (-t) = 1 := by
  rw [spin, spin, ← Complex.exp_add, neg_mul, Complex.ofReal_neg, neg_mul, add_neg_cancel,
    Complex.exp_zero]

theorem contMDiff_rotate (ε : ℝ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
    fun x : ℝ × ClosedBall 2 => point (spin (ε * x.1) * coord x.2) (norm_spin_mul _ _) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => spin (ε * t) :=
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).mul contDiff_const)).mul
      contDiff_const).cexp
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℂ) ∞
      fun x : ℝ × ClosedBall 2 => spin (ε * x.1) * coord x.2 :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      ((h1.contMDiff.comp contMDiff_fst).prodMk_space (contMDiff_coord.comp contMDiff_snd))
  exact isSmoothDomain.contMDiff_of_comp (toComplex.symm.contDiff.contMDiff.comp h2)

/-- **The quarter turn** of the disc, as an isotopy: at the time `t` the disc is turned by the
angle `π t / 2`. -/
def turn : (ℝ × ClosedBall 2) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡∂ 2), 𝓘(ℝ, ℝ).prod (𝓡∂ 2)⟯ (ℝ × ClosedBall 2) where
  toFun x := (x.1, point (spin (1 * x.1) * coord x.2) (norm_spin_mul _ _))
  invFun x := (x.1, point (spin (-1 * x.1) * coord x.2) (norm_spin_mul _ _))
  left_inv x := Prod.ext rfl (coord_injective (by
    rw [coord_point, coord_point, neg_one_mul, one_mul, ← mul_assoc, mul_comm (spin (-x.1)),
      spin_mul_spin_neg, one_mul]))
  right_inv x := Prod.ext rfl (coord_injective (by
    rw [coord_point, coord_point, neg_one_mul, one_mul, ← mul_assoc, spin_mul_spin_neg, one_mul]))
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_rotate 1)
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_rotate (-1))

theorem coord_turn (t : ℝ) (x : ClosedBall 2) : coord (turn (t, x)).2 = spin t * coord x :=
  (coord_point _ (norm_spin_mul _ _)).trans (by rw [one_mul])

theorem turn_zero (x : ClosedBall 2) : turn (0, x) = (0, x) :=
  Prod.ext rfl (coord_injective (by rw [coord_turn]; simp [spin]))

/-- The quarter turn carries the chords of slope `-1` onto the chords of slope `1`. -/
theorem image_turn : (fun x => (turn (1, x)).2) '' chords 1 = chords (-1) := by
  have h : ∀ x, (turn (1, x)).2 ∈ chords (-1) ↔ x ∈ chords 1 := fun x => by
    have hs : spin 1 = Complex.I := by
      rw [spin, one_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
    show |(coord _).re + -1 * (coord _).im| = 1 ↔ |(coord x).re + 1 * (coord x).im| = 1
    rw [coord_turn, hs, Complex.I_mul_re, Complex.I_mul_im, ← abs_neg]
    ring_nf
  ext y
  refine ⟨fun ⟨x, hx, hy⟩ => hy ▸ (h x).2 hx, fun hy => ?_⟩
  have h1 : (turn (1, (turn.symm (1, y)).2)).2 = y :=
    congrArg Prod.snd (turn.apply_symm_apply (1, y))
  exact ⟨_, (h _).1 (h1.symm ▸ hy), h1⟩

/-- **A homeomorphism of the disc that fixes the four points** does not carry the chords of slope
`-1`, one of which joins `1` to `i`, onto the chords of slope `1`. -/
theorem image_ne_of_fixed (φ : ClosedBall 2 ≃ₜ ClosedBall 2) (h : ∀ x ∈ marked, φ x = x) :
    φ '' chords 1 ≠ chords (-1) := by
  intro he
  rw [chords_eq, chords_eq, image_union] at he
  have hc : IsPreconnected (φ '' chord 1 1) := by
    rw [← image_path (by norm_num) (by norm_num)]
    exact (isPreconnected_Icc.image _
      (contMDiffOn_path _ (contDiff_line 1 1) _).continuousOn).image _ φ.continuous.continuousOn
  have h1 : ∀ (z : ℂ) (hz : ‖z‖ ≤ 1), z ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ) →
      z.re + z.im = 1 → point z hz ∈ φ '' chord 1 1 := fun z hz hm hl =>
    ⟨point z hz, by simpa [chord, coord_point] using hl, h _ (by rwa [marked, mem_ofPred_eq,
      coord_point])⟩
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 hc _ _ (isClosed_chord (-1) 1)
    (isClosed_chord (-1) (-1)) (subset_union_left.trans he.subset)
    ⟨point 1 (by simp), h1 1 _ (by simp) (by simp), by simp [chord, coord_point]⟩
    ⟨point Complex.I (by simp), h1 _ _ (by simp) (by simp), by simp [chord, coord_point]⟩
  exact disjoint_left.1 (disjoint_chord (-1) one_ne_zero) hx hx'

end ComplementaryLemmas.DiscChords
