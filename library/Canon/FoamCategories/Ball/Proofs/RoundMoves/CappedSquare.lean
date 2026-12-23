/-
Systems of arcs across a square with a bulging top.
-/
import Canon.Lemmas.Jordan.ChordStraightening
import Canon.Lemmas.Topology.DiscSlide

/-!
# Arcs across a square with a bulging top

The capped square is the unit square with its top replaced by the graph of `x ↦ 1 + x (1 - x)`, so
that the top is strictly convex.  A system of disjoint arcs in
it from the bottom to the top is straightened by a homeomorphism that fixes the boundary.  Hence
the ends of such a system come in the same order below and above and two systems with the same
ends differ by such a homeomorphism.

## Main definitions

* `FloerLinks.RoundMoves.cappedSquare`: the cell.
* `FloerLinks.RoundMoves.IsArcSystem`: the systems of arcs.

## Main results

* `FloerLinks.RoundMoves.IsArcSystem.exists_homeomorph`: systems with the same ends
  differ by a homeomorphism that fixes the boundary.
* `FloerLinks.RoundMoves.exists_interpolation`: increasing assignments on a finite set
  extend to homeomorphisms of the line.
-/

noncomputable section

open Set Metric ComplexConjugate Jordan

namespace FloerLinks.RoundMoves

/-- The height of the top over `x`. -/
def cap (x : ℝ) : ℝ := 1 + x * (1 - x)

/-- The square with a bulging top. -/
def cappedSquare : Set ℂ := {z | z.re ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ z.im ∧ z.im ≤ cap z.re}

/-- Its open part. -/
def openCapped : Set ℂ := {z | z.re ∈ Ioo (0 : ℝ) 1 ∧ 0 < z.im ∧ z.im < cap z.re}

/-- The point of the bottom over `x`. -/
def lowPt (x : ℝ) : ℂ := ⟨x, 0⟩

/-- The point of the top over `x`. -/
def highPt (x : ℝ) : ℂ := ⟨x, cap x⟩

theorem continuous_cap : Continuous cap := by
  unfold cap
  fun_prop

theorem one_le_cap {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 1 ≤ cap x := by
  unfold cap
  nlinarith [mul_nonneg hx.1 (sub_nonneg.2 hx.2)]

theorem cap_le_two {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : cap x ≤ 2 := by
  unfold cap
  nlinarith [hx.1, hx.2, mul_nonneg hx.1 hx.1]

/-- The top is concave. -/
theorem cap_combination (x y : ℝ) {a b : ℝ} (hab : a + b = 1) :
    cap (a * x + b * y) = a * cap x + b * cap y + a * b * (x - y) ^ 2 := by
  obtain rfl : b = 1 - a := by linarith
  unfold cap
  ring

theorem convex_cappedSquare : Convex ℝ cappedSquare := by
  intro z hz w hw a b ha hb hab
  simp only [cappedSquare, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero] at hz hw ⊢
  obtain ⟨⟨z0, z1⟩, z2, z3⟩ := hz
  obtain ⟨⟨w0, w1⟩, w2, w3⟩ := hw
  refine ⟨⟨?_, ?_⟩, by positivity, ?_⟩
  · positivity
  · calc a * z.re + b * w.re ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left z1 ha) (mul_le_mul_of_nonneg_left w1 hb)
      _ = 1 := by rw [mul_one, mul_one, hab]
  · rw [cap_combination _ _ hab]
    nlinarith [mul_le_mul_of_nonneg_left z3 ha, mul_le_mul_of_nonneg_left w3 hb,
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (z.re - w.re))]

theorem isCompact_cappedSquare : IsCompact cappedSquare := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).reProdIm
    (isCompact_Icc (a := (0 : ℝ)) (b := 2))).of_isClosed_subset ?_ ?_
  · exact (isClosed_Icc.preimage Complex.continuous_re).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im (continuous_cap.comp Complex.continuous_re)))
  · exact fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans (cap_le_two hz.1)⟩

theorem openCapped_subset : openCapped ⊆ cappedSquare :=
  fun _ hz => ⟨Ioo_subset_Icc_self hz.1, hz.2.1.le, hz.2.2.le⟩

theorem interior_cappedSquare : interior cappedSquare = openCapped := by
  refine Subset.antisymm (fun z hz => ?_) (interior_maximal openCapped_subset ?_)
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
    have hm : ∀ w : ℂ, ‖w‖ < ε → z + w ∈ cappedSquare := fun w hw =>
      interior_subset (hball (by simpa [dist_eq_norm] using hw))
    have hn : ∀ s : ℝ, |s| = ε / 2 →
        z + (s : ℂ) ∈ cappedSquare ∧ z + (s : ℂ) * Complex.I ∈ cappedSquare := fun s hs => by
      constructor <;> apply hm <;> simp [hs, half_lt_self hε]
    obtain ⟨h₁, h₂⟩ := hn (ε / 2) (abs_of_pos (half_pos hε))
    obtain ⟨h₃, h₄⟩ := hn (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)])
    simp only [cappedSquare, mem_ofPred_eq, mem_Icc, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] at h₁ h₂ h₃ h₄
    exact ⟨⟨by linarith [h₃.1.1], by linarith [h₁.1.2]⟩, by linarith [h₄.2.1],
      by linarith [h₂.2.2]⟩
  · exact (isOpen_Ioo.preimage Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im (continuous_cap.comp Complex.continuous_re)))

theorem lowPt_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : lowPt x ∈ cappedSquare :=
  ⟨hx, le_rfl, zero_le_one.trans (one_le_cap hx)⟩

theorem highPt_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : highPt x ∈ cappedSquare :=
  ⟨hx, zero_le_one.trans (one_le_cap hx), le_rfl⟩

theorem lowPt_notMem (x : ℝ) : lowPt x ∉ openCapped := fun h => lt_irrefl (0 : ℝ) h.2.1

theorem highPt_notMem (x : ℝ) : highPt x ∉ openCapped := fun h => lt_irrefl (cap x) h.2.2

theorem highPt_inj {x y : ℝ} : highPt x = highPt y ↔ x = y :=
  ⟨fun h => congrArg Complex.re h, congrArg highPt⟩

theorem lowPt_ne_highPt (x : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : lowPt x ≠ highPt y := fun h =>
  absurd ((congrArg Complex.im h : (0 : ℝ) = cap y)) (zero_lt_one.trans_le (one_le_cap hy)).ne

/-- The chord from the bottom to an inner point of the top runs through the open part. -/
theorem openSegment_low_high {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    openSegment ℝ (lowPt x) (highPt y) ⊆ openCapped := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  simp only [openCapped, mem_ofPred_eq, lowPt, highPt, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, mul_zero, zero_add, mem_Ioo]
  have hc := zero_lt_one.trans_le (one_le_cap (Ioo_subset_Icc_self hy))
  refine ⟨⟨by nlinarith [mul_nonneg ha.le hx.1, mul_pos hb hy.1], ?_⟩, by positivity, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hx.2 ha.le, mul_lt_mul_of_pos_left hy.2 hb]
  · rw [cap_combination _ _ hab]
    nlinarith [mul_le_mul_of_nonneg_left (one_le_cap hx) ha.le,
      mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (x - y))]

/-- Chords of a convex cell that do not meet inside it do not separate each other's ends. -/
theorem zero_le_side_mul {A : Set ℂ} (hA : Convex ℝ A) {a b c d : ℂ} (hab : a ≠ b)
    (ha : a ∉ interior A) (hb : b ∉ interior A) (h₁ : openSegment ℝ a b ⊆ interior A)
    (h₂ : openSegment ℝ c d ⊆ interior A)
    (h : ∀ z ∈ openSegment ℝ a b, z ∉ openSegment ℝ c d) :
    0 ≤ chordSide a b c * chordSide a b d := by
  by_contra hneg
  push Not at hneg
  set p := chordSide a b c
  set q := chordSide a b d
  have hpq : p ≠ q := fun e => by
    rw [e] at hneg
    exact absurd hneg (mul_self_nonneg q).not_gt
  have hsum : q / (q - p) + -p / (q - p) = 1 := by
    rw [← add_div, ← sub_eq_add_neg, div_self (sub_ne_zero.2 hpq.symm)]
  have hpos : 0 < q / (q - p) ∧ 0 < -p / (q - p) := by
    rcases mul_neg_iff.1 hneg with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact ⟨div_pos_of_neg_of_neg hq (by linarith),
        div_pos_of_neg_of_neg (by linarith) (by linarith)⟩
    · exact ⟨div_pos hq (by linarith), div_pos (by linarith) (by linarith)⟩
  set z := (q / (q - p)) • c + (-p / (q - p)) • d
  have hz : z ∈ openSegment ℝ c d := ⟨_, _, hpos.1, hpos.2, hsum, rfl⟩
  have hz0 : chordSide a b z = 0 := by
    rw [chordSide_combination a b c d hsum]
    show q / (q - p) * p + -p / (q - p) * q = 0
    ring
  rcases mem_pair_of_chordSide_eq_zero hA hab ha hb h₁ (interior_subset (h₂ hz)) hz0 with
    h' | h' | h'
  · exact h z h' hz
  · exact ha (h' ▸ h₂ hz)
  · exact hb (h' ▸ h₂ hz)

/-- The side of a point of the top at a chord from the bottom to the top. -/
theorem side_stub_high (x y w : ℝ) :
    chordSide (lowPt x) (highPt y) (highPt w) = (w - y) * ((y - x) * (1 - w - y) - cap y) := by
  simp only [chordSide, lowPt, highPt, cap, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The side of a point of the bottom at a chord from the bottom to the top. -/
theorem side_stub_low (x y w : ℝ) :
    chordSide (lowPt x) (highPt y) (lowPt w) = -((w - x) * cap y) := by
  simp only [chordSide, lowPt, highPt, cap, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem side_stub_neg {x y w : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) : (y - x) * (1 - w - y) - cap y < 0 := by
  have h1 : |y - x| ≤ 1 := abs_le.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
  have h2 : |1 - w - y| < 1 := abs_lt.2 ⟨by linarith [hw.2, hy.2], by linarith [hw.1, hy.1]⟩
  have h3 : (y - x) * (1 - w - y) < 1 :=
    lt_of_le_of_lt (le_abs_self _) (by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) h1) h2)
  linarith [one_le_cap hy]

/-- Arcs across the capped square from the bottom at `x` to the top at `y`, disjoint in the open
part. -/
structure IsArcSystem {ι : Type*} (x y : ι → ℝ) (S : ι → Set ℂ) : Prop where
  low_mem : ∀ i, x i ∈ Ioo (0 : ℝ) 1
  high_mem : ∀ i, y i ∈ Ioo (0 : ℝ) 1
  high_inj : Function.Injective y
  stub : ∀ i, IsArc (S i) (lowPt (x i)) (highPt (y i)) ∧
    S i ⊆ openCapped ∪ {lowPt (x i), highPt (y i)}
  apart : ∀ i j, i ≠ j → ∀ z ∈ openCapped, z ∈ S i → z ∉ S j

namespace IsArcSystem

variable {ι : Type*} {x y : ι → ℝ} {S S' : ι → Set ℂ}

theorem isChordArc (h : IsArcSystem x y S) (i : ι) :
    IsChordArc cappedSquare (S i) (lowPt (x i)) (highPt (y i)) :=
  ⟨(h.stub i).1, lowPt_mem (Ioo_subset_Icc_self (h.low_mem i)),
    highPt_mem (Ioo_subset_Icc_self (h.high_mem i)), interior_cappedSquare ▸ lowPt_notMem _,
    interior_cappedSquare ▸ highPt_notMem _, interior_cappedSquare.symm ▸ (h.stub i).2,
    interior_cappedSquare.symm ▸
      openSegment_low_high (Ioo_subset_Icc_self (h.low_mem i)) (h.high_mem i)⟩

/-- **Straightening.**  One homeomorphism, fixing all off the open part, carries the chords onto
the arcs. -/
theorem exists_straighten [Finite ι] (h : IsArcSystem x y S) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ openCapped → g z = z) ∧
      ∀ i, g '' segment ℝ (lowPt (x i)) (highPt (y i)) = S i := by
  have := Fintype.ofFinite ι
  have hends : ∀ i j, i ≠ j →
      ({lowPt (x i), highPt (y i)} : Set ℂ) ≠ {lowPt (x j), highPt (y j)} := fun i j hne e => by
    rcases (e ▸ mem_insert_of_mem _ rfl : highPt (y i) ∈
        ({lowPt (x j), highPt (y j)} : Set ℂ)) with h' | h'
    · exact lowPt_ne_highPt _ (Ioo_subset_Icc_self (h.high_mem i)) h'.symm
    · exact hne (h.high_inj (highPt_inj.1 h'))
  obtain ⟨g, hg, hgL⟩ := exists_homeomorph_straighten_chords Finset.univ (fun i => lowPt (x i))
    (fun i => highPt (y i)) S convex_cappedSquare isCompact_cappedSquare
    (fun i _ => h.isChordArc i)
    (fun i _ j _ hne z hz => h.apart i j hne z (interior_cappedSquare ▸ hz))
    fun i _ j _ hne => hends i j hne
  exact ⟨g, interior_cappedSquare ▸ hg, fun i => hgL i (Finset.mem_univ _)⟩

/-- Arcs from the bottom keep their order at the top. -/
theorem lt_of_lt [Finite ι] (h : IsArcSystem x y S) {i i' : ι} (hlt : x i < x i') :
    y i < y i' := by
  have hne : i ≠ i' := fun e => hlt.ne (congrArg x e)
  obtain ⟨g, hg, hgL⟩ := h.exists_straighten
  have hs := zero_le_side_mul convex_cappedSquare (h.isChordArc i).isArc.ne
    (h.isChordArc i).left_notMem (h.isChordArc i).right_notMem (h.isChordArc i).chord
    (h.isChordArc i').chord fun z hz hz' => h.apart i i' hne (g z)
      (mapsTo_of_fix_compl g hg (interior_cappedSquare ▸ (h.isChordArc i).chord hz))
      (hgL i ▸ mem_image_of_mem _ (openSegment_subset_segment ℝ _ _ hz))
      (hgL i' ▸ mem_image_of_mem _ (openSegment_subset_segment ℝ _ _ hz'))
  rw [side_stub_low, side_stub_high] at hs
  have hq := side_stub_neg (Ioo_subset_Icc_self (h.low_mem i))
    (Ioo_subset_Icc_self (h.high_mem i)) (h.high_mem i')
  have hc := zero_lt_one.trans_le (one_le_cap (Ioo_subset_Icc_self (h.high_mem i)))
  by_contra hcon
  have h1 : 0 < (y i' - y i) * ((y i - x i) * (1 - y i' - y i) - cap (y i)) :=
    mul_pos_of_neg_of_neg
      (sub_neg.2 (lt_of_le_of_ne (not_lt.1 hcon) fun e => hne (h.high_inj e.symm))) hq
  nlinarith [mul_pos (mul_pos (sub_pos.2 hlt) hc) h1]

/-- **Systems with the same ends** differ by a homeomorphism that fixes all off the open part. -/
theorem exists_homeomorph [Finite ι] (h : IsArcSystem x y S) (h' : IsArcSystem x y S') :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ openCapped → g z = z) ∧ ∀ i, g '' S i = S' i := by
  obtain ⟨g, hg, hgL⟩ := h.exists_straighten
  obtain ⟨g', hg', hgL'⟩ := h'.exists_straighten
  refine ⟨g.symm.trans g', fun z hz => ?_, fun i => ?_⟩
  · have : g.symm z = z := g.injective (by rw [g.apply_symm_apply, hg z hz])
    rw [Homeomorph.trans_apply, this, hg' z hz]
  · rw [← hgL i, ← hgL' i, image_image]
    simp

end IsArcSystem

/-- A vertical segment of the capped square. -/
theorem segment_lowPt_highPt (x : ℝ) :
    segment ℝ (lowPt x) (highPt x) = (fun t : ℝ => (⟨x, t * cap x⟩ : ℂ)) '' Icc (0 : ℝ) 1 := by
  rw [segment_eq_image]
  refine image_congr fun t _ => Complex.ext ?_ ?_
  · simp [lowPt, highPt]
    ring
  · simp [lowPt, highPt]

/-- The vertical segments over different points form a system. -/
theorem isArcSystem_vertical {ι : Type*} {x : ι → ℝ} (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1)
    (hinj : Function.Injective x) :
    IsArcSystem x x fun i => segment ℝ (lowPt (x i)) (highPt (x i)) where
  low_mem := hx
  high_mem := hx
  high_inj := hinj
  stub i := by
    refine ⟨isArc_segment (lowPt_ne_highPt _ (Ioo_subset_Icc_self (hx i))), ?_⟩
    rw [← insert_endpoints_openSegment]
    exact insert_subset (Or.inr (Or.inl rfl)) (insert_subset (Or.inr (Or.inr rfl))
      ((openSegment_low_high (Ioo_subset_Icc_self (hx i)) (hx i)).trans subset_union_left))
  apart i j hne z _ hi hj := by
    rw [segment_lowPt_highPt] at hi hj
    obtain ⟨s, -, rfl⟩ := hi
    obtain ⟨t, -, he⟩ := hj
    exact hne (hinj (congrArg Complex.re he).symm)

/-- An increasing assignment on a finite set of the open interval extends to an increasing
homeomorphism of the line that fixes both ends of the interval. -/
theorem exists_interpolation (s : Finset ℝ) (f : ℝ → ℝ) (hs : ∀ t ∈ s, t ∈ Ioo (0 : ℝ) 1)
    (hf : ∀ t ∈ s, f t ∈ Ioo (0 : ℝ) 1) (hmono : StrictMonoOn f (s : Set ℝ)) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ t ∈ s, φ t = f t := by
  set e := s.orderEmbOfFin rfl
  have he : ∀ j, e j ∈ s := fun j => Finset.orderEmbOfFin_mem s rfl j
  obtain ⟨φ, hc, hm, h0, h1, hφ⟩ := DiscSlide.exists_strictMono_interpolation s.card 0 1 e
    (fun j => f (e j)) e.strictMono (fun i j hij => hmono (he i) (he j) (e.strictMono hij))
    (fun j => hs _ (he j)) fun j => hf _ (he j)
  refine ⟨φ, hc, hm, h0 0 le_rfl, h1 1 le_rfl, fun t ht => ?_⟩
  obtain ⟨j, rfl⟩ : t ∈ range e := by
    rw [Finset.range_orderEmbOfFin]
    exact ht
  exact hφ j

end FloerLinks.RoundMoves
