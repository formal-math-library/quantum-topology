import Canon.Lemmas.ComplementaryLemmas.SkeinStated.BigonDiagrams

/-!
# Horizontal arcs in the square bigon

The two strands of the square bigon, counted along its upper side, and heights for them that go up
along the one edge and down along the other. A round loop in the middle of the bigon.

## Main definitions

* `ComplementaryLemmas.StatedDiagram.strandIndex`: the strands in their order along the upper side.
* `ComplementaryLemmas.StatedDiagram.crossed`: heights that change their order from edge to edge.
* `ComplementaryLemmas.StatedDiagram.noArcs`: the empty tangle of the bigon, or a round loop in it. -/

noncomputable section

open Set Function unitInterval ThickenedOrientation ArcMarkedSurface
open scoped Manifold

namespace ComplementaryLemmas.StatedDiagram

open ArcMarkedSurface.TwoStrands (mid centre endParam mem_interior_Icc_iff)
open GluedBigons (bigon)
open SquareEdgeChart (Square)

/-- The strands of the square bigon in their order along the upper side. -/
def strandIndex : Fin 2 ≃ Bool where
  toFun i := decide (i = 0)
  invFun a := cond a 0 1
  left_inv i := by fin_cases i <;> rfl
  right_inv a := by cases a <;> rfl

/-- The projected cores of the two strands are disjoint and embedded. -/
theorem injective_core (h : Heights) :
    Injective fun p : Bool × I => (pairArc h p.1 (mid, p.2, mid)).1 := by
  rintro ⟨a, t⟩ ⟨a', t'⟩ he
  have he : place a t = place a' t' := (pairArc_fst h a mid t).symm.trans
    (Eq.trans he (pairArc_fst h a' mid t'))
  have h1 : centre a = centre a' := congrArg (fun w : Square => (w.1 : ℝ)) he
  have h2 : 2 * (t : ℝ) - 1 = 2 * t' - 1 := congrArg (fun w : Square => (w.2 : ℝ)) he
  obtain rfl : t = t' := Subtype.ext (by linarith)
  cases a <;> cases a' <;> first | rfl | (norm_num [centre] at h1)

/-- Each strand runs from the left edge to the right edge. -/
theorem ends_core (h : Heights) (a : Bool) :
    (pairArc h a (mid, 0, mid)).1 ∈ range (bigon.edge false) ∧
      (pairArc h a (mid, 1, mid)).1 ∈ range (bigon.edge true) :=
  ⟨⟨_, (pairArc_end h a false mid).symm⟩, ⟨_, (pairArc_end h a true mid).symm⟩⟩

/-- The strands are counted along the right edge. -/
theorem along_core (h : Heights) : ∃ s : Fin 2 → I, StrictMono s ∧
    ∀ i, (pairArc h (strandIndex i) (mid, 1, mid)).1 = bigon.edge true (s i) := by
  refine ⟨fun i => endParam (xor (strandIndex i) true), fun i j hij => ?_,
    fun i => pairArc_end h _ true mid⟩
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  change (1 / 4 : ℝ) < 3 / 4
  norm_num

/-- Heights for two strands: over `x = 1/2` they go down from the lower to the upper side, over
`x = -1/2` they go up. -/
def crossed : Heights where
  toFun a p := cond a (1 - 2 * (p.1 : ℝ)) (2 * p.1 - 1) / 8 + ((p.2 : ℝ) - 1 / 2) / 32
  continuous a := by cases a <;> simp only [cond_false, cond_true] <;> fun_prop
  strictMono a t s s' h := by
    have h' : (s : ℝ) < s' := h
    change _ + ((s : ℝ) - 1 / 2) / 32 < _ + ((s' : ℝ) - 1 / 2) / 32
    linarith
  abs_lt a p := by
    have := p.1.2.1
    have := p.1.2.2
    have := p.2.2.1
    have := p.2.2.2
    cases a <;> exact abs_lt.2 ⟨by simp only [cond_false, cond_true]; linarith,
      by simp only [cond_false, cond_true]; linarith⟩

/-- On the lower side the strand over `x = 1/2` is the higher one, on the upper side the other. -/
theorem crossed_lt (e : Bool) (s s' : I) :
    crossed.toFun e (cond e 1 0, s) < crossed.toFun (!e) (cond e 1 0, s') := by
  have h1 := s.2.2
  have h2 := s'.2.1
  cases e
  · change (2 * ((0 : I) : ℝ) - 1) / 8 + ((s : ℝ) - 1 / 2) / 32 <
      (1 - 2 * ((0 : I) : ℝ)) / 8 + ((s' : ℝ) - 1 / 2) / 32
    rw [Icc.coe_zero]
    linarith
  · change (1 - 2 * ((1 : I) : ℝ)) / 8 + ((s : ℝ) - 1 / 2) / 32 <
      (2 * ((1 : I) : ℝ) - 1) / 8 + ((s' : ℝ) - 1 / 2) / 32
    rw [Icc.coe_one]
    linarith

theorem eq_of_crossed_lt {e c c' : Bool}
    (h : crossed.toFun c (cond e 1 0, mid) < crossed.toFun c' (cond e 1 0, mid)) :
    c = e ∧ c' = !e := by
  have h1 := crossed_lt e mid mid
  cases c <;> cases c' <;> cases e <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd h (lt_irrefl _) | exact absurd h h1.not_gt

theorem crossed_ne (e : Bool) (s s' : I) : crossed.toFun false (cond e 1 0, FramedLink.band s) ≠
    crossed.toFun true (cond e 1 0, FramedLink.band s') := by
  cases e
  · exact (crossed_lt false _ _).ne
  · exact (crossed_lt true _ _).ne'

/-! ### A round loop -/

theorem circle_norm_sq (θ : Circle) : (θ : ℂ).re ^ 2 + (θ : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe θ
  rw [Complex.normSq_apply] at h
  linarith

theorem ring_mem (θ : Circle) (s : I) :
    |(1 + (s : ℝ)) / 4 * (θ : ℂ).re| < 1 ∧ |(1 + (s : ℝ)) / 4 * (θ : ℂ).im| < 1 := by
  have h := circle_norm_sq θ
  have hre : |(θ : ℂ).re| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have him : |(θ : ℂ).im| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have h0 := s.2.1
  have h1 := s.2.2
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (1 + (s : ℝ)) / 4)]
  constructor <;> nlinarith [abs_nonneg (θ : ℂ).re, abs_nonneg (θ : ℂ).im]

/-- A round loop in the middle of the thickened square, framed along the square. -/
def ring : FramedLink (Square × Icc (-1 : ℝ) 1) where
  ι := Unit
  toFun _ := ⟨fun p => ((⟨(1 + (p.2.1 : ℝ)) / 4 * (p.1 : ℂ).re, abs_le.1 (ring_mem p.1 p.2.1).1.le⟩,
    ⟨(1 + (p.2.1 : ℝ)) / 4 * (p.1 : ℂ).im, abs_le.1 (ring_mem p.1 p.2.1).2.le⟩),
    ⟨(p.2.2 : ℝ) - 1 / 2, by linarith [p.2.2.2.1], by linarith [p.2.2.2.2]⟩), by
      have h1 : Continuous fun p : Circle × I × I => (p.1 : ℂ).re :=
        Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
      have h2 : Continuous fun p : Circle × I × I => (p.1 : ℂ).im :=
        Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
      fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, θ, s, u⟩ ⟨⟨⟩, θ', s', u'⟩ h
    have hx : (1 + (s : ℝ)) / 4 * (θ : ℂ).re = (1 + (s' : ℝ)) / 4 * (θ' : ℂ).re :=
      congrArg (fun q : Square × Icc (-1 : ℝ) 1 => (q.1.1 : ℝ)) h
    have hy : (1 + (s : ℝ)) / 4 * (θ : ℂ).im = (1 + (s' : ℝ)) / 4 * (θ' : ℂ).im :=
      congrArg (fun q : Square × Icc (-1 : ℝ) 1 => (q.1.2 : ℝ)) h
    have hz : (u : ℝ) - 1 / 2 = u' - 1 / 2 :=
      congrArg (fun q : Square × Icc (-1 : ℝ) 1 => (q.2 : ℝ)) h
    have h0 := s.2.1
    have h0' := s'.2.1
    have hr : ((1 + (s : ℝ)) / 4) ^ 2 = ((1 + (s' : ℝ)) / 4) ^ 2 := by
      calc ((1 + (s : ℝ)) / 4) ^ 2
          = ((1 + (s : ℝ)) / 4 * (θ : ℂ).re) ^ 2 + ((1 + (s : ℝ)) / 4 * (θ : ℂ).im) ^ 2 := by
            linear_combination -((1 + (s : ℝ)) / 4) ^ 2 * circle_norm_sq θ
        _ = ((1 + (s' : ℝ)) / 4) ^ 2 := by
            rw [hx, hy]
            linear_combination ((1 + (s' : ℝ)) / 4) ^ 2 * circle_norm_sq θ'
    have hs := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 hr
    obtain rfl : s = s' := Subtype.ext (by linarith)
    obtain rfl : u = u' := Subtype.ext (by linarith)
    have hpos : (1 + (s : ℝ)) / 4 ≠ 0 := by positivity
    obtain rfl : θ = θ' := Subtype.ext (Complex.ext (mul_left_cancel₀ hpos hx)
      (mul_left_cancel₀ hpos hy))
    rfl

theorem ring_mem_interior (k : ring.ι) (x : Circle × I × I) : ring.toFun k x ∈
    (SquareEdgeChart.model.prod (𝓡∂ 1)).interior (Square × Icc (-1 : ℝ) 1) := by
  obtain ⟨h1, h2⟩ := ring_mem x.1 x.2.1
  have h3 := x.2.2.2.1
  have h4 := x.2.2.2.2
  rw [ModelWithCorners.interior_prod, mem_prod, ModelWithCorners.interior_prod, mem_prod,
    mem_interior_Icc_iff, mem_interior_Icc_iff, mem_interior_Icc_iff]
  refine ⟨⟨abs_lt.1 h1, abs_lt.1 h2⟩, ?_⟩
  change -1 < (x.2.2 : ℝ) - 1 / 2 ∧ (x.2.2 : ℝ) - 1 / 2 < 1
  constructor <;> linarith

/-- The tangle of the bigon without arcs whose closed components are those of `L`. -/
def closed (L : FramedLink (Square × Icc (-1 : ℝ) 1)) (hL : ∀ k x, L.toFun k x ∈
    (SquareEdgeChart.model.prod (𝓡∂ 1)).interior (Square × Icc (-1 : ℝ) 1)) : bigon.Tangle where
  link := L
  κ := Empty
  arc := Empty.elim
  injective p _ _ := p.1.elim
  disjoint _ _ a := a.elim
  link_mem := hL
  arc_mem a := a.elim
  end_mem a := a.elim
  end_vertical a := a.elim
  end_up a := a.elim
  heights_ne a := a.elim

end ComplementaryLemmas.StatedDiagram

end
