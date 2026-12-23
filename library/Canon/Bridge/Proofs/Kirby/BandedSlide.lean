import Canon.Bridge.Proofs.Kirby.BandCaps
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Bridge.Proofs.Surgery.Tube
import Canon.Kirby.HandleSlide
import Canon.Lemmas.Kirby.SlideLink
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram

/-!
# A band sum by the straight caps is a handle slide

Let two components of a framed link be joined by a band in normal form. Its band sum by the caps
`Canon.bandCap` runs along both components in their directions and crosses the band inside the
rectangle `[-1, 1] × [-5/8, 5/8]` of the plane of the chart, which is a band in the sense of
`Kirby.IsBand`. Once the second component is lowered to the far edge of the annulus below it and a
tube has the second curve as parallel and misses the rectangle, the band sum is a handle slide
`Kirby.IsHandleSlide` in the 3-sphere.

## Main results

* `Canon.Skein.Slide.SlideData.IsSumLink.isHandleSlideAt_toSphere`: the slide.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function Metric Filter

/-- Three-space. -/
private abbrev R3 := EuclideanSpace ℝ (Fin 3)

namespace Canon.Skein.Slide

/-- The unit square mapped affinely onto the rectangle `[-1, 1] × [-5/8, 5/8]` in the plane of a
band chart. -/
def flatRectangle (p : ℝ × ℝ) : R3 := !₂[2 * p.1 - 1, 5 / 4 * p.2 - 5 / 8, 0]

/-- The parametrised rectangle is smooth. -/
theorem contDiff_flatRectangle : ContDiff ℝ ∞ flatRectangle := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact (contDiff_const.mul contDiff_fst).sub contDiff_const
  · exact (contDiff_const.mul contDiff_snd).sub contDiff_const
  · exact contDiff_const

/-- The parametrised rectangle is injective. -/
theorem injective_flatRectangle : Injective flatRectangle := fun p q h => by
  have h0 := congrArg (fun x : R3 => x 0) h
  have h1 := congrArg (fun x : R3 => x 1) h
  simp [flatRectangle] at h0 h1
  exact Prod.ext h0 h1

/-- The differential of the parametrised rectangle is injective. -/
theorem fderiv_flatRectangle_injective (p : ℝ × ℝ) : Injective (fderiv ℝ flatRectangle p) := by
  let ℓ : ℝ × ℝ →L[ℝ] R3 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (!₂[2, 0, 0] : R3) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (!₂[0, 5 / 4, 0] : R3)
  have e : flatRectangle = fun q => ℓ q + !₂[-1, -(5 / 8), 0] := by
    funext q
    ext k
    fin_cases k <;> simp [flatRectangle, ℓ] <;> ring
  rw [e, fderiv_add_const, ℓ.fderiv]
  intro u v h
  have h0 := congrArg (fun x : R3 => x 0) h
  have h1 := congrArg (fun x : R3 => x 1) h
  simp [ℓ] at h0 h1
  exact Prod.ext h0 h1

/-- The rectangle lies in the cube of the band. -/
theorem flatRectangle_mem {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    flatRectangle p ∈ bandCube ∧ |flatRectangle p 0| ≤ 1 ∧ |flatRectangle p 1| ≤ 5 / 8 ∧
      flatRectangle p 2 = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ 1 ∧ p.2 ≤ 1 :=
    ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  have hx : |2 * p.1 - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hy : |5 / 4 * p.2 - 5 / 8| ≤ 5 / 8 := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨fun k => ?_, by simpa [flatRectangle] using hx, by simpa [flatRectangle] using hy,
    by simp [flatRectangle]⟩
  fin_cases k <;> simp [flatRectangle] <;> linarith

/-- Every point of the rectangle has parameters in the unit square. -/
theorem exists_flatRectangle_eq {q : R3} (hx : |q 0| ≤ 1) (hy : |q 1| ≤ 5 / 8) (hz : q 2 = 0) :
    ∃ p ∈ Icc (0 : ℝ × ℝ) 1, flatRectangle p = q := by
  obtain ⟨x0, x1⟩ := abs_le.1 hx
  obtain ⟨y0, y1⟩ := abs_le.1 hy
  refine ⟨((q 0 + 1) / 2, 4 / 5 * q 1 + 1 / 2), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
    try (simp; linarith)
  ext k
  fin_cases k <;> simp [flatRectangle, hz] <;> ring

/-- The straight cap follows one of the sides below the rectangle or lies in the rectangle between
the sides. -/
theorem bandCap_trichotomy {u : ℝ} (hu : u ∈ Ico (0 : ℝ) (1 / 16)) :
    (u ≤ 3 / 128 ∧ bandCap u = !₂[-1, 16 * u - 1, 0]) ∨
      (5 / 128 ≤ u ∧ bandCap u = !₂[1, -(16 * u), 0]) ∨
      |bandCap u 0| < 1 ∧ |bandCap u 1| ≤ 5 / 8 := by
  rcases le_or_gt u (3 / 128) with h | h
  · exact .inl ⟨h, bandCap_of_le h⟩
  rcases le_or_gt (5 / 128) u with h' | h'
  · exact .inr (.inl ⟨h', bandCap_of_ge h'⟩)
  obtain ⟨-, b0, b1, -⟩ := bandCap_bounds hu
  have s0 : 0 < capShare u := smoothTransition.pos_of_pos (by linarith)
  have s1 : capShare u < 1 := smoothTransition.lt_one_of_lt_one (by linarith)
  have hy : bandCap u 1 = -1 + 16 * ((1 - capShare u) * u + capShare u * (1 / 16 - u)) := by
    simp [bandCap]
  refine .inr (.inr ⟨?_, abs_le.2 ⟨?_, by linarith⟩⟩)
  · rw [show bandCap u 0 = -1 + 2 * capShare u by simp [bandCap], abs_lt]
    constructor <;> linarith
  · have n1 := mul_le_mul_of_nonneg_left h.le (show 0 ≤ 1 - capShare u by linarith)
    have n2 := mul_le_mul_of_nonneg_left (show 3 / 128 ≤ 1 / 16 - u by linarith) s0.le
    linarith

/-- Differentiable curves that agree on an interval have the same velocities there. -/
theorem deriv_eq_of_eqOn_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ → F}
    {lo hi u : ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (h : EqOn f g (Icc lo hi))
    (hlt : lo < hi) (hu : u ∈ Icc lo hi) : deriv f u = deriv g u := by
  have hd := uniqueDiffOn_Icc hlt u hu
  rw [← (hf u).derivWithin hd, ← (hg u).derivWithin hd]
  exact derivWithin_congr h (h hu)

namespace SlideData

variable {S : Set R3} (D : SlideData S)

/-- At each parameter the band sum by straight caps runs along one of the two curves in its
direction, outside the open edges of the rectangle, or lies in the rectangle between its
edges. -/
theorem sumCurve_bandCap_cases (t : ℝ) :
    (∃ u, D.sumCurve bandCap bandCap t = D.a u ∧
        deriv (D.sumCurve bandCap bandCap) t = (15 / 8 : ℝ) • deriv D.a u ∧
        ∀ q ∈ bandCube, D.φ q = D.a u → 5 / 8 ≤ |q 1|) ∨
      (∃ u, D.sumCurve bandCap bandCap t = D.b u ∧
        deriv (D.sumCurve bandCap bandCap) t = (15 / 8 : ℝ) • deriv D.b u ∧
        ∀ q ∈ bandCube, D.φ q = D.b u → 5 / 8 ≤ |q 1|) ∨
      ∃ q : R3, |q 0| < 1 ∧ |q 1| ≤ 5 / 8 ∧ q 2 = 0 ∧
        D.sumCurve bandCap bandCap t = D.φ q := by
  have hc := isBandCap_bandCap
  have hφ : Differentiable ℝ D.φ := D.smooth_chart.differentiable (by simp)
  have hcap : Differentiable ℝ bandCap := contDiff_bandCap.differentiable (by simp)
  have hedge : ∀ {p q : R3} {z : R3}, z = D.φ p → D.φ q = z → 5 / 8 ≤ |p 1| → 5 / 8 ≤ |q 1| :=
    fun hp hq h => by rwa [D.injective_chart (hq.trans hp)]
  rcases D.sum_cases hc hc t with ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩
  · refine .inl ⟨u, h.apply_eq, h.deriv_eq (D.smooth_a.differentiable (by simp)), fun q hq e => ?_⟩
    rcases (D.cube_left hq h.1 e).2.2 with hy | hy
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  · have he := h.apply_eq
    have hd := h.deriv_eq (hφ.comp hcap)
    rcases bandCap_trichotomy h.1 with ⟨hu, ec⟩ | ⟨hu, ec⟩ | ⟨hx, hy⟩
    · have key : EqOn (fun x => D.φ (bandCap x)) (fun x => D.a (x + 1 / 16))
          (Icc (-(1 / 16)) (3 / 128)) := fun x hx => by
        show D.φ (bandCap x) = D.a (x + 1 / 16)
        rw [bandCap_of_le hx.2, (D.side_a _ ⟨by linarith [hx.1], by linarith [hx.2]⟩).1]
        ring_nf
      have hu' : u ∈ Icc (-(1 / 16) : ℝ) (3 / 128) := ⟨by linarith [h.1.1], hu⟩
      have ek := key hu'
      refine .inl ⟨u + 1 / 16, he.trans ek, hd.trans ?_, fun q _ eq =>
        hedge ek.symm eq ?_⟩
      · rw [← deriv_comp_add_const D.a (1 / 16) u]
        congr 1
        exact deriv_eq_of_eqOn_Icc (hφ.comp hcap)
          ((D.smooth_a.differentiable (by simp)).comp (differentiable_id.add_const _)) key
          (by norm_num) hu'
      · rw [ec]
        simp
        rw [abs_of_neg (by linarith)]
        linarith
    · have key : EqOn (fun x => D.φ (bandCap x)) (fun x => D.b (x + 1 / 8))
          (Icc (5 / 128) (1 / 8)) := fun x hx => by
        show D.φ (bandCap x) = D.b (x + 1 / 8)
        rw [bandCap_of_ge hx.1, (D.side_b _ ⟨by linarith [hx.1], by linarith [hx.2]⟩).1]
        ring_nf
      have hu' : u ∈ Icc (5 / 128 : ℝ) (1 / 8) := ⟨hu, by linarith [h.1.2]⟩
      have ek := key hu'
      refine .inr (.inl ⟨u + 1 / 8, he.trans ek, hd.trans ?_, fun q _ eq =>
        hedge ek.symm eq ?_⟩)
      · rw [← deriv_comp_add_const D.b (1 / 8) u]
        congr 1
        exact deriv_eq_of_eqOn_Icc (hφ.comp hcap)
          ((D.smooth_b.differentiable (by simp)).comp (differentiable_id.add_const _)) key
          (by norm_num) hu'
      · rw [ec]
        simp
        rw [abs_of_pos (by linarith)]
        linarith
    · exact .inr (.inr ⟨bandCap u, hx, hy, bandCap_apply_two u, he⟩)
  · refine .inr (.inl ⟨u, h.apply_eq, h.deriv_eq (D.smooth_b.differentiable (by simp)),
      fun q hq e => ?_⟩)
    rcases (D.cube_right hq h.1 e).2.2 with hy | hy
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  · have he := h.apply_eq
    have hd := h.deriv_eq (hφ.comp hcap.neg)
    rcases bandCap_trichotomy h.1 with ⟨hu, ec⟩ | ⟨hu, ec⟩ | ⟨hx, hy⟩
    · have key : EqOn (fun x => D.φ (-bandCap x)) (fun x => D.b (x + 1 / 16))
          (Icc (-(1 / 16)) (3 / 128)) := fun x hx => by
        show D.φ (-bandCap x) = D.b (x + 1 / 16)
        rw [bandCap_of_le hx.2, (D.side_b _ ⟨by linarith [hx.1], by linarith [hx.2]⟩).1]
        congr 1
        ext k
        fin_cases k <;> simp
        ring
      have hu' : u ∈ Icc (-(1 / 16) : ℝ) (3 / 128) := ⟨by linarith [h.1.1], hu⟩
      have ek := key hu'
      refine .inr (.inl ⟨u + 1 / 16, he.trans ek, hd.trans ?_, fun q _ eq =>
        hedge ek.symm eq ?_⟩)
      · rw [← deriv_comp_add_const D.b (1 / 16) u]
        congr 1
        exact deriv_eq_of_eqOn_Icc (hφ.comp hcap.neg)
          ((D.smooth_b.differentiable (by simp)).comp (differentiable_id.add_const _)) key
          (by norm_num) hu'
      · rw [ec]
        simp
        rw [abs_of_pos (by linarith)]
        linarith
    · have key : EqOn (fun x => D.φ (-bandCap x)) (fun x => D.a (x + 1 / 8))
          (Icc (5 / 128) (1 / 8)) := fun x hx => by
        show D.φ (-bandCap x) = D.a (x + 1 / 8)
        rw [bandCap_of_ge hx.1, (D.side_a _ ⟨by linarith [hx.1], by linarith [hx.2]⟩).1]
        congr 1
        ext k
        fin_cases k <;> simp
        ring
      have hu' : u ∈ Icc (5 / 128 : ℝ) (1 / 8) := ⟨hu, by linarith [h.1.2]⟩
      have ek := key hu'
      refine .inl ⟨u + 1 / 8, he.trans ek, hd.trans ?_, fun q _ eq =>
        hedge ek.symm eq ?_⟩
      · rw [← deriv_comp_add_const D.a (1 / 8) u]
        congr 1
        exact deriv_eq_of_eqOn_Icc (hφ.comp hcap.neg)
          ((D.smooth_a.differentiable (by simp)).comp (differentiable_id.add_const _)) key
          (by norm_num) hu'
      · rw [ec]
        simp
        rw [abs_of_pos (by linarith)]
        linarith
    · exact .inr (.inr ⟨-bandCap u, by simpa using hx, by simpa using hy, by simp, he⟩)

/-- The caps belong to the band sum. -/
theorem cap_mem_range_sumCurve {c d : ℝ → R3} (hc : IsBandCap c) (hd : IsBandCap d) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (1 / 16)) :
    D.φ (c u) ∈ range (D.sumCurve c d) ∧ D.φ (-d u) ∈ range (D.sumCurve c d) := by
  obtain ⟨u0, u1⟩ := hu
  constructor
  · refine ⟨8 / 15 * (u + 7 / 8), ?_⟩
    have hf : Int.fract (8 / 15 * (u + 7 / 8)) = 8 / 15 * (u + 7 / 8) :=
      Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    rcases D.sum_cases hc hd (8 / 15 * (u + 7 / 8)) with ⟨v, h⟩ | ⟨v, h⟩ | ⟨v, h⟩ | ⟨v, h⟩ <;>
      have hv := h.2.1 <;> rw [hf] at hv <;> have v0 := h.1.1 <;> have v1 := h.1.2
    · linarith
    · rw [h.apply_eq, show v = u by linarith]
    · linarith
    · linarith
  · refine ⟨8 / 15 * (u + 29 / 16), ?_⟩
    have hf : Int.fract (8 / 15 * (u + 29 / 16)) = 8 / 15 * (u + 29 / 16) :=
      Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    rcases D.sum_cases hc hd (8 / 15 * (u + 29 / 16)) with ⟨v, h⟩ | ⟨v, h⟩ | ⟨v, h⟩ | ⟨v, h⟩ <;>
      have hv := h.2.1 <;> rw [hf] at hv <;> have v0 := h.1.1 <;> have v1 := h.1.2
    · linarith
    · linarith
    · linarith
    · rw [h.apply_eq, show v = u by linarith]

/-- The band sum by straight caps contains both curves outside the open edges of the rectangle. -/
theorem mem_range_sumCurve_bandCap (u : ℝ) :
    ((∀ y, |y| < 5 / 8 → D.a u ≠ D.φ !₂[-1, y, 0]) →
        D.a u ∈ range (D.sumCurve bandCap bandCap)) ∧
      ((∀ y, |y| < 5 / 8 → D.b u ≠ D.φ !₂[1, y, 0]) →
        D.b u ∈ range (D.sumCurve bandCap bandCap)) := by
  have hc := isBandCap_bandCap
  constructor <;> intro h
  · obtain ⟨v, ⟨v0, v1⟩, hv⟩ := D.periodic_a.exists_mem_Ico one_pos u (1 / 16)
    rw [hv] at h ⊢
    rcases le_or_gt (3 / 16) v with h3 | h3
    · exact ⟨_, congrArg Prod.fst (bandSplice_left (a := fun u => (D.a u, D.va u))
        ⟨h3, by linarith⟩)⟩
    have ea := (D.side_a v ⟨by linarith, by linarith⟩).1
    rcases le_or_gt (5 / 8) (16 * v - 2) with hy | hy
    · convert (D.cap_mem_range_sumCurve hc hc
        (show v - 1 / 8 ∈ Ico (0 : ℝ) (1 / 16) from ⟨by linarith, by linarith⟩)).2 using 1
      rw [ea, bandCap_of_ge (by linarith)]
      congr 1
      ext k
      fin_cases k <;> simp
      ring
    rcases le_or_gt (16 * v - 2) (-(5 / 8)) with hy' | hy'
    · convert (D.cap_mem_range_sumCurve hc hc
        (show v - 1 / 16 ∈ Ico (0 : ℝ) (1 / 16) from ⟨by linarith, by linarith⟩)).1 using 1
      rw [ea, bandCap_of_le (by linarith)]
      ring_nf
    exact absurd ea (h _ (abs_lt.2 ⟨by linarith, hy⟩))
  · obtain ⟨v, ⟨v0, v1⟩, hv⟩ := D.periodic_b.exists_mem_Ico one_pos u (1 / 16)
    rw [hv] at h ⊢
    rcases le_or_gt (3 / 16) v with h3 | h3
    · exact ⟨_, congrArg Prod.fst ((D.areSpliceable hc hc).bandSplice_right
        (b := fun u => (D.b u, D.vb u)) ⟨h3, by linarith⟩)⟩
    have eb := (D.side_b v ⟨by linarith, by linarith⟩).1
    rcases le_or_gt (5 / 8) (2 - 16 * v) with hy | hy
    · convert (D.cap_mem_range_sumCurve hc hc
        (show v - 1 / 16 ∈ Ico (0 : ℝ) (1 / 16) from ⟨by linarith, by linarith⟩)).2 using 1
      rw [eb, bandCap_of_le (by linarith)]
      congr 1
      ext k
      fin_cases k <;> simp
      ring
    rcases le_or_gt (2 - 16 * v) (-(5 / 8)) with hy' | hy'
    · convert (D.cap_mem_range_sumCurve hc hc
        (show v - 1 / 8 ∈ Ico (0 : ℝ) (1 / 16) from ⟨by linarith, by linarith⟩)).1 using 1
      rw [eb, bandCap_of_ge (by linarith)]
      ring_nf
    exact absurd eb (h _ (abs_lt.2 ⟨by linarith, hy⟩))

end SlideData

end Canon.Skein.Slide

namespace Kirby

/-- Knots in a manifold that are images under an injective differentiable map of curves in space
with positively proportional velocities at their common points are codirected. -/
theorem codirected_of_deriv_comp {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K K' : Knot.Link (𝓡 3) M 1} {F : R3 → M}
    {f g : ℝ → R3} (hF : MDifferentiable (𝓡 3) (𝓡 3) F) (hinj : Function.Injective F)
    (hK : ∀ t, K 0 t = F (f t)) (hK' : ∀ t, K' 0 t = F (g t))
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : ∀ s t, f s = g t → ∃ c : ℝ, 0 < c ∧ deriv f s = c • deriv g t) : Codirected K K' := by
  intro s t hst
  rw [hK, hK'] at hst
  obtain hfg := hinj hst
  obtain ⟨c, hc, hd⟩ := h s t hfg
  have key : ∀ {e : ℝ → R3}, Differentiable ℝ e → ∀ x,
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (F ∘ e) x (1 : ℝ) =
        mfderiv (𝓡 3) (𝓡 3) F (e x) (deriv e x) := fun {e} he x => by
    rw [mfderiv_comp x (hF _) (he x).mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  refine ⟨c, hc, ?_⟩
  rw [show K 0 = F ∘ f from funext hK, show K' 0 = F ∘ g from funext hK']
  have aux : ∀ x y u v : R3, x = y → u = c • v →
      mfderiv (𝓡 3) (𝓡 3) F x u = c • mfderiv (𝓡 3) (𝓡 3) F y v := by
    rintro x _ u v rfl rfl
    exact (mfderiv (𝓡 3) (𝓡 3) F x).map_smul c v
  exact (key hf s).trans ((aux _ _ _ _ hfg hd).trans (congrArg (c • ·) (key hg t).symm))

/-- Knots in the sphere that are images of curves in space with positively proportional
velocities at their common points are codirected. -/
theorem codirected_of_deriv
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {f g : ℝ → R3}
    (hK : ∀ t, K 0 t = Knot.stereoInv (f t)) (hK' : ∀ t, K' 0 t = Knot.stereoInv (g t))
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : ∀ s t, f s = g t → ∃ c : ℝ, 0 < c ∧ deriv f s = c • deriv g t) : Codirected K K' :=
  codirected_of_deriv_comp (Knot.contMDiff_stereoInv.mdifferentiable (by simp))
    Knot.stereoInv_injective hK hK' hf hg h

end Kirby

namespace Canon.Skein.Slide.SlideData

open SpatialFramedLink

variable {S : Set R3} {D : SlideData S} {L M : SpatialFramedLink} {i j : Fin L.numComponents}
  {f : Fin L.numComponents ≃ Fin M.numComponents}

/-- A band sum by straight caps is a slide of the component `i` over the component `j`, in the
direction of the component `i`, of the framed link with the second component
lowered across the annulus, whenever a tube of that link has the second curve as the parallel of
the second component, realises its framing and misses the rectangle of the band. -/
theorem IsSumLink.isHandleSlideAt_toSphere (hM : D.IsSumLink L i j bandCap bandCap M f)
    (hS : ∀ k, k ≠ i → k ≠ j → range (L.curve k) ⊆ S) (ha : D.a = L.curve i)
    (hva : D.va = L.framing i) (hb : D.b = L.curve j) (hvb : D.vb = L.framing j)
    {N : SpatialFramedLink} {g : Fin L.numComponents ≃ Fin N.numComponents}
    (hLN : L.IsIsotopicVia N g) (hNj : N.curve (g j) = fun t => D.b t - D.width • D.vb t)
    (hN : ∀ k, k ≠ j → N.curve (g k) = L.curve k)
    (T : Knot.Tube (Knot.Link.ofPeriodOne N.toLink g))
    (hpar : ∀ t, T j (t, 1) = D.b ((2 * π)⁻¹ * t))
    (hlk : (T.corePair j).linkingNumber 0 1 = N.framingNumber (g j))
    (hmiss : ∀ q : R3, |q 0| ≤ 1 → |q 1| ≤ 5 / 8 → q 2 = 0 → ∀ p : ℝ × ℂ, ‖p.2‖ < 1 →
      D.φ q ≠ T j p) :
    Kirby.IsHandleSlideAt (Equiv.refl _) i j (Knot.IntFramedLink.ofPeriodOne N g).toSphere
        (Knot.IntFramedLink.ofPeriodOne M f).toSphere ∧
      Kirby.Codirected ((Knot.IntFramedLink.ofPeriodOne M f).toSphere.toLink.component i)
        ((Knot.IntFramedLink.ofPeriodOne N g).toSphere.toLink.component i) := by
  have hc := isBandCap_bandCap
  have hij := hM.ne
  have hp : (2 * π) ≠ 0 := by positivity
  set σ := D.sumCurve bandCap bandCap with hσ
  set w : ℝ := (2 * π)⁻¹
  -- the curves involved
  have hTpar : ∀ t, T.toSphere.reorientFalse.parallel j 0 t = Knot.stereoInv (D.b (w * t)) :=
    fun t => congrArg Knot.stereoInv (hpar t)
  have hK₁ : ∀ t, (((Knot.IntFramedLink.ofPeriodOne N g).toSphere.toLink.reorient
      fun _ => false).component i) 0 t = Knot.stereoInv (D.a (w * t)) := fun t => by
    show Knot.stereoInv (N.curve (g i) (w * t)) = _
    rw [hN i hij, ha]
  have hK : ∀ t, ((Knot.IntFramedLink.ofPeriodOne M f).toSphere.toLink.component
      ((Equiv.refl _) i)) 0 t = Knot.stereoInv (σ (w * t)) := fun t => by
    show Knot.stereoInv (M.curve (f i) (w * t)) = _
    rw [hM.curve_sum]
  have hrange : ∀ {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
      {c : ℝ → R3}, (∀ t, K 0 t = Knot.stereoInv (c (w * t))) →
      K.carrier = Knot.stereoInv '' range c := fun {K c} hK => by
    rw [Knot.Link.carrier, ← range_comp]
    ext x
    constructor
    · intro hx
      obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hx
      rw [Subsingleton.elim l 0]
      exact ⟨w * t, (hK t).symm⟩
    · rintro ⟨u, rfl⟩
      exact mem_iUnion.2 ⟨0, 2 * π * u,
        (hK _).trans (congrArg (fun x => Knot.stereoInv (c x)) (inv_mul_cancel_left₀ hp u))⟩
  set b : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => Knot.stereoInv (D.φ (flatRectangle p)) with hbdef
  have hside : ∀ {x : ℝ} {γ : ℝ → R3},
      (∀ t, ∀ q ∈ bandCube, D.φ q = γ t → q ∈ bandSide x) →
      (∀ y, |y| ≤ 5 / 8 → D.φ !₂[x, y, 0] ∈ range γ) → ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
        (b p ∈ Knot.stereoInv '' range γ ↔ flatRectangle p 0 = x) := fun {x γ} hc hs p hp => by
    obtain ⟨hcube, -, hy, hz⟩ := flatRectangle_mem hp
    rw [Knot.stereoInv_injective.mem_set_image]
    refine ⟨fun ⟨t, ht⟩ => (hc t _ hcube ht.symm).1, fun h => ?_⟩
    convert hs _ hy using 2
    ext k
    fin_cases k <;> simp [h, hz]
  have hon : ∀ y : ℝ, |y| ≤ 5 / 8 →
      D.φ !₂[-1, y, 0] ∈ range D.a ∧ D.φ !₂[1, y, 0] ∈ range D.b := fun y hy => by
    obtain ⟨y0, y1⟩ := abs_le.1 hy
    exact ⟨⟨(y + 2) / 16, by rw [(D.side_a _ ⟨by linarith, by linarith⟩).1]; ring_nf⟩,
      ⟨(2 - y) / 16, by rw [(D.side_b _ ⟨by linarith, by linarith⟩).1]; ring_nf⟩⟩
  have hband : Kirby.IsBand b
      (((Knot.IntFramedLink.ofPeriodOne N g).toSphere.toLink.reorient fun _ => false).component i)
      (T.toSphere.reorientFalse.parallel j) := by
    refine ⟨Knot.contMDiff_stereoInv.comp
        (D.smooth_chart.comp contDiff_flatRectangle).contMDiff,
      fun p _ q _ h => injective_flatRectangle (D.injective_chart (Knot.stereoInv_injective h)),
      fun p _ => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · have hd := D.smooth_chart.differentiable (by simp)
      have hr := contDiff_flatRectangle.differentiable (by simp)
      rw [show b = Knot.stereoInv ∘ (D.φ ∘ flatRectangle) from rfl,
        mfderiv_comp p ((Knot.contMDiff_stereoInv.mdifferentiable (by simp)) _)
          ((hd _).comp p (hr p)).mdifferentiableAt, mfderiv_eq_fderiv,
        fderiv_comp p (hd _) (hr p)]
      exact (Knot.mfderiv_stereoInv_injective _).comp
        ((D.injective_fderiv _).comp (fderiv_flatRectangle_injective p))
    · rw [hrange hK₁, hside D.cube_a (fun y hy => (hon y hy).1) p hp]
      simp [flatRectangle]
    · rw [hrange hTpar, hside D.cube_b (fun y hy => (hon y hy).2) p hp]
      simp [flatRectangle]
      constructor <;> intro h <;> linarith
  have hopen : ∀ y : ℝ, |y| < 5 / 8 → 4 / 5 * y + 1 / 2 ∈ Ioo (0 : ℝ) 1 ∧
      flatRectangle (0, 4 / 5 * y + 1 / 2) = !₂[-1, y, 0] ∧
      flatRectangle (1, 4 / 5 * y + 1 / 2) = !₂[1, y, 0] := fun y hy => by
    obtain ⟨y0, y1⟩ := abs_lt.1 hy
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩ <;>
    · ext k
      fin_cases k <;> simp [flatRectangle] <;> ring
  have hsum : Kirby.IsBandSum b
      (((Knot.IntFramedLink.ofPeriodOne N g).toSphere.toLink.reorient fun _ => false).component i)
      (T.toSphere.reorientFalse.parallel j)
      ((Knot.IntFramedLink.ofPeriodOne M f).toSphere.toLink.component ((Equiv.refl _) i)) := by
    refine ⟨hband, ?_⟩
    rw [hrange hK₁, hrange hTpar, hrange hK]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [disjoint_image_iff Knot.stereoInv_injective, disjoint_left]
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      exact D.a_ne_b s t ht.symm
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      rcases D.sumCurve_bandCap_cases t with ⟨u, e, -⟩ | ⟨u, e, -⟩ | ⟨q, hx, hy, hz, e⟩ <;>
        rw [← hσ] at e <;> rw [e]
      · exact .inl (.inl (mem_image_of_mem _ (mem_range_self u)))
      · exact .inr (mem_image_of_mem _ (mem_range_self u))
      · obtain ⟨p, hp, hpe⟩ := exists_flatRectangle_eq hx.le hy hz
        exact .inl (.inr ⟨p, hp, by rw [hbdef, ← hpe]⟩)
    · rintro _ ⟨⟨_, ⟨u, rfl⟩, rfl⟩, hne⟩
      refine mem_image_of_mem _ ((D.mem_range_sumCurve_bandCap u).1 fun y hy e => hne ?_)
      exact ⟨(0, 4 / 5 * y + 1 / 2), ⟨rfl, (hopen y hy).1⟩, by
        rw [e, hbdef, ← (hopen y hy).2.1]⟩
    · rintro _ ⟨⟨_, ⟨u, rfl⟩, rfl⟩, hne⟩
      refine mem_image_of_mem _ ((D.mem_range_sumCurve_bandCap u).2 fun y hy e => hne ?_)
      exact ⟨(1, 4 / 5 * y + 1 / 2), ⟨rfl, (hopen y hy).1⟩, by
        rw [e, hbdef, ← (hopen y hy).2.2]⟩
    · rw [disjoint_left]
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ ⟨p, ⟨hp1, hp2⟩, e⟩
      have hp : p ∈ Icc (0 : ℝ × ℝ) 1 := by
        obtain ⟨h, h'⟩ := hp2
        rcases hp1 with h1 | h1 <;> exact ⟨⟨by simp [h1], h.le⟩, by simp [h1], h'.le⟩
      obtain ⟨hcube, -, -, -⟩ := flatRectangle_mem hp
      have e' : D.φ (flatRectangle p) = σ t := Knot.stereoInv_injective e
      have hy : |flatRectangle p 1| < 5 / 8 := by
        obtain ⟨h, h'⟩ := hp2
        rw [show flatRectangle p 1 = 5 / 4 * p.2 - 5 / 8 by simp [flatRectangle], abs_lt]
        constructor <;> linarith
      have hx : |flatRectangle p 0| = 1 := by
        rcases hp1 with h | h <;> norm_num [flatRectangle, h]
      rcases D.sumCurve_bandCap_cases t with ⟨u, e₁, -, h⟩ | ⟨u, e₁, -, h⟩ | ⟨q, hqx, -, -, e₁⟩
      · exact absurd (h _ hcube (e'.trans e₁)) hy.not_ge
      · exact absurd (h _ hcube (e'.trans e₁)) hy.not_ge
      · rw [D.injective_chart (e'.trans e₁)] at hx
        exact hqx.ne hx
  have hdir : Kirby.Codirected
      ((Knot.IntFramedLink.ofPeriodOne M f).toSphere.toLink.component ((Equiv.refl _) i))
      (((Knot.IntFramedLink.ofPeriodOne N g).toSphere.toLink.reorient
        fun _ => false).component i) := by
    refine Kirby.codirected_of_deriv hK hK₁ ?_ ?_ fun s t e => ?_
    · exact ((D.contDiff_sumCurve hc hc).differentiable (by simp)).comp
        (differentiable_id.const_mul w)
    · exact (D.smooth_a.differentiable (by simp)).comp (differentiable_id.const_mul w)
    · refine ⟨15 / 8, by norm_num, ?_⟩
      rw [deriv_comp_mul_left, deriv_comp_mul_left, smul_comm (15 / 8 : ℝ) w]
      congr 1
      rcases D.sumCurve_bandCap_cases (w * s) with ⟨u, e₁, h, -⟩ | ⟨u, e₁, -⟩ |
          ⟨q, hx, hy, hz, e₁⟩
      · obtain ⟨k, hk⟩ := D.injective_a u (w * t) (e₁.symm.trans e)
        rw [h, hk, ← deriv_comp_add_const D.a (k : ℝ) u,
          show (fun x => D.a (x + k)) = D.a from
            funext fun x => by simpa using (D.periodic_a.int_mul k) x]
      · exact absurd (e.symm.trans e₁) (D.a_ne_b _ _)
      · have hq : q ∈ bandCube := fun k => by
          fin_cases k <;> simp [hz] <;> linarith
        have := (D.cube_a (w * t) q hq (e₁.symm.trans e)).1
        rw [this] at hx
        norm_num at hx
  refine ⟨⟨hij, fun k hk => ?_, fun _ => false, T.toSphere.reorientFalse, b,
    ?_, fun p hp k hk => ?_, fun p hp => ?_, hsum, hdir, ?_, ?_⟩, ?_⟩
  · have ec : M.curve (f k) = N.curve (g k) := by
      rcases eq_or_ne k j with rfl | hkj
      · rw [hM.curve_over, hNj]
      · rw [hM.curve_of_ne k hk hkj, hN k hkj]
    refine ⟨funext fun t => congrArg Knot.stereoInv (congrFun ec (w * t)), ?_⟩
    show M.framingNumber (f k) = N.framingNumber (g k)
    rw [hM.framingNumber_eq_of_ne hb hvb hk, hLN.framingNumber_eq]
  · show (T.toSphere.corePair j).sphereLinkingNumber 0 1 = _
    rw [Knot.Tube.sphereLinkingNumber_corePair_toSphere, hlk]
    rfl
  · rintro ⟨t, ht⟩
    obtain ⟨hcube, -, -, hz⟩ := flatRectangle_mem hp
    have h : N.curve (g k) (w * t) = D.φ (flatRectangle p) := Knot.stereoInv_injective ht
    rcases eq_or_ne k j with rfl | hkj
    · rw [hNj] at h
      exact D.annulus_ne_band D.width ⟨D.width_pos, le_rfl⟩ _ _ hcube hz h.symm
    · rw [hN k hkj] at h
      exact disjoint_left.1 D.spectators_cube ⟨_, hcube, h.symm⟩ (hS k hk hkj (mem_range_self _))
  · rintro ⟨x, ⟨-, hx⟩, e⟩
    obtain ⟨-, h0, h1, h2⟩ := flatRectangle_mem hp
    exact hmiss _ h0 h1 h2 x (by simpa using hx) (Knot.stereoInv_injective e).symm
  · refine Kirby.codirected_of_deriv hK hTpar ?_ ?_ fun s t e => ?_
    · exact ((D.contDiff_sumCurve hc hc).differentiable (by simp)).comp
        (differentiable_id.const_mul w)
    · exact (D.smooth_b.differentiable (by simp)).comp (differentiable_id.const_mul w)
    · refine ⟨15 / 8, by norm_num, ?_⟩
      rw [deriv_comp_mul_left, deriv_comp_mul_left, smul_comm (15 / 8 : ℝ) w]
      congr 1
      rcases D.sumCurve_bandCap_cases (w * s) with ⟨u, e₁, -⟩ | ⟨u, e₁, h, -⟩ |
          ⟨q, hx, hy, hz, e₁⟩
      · exact absurd (e₁.symm.trans e) (D.a_ne_b _ _)
      · obtain ⟨-, k, hk⟩ := D.injective_annulus 0 (left_mem_Icc.2 D.width_pos.le) 0
          (left_mem_Icc.2 D.width_pos.le) u (w * t) (by simpa using e₁.symm.trans e)
        rw [h, hk, ← deriv_comp_add_const D.b (k : ℝ) u,
          show (fun x => D.b (x + k)) = D.b from
            funext fun x => by simpa using (D.periodic_b.int_mul k) x]
      · have hq : q ∈ bandCube := fun k => by
          fin_cases k <;> simp [hz] <;> linarith
        have := (D.cube_b (w * t) q hq (e₁.symm.trans e)).1
        rw [this] at hx
        norm_num at hx
  · show M.framingNumber (f i) = N.framingNumber (g i) + N.framingNumber (g j) +
      2 * ((Knot.Link.ofPeriodOne N.toLink g).toSphere.reorient fun _ => false).sphereLinkingNumber
        i j
    rw [Knot.Link.reorient_false, Knot.Link.sphereLinkingNumber_toSphere,
      Knot.Link.linkingNumber_ofPeriodOne _ _ hij, hM.framingNumber_eq hc hc ha hva hb hvb,
      hLN.framingNumber_eq, hLN.framingNumber_eq, ← hLN.linkingMatrix_eq,
      linkingMatrix, dif_neg (g.injective.ne hij)]
  · exact Eq.mp (congrArg (fun X => Kirby.Codirected _ (Knot.Link.component X i))
      (Knot.Link.reorient_false _)) hdir

end Canon.Skein.Slide.SlideData

end
