/-
Products of a disc with a segment pinched over the rim, and maps induced on quotients.
-/
import Canon.Lemmas.Topology.CompactQuotient
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Pinched products

The product of a closed disc with a segment, with the segments over the rim pinched to points, is
a closed ball; the product of two segments, pinched over the ends of the second, is a closed disc.
These are the shapes of the new parts of the standard handles.

## Main results

* `BordismPresentation.Generation.exists_descend`: a map with the fibres of a quotient map
  descends to an injective map.
* `exists_pinched_disc`, `exists_pinched_ball`: the two pinching maps.
-/

open Set Metric
open scoped unitInterval

noncomputable section

namespace BordismPresentation.Generation

/-- A continuous map which has the fibres of a continuous surjection from a compact space onto a
Hausdorff space descends to an injective continuous map with the same image. -/
theorem exists_descend {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace Z] {f : X → Y} (hf : Continuous f) (hs : Function.Surjective f)
    {g : X → Z} (hg : Continuous g) (h : ∀ x x', f x = f x' ↔ g x = g x') :
    ∃ e : C(Y, Z), Function.Injective e ∧ (∀ x, e (f x) = g x) ∧ range e = range g := by
  have hq := Topology.IsQuotientMap.of_compact_t2 hf hs
  let e : Y → Z := fun y => g (Function.surjInv hs y)
  have he : ∀ x, e (f x) = g x := fun x => (h _ _).1 (Function.surjInv_eq hs (f x))
  have hec : Continuous e := by
    rw [hq.continuous_iff]
    exact (funext he : e ∘ f = g) ▸ hg
  refine ⟨⟨e, hec⟩, fun y y' hy => ?_, he, ?_⟩
  · obtain ⟨x, rfl⟩ := hs y
    obtain ⟨x', rfl⟩ := hs y'
    exact (h x x').2 ((he x).symm.trans (hy.trans (he x')))
  · refine Subset.antisymm (range_subset_iff.2 fun y => ⟨_, rfl⟩) (range_subset_iff.2 fun x => ?_)
    exact ⟨f x, he x⟩

/-- Where the height `a` of a pinched segment is positive, equal heights give equal parameters. -/
private theorem eq_of_pinch {a : ℝ} (ha : a ≠ 0) {t t' : I}
    (h : (2 * (t : ℝ) - 1) * a = (2 * (t' : ℝ) - 1) * a) : t = t' :=
  Subtype.ext (by have := mul_right_cancel₀ ha h; linarith)

/-- Every height in the pinched segment of half length `√q` is taken. -/
private theorem exists_pinch {q y : ℝ} (hq : 0 ≤ q) (hy : y ^ 2 ≤ q) :
    ∃ t : I, (2 * (t : ℝ) - 1) * Real.sqrt q = y := by
  rcases hq.eq_or_lt with rfl | hpos
  · exact ⟨0, by rw [Real.sqrt_zero, mul_zero]; nlinarith⟩
  · have hs := Real.sqrt_pos.2 hpos
    have hb : |y / Real.sqrt q| ≤ 1 := by
      rw [abs_div, abs_of_pos hs, div_le_one hs]
      exact Real.abs_le_sqrt hy
    rw [abs_le] at hb
    refine ⟨⟨(y / Real.sqrt q + 1) / 2, by constructor <;> linarith [hb.1, hb.2]⟩, ?_⟩
    field_simp
    ring

/-- The square pinched over two opposite edges is the closed disc, the middle of each segment on
the first axis. -/
theorem exists_pinched_disc : ∃ Φ : C(I × I, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
    Function.Surjective Φ ∧ (∀ p p', Φ p = Φ p' ↔
      p = p' ∨ p.2 = p'.2 ∧ (p.2 = 0 ∨ p.2 = 1)) ∧
    ∀ p : I × I, (Φ p : EuclideanSpace ℝ (Fin 2)) = !₂[2 * (p.2 : ℝ) - 1,
      (2 * (p.1 : ℝ) - 1) * Real.sqrt (1 - (2 * (p.2 : ℝ) - 1) ^ 2)] := by
  let q : I → ℝ := fun w => 1 - (2 * (w : ℝ) - 1) ^ 2
  have hq : ∀ w, 0 ≤ q w := fun w => by
    simp only [q]; nlinarith [w.2.1, w.2.2]
  let g : I × I → EuclideanSpace ℝ (Fin 2) := fun p =>
    !₂[2 * (p.2 : ℝ) - 1, (2 * (p.1 : ℝ) - 1) * Real.sqrt (q p.2)]
  have hmem : ∀ p, g p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun p => by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, g]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_pow, Real.sq_sqrt (hq _)]
    have h2 : (2 * (p.1 : ℝ) - 1) ^ 2 ≤ 1 := by nlinarith [p.1.2.1, p.1.2.2]
    nlinarith [mul_le_mul_of_nonneg_right h2 (hq p.2)]
  have hgc : Continuous g := by fun_prop
  refine ⟨⟨fun p => ⟨g p, hmem p⟩, hgc.subtype_mk _⟩, fun v => ?_, fun p p' => ?_, fun _ => rfl⟩
  · have hv : (v : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (v : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 ≤ 1 := by
      have h := mem_closedBall_zero_iff.1 v.2
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_one] at h
      simpa [Fin.sum_univ_two] using h
    set x := (v : EuclideanSpace ℝ (Fin 2)) 0
    let w : I := ⟨(x + 1) / 2, by
      constructor <;> nlinarith [sq_nonneg ((v : EuclideanSpace ℝ (Fin 2)) 1)]⟩
    obtain ⟨t, ht⟩ := exists_pinch (y := (v : EuclideanSpace ℝ (Fin 2)) 1) (hq w)
      (by simp only [q, w]; ring_nf; ring_nf at hv; linarith)
    refine ⟨(t, w), Subtype.ext (PiLp.ext fun i => ?_)⟩
    fin_cases i
    · simp [g, w, x]; ring
    · simpa [g] using ht
  · constructor
    · intro h
      have h0 := congrArg (fun v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        (v : EuclideanSpace ℝ (Fin 2)) 0) h
      have h1 := congrArg (fun v : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        (v : EuclideanSpace ℝ (Fin 2)) 1) h
      simp [g] at h0 h1
      have hw : p.2 = p'.2 := Subtype.ext (by linarith)
      rw [← hw] at h1
      by_cases hz : p.2 = 0 ∨ p.2 = 1
      · exact Or.inr ⟨hw, hz⟩
      · refine Or.inl (Prod.ext (eq_of_pinch ?_ h1) hw)
        push Not at hz
        have h0' : (0 : ℝ) < p.2 := unitInterval.pos_iff_ne_zero.2 hz.1
        have h1' : (p.2 : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 hz.2
        exact (Real.sqrt_pos.2 (by simp only [q]; nlinarith)).ne'
    · rintro (rfl | ⟨hw, hz⟩)
      · rfl
      · have hq0 : q p.2 = 0 := by
          rcases hz with h | h
          · simp [q, h]
          · norm_num [q, h]
        apply Subtype.ext
        show g p = g p'
        simp [g, ← hw, hq0]

/-- The product of the closed disc with a segment, pinched over the circle, is the closed ball. -/
theorem exists_pinched_ball :
    ∃ Φ : C(I × closedBall (0 : ℂ) 1, closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
      Function.Surjective Φ ∧ ∀ p p', Φ p = Φ p' ↔
        p = p' ∨ p.2 = p'.2 ∧ ‖(p.2 : ℂ)‖ = 1 := by
  let q : closedBall (0 : ℂ) 1 → ℝ := fun z => 1 - ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2)
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hq : ∀ z, 0 ≤ q z := fun z => by
    have h := mem_closedBall_zero_iff.1 z.2
    simp only [q]; rw [← hn]; nlinarith [norm_nonneg (z : ℂ)]
  let g : I × closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3) := fun p =>
    !₂[(p.2 : ℂ).re, (p.2 : ℂ).im, (2 * (p.1 : ℝ) - 1) * Real.sqrt (q p.2)]
  have hmem : ∀ p, g p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun p => by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, g]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_pow, Real.sq_sqrt (hq _)]
    have h2 : (2 * (p.1 : ℝ) - 1) ^ 2 ≤ 1 := by nlinarith [p.1.2.1, p.1.2.2]
    have h3 : q p.2 = 1 - ((p.2 : ℂ).re ^ 2 + (p.2 : ℂ).im ^ 2) := rfl
    nlinarith [mul_le_mul_of_nonneg_right h2 (hq p.2)]
  have hgc : Continuous g := by fun_prop
  refine ⟨⟨fun p => ⟨g p, hmem p⟩, hgc.subtype_mk _⟩, fun v => ?_, fun p p' => ?_⟩
  · have hv : (v : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (v : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
        (v : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 ≤ 1 := by
      have h := mem_closedBall_zero_iff.1 v.2
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_one] at h
      simpa [Fin.sum_univ_three] using h
    let z : ℂ := ⟨(v : EuclideanSpace ℝ (Fin 3)) 0, (v : EuclideanSpace ℝ (Fin 3)) 1⟩
    have hz : z ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]
      nlinarith [hn z, norm_nonneg z, sq_nonneg ((v : EuclideanSpace ℝ (Fin 3)) 2)]
    obtain ⟨t, ht⟩ := exists_pinch (y := (v : EuclideanSpace ℝ (Fin 3)) 2) (hq ⟨z, hz⟩)
      (by simp only [q, z]; linarith)
    refine ⟨(t, ⟨z, hz⟩), Subtype.ext (PiLp.ext fun i => ?_)⟩
    fin_cases i <;> simp_all [g, z]
  · constructor
    · intro h
      have hc : ∀ i : Fin 3, g p i = g p' i := fun i => congrArg
        (fun v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          (v : EuclideanSpace ℝ (Fin 3)) i) h
      have h0 := hc 0
      have h1 := hc 1
      have h2 := hc 2
      simp [g] at h0 h1 h2
      have hw : p.2 = p'.2 := Subtype.ext (Complex.ext h0 h1)
      rw [← hw] at h2
      by_cases hz : ‖(p.2 : ℂ)‖ = 1
      · exact Or.inr ⟨hw, hz⟩
      · refine Or.inl (Prod.ext (eq_of_pinch ?_ h2) hw)
        have hlt : ‖(p.2 : ℂ)‖ < 1 :=
          lt_of_le_of_ne (mem_closedBall_zero_iff.1 p.2.2) hz
        refine (Real.sqrt_pos.2 ?_).ne'
        simp only [q]
        rw [← hn]
        nlinarith [norm_nonneg (p.2 : ℂ)]
    · rintro (rfl | ⟨hw, hz⟩)
      · rfl
      · have hq0 : q p.2 = 0 := by simp only [q]; rw [← hn, hz]; norm_num
        apply Subtype.ext
        show g p = g p'
        simp [g, ← hw, hq0]

end BordismPresentation.Generation
