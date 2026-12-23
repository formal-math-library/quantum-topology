import Canon.Lemmas.ComplementaryLemmas.PseudoCircle
import Canon.Topology.Category.DeltaGenerated.Quillen.Compression
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.TietzeExtension

/-!
# A space over the pseudo-circle with a map to the circle

Over the open points of the pseudo-circle put a line, over one closed point the half-line of the
numbers `t ≥ 1`, over the other one that of the numbers `t ≤ -1`. Every square from the boundary of
a cube to the projection of this space to the pseudo-circle has a filler. The space has a map to the
circle, of which the circle is a retract, although the maps from the pseudo-circle itself to the
circle are constant.

## Main definitions

* `ComplementaryLemmas.PseudoCircle.Ribbon`: the space of these lines and half-lines.
* `ComplementaryLemmas.PseudoCircle.Ribbon.proj`: its projection to the pseudo-circle.
* `ComplementaryLemmas.PseudoCircle.Ribbon.toCircle`: its map to the circle.

## Main results

* `ComplementaryLemmas.PseudoCircle.Ribbon.hasCubeLifts_proj`: squares from the boundary of a cube to the
  projection have fillers.
* `ComplementaryLemmas.PseudoCircle.Ribbon.toCircle_ofCircle`: the map to the circle has a section.
-/

open Topology unitInterval KTheory DeltaGeneratedQuillen

noncomputable section

namespace ComplementaryLemmas.PseudoCircle

open KTheory.PseudoCircle

/-- Lines over the open points of the pseudo-circle, half-lines over the closed ones. -/
abbrev Ribbon : Type :=
  {x : PseudoCircle × ℝ // (x.1 = a → 1 ≤ x.2) ∧ (x.1 = b → x.2 ≤ -1)}

namespace Ribbon

/-- The projection to the pseudo-circle. -/
def proj : C(Ribbon, PseudoCircle) :=
  ⟨fun x => x.1.1, by fun_prop⟩

/-- Every square from the boundary of a cube to the projection has a filler. -/
theorem hasCubeLifts_proj : HasCubeLifts proj := by
  classical
  intro n f F hF
  have ha : IsClosed (F ⁻¹' {a}) :=
    IsClosed.preimage F.continuous (isOpen_compl_iff.1 (isOpen_star true))
  have hb : IsClosed (F ⁻¹' {b}) :=
    IsClosed.preimage F.continuous (isOpen_compl_iff.1 (isOpen_star false))
  have hA := isClosed_boundary n
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hA
    (⟨fun y => (f y).1.2, by fun_prop⟩ : C(Cube.boundary (Fin n), ℝ))
  have hg' (y : Cube.boundary (Fin n)) : g y = (f y).1.2 := DFunLike.congr_fun hg y
  let φ : (I^(Fin n)) → ℝ := fun x =>
    if F x = a then max (g x) 1 else if F x = b then min (g x) (-1) else g x
  have hφA (y : Cube.boundary (Fin n)) : φ y = (f y).1.2 := by
    have h1 := (f y).2.1
    have h2 := (f y).2.2
    have h3 : F y = (f y).1.1 := hF y
    simp only [φ, hg', h3]
    split_ifs with h4 h5
    exacts [max_eq_left (h1 h4), min_eq_left (h2 h5), rfl]
  have hc : ContinuousOn φ (Cube.boundary (Fin n) ∪ (F ⁻¹' {a} ∪ F ⁻¹' {b})) := by
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ ha hb) hA
      (ha.union hb)
    · exact g.continuous.continuousOn.congr fun y hy => (hφA ⟨y, hy⟩).trans (hg' ⟨y, hy⟩).symm
    · exact (g.continuous.max (continuous_const (y := 1))).continuousOn.congr fun y hy => if_pos hy
    · refine (g.continuous.min (continuous_const (y := -1))).continuousOn.congr fun y hy => ?_
      have hy' : F y = b := hy
      simp [φ, hy']
  obtain ⟨L, hL⟩ := ContinuousMap.exists_restrict_eq (hA.union (ha.union hb))
    ⟨_, hc.domRestrict⟩
  have hL' (y) (hy : y ∈ Cube.boundary (Fin n) ∪ (F ⁻¹' {a} ∪ F ⁻¹' {b})) : L y = φ y :=
    DFunLike.congr_fun hL ⟨y, hy⟩
  refine ⟨⟨fun y => ⟨(F y, L y), fun h => ?_, fun h => ?_⟩, by fun_prop⟩, fun y => ?_, rfl⟩
  · have h' : F y = a := h
    change 1 ≤ L y
    rw [hL' y (.inr (.inl h))]
    simp [φ, h']
  · have h' : F y = b := h
    change L y ≤ -1
    rw [hL' y (.inr (.inr h))]
    simp [φ, h']
  · exact Subtype.ext (Prod.ext (hF y) ((hL' y (.inl y.2)).trans (hφA y)))

open Classical in
/-- The lines over the two open points wrap round the two halves of the circle. -/
def toCircle : C(Ribbon, Circle) where
  toFun x := if x.1.1 = p then Circle.exp (Real.pi - Real.arcsin x.1.2) else
    Circle.exp (Real.arcsin x.1.2)
  continuous_toFun := by
    refine Continuous.if (fun x hx => ?_) (by fun_prop) (by fun_prop)
    have hx' : x.1.1 ∈ frontier {p} := proj.continuous.frontier_preimage_subset {p} hx
    have hp : IsOpen ({p} : Set PseudoCircle) := fun h => by simp at h
    have hq : IsOpen ({q} : Set PseudoCircle) := fun h => by simp at h
    rw [hp.frontier_eq] at hx'
    obtain ⟨⟨y, t⟩, h1, h2⟩ := x
    cases y
    · simp only [Real.arcsin_of_one_le (h1 rfl)]
      ring_nf
    · simp only [Real.arcsin_of_le_neg_one (h2 rfl)]
      rw [← Circle.exp_sub_two_pi]
      ring_nf
    · exact absurd rfl hx'.2
    · obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hx'.1 _ hq rfl
      exact absurd (hz.symm.trans hz') (by simp)

/-- The circle as a loop in the lines. -/
def ofCircle : C(Circle, Ribbon) where
  toFun z := ⟨(if 0 ≤ (z : ℂ).im then path a (.inl rfl) (z : ℂ).re else
    path b (.inr rfl) (z : ℂ).re, (z : ℂ).im), by
      have h := Complex.normSq_apply (z : ℂ)
      rw [Circle.normSq_coe] at h
      simp only [path, ContinuousMap.coe_mk]
      constructor <;> split_ifs with h1 h2 h3 h4 h5 <;> intro h0 <;> first
        | (simp at h0; done)
        | have h6 : (z : ℂ).re = 0 := by linarith
          rw [h6] at h
          nlinarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (.prodMk (.if_le (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) fun z hz => ?_) (by fun_prop)) _
    have h := Complex.normSq_apply (z : ℂ)
    rw [Circle.normSq_coe, ← hz] at h
    have h0 : (z : ℂ).re ≠ 0 := fun h0 => by simp [h0] at h
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · simp [path, h1]
    · simp [path, h1]

/-- The circle is a retract of the lines. -/
theorem toCircle_ofCircle (z : Circle) : toCircle (ofCircle z) = z := by
  have h := Complex.normSq_apply (z : ℂ)
  rw [Circle.normSq_coe] at h
  have h1 : 1 - (z : ℂ).im ^ 2 = (z : ℂ).re ^ 2 := by linarith
  have h2 : Real.sin (Real.arcsin (z : ℂ).im) = (z : ℂ).im :=
    Real.sin_arcsin (by nlinarith) (by nlinarith)
  have h3 : (ofCircle z).1.1 = p ↔ (z : ℂ).re < 0 := by
    simp only [ofCircle, path, ContinuousMap.coe_mk]
    split_ifs <;> simp_all
  have h4 : Real.cos (Real.arcsin (z : ℂ).im) = |(z : ℂ).re| := by
    rw [Real.cos_arcsin, h1, Real.sqrt_sq_eq_abs]
  by_cases h5 : (z : ℂ).re < 0
  · have h6 : toCircle (ofCircle z) = Circle.exp (Real.pi - Real.arcsin (z : ℂ).im) :=
      if_pos (h3.2 h5)
    refine Circle.ext (Complex.ext ?_ ?_)
    · rw [h6, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, h4, abs_of_neg h5,
        neg_neg]
    · rw [h6, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, h2]
  · have h6 : toCircle (ofCircle z) = Circle.exp (Real.arcsin (z : ℂ).im) :=
      if_neg (mt h3.1 h5)
    refine Circle.ext (Complex.ext ?_ ?_)
    · rw [h6, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, h4, abs_of_nonneg (not_lt.1 h5)]
    · rw [h6, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, h2]

end Ribbon

end ComplementaryLemmas.PseudoCircle
