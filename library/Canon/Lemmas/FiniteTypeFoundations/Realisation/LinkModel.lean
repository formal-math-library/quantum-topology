/-
The boxes around linked leaves.
-/
import Canon.Lemmas.Clasper.LinkingBox
import Canon.Lemmas.FiniteTypeFoundations.Realisation.Zones

/-!
# The box of two linked leaves

An embedding of the model space onto the box around the two leaves of an edge, in which they are
the standard Hopf link.

## Main results

* `FiniteTypeFoundations.Unfolding.linkModel`, `range_linkModel`.
* `FiniteTypeFoundations.Unfolding.linkModel_hopfCircle`: the cores and their parallels.
* `FiniteTypeFoundations.Unfolding.mem_hopfStub_iff`: the half planes of the bands.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Unfolding

open Clasper (boundCoord)

open Clasper (stdOr)

/-- The embedding of the model space onto the box at height `H`. -/
def linkModel (H : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (H + (boundCoord (p.1 - 1 / 2) + 1 / 2) / 20,
    ((boundCoord p.2.re / 20 : ℝ) : ℂ) +
      ((-(2 / 5) + boundCoord p.2.im / 20 : ℝ) : ℂ) * Complex.I)

theorem contDiff_linkModel (H : ℝ) : ContDiff ℝ ∞ (linkModel H) := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => boundCoord p.2.re :=
    Clasper.contDiff_boundCoord.comp (Complex.reCLM.contDiff.comp contDiff_snd)
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => boundCoord p.2.im :=
    Clasper.contDiff_boundCoord.comp (Complex.imCLM.contDiff.comp contDiff_snd)
  have hfst : ContDiff ℝ ∞ fun p : ℝ × ℂ => boundCoord (p.1 - 1 / 2) :=
    Clasper.contDiff_boundCoord.comp (contDiff_fst.sub contDiff_const)
  exact (contDiff_const.add ((hfst.add contDiff_const).div_const _)).prodMk
    ((Complex.ofRealCLM.contDiff.comp (hre.div_const _)).add
      ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.add (him.div_const _))).mul contDiff_const))

theorem injective_linkModel (H : ℝ) : Function.Injective (linkModel H) := fun p q h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun x : ℝ × ℂ => x.2.re) h
  have h3 := congrArg (fun x : ℝ × ℂ => x.2.im) h
  simp [linkModel, -Complex.ofReal_div] at h1 h2 h3
  have hm := Clasper.strictMono_boundCoord.injective
  refine Prod.ext ?_ (Complex.ext (hm h2) (hm h3))
  have := @hm (p.1 - 1 / 2) (q.1 - 1 / 2) (by linarith)
  linarith

theorem preserves_linkModel (H : ℝ) : (stdOr).Preserves stdOr (linkModel H) := by
  intro p
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have hB : ∀ t, HasDerivAt boundCoord (deriv boundCoord t) t := fun t =>
    (Clasper.contDiff_boundCoord.differentiable (by simp) t).hasDerivAt
  have hfst : HasFDerivAt (fun q : ℝ × ℂ => boundCoord (q.1 - 1 / 2))
      (deriv boundCoord (p.1 - 1 / 2) • ContinuousLinearMap.fst ℝ ℝ ℂ) p :=
    (hB (p.1 - 1 / 2)).comp_hasFDerivAt (f := fun q : ℝ × ℂ => q.1 - 1 / 2) p
      (hasFDerivAt_fst.sub_const (1 / 2 : ℝ))
  have hre : HasFDerivAt (fun q : ℝ × ℂ => boundCoord q.2.re)
      (deriv boundCoord p.2.re • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (hB p.2.re).comp_hasFDerivAt (f := fun q : ℝ × ℂ => q.2.re) p
      (Complex.reCLM.hasFDerivAt.comp p hasFDerivAt_snd)
  have him : HasFDerivAt (fun q : ℝ × ℂ => boundCoord q.2.im)
      (deriv boundCoord p.2.im • Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (hB p.2.im).comp_hasFDerivAt (f := fun q : ℝ × ℂ => q.2.im) p
      (Complex.imCLM.hasFDerivAt.comp p hasFDerivAt_snd)
  have hd : HasFDerivAt (linkModel H) _ p :=
    (((hfst.add_const (1 / 2 : ℝ)).mul_const (20 : ℝ)⁻¹).const_add H).prodMk
      ((Complex.ofRealCLM.hasFDerivAt.comp p (hre.mul_const (20 : ℝ)⁻¹)).add
        ((Complex.ofRealCLM.hasFDerivAt.comp p
          ((him.mul_const (20 : ℝ)⁻¹).const_add (-(2 / 5) : ℝ))).mul_const Complex.I))
  rw [hd.fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]
  have := Clasper.deriv_boundCoord_pos (p.1 - 1 / 2)
  have := Clasper.deriv_boundCoord_pos p.2.re
  have := Clasper.deriv_boundCoord_pos p.2.im
  rw [one_div] at *
  positivity

theorem range_linkModel (H : ℝ) : range (linkModel H) = linkBox H := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    have a := abs_lt.1 (Clasper.abs_boundCoord_lt p.2.im)
    have b := abs_lt.1 (Clasper.abs_boundCoord_lt p.2.re)
    have c := abs_lt.1 (Clasper.abs_boundCoord_lt (p.1 - 1 / 2))
    simp [linkModel, linkBox, -Complex.ofReal_div, abs_lt] at *
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h1'⟩, h2, h3⟩
    rw [abs_lt] at h2 h3
    obtain ⟨w, hw⟩ := Clasper.exists_boundCoord_eq (c := 20 * (x.2.im + 2 / 5))
      (abs_lt.2 ⟨by linarith, by linarith⟩)
    obtain ⟨u, hu⟩ := Clasper.exists_boundCoord_eq (c := 20 * x.2.re)
      (abs_lt.2 ⟨by linarith, by linarith⟩)
    obtain ⟨v, hv⟩ := Clasper.exists_boundCoord_eq (c := 20 * (x.1 - H) - 1 / 2)
      (abs_lt.2 ⟨by linarith, by linarith⟩)
    refine ⟨(v + 1 / 2, ⟨u, w⟩), Prod.ext ?_ (Complex.ext ?_ ?_)⟩
    · simp only [linkModel, add_sub_cancel_right, hv]
      ring
    · simp [linkModel, hu, -Complex.ofReal_div]
    · simp [linkModel, hw, -Complex.ofReal_div]

/-- The standard Hopf link and its parallels go to the circles of the two leaves. -/
theorem linkModel_hopfCircle (H : ℝ) {c : ℝ} (hc : 1 ≤ c) (hc' : c ≤ 11 / 10) (t : ℝ) :
    linkModel H (Clasper.modelToEuclidean.symm (Clasper.hopfCircle false c t)) =
      (H + c * Real.cos t / 20, (⟨c * Real.sin t / 20, -(2 / 5)⟩ : ℂ)) ∧
    linkModel H (Clasper.modelToEuclidean.symm (Clasper.hopfCircle true c t)) =
      (H + (1 + c * Real.cos t) / 20, (⟨0, -(2 / 5) - c * Real.sin t / 20⟩ : ℂ)) := by
  have hs : |c * Real.sin t| ≤ 11 / 10 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ c)]
    nlinarith [Real.abs_sin_le_one t, abs_nonneg (Real.sin t)]
  have hk : |c * Real.cos t| ≤ 11 / 10 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ c)]
    nlinarith [Real.abs_cos_le_one t, abs_nonneg (Real.cos t)]
  rw [abs_le] at hs hk
  have h0 : boundCoord 0 = 0 := Clasper.boundCoord_eq_self (by norm_num)
  constructor <;> simp only [Clasper.hopfCircle, Bool.false_eq_true, if_false, if_true,
    Clasper.ThetaRealisation.symm_toLp, linkModel]
  · rw [h0, Clasper.boundCoord_eq_self (t := c * Real.sin t) (abs_le.2 ⟨by linarith, by linarith⟩),
      Clasper.boundCoord_eq_self (t := c * Real.cos t - 1 / 2)
        (abs_le.2 ⟨by linarith, by linarith⟩)]
    refine Prod.ext (by simp) (Complex.ext ?_ ?_) <;>
      simp [-Complex.ofReal_div, -Complex.ofReal_sin, -Complex.ofReal_cos]
  · rw [h0, Clasper.boundCoord_eq_self (t := -(c * Real.sin t))
        (abs_le.2 ⟨by linarith, by linarith⟩),
      Clasper.boundCoord_eq_self (t := 1 + c * Real.cos t - 1 / 2)
        (abs_le.2 ⟨by linarith, by linarith⟩)]
    refine Prod.ext (by ring) (Complex.ext ?_ ?_) <;>
      simp [-Complex.ofReal_div, -Complex.ofReal_sin, -Complex.ofReal_cos]
    ring

/-- The half planes of the bands in the coordinates of the box. -/
theorem mem_hopfStub_iff (H : ℝ) (b : Bool) (p : ℝ × ℂ) :
    Clasper.modelToEuclidean p ∈ Clasper.hopfStub b ↔
      if b then (linkModel H p).2.re = 0 ∧ (linkModel H p).2.im < -(2 / 5)
      else 0 < (linkModel H p).2.re ∧ (linkModel H p).2.im = -(2 / 5) := by
  have h0 : boundCoord 0 = 0 := Clasper.boundCoord_eq_self (by norm_num)
  have hm := Clasper.strictMono_boundCoord
  have hpos : ∀ t, 0 < boundCoord t ↔ 0 < t := fun t => by rw [← h0, hm.lt_iff_lt, h0]
  have hneg : ∀ t, boundCoord t < 0 ↔ t < 0 := fun t => by rw [← h0, hm.lt_iff_lt, h0]
  have heq : ∀ t, boundCoord t = 0 ↔ t = 0 := fun t => by rw [← h0, hm.injective.eq_iff, h0]
  cases b
  · show 0 < p.2.re ∧ p.2.im = 0 ↔ _
    simp [linkModel, -Complex.ofReal_div, hpos, heq]
  · show p.2.re = 0 ∧ p.2.im < 0 ↔ _
    simp [linkModel, -Complex.ofReal_div, heq, ← hneg p.2.im]
    intro _
    constructor <;> intro h <;> linarith

end FiniteTypeFoundations.Unfolding
