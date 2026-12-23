/-
Representatives on the triangle moved with the scaling of their families.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.CornerPoint
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Structure
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Corner
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath

/-!
# Scaled representatives on the triangle

In the coordinates of the middle corner the operator of a representative has the potential
`(a - b A) B`, whose limit is that of the linearised equation at the constant map and does not
involve the structure `A`.  When the family is scaled towards `i` the potential `B` is therefore
moved near that corner so that `(a - b A) B` stays what it was: the moved representative lies over
the same class for the scaled family, and it is the old one where the structure is unchanged.

## Main definitions

* `FarFloer.Signs.scaledFamily`: a family scaled towards `i`.
* `FarFloer.Signs.scaledTriangleRep`: the representative moved with it.

## Main results

* `FarFloer.Signs.isComplexFamily_scaledFamily_zero`: scaling by zero gives the family `i`.
* `FarFloer.Signs.isOverTriangle_scaledTriangleRep`: the moved representative lies over the class.
-/

open scoped Manifold ContDiff
open Set Filter HeegaardFloer
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Orientation (convergesAtEnd_congr_tail)
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerCoordinate cornerDerivative
  cornerRep scaleBy IsOverTriangle triangleOperator halfPlanePoint norm_halfPlanePoint)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- Two scalars in one complex structure compose to their product. -/
theorem scaleBy_mul_scaleBy {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : A * A = -1) (z w : ℂ) :
    scaleBy z A * scaleBy w A = scaleBy (z * w) A := by
  refine ContinuousLinearMap.ext fun u => ?_
  have h : A (A u) = -u := DFunLike.congr_fun hA u
  show (scaleBy z A) (scaleBy w A u) = _
  simp only [scaleBy, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add,
    map_smul, h, Complex.mul_re, Complex.mul_im]
  module

/-- The scalar one is the identity. -/
theorem scaleBy_one (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : scaleBy 1 A = 1 := by
  refine ContinuousLinearMap.ext fun u => ?_
  simp [scaleBy]

/-- The middle corner is later than the time minus one where the half plane point is not too
close to one. -/
theorem neg_one_le_snd_cornerCoordinate_of_norm {p : ℝ × ℝ}
    (h : ‖1 + halfPlanePoint p‖ ≤ Real.exp Real.pi * ‖1 - halfPlanePoint p‖)
    (h' : 0 < ‖1 - halfPlanePoint p‖) : -1 ≤ (cornerCoordinate p).2 := by
  rw [show (cornerCoordinate p).2 =
    -(Real.log ‖(1 + halfPlanePoint p) / (1 - halfPlanePoint p)‖ / Real.pi) from
      snd_equivRealProd_log _, neg_le_neg_iff, div_le_one Real.pi_pos]
  rcases (norm_nonneg ((1 + halfPlanePoint p) / (1 - halfPlanePoint p))).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    exact Real.pi_pos.le
  · rw [Real.log_le_iff_le_exp h0, norm_div, div_le_iff₀ h']
    exact h

/-- Beyond the time one at the outer ends the middle corner is later than the time minus one. -/
theorem neg_one_le_snd_cornerCoordinate {p : ℝ × ℝ} (h : 1 ≤ |p.2|) :
    -1 ≤ (cornerCoordinate p).2 := by
  set w := halfPlanePoint p
  set E := Real.exp Real.pi
  have hE : 3 ≤ E := by
    have := Real.add_one_le_exp Real.pi
    simp only [E]
    linarith [Real.pi_gt_three]
  have hw : ‖w‖ = Real.exp (-(Real.pi * p.2)) := norm_halfPlanePoint p
  have key : ‖1 + w‖ ≤ E * ‖1 - w‖ ∧ 0 < ‖1 - w‖ := by
    have hadd : ‖1 + w‖ ≤ 1 + ‖w‖ := (norm_add_le _ _).trans (by rw [norm_one])
    rcases le_abs.1 h with h' | h'
    · have hs : ‖w‖ ≤ E⁻¹ := by
        rw [hw, ← Real.exp_neg]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
      have hsub : 1 - ‖w‖ ≤ ‖1 - w‖ := by simpa using norm_sub_norm_le (1 : ℂ) w
      have hE' : E * E⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
      constructor <;> nlinarith [norm_nonneg w]
    · have hs : E ≤ ‖w‖ := by
        rw [hw]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
      have hsub : ‖w‖ - 1 ≤ ‖1 - w‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le w (1 : ℂ)
      constructor <;> nlinarith
  exact neg_one_le_snd_cornerCoordinate_of_norm key.1 key.2

/-- Right of the middle line, near every point the coordinate of the middle corner has time at
least minus one. -/
theorem eventually_neg_one_le_snd_cornerCoordinate {p : ℝ × ℝ} (hp : p ∈ triangleStrip)
    (hs : 1 / 2 ≤ p.1) : ∀ᶠ q in nhdsWithin p triangleStrip, -1 ≤ (cornerCoordinate q).2 := by
  have hw : 0 < ‖1 - halfPlanePoint p‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (halfPlanePoint_ne_one hp).symm)
  have hre : (halfPlanePoint p).re ≤ 0 := by
    rw [ContactIndependence.halfPlanePoint_re_im p, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos, hp.1.1.2]))
  have hle : ‖1 + halfPlanePoint p‖ ≤ ‖1 - halfPlanePoint p‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.sub_im, Complex.add_im,
      Complex.one_im]
    nlinarith
  have hc := contDiff_halfPlanePoint.continuous
  have h : ∀ᶠ q : ℝ × ℝ in nhds p, ‖1 + halfPlanePoint q‖ <
      Real.exp Real.pi * ‖1 - halfPlanePoint q‖ ∧ 0 < ‖1 - halfPlanePoint q‖ :=
    ((isOpen_lt ((continuous_const.add hc).norm)
      (continuous_const.mul (continuous_const.sub hc).norm)).inter
        (isOpen_lt continuous_const (continuous_const.sub hc).norm)).mem_nhds
      ⟨hle.trans_lt (lt_mul_of_one_lt_left hw (Real.one_lt_exp_iff.2 Real.pi_pos)), hw⟩
  filter_upwards [nhdsWithin_le_nhds h] with q hq
  exact neg_one_le_snd_cornerCoordinate_of_norm hq.1.le hq.2

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The family `K` scaled towards `i` by `t`. -/
def scaledFamily (t : ℝ) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) :
    EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X :=
  fun z q => FloerAnalysis.Scaling.scaleToI (E := Fin d → ℂ) t
    (FloerAnalysis.Scaling.modelMap (K z q))

/-- The family scaled by zero is the family `i`. -/
theorem scaledFamily_zero_eq (K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) :
    scaledFamily 0 K = scaledFamily 0 K' := by
  funext z q
  exact (FloerAnalysis.Scaling.scaleToI_zero _).trans (FloerAnalysis.Scaling.scaleToI_zero _).symm

/-- The family scaled by zero is `i` on the triangle. -/
theorem isComplexFamily_scaledFamily_zero (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) :
    IsComplexFamily (scaledFamily 0 K) := fun p _ q w => by
  show FloerAnalysis.Scaling.scaleToI (E := Fin d → ℂ) 0 _ w = _
  rw [FloerAnalysis.Scaling.scaleToI_zero]
  rfl

/-- The representative `r` moved with the scaling of `K` by `t`: near the middle corner its
potential is changed so that the potential in the coordinates of the corner stays. -/
def scaledTriangleRep (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (t : ℝ) :
    StripRep d X :=
  (r.map, r.frame, r.coframe, fun p =>
    r.potential p + Real.smoothTransition (-1 - (cornerCoordinate p).2) •
      (scaleBy (starRingEnd ℂ (cornerDerivative (cornerCoordinate p)))⁻¹
          (ContactIndependence.frameStructure r (scaledFamily t K) p) *
        (scaleBy (starRingEnd ℂ (cornerDerivative (cornerCoordinate p)))
          (ContactIndependence.frameStructure r K p) * r.potential p) - r.potential p))

variable {r : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {t : ℝ} {p : ℝ × ℝ}

/-- A square root of minus one on the tangent space is one in the frame. -/
theorem frameStructure_sq {K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hr : (r.frame p).comp (r.coframe p) = ContinuousLinearMap.id ℝ _ ∧
      (r.coframe p).comp (r.frame p) = ContinuousLinearMap.id ℝ _)
    (hK : ∀ w : Fin d → ℂ, (show Fin d → ℂ from K' (stripPoint p) (r.map p)
      (show Fin d → ℂ from K' (stripPoint p) (r.map p) w)) = -w) :
    ContactIndependence.frameStructure r K' p * ContactIndependence.frameStructure r K' p = -1 := by
  ext w : 1
  show r.coframe p (show Fin d → ℂ from K' (stripPoint p) (r.map p) (r.frame p (r.coframe p
    (show Fin d → ℂ from K' (stripPoint p) (r.map p) (r.frame p w))))) = -w
  rw [show ∀ u, r.frame p (r.coframe p u) = u from DFunLike.congr_fun hr.1]
  erw [hK, map_neg]
  exact congrArg Neg.neg (DFunLike.congr_fun hr.2 w)

/-- Before the cut-off the representative is unchanged. -/
theorem scaledTriangleRep_potential_of_le (h : -1 ≤ (cornerCoordinate p).2) :
    (scaledTriangleRep r K t).potential p = r.potential p := by
  show r.potential p + Real.smoothTransition _ • _ = _
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ext u : 1
  simp

/-- **Where the scaled structure is the old one** the potential is unchanged. -/
theorem scaledTriangleRep_potential_of_eq
    (he : ContactIndependence.frameStructure r (scaledFamily t K) p =
      ContactIndependence.frameStructure r K p)
    (hA : ContactIndependence.frameStructure r K p * ContactIndependence.frameStructure r K p =
      -1) :
    (scaledTriangleRep r K t).potential p = r.potential p := by
  rcases le_or_gt (-1) (cornerCoordinate p).2 with h | h
  · exact scaledTriangleRep_potential_of_le h
  · show r.potential p + Real.smoothTransition _ • _ = _
    rw [he, ← mul_assoc, scaleBy_mul_scaleBy hA, inv_mul_cancel₀, scaleBy_one, one_mul, sub_self,
      smul_zero, add_zero]
    exact (map_ne_zero _).2 (cornerDerivative_ne_zero (show (cornerCoordinate p).2 < 0 by linarith))

/-- **Deep in the middle corner** the potential read in its coordinates is unchanged. -/
theorem cornerRep_scaledTriangleRep_potential {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip)
    (h2 : q.2 ≤ -2)
    (hA : ContactIndependence.frameStructure r (scaledFamily t K) (cornerPoint q) *
      ContactIndependence.frameStructure r (scaledFamily t K) (cornerPoint q) = -1) :
    (cornerRep (scaledTriangleRep r K t) (scaledFamily t K)).potential q =
      (cornerRep r K).potential q := by
  have e := ContactIndependence.cornerCoordinate_cornerPoint (show q.2 < 0 by linarith) hq.1
  show (scaleBy _ (ContactIndependence.frameStructure r (scaledFamily t K) (cornerPoint q))) *
      (r.potential (cornerPoint q) + Real.smoothTransition _ • _) = _
  rw [e, Real.smoothTransition.one_of_one_le (by linarith), one_smul, add_sub_cancel, ← mul_assoc,
    scaleBy_mul_scaleBy hA, mul_inv_cancel₀, scaleBy_one, one_mul]
  · rfl
  · exact (map_ne_zero _).2 (cornerDerivative_ne_zero (show q.2 < 0 by linarith))

/-- **Smoothness** of the moved potential on the triangle. -/
theorem contDiffOn_scaledTriangleRep_potential (hB : ContDiffOn ℝ ∞ r.potential triangleStrip)
    (hA : ContDiffOn ℝ ∞ (ContactIndependence.frameStructure r K) triangleStrip)
    (hAt : ContDiffOn ℝ ∞ (ContactIndependence.frameStructure r (scaledFamily t K))
      triangleStrip) :
    ContDiffOn ℝ ∞ (scaledTriangleRep r K t).potential triangleStrip := by
  intro p hp
  by_cases hs : (1 / 2 : ℝ) ≤ p.1
  · -- right of the middle line the cut-off vanishes nearby
    have hev := eventually_neg_one_le_snd_cornerCoordinate hp hs
    refine (hB p hp).congr_of_eventuallyEq ?_
      (scaledTriangleRep_potential_of_le (hev.self_of_nhdsWithin hp))
    filter_upwards [hev] with q hq
    exact scaledTriangleRep_potential_of_le hq
  · rw [not_le] at hs
    set S := triangleStrip ∩ {q : ℝ × ℝ | q.1 < 1 / 2}
    have hS : S ∈ nhdsWithin p triangleStrip :=
      inter_mem_nhdsWithin _ ((isOpen_lt continuous_fst continuous_const).mem_nhds hs)
    refine ContDiffWithinAt.mono_of_mem_nhdsWithin ?_ hS
    have hc : ContDiffOn ℝ ∞ cornerCoordinate S := contDiffOn_cornerCoordinate
    have hd : ContDiffOn ℝ ∞ (fun q => starRingEnd ℂ (cornerDerivative (cornerCoordinate q))) S :=
      Complex.conjCLE.contDiff.comp_contDiffOn
        (contDiffOn_cornerDerivative.comp hc fun q hq => (cornerCoordinate_mem hq.1 hq.2).2)
    have hd0 : ∀ q ∈ S, starRingEnd ℂ (cornerDerivative (cornerCoordinate q)) ≠ 0 := fun q hq =>
      (map_ne_zero _).2 (cornerDerivative_ne_zero (cornerCoordinate_mem hq.1 hq.2).2)
    have hsc : ∀ {f : ℝ × ℝ → ℂ} {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
        ContDiffOn ℝ ∞ f S → ContDiffOn ℝ ∞ A S → ContDiffOn ℝ ∞ (fun q => scaleBy (f q) (A q)) S :=
      fun hf hg => ((Complex.reCLM.contDiff.comp_contDiffOn hf).smul contDiffOn_const).add
        ((Complex.imCLM.contDiff.comp_contDiffOn hf).smul hg)
    have hB' : ContDiffOn ℝ ∞ r.potential S := hB.mono inter_subset_left
    exact (hB'.add ((Real.smoothTransition.contDiff.comp_contDiffOn
      (contDiffOn_const.sub (contDiff_snd.comp_contDiffOn hc))).smul
      (((hsc (hd.inv hd0) (hAt.mono inter_subset_left)).clm_comp
        ((hsc hd (hA.mono inter_subset_left)).clm_comp hB')).sub hB'))) p ⟨hp, hs⟩

section Over

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {ψ : TriangleClass Tα Tβ Tγ x y v}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The map and the frame at the corner depend only on the map and the frame. -/
theorem cornerRep_map_frameInChart_congr {q r : StripRep d X}
    (K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (hm : q.map = r.map) (hf : q.frame = r.frame)
    (z : X) :
    (ContactIndependence.cornerRep q K').map = (ContactIndependence.cornerRep r K).map ∧
      (ContactIndependence.cornerRep q K').frameInChart z =
        (ContactIndependence.cornerRep r K).frameInChart z := by
  obtain ⟨qm, qf, qc, qp⟩ := q
  obtain ⟨rm, rf, rc, rp⟩ := r
  simp only [StripRep.map, StripRep.frame] at hm hf
  subst hm hf
  refine ⟨?_, ?_⟩
  · unfold ContactIndependence.cornerRep StripRep.map
    rfl
  · unfold StripRep.frameInChart ContactIndependence.cornerRep StripRep.map StripRep.frame
    rfl

/-- **The moved representative lies over the class** for the scaled family. -/
theorem isOverTriangle_scaledTriangleRep (hr : IsOverTriangle r K ψ)
    (hA : ContDiffOn ℝ ∞ (ContactIndependence.frameStructure r K) triangleStrip)
    (hAt : ContDiffOn ℝ ∞ (ContactIndependence.frameStructure r (scaledFamily t K)) triangleStrip)
    (hsq : ∀ p ∈ triangleStrip, ContactIndependence.frameStructure r (scaledFamily t K) p *
      ContactIndependence.frameStructure r (scaledFamily t K) p = -1) :
    IsOverTriangle (scaledTriangleRep r K t) (scaledFamily t K) ψ := by
  obtain ⟨hu, hf, hs, hB, he, hx, hv, l, l', hl, hls, hsrc, hm, hfr, hp⟩ := hr
  have hend : ∀ {σ : ℤˣ} {z : X}, r.HasEnd z σ → (scaledTriangleRep r K t).HasEnd z σ := by
    rintro σ z ⟨l, l', hl, hls, hsrc, hm, hfr, hp⟩
    refine ⟨l, l', hl, hls, hsrc, hm, hfr,
      convergesAtEnd_congr_tail hp (R₀ := 1) fun a ha hT => ?_⟩
    refine scaledTriangleRep_potential_of_le (neg_one_le_snd_cornerCoordinate ?_)
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hT <;>
      first | exact hT.le.trans (le_abs_self _) | exact le_abs.2 (Or.inr (by linarith))
  obtain ⟨em, ef⟩ := cornerRep_map_frameInChart_congr K (scaledFamily t K)
    (q := scaledTriangleRep r K t) (r := r) (by unfold scaledTriangleRep StripRep.map; rfl)
    (by unfold scaledTriangleRep StripRep.frame; rfl) y
  rw [← em] at hsrc hm
  rw [← ef] at hfr
  refine ⟨hu, hf, hs, contDiffOn_scaledTriangleRep_potential hB hA hAt, he, hend hx, hend hv,
    l, l', hl, hls, hsrc, hm, hfr, convergesAtEnd_congr_tail hp (R₀ := 2) fun a ha hT => ?_⟩
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
  exact (cornerRep_scaledTriangleRep_potential ha (by linarith)
    (hsq _ (cornerPoint_mem ha (by linarith)).1))

end Over

end FarFloer.Signs

end
