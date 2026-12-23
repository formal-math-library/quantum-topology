/-
The deformation of the identity of the glued space into the translation by cusp.
-/
import Canon.Lemmas.CassonGordon.Trefoil.CapGluing
import Canon.Lemmas.CassonGordon.Trefoil.CapShift
import Canon.Lemmas.Manifold.OpenGluingFlow

/-!
# The shift of the glued space

The segment of translations of the torus part and the rotations and translations of the caps glue
to a deformation of the identity of `Hex.Closed` into the action of `(1, 0)`, which keeps the
second pair on the torus part, and the radius in the disc and the last coordinate on the caps.

## Main results

* `Knot.CassonGordon.Hex.exists_closedShift`.
-/

open Set Filter Topology
open scoped Real
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The coordinate about a centre of a point with a lift in the disc. -/
theorem discCoord_proj {j : ZMod 3} {x : EuclideanSpace ℝ (Fin 4)} (h : ‖offset j x‖ < 1 / 2) :
    discCoord j (proj x) = offset j x := by
  refine Complex.ext ?_ ?_
  · show nearRep (((x 0 : ℝ) : AddCircle (1 : ℝ)) - ((j.val : ℝ) / 3 : ℝ)) = x 0 - (j.val : ℝ) / 3
    rw [← AddCircle.coe_sub]
    exact nearRep_coe ((Complex.abs_re_le_norm (offset j x)).trans_lt h)
  · exact nearRep_coe ((Complex.abs_im_le_norm (offset j x)).trans_lt h)

/-- Every point has a lift with its coordinate about a centre. -/
theorem exists_lift_discCoord (j : ZMod 3) (q : FlatTorus 4) :
    ∃ x, proj x = q ∧ offset j x = discCoord j q := by
  obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  refine ⟨!₂[(j.val : ℝ) / 3 + (discCoord j (proj x)).re, (discCoord j (proj x)).im, x 2, x 3],
    ?_, Complex.ext (by simp [offset]) (by simp [offset])⟩
  funext i
  fin_cases i
  · show ((((j.val : ℝ) / 3 + nearRep (proj x 0 - ((j.val : ℝ) / 3 : ℝ)) : ℝ)) :
      AddCircle (1 : ℝ)) = proj x 0
    rw [AddCircle.coe_add, coe_nearRep, add_sub_cancel]
  · exact coe_nearRep (proj x 1)
  · rfl
  · rfl

theorem mem_cap_of_norm_discCoord_lt {j : ZMod 3} {q : FlatTorus 4}
    (h : ‖discCoord j q‖ < 1 / 8) : q ∈ Cap :=
  let ⟨x, hx, ho⟩ := exists_lift_discCoord j q
  mem_cap.2 ⟨x, j, ho ▸ h, hx⟩

theorem exists_capIndex (q : Cap) : ∃ j, ‖discCoord j (q : FlatTorus 4)‖ < 1 / 8 := by
  obtain ⟨x, j, hj, hx⟩ := mem_cap.1 q.2
  exact ⟨j, by rwa [← hx, discCoord_proj (hj.trans (by norm_num))]⟩

/-- The disc of a point of the caps. -/
def capIndex (q : Cap) : ZMod 3 := Classical.choose (exists_capIndex q)

theorem norm_discCoord_capIndex_lt (q : Cap) :
    ‖discCoord (capIndex q) (q : FlatTorus 4)‖ < 1 / 8 :=
  Classical.choose_spec (exists_capIndex q)

theorem capIndex_eq {q : Cap} {j : ZMod 3} (h : ‖discCoord j (q : FlatTorus 4)‖ < 1 / 8) :
    capIndex q = j := by
  obtain ⟨x, hx, ho⟩ := exists_lift_discCoord (capIndex q) q
  obtain ⟨x', hx', ho'⟩ := exists_lift_discCoord j q
  exact (offset_eq (hx.trans hx'.symm) (ho ▸ norm_discCoord_capIndex_lt q) (ho' ▸ h)).1

theorem norm_capOffset_eq_discCoord {q : Cap} {j : ZMod 3}
    (h : ‖discCoord j (q : FlatTorus 4)‖ < 1 / 8) :
    ‖capOffset q‖ = ‖discCoord j (q : FlatTorus 4)‖ := by
  obtain ⟨x, hx, ho⟩ := exists_lift_discCoord j q
  rw [capOffset_eq (ho ▸ h) hx, ho]

theorem norm_discCoord_capShift_lt (t : ℝ) (q : Cap) :
    ‖discCoord (capIndex q) (capShift (capIndex q) (t, q))‖ < 1 / 8 := by
  rw [norm_discCoord_capShift ((norm_discCoord_capIndex_lt q).trans (by norm_num))]
  exact norm_discCoord_capIndex_lt q

/-- The rotations and translations of the caps. -/
def capFlow : C(unitInterval × Cap, Cap) :=
  ⟨fun x => ⟨capShift (capIndex x.2) (x.1, x.2),
      mem_cap_of_norm_discCoord_lt (norm_discCoord_capShift_lt _ _)⟩,
    Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x => by
      have h := norm_discCoord_capIndex_lt x.2
      have hc : Continuous fun z : unitInterval × Cap => ((z.2 : FlatTorus 4)) :=
        continuous_subtype_val.comp continuous_snd
      have hev : ∀ᶠ z in 𝓝 x, capIndex z.2 = capIndex x.2 := by
        have hd : ContinuousAt
            (fun z : unitInterval × Cap => ‖discCoord (capIndex x.2) (z.2 : FlatTorus 4)‖) x :=
          (continuous_norm.continuousAt.comp
            (continuousAt_discCoord (h.trans (by norm_num)))).comp
            (f := fun z : unitInterval × Cap => (z.2 : FlatTorus 4)) hc.continuousAt
        filter_upwards [hd.eventually (gt_mem_nhds h)] with z hz
        exact capIndex_eq hz
      refine ContinuousAt.congr_of_eventuallyEq ?_ (hev.mono fun z hz =>
        congrArg (fun j => capShift j ((z.1 : ℝ), (z.2 : FlatTorus 4))) hz)
      exact (continuousAt_capShift (h.trans (by norm_num))).comp
        (f := fun z : unitInterval × Cap => ((z.1 : ℝ), (z.2 : FlatTorus 4)))
        ((continuous_subtype_val.comp continuous_fst).prodMk hc).continuousAt) _⟩

theorem segmentShift_fibreVector_mem (t : unitInterval) (a : SlopeDomain) :
    segmentShift fibreVector (t, (a : FlatTorus 4)) ∈ SlopeDomain := by
  rw [mem_slopeDomain, base_segmentShift_fibreVector]
  exact mem_slopeDomain.1 a.2

/-- The segment of translations on the torus part. -/
def slopeFlow : C(unitInterval × SlopeDomain, SlopeDomain) :=
  ⟨fun x => ⟨segmentShift fibreVector (x.1, x.2), segmentShift_fibreVector_mem x.1 x.2⟩,
    ((segmentShift fibreVector).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

/-- **The shift of the glued space.** -/
theorem exists_closedShift : ∃ F : C(unitInterval × Closed, Closed),
    (∀ p, F (0, p) = p) ∧
    (∀ p, F (1, p) = Multiplicative.ofAdd ((1, 0) : Deck) • p) ∧
    (∀ t a, ∃ a' : SlopeDomain, F (t, capGluing.inl a) = capGluing.inl a' ∧
      base (a' : FlatTorus 4) = base (a : FlatTorus 4)) ∧
    ∀ t q, ∃ q' : Cap, F (t, capGluing.inr q) = capGluing.inr q' ∧
      ‖capOffset q'‖ = ‖capOffset q‖ ∧ (q' : FlatTorus 4) 3 = (q : FlatTorus 4) 3 := by
  obtain ⟨F, hl, hr⟩ := capGluing.exists_family slopeFlow capFlow fun t a ha => by
    rw [capGluing_U] at ha ⊢
    obtain ⟨j, y, rfl⟩ := exists_endMap ha
    have he : slopeFlow (t, endMap j y) =
        endMap j ⟨y + (t : ℝ) • paramVector j, add_smul_paramVector_mem j t y.2⟩ :=
      Subtype.ext (segmentShift_endPoint j t y)
    rw [he]
    refine ⟨endMap_mem _ _, ?_⟩
    rw [capGluing_σ, capSigma_endMap, capSigma_endMap]
    refine Subtype.ext ?_
    show capPoint j _ = capShift (capIndex (capMap j y)) ((t : ℝ), capPoint j y)
    rw [capIndex_eq (j := j) (q := capMap j y) (by
      show ‖discCoord j (capPoint j y)‖ < 1 / 8
      rw [discCoord_capPoint j y.2, Manifold.norm_polar _ y.2.1.le]
      exact y.2.2), capShift_capPoint j t y.2]
  refine ⟨F, fun p => ?_, fun p => ?_,
    fun t a => ⟨_, hl t a, base_segmentShift_fibreVector t a⟩,
    fun t q => ⟨_, hr t q, ?_, capShift_three (capIndex q) (t : ℝ) _⟩⟩
  · obtain ⟨a | q, rfl⟩ := capGluing.surjective_proj p
    · exact (hl 0 a).trans (congrArg capGluing.inl (Subtype.ext (segmentShift_zero _ _)))
    · exact (hr 0 q).trans (congrArg capGluing.inr (Subtype.ext (capShift_zero _ _)))
  · obtain ⟨a | q, rfl⟩ := capGluing.surjective_proj p
    · exact (hl 1 a).trans (congrArg capGluing.inl
        (Subtype.ext (segmentShift_fibreVector_one _)))
    · refine (hr 1 q).trans (Eq.trans ?_ (smul_inr _ q).symm)
      exact congrArg capGluing.inr (Subtype.ext (capShift_one _ _))
  · rw [norm_capOffset_eq_discCoord (q := capFlow (t, q)) (j := capIndex q)
      (norm_discCoord_capShift_lt _ _), norm_capOffset_eq_discCoord (norm_discCoord_capIndex_lt q)]
    exact norm_discCoord_capShift ((norm_discCoord_capIndex_lt q).trans (by norm_num)) _

end Knot.CassonGordon.Hex

end
