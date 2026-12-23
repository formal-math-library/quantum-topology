/-
The strands of the row at the seam, read in the box.
-/
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.Comparison

/-!
# The strands of the row in the box

Read in the box of a slab at the seam, the strands of the triangles of the row are vertical ribbons
at their places, framed towards the viewer.  With the lines at the slots they make up the vertical
ribbons of the boundary at the seam.

## Main results

* `FieldTheoryResults.Orbifold.map_seamBox_lane`, `map_seamBox_rowStrands`: the strands in the box.
* `FieldTheoryResults.Orbifold.map_seamBox_rowStrands_sup`: with the slots, the cylinder of the boundary.
-/

open Set Filter Topology RibbonGraphB CategoryTheory
open scoped ContDiff Topology
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene straightPoint lane
  toSpace windowTime centroid laneFraming)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (seamPoint seamSlope seamPlace seamBoundary slant
  straightPos straightScale flatPage columnShift)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips rowTable slots PageStrand)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {C : BookChoices s slack}

/-- Near the strand of a triangle of the row the page is read affinely. -/
theorem seamRead_eventuallyEq (E : BookScene C) (i : Fin (4 * (n + 1))) :
    seamRead E =ᶠ[𝓝 (centroid (slots n) (rowTable n i))] fun z =>
      let d := z - centroid (slots n) (rowTable n i)
      (1 / 2 - straightScale n * d.im, (seamPlace n (.inl i)).2 +
        4 / 3 * straightScale n * ((slant d).re - seamSlope n i * d.im)) := by
  set c := centroid (slots n) (rowTable n i)
  set q := seamPoint n (.inl i) with hq
  have hρ := E.seamRoom_pos
  have hη := E.saturation_pos
  have hc : Continuous fun z => slant (straightPos n z) := by
    unfold Coordinates.slant Coordinates.straightPos
    fun_prop
  have hcq : slant (straightPos n c) = q := rfl
  have h₁ : ∀ᶠ z in 𝓝 c, |(slant (straightPos n z)).re - q.re| < E.seamRoom :=
    (((Complex.continuous_re.comp hc).sub continuous_const).abs.continuousAt.eventually_lt
      continuousAt_const (by simp [hcq, hρ]))
  have h₂ : ∀ᶠ z in 𝓝 c, |(slant (straightPos n z)).im - q.im| < E.saturation :=
    (((Complex.continuous_im.comp hc).sub continuous_const).abs.continuousAt.eventually_lt
      continuousAt_const (by simp [hcq, hη]))
  filter_upwards [h₁, h₂] with z hz₁ hz₂
  have hs := E.seamTime_pos
  have hq4 := E.seamTime_le_quarter
  have hb₁ : Coordinates.seamBump E.seamTime 0 = 1 :=
    Coordinates.seamBump_eq_one hs hq4 (by simpa using hs.le)
  have hb₂ : Coordinates.seamBump (E.seamTime / 2) 0 = 1 :=
    Coordinates.seamBump_eq_one (half_pos hs) (by linarith) (by simpa using (half_pos hs).le)
  have hd : ∀ x, Coordinates.columnDepth C.point
      (fun k => windowTime (bookFlips w).length k.1 0) s.slopes C.width C.duration 0 x = 0 :=
    fun x => (E.depth_le 0 x).2 ⟨0, by simpa using mul_pos two_pos hs⟩
  have hnear := Coordinates.seamShift_near (q := fun j => seamPoint n (.inl j)) (seamSlope n) hs
    hq4 hρ hη (fun a b hab => E.seam_apart fun e => hab (Sum.inl.inj e)) 0 (i := i) hz₁.le hz₂.le
  have e : straightPos n z = straightPos n c + straightScale n • (z - c) := by
    rw [← Coordinates.straightPos_sub]
    ring
  simp only [seamRead, flatPage]
  rw [hnear]
  simp only [hb₁, hb₂, columnShift, hd, seamPlace, seamPoint, slant, e,
    show Stages.restPath n (.inl i) = c from rfl]
  refine Prod.ext ?_ ?_
  · simp
  · simp
    ring

variable {Cat : Type u} [Category.{v} Cat]

/-- **The strand of a triangle of the row in the box** is a vertical ribbon at its place. -/
theorem map_seamBox_lane (E : BookScene C) {t₂ : ℝ} (ht : t₂ < E.margin) (i : Fin (4 * (n + 1)))
    (X : Cat) :
    (lane (fun _ => slots n) (rowTable n i) (Icc t₂ E.margin) X).map (seamBox E t₂) =
      curveFigure (fun u => ((seamPlace n (.inl i)).1, (seamPlace n (.inl i)).2, u))
        (fun _ => (1, 0, 0)) (outward (!(rowTable n i).2)) X := by
  set c := centroid (slots n) (rowTable n i)
  set F := laneFraming (slots n) (rowTable n i)
  set P := seamPlace n (.inl i) with hP
  have hne : E.margin - t₂ ≠ 0 := (sub_pos.2 ht).ne'
  have hat : seamRead E c = P := by
    rw [(seamRead_eventuallyEq E i).self_of_nhds]
    simp [hP, seamPlace, slant]
  rw [lane, map_curveFigureOn_eqOn
    (γ' := fun t => (P.1, P.2, (E.margin - t) / (E.margin - t₂)))
    (ν' := fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) ht (by unfold toSpace; fun_prop) (by fun_prop)
    (fun t _ => differentiable_seamBox E t₂ _) ?_ ?_]
  · have h := curveFigure_comp_affine_rev ht
      (fun t => (P.1, P.2, (E.margin - t) / (E.margin - t₂))) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (outward (!(rowTable n i).2)) X
    rw [show -outward (!(rowTable n i).2) = outward (rowTable n i).2 by
      cases (rowTable n i).2 <;> simp [outward]] at h
    rw [← h]
    exact congrArg (curveFigure · _ _ _) (funext fun u => by
      rw [sub_sub_cancel, mul_div_cancel_left₀ _ hne])
  · intro t _
    show seamBox E t₂ (toSpace c t) = _
    simp only [seamBox, show straightPoint (toSpace c t) = c from Complex.ext rfl rfl, hat]
    rfl
  · intro t _
    refine ⟨-(straightScale n * F.im), neg_pos.2 (mul_neg_of_pos_of_neg
      (Coordinates.straightScale_pos n) (Stages.laneFraming_rowTable_im_neg i)), 0, ?_⟩
    rw [zero_smul, add_zero]
    have hline : HasDerivAt (fun h : ℝ => toSpace c t + h • toSpace F 0) (toSpace F 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (toSpace F 0)).const_add (toSpace c t)
    refine ((differentiable_seamBox E t₂ _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
      (by simp [c])).unique ?_
    have hz : Continuous fun h : ℝ => c + h • F := by fun_prop
    have hev : ∀ᶠ h : ℝ in 𝓝 0, seamBox E t₂ (toSpace c t + h • toSpace F 0) =
        ((2 : ℝ)⁻¹ - straightScale n * F.im * h, P.2, (E.margin - t) / (E.margin - t₂)) := by
      have h0 : Tendsto (fun h : ℝ => c + h • F) (𝓝 0) (𝓝 c) := by simpa using hz.tendsto 0
      filter_upwards [h0.eventually (seamRead_eventuallyEq E i)] with h hh
      simp only [seamBox, show straightPoint (toSpace c t + h • toSpace F 0) = c + h • F from
        Complex.ext (by simp [straightPoint, toSpace]) (by simp [straightPoint, toSpace]), hh]
      have hF : F.im ≠ 0 := (Stages.laneFraming_rowTable_im_neg i).ne
      have hm : (slant F).re - seamSlope n i * F.im = 0 := by
        rw [seamSlope, div_mul_cancel₀ _ hF, sub_self]
      simp only [slant, Complex.add_re, Complex.ofReal_re] at hm ⊢
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [c]
        ring
      · simp [P, c]
        right
        linear_combination h * hm
      · simp [toSpace]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (straightScale n * F.im)).const_sub
      ((2 : ℝ)⁻¹)).prodMk ((hasDerivAt_const (0 : ℝ) P.2).prodMk
        (hasDerivAt_const (0 : ℝ) ((E.margin - t) / (E.margin - t₂))))

/-- **The strands of the row in the box** are vertical ribbons at their places. -/
theorem map_seamBox_rowStrands (E : BookScene C) {t₂ : ℝ} (ht : t₂ < E.margin)
    (col : Fin (4 * (n + 1)) → Cat) :
    (rowStrands (Icc t₂ E.margin) col).map (seamBox E t₂) =
      ⨆ i, curveFigure (fun u => ((seamPlace n (.inl i)).1, (seamPlace n (.inl i)).2, u))
        (fun _ => (1, 0, 0)) (outward (!(rowTable n i).2)) (col i) := by
  rw [rowStrands, Figure.map_iSup]
  exact iSup_congr fun i => map_seamBox_lane E ht i (col i)

/-- The strands of the row in the box and the lines at the slots are the vertical ribbons of the
boundary at the seam. -/
theorem map_seamBox_rowStrands_sup (E : BookScene C) {t₂ : ℝ} (ht : t₂ < E.margin)
    (colS : PageStrand n → Cat) :
    (rowStrands (Icc t₂ E.margin) fun i => colS (.inl i)).map (seamBox E t₂) ⊔ slotLines colS =
      (seamBoundary colS).cylinder := by
  rw [map_seamBox_rowStrands E ht, Boundary.cylinder_eq_iSup_curveFigure]
  refine Eq.trans ?_ (iSup_range (g := fun a : (ℝ × ℝ) × (ℝ × ℝ) × Cat × Bool =>
    curveFigure (fun τ => (a.1.1, a.1.2, τ)) (fun _ => (a.2.1.1, a.2.1.2, 0))
      (outward a.2.2.2) a.2.2.1) (f := Coordinates.seamEnd colS)).symm
  rw [iSup_sum]
  rfl

end FieldTheoryResults.Orbifold

end
