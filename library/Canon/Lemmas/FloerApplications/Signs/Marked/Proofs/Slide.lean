/-
Lemmas only: handleslides join marked diagrams by triangles once isotopies and thin slides do.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.RigidWitness
import Canon.Lemmas.FloerApplications.Signs.Slide.Squeeze
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCore
import Canon.Lemmas.FloerAnalysis.BP.RigidInvariance
import Canon.Lemmas.FloerAnalysis.HS.SlideConfigExists
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.JoinedByTriangles

/-!
# Handleslides and triangles

A slide of an upper circle is read backwards: on the slid diagram it has a base, whose core is the
family before the slide.  The lower circles leave the arc of the base by an isotopy that keeps the
diagram rigid, and the slid circles are then moved thin along the core.  So a handleslide is an
isotopy, a thin slide and an isotopy.  A slide of a lower circle is one of an upper circle of the
interchanged diagrams.

## Main results

* `FarFloer.Signs.areJoinedByTriangles_of_isHandleslide`: handleslides, from isotopies and thin
  slides.
-/

open Set Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.HS
open FloerAnalysis.Isotopy PointedDiagram FurtherNotions.SignedKnotFloer
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- A rigid diagram stays rigid with its families interchanged. -/
theorem isRigid_dual {D : PointedDiagram} {z : Finset D.Surface} (h : IsRigid D z) :
    IsRigid (Duality.dual D) z :=
  ⟨(Duality.vanishesOnPeriodic_dual_iff D z).2 h.vanishes,
    fun φ hφ h0 y hy => h.eq_zero φ (isPeriodicDomain_swap hφ) h0 y fun hy' => hy hy'.symm⟩

variable
  (hisotopy : ∀ P Q : MarkedDiagram, IsRigid P.1 P.2 → IsRigid Q.1 Q.2 →
    IsIsotopic P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface) →
      AreJoinedByTriangles P Q)
  (hthin : ∀ (D : PointedDiagram) (z : Finset D.Surface)
    (B : SlideBase D (range D.w ∪ (z : Set D.Surface))) (a : Fin D.d → Circle → D.Surface)
    (ha : IsDiagramFamily D a) (hcore : IsDiagramFamily D B.coreCurve)
    (hx : CurveFamily.Crosses a B.coreCurve),
    IsRigid D z → IsRigid (withCircles ha hcore hx) z →
    IsSmoothCircleIsotopy (range D.w ∪ (z : Set D.Surface)) D.lower a →
    Disjoint (thinCorners (SlideFrame.ofBase B)) (circleSet a) →
    (∃ U : Set ℂ, IsOpen U ∧ segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ U ∧
      closure U ⊆ B.window ∧ Disjoint (B.chart '' closure U) (circleSet a)) →
    ∃ (c : Fin D.d → Circle → D.Surface) (hc : IsDiagramFamily D c)
      (hac : CurveFamily.Crosses a c),
      IsSmoothCircleIsotopy (range D.w ∪ (z : Set D.Surface)) D.upper c ∧
        AreJoinedByTriangles ⟨withCircles ha hc hac, z⟩ ⟨withCircles ha hcore hx, z⟩)
include hisotopy hthin

/-- **A slide of an upper circle joins the diagrams by triangles.** -/
theorem areJoinedByTriangles_of_upperSlide {P Q : MarkedDiagram} (hP : IsRigid P.1 P.2)
    (hQ : IsRigid Q.1 Q.2) (e : P.1.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.1.Surface)
    (hw : e '' range P.1.w = range Q.1.w)
    (hz : e '' (P.2 : Set P.1.Surface) = (Q.2 : Set Q.1.Surface))
    (hl : range (fun i => range (e ∘ P.1.lower i)) = range (range ∘ Q.1.lower))
    (hu : IsSmoothHandleslide (range Q.1.w ∪ (Q.2 : Set Q.1.Surface))
      (fun i => e ∘ P.1.upper i) Q.1.upper) : AreJoinedByTriangles P Q := by
  obtain ⟨D, z⟩ := P
  obtain ⟨D', z'⟩ := Q
  -- the slide read backwards
  have hw' : e.symm '' range D'.w = range D.w := by simp [← hw, image_image]
  have hz' : e.symm '' (z' : Set D'.Surface) = (z : Set D.Surface) := by simp [← hz, image_image]
  have hl' : range (fun i => range (e.symm ∘ D'.lower i)) = range (range ∘ D.lower) := by
    have := congrArg (fun s => image e.symm '' s) hl.symm
    simp only [← range_comp] at this
    refine Eq.trans ?_ (this.trans ?_)
    · exact congrArg range (funext fun i => range_comp _ _)
    · exact congrArg range (funext fun i => by simp [range_comp, image_image])
  have hu' : IsSmoothHandleslide (range D.w ∪ (z : Set D.Surface))
      (fun i => e.symm ∘ D'.upper i) D.upper := by
    have := MOV.isSmoothHandleslide_pullback (MOV.d_eq_of_equiv e.toHomeomorph hw)
      (MOV.realDiffeomorph e) hu
    rwa [show ⇑(MOV.realDiffeomorph e).symm = ⇑e.symm from rfl, image_union, hw', hz'] at this
  obtain ⟨B, hcore, hB, -⟩ := exists_slideBase_of_slide e.symm hQ.notMem_range hw' hz' hu'
  -- the lower circles made transverse to the core
  have hKc : IsClosed (range D.w ∪ (z : Set D.Surface)) :=
    ((finite_range D.w).union z.finite_toSet).isClosed
  have hKl := disjoint_avoid_lower e.symm hQ.notMem_range hz' hl'
  obtain ⟨a₀, -, hemb, hdis, -, hiso₀, hx₀, -⟩ := MOV.exists_transverse_translate
    D.lower_isSmoothEmbedding D.lower_disjoint hKc
    (fun i => (hKl.mono_right (subset_iUnion (fun i => range (D.lower i)) i)).symm)
    (b := B.coreCurve) fun j => (hB.isSmoothEmbedding j).contMDiff
  have ha₀ : IsDiagramFamily D a₀ :=
    (isDiagramFamily_lower D).move hKc subset_union_left hiso₀ hemb hdis
  have hx₀' : CurveFamily.Crosses a₀ B.coreCurve := hx₀
  have hR₀ : IsRigid (withCircles ha₀ hB hx₀') z := hQ.of_isIsotopic
    ⟨e.symm, hw', hz', isSmoothCircleIsotopy_lower_of_slide e.symm hl' hiso₀, hcore⟩
  -- the lower circles off the arc
  have hseg : segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ B.window :=
    (segment_subset_pants B.shape).trans B.pants_subset_window
  obtain ⟨a₁, U₁, hU₁, hsegU₁, hclU₁, hdisU₁, ha₁, hiso, -, -, -⟩ :=
    exists_lower_off_slideArc B ((finite_range D.w).union z.finite_toSet) subset_union_left hB
      ha₀ (disjoint_of_isotopy hiso₀) z.finite_toSet (isCircleWitness_of_isRigid hR₀)
      ((B.disjoint_avoid.mono_left (image_mono hseg)).symm.mono_left subset_union_right)
      B.isOpen_window hseg
  -- and off the limits of the crossings of the thin family, seen as constant curves
  have hsc : IsCompact (segment ℝ (B.shape.oldRight : ℂ) (B.shape.keptLeft : ℂ)) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hδU⟩ := hsc.exists_cthickening_subset_open hU₁ hsegU₁
  set C := B.chart '' Metric.cthickening δ
    (segment ℝ (B.shape.oldRight : ℂ) (B.shape.keptLeft : ℂ))
  have hCU : C ⊆ B.chart '' closure U₁ := image_mono (hδU.trans subset_closure)
  have hKC : IsClosed ((range D.w ∪ (z : Set D.Surface)) ∪ C) :=
    hKc.union (hsc.cthickening.image_of_continuousOn
      (B.isDisc.contMDiffOn.continuousOn.mono ((hδU.trans subset_closure).trans
        ((hclU₁.trans inter_subset_right).trans B.window_subset)))).isClosed
  have : Finite (thinCorners (SlideFrame.ofBase B)) := finite_thinCorners.to_subtype
  have hdisK : ∀ i, Disjoint (range (a₁ i)) ((range D.w ∪ (z : Set D.Surface)) ∪ C) := fun i =>
    (disjoint_union_left.2 ⟨(disjoint_of_isotopy hiso).mono_left subset_union_left,
      hdisU₁.mono_left hCU⟩).symm.mono_left (subset_iUnion (fun i => range (a₁ i)) i)
  obtain ⟨a, -, hemb', hdis', hdisC, hiso₂, hcross, -⟩ := MOV.exists_transverse_translate
    ha₁.isSmoothEmbedding ha₁.disjoint hKC hdisK
    (b := Sum.elim B.coreCurve fun p : thinCorners (SlideFrame.ofBase B) => fun _ => p.1)
    (fun x => by
      rcases x with j | p
      exacts [(hB.isSmoothEmbedding j).contMDiff, contMDiff_const])
  have ha : IsDiagramFamily D a :=
    ha₁.move hKC (subset_union_left.trans subset_union_left) hiso₂ hemb' hdis'
  have hx : CurveFamily.Crosses a B.coreCurve := fun i j => hcross i (Sum.inl j)
  have hcorner : Disjoint (thinCorners (SlideFrame.ofBase B)) (circleSet a) := by
    refine disjoint_left.2 fun p hp hpa => ?_
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 hpa
    exact hcross i (Sum.inr ⟨p, hp⟩) u 1 hu (by
      simp [HeegaardFloer.velocity, deriv_const])
  have hla : IsSmoothCircleIsotopy (range D.w ∪ (z : Set D.Surface)) D.lower a :=
    MOV.isSmoothCircleIsotopy_trans (MOV.isSmoothCircleIsotopy_trans hiso₀
      (isSmoothCircleIsotopy_mono hiso subset_union_left))
      (isSmoothCircleIsotopy_mono hiso₂ subset_union_left)
  have hQa : IsIsotopic D' (z' : Set D'.Surface) (withCircles ha hB hx) (z : Set D.Surface) :=
    ⟨e.symm, hw', hz', isSmoothCircleIsotopy_lower_of_slide e.symm hl' hla, hcore⟩
  have hR : IsRigid (withCircles ha hB hx) z := hQ.of_isIsotopic hQa
  -- isotopy, thin slide, isotopy
  obtain ⟨c, hc, hac, hciso, hjoin⟩ := hthin D z B a ha hB hx hP hR hla hcorner
    ⟨Metric.thickening δ _, Metric.isOpen_thickening, Metric.self_subset_thickening hδ _,
      (Metric.closure_thickening_subset_cthickening δ _).trans ((hδU.trans subset_closure).trans
        (hclU₁.trans inter_subset_right)),
      (disjoint_iUnion_right.2 fun i => (hdisC i).symm.mono_left subset_union_right).mono_left
        (image_mono (Metric.closure_thickening_subset_cthickening δ _))⟩
  have hPc : IsIsotopic D (z : Set D.Surface) (withCircles ha hc hac) (z : Set D.Surface) :=
    ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, image_id _, hla, hciso⟩
  exact ((hisotopy ⟨D, z⟩ ⟨withCircles ha hc hac, z⟩ hP (hP.of_isIsotopic hPc) hPc).trans
    hjoin).trans (hisotopy ⟨withCircles ha hB hx, z⟩ ⟨D', z'⟩ hR hQ (MOV.isIsotopic_symm hQa))

/-- **Handleslides join the diagrams by triangles**, from isotopies and thin slides. -/
theorem areJoinedByTriangles_of_isHandleslide (P Q : MarkedDiagram) (hP : IsRigid P.1 P.2)
    (hQ : IsRigid Q.1 Q.2)
    (h : IsHandleslide P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface)) :
    AreJoinedByTriangles P Q := by
  obtain ⟨e, hw, hz, ⟨hl, hu⟩ | ⟨hu, hl⟩⟩ := h
  · exact areJoinedByTriangles_of_upperSlide hisotopy hthin hP hQ e hw hz hl hu
  · exact .dual hP hQ (areJoinedByTriangles_of_upperSlide hisotopy hthin
      (P := ⟨Duality.dual P.1, P.2⟩) (Q := ⟨Duality.dual Q.1, Q.2⟩)
      (isRigid_dual hP) (isRigid_dual hQ) e hw hz hu hl)

end FarFloer.Signs

end
