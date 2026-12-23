/-
Shifted lifts and classes of simple diagrams, read on a model of a triangulated surface.
-/
import Canon.Bridge.Proofs.Export.Skein.DiagramClass
import Canon.Bridge.Proofs.Export.Skein.LeadingTermModel
import Canon.Bridge.Proofs.Export.Skein.NormalShadowLead
import Canon.Bridge.Proofs.Export.Skein.SimpleCurves
import Canon.Bridge.Proofs.Export.Skein.SlideLift
import Canon.Bridge.Proofs.Export.Skein.TriangleModel
import Canon.Export.Skein.ShiftedLift
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Skein.ChekhovFock

/-!
# Leading terms read on a model

The slid curves of a crossingless diagram of a model give a shifted lift on the surface, whose
shadow corresponds to the slid image.  Diagrams pulled back from two simple multicurves are
isotopic only when the multicurves have one class.

## Main results

* `Export.IsTriangleModel.exists_shiftedLift_slide`
* `Export.mk_eq_mk_of_isIsotopic_pulledDiagram`
* `Export.repr_sum_smul_monomial`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Export

open Canon Canon.MarkedSurface Canon.MarkedSurface.ShiftBoxes
open _root_.Skein.HomotopicMulticurves

variable {M : Canon.MarkedSurface} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {U : TopologicalSpace.Opens S}

/-- A shifted curve depends on the curve that it shifts only through its values on the
parameters. -/
lemma IsShiftedCurve.congr_left {T : Canon.IdealTriangulation M} {a : Bool}
    {γ γ' x : ℝ → M.carrier} (h : IsShiftedCurve T a γ x)
    (he : EqOn γ' γ (paramDomain a)) : IsShiftedCurve T a γ' x := by
  refine ⟨fun ha => ?_, fun ha => ?_, h.notMem_marked⟩
  · subst ha
    obtain ⟨hc, hi, y, ⟨H, hHc, h0, h1, hends, hm⟩, ht, hxy⟩ := h.arc rfl
    refine ⟨hc, hi, y, ⟨H, hHc, fun t ht' => (h0 t ht').trans (he ht').symm, h1,
      fun s hs => ?_, hm⟩, ht, hxy⟩
    rw [he (show (0 : ℝ) ∈ paramDomain true from left_mem_Icc.2 zero_le_one),
      he (show (1 : ℝ) ∈ paramDomain true from right_mem_Icc.2 zero_le_one)]
    exact hends s hs
  · subst ha
    obtain ⟨hc, hp, hi, H, hHc, hm, hper, h0, h1⟩ := h.loop rfl
    exact ⟨hc, hp, hi, H, hHc, hm, hper, fun u => (h0 u).trans (he trivial).symm, h1⟩

/-- **The shifted lift of a diagram of a model.**  The slid curves of a crossingless diagram,
carried to the surface and lifted at heights in positive order, are a shifted lift, against the
boundary orientation, of a tangle of the carried diagram, and the shadow of the lift corresponds
to the slid image. -/
theorem IsTriangleModel.exists_shiftedLift_slide [T2Space S] {F E : Type*}
    {T : Canon.IdealTriangulation M} {Δ : Surface.IdealTriangulation U F E}
    {eE : Fin T.numEdges ≃ E} {eF : Fin T.numFaces ≃ F}
    {oS : _root_.Manifold.Orientation (𝓡∂ 2) S} {oU : _root_.Manifold.Orientation (𝓡∂ 2) U}
    (Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S)
    (hmodel : IsTriangleModel T Δ Φ.toHomeomorph eE eF)
    (hΦ : (_root_.Manifold.Orientation.ofOther M.orientation).Preserves oS Φ)
    (hoU : oU.Preserves oS Subtype.val) (B : ShiftBoxes M) {D : CurveDiagram M}
    (hD : D.IsCrossingless) {h : Fin hD.flatLink.numCurves → ℝ → ℝ}
    (H : IsShiftHeight B hD.flatLink h)
    (c : Fin D.numCurves → MarkedCurve (𝓡∂ 2) S (U : Set S)ᶜ)
    (hl : ∀ i, (c i).loop = !D.isArc i)
    (hc : ∀ i, EqOn (c i).toFun (Φ ∘ D.curve i) (paramDomain (D.isArc i)))
    {T₀ : _root_.Skein.MarkedTangle (𝓡∂ 2) (U : Set S)ᶜ}
    (hT₀ : IsSimpleDiagramTangle T₀ (fun i => (c i).loop) fun i => (c i).toFun) :
    ∃ (Th : _root_.Skein.MarkedTangle (𝓡∂ 2) (U : Set S)ᶜ)
      (T' : _root_.Skein.StatedSurfaceTangle (𝓡∂ 2) U) (y : Fin D.numCurves → ℝ → U),
      IsSimpleDiagramTangle Th (fun i => (c i).loop) (fun i => (c i).toFun) ∧
      IsShiftedLift (-oS) Th T' ∧
      IsVerticalLift T' (fun i => (c i).loop) y ∧ IsPlusStated T' ∧
      T'.IsPositivelyOrdered oU ∧
      Φ ⁻¹' (Subtype.val '' tangleShadow T') = Subtype.val '' B.slidImage D := by
  have hna : ∀ i, (!(c i).loop) = D.isArc i := fun i => by rw [hl, Bool.not_not]
  have hsc : ∀ i, IsShiftedCurve T (!(c i).loop)
      (fun t => Φ.toHomeomorph.symm ((c i).toFun t))
      fun t => (B.slidePunctured D i t : M.carrier) := fun i => by
    rw [hna]
    exact (isShiftedCurve_of_motion (isSlideMotion_refl B D) hD i).congr_left fun t ht => by
      rw [hc i ht]
      exact Φ.symm_apply_apply _
  have hdis : Pairwise (Disjoint on fun i =>
      curveImage (!(c i).loop) fun t => (B.slidePunctured D i t : M.carrier)) := fun i j hij => by
    simp only [onFun, hna]
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨t, ht, e⟩
    exact hij ((isSlidFamily_of_motion (isSlideMotion_refl B D) hD).meet i j u hu t ht 1
      e.symm).1
  obtain ⟨y, hy, hyv, hpre⟩ := hmodel.isBoundaryShift (g := fun i => (c i).toFun) hsc hdis
    fun i hi => (c i).2.2.2.2.2.1 hi
  have hper : ∀ i, (c i).loop = true → Periodic (y i) 1 := fun i hi t => by
    have hd : ∀ s, s ∈ MarkedCurve.domain (c i).loop := fun s => by
      rw [hi]; exact mem_univ s
    refine Subtype.ext ?_
    rw [hyv i _ (hd _), hyv i _ (hd _)]
    exact congrArg Φ.toHomeomorph (((hsc i).loop (by simp [hi])).2.1 t)
  obtain ⟨T', hT', hplus, hord, ⟨ρ, hρ, hband⟩, hsh⟩ := exists_plusLift_slide B
    (fun x hx => T.exists_marked_mem_boundary hx) Φ hΦ hmodel.image_eq hoU D hD H
    (fun i => (c i).loop) hl y hyv hper
  obtain ⟨Th, hTh, hlift⟩ := exists_shiftedLift_of_slide B Φ hΦ hmodel.image_eq hD hT₀ hl hc
    (η := fun i t => squash (h i t))
    (fun i => contDiff_squash.comp_contDiffOn (H.toIsLinkHeight.contDiffOn i))
    (fun i hi t => congrArg squash (H.toIsLinkHeight.periodic i hi t)) hρ y
    (fun i t ht => hyv i t (by rw [hl i, ← paramDomain_eq_domain, Bool.not_not]; exact ht))
    hplus hband
  refine ⟨Th, T', y, hTh, hlift, hT', hplus, hord, ?_⟩
  rw [tangleShadow, hsh]
  refine hpre.trans ?_
  simp only [slidImage, image_iUnion, curveImage, hna, image_image]
  exact iUnion_congr fun i => by cases D.isArc i <;> rfl

/-- Simple multicurves whose pulled back diagrams are isotopic have one class. -/
theorem mk_eq_mk_of_isIsotopic_pulledDiagram (Φ : M.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S)
    (himg : Φ '' (M.punctured : Set M.carrier) = U) (hb : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S)
    [T2Space S] {n n' : ℕ} {c : Fin n → MarkedCurve (𝓡∂ 2) S (U : Set S)ᶜ}
    {c' : Fin n' → MarkedCurve (𝓡∂ 2) S (U : Set S)ᶜ} (hc : IsDiagramCurves c)
    (hc' : IsDiagramCurves c')
    (h : (pulledDiagram Φ himg hb hc).IsIsotopic (pulledDiagram Φ himg hb hc')) :
    _root_.Skein.SimpleMulticurveClass.mk _ hc.simple =
      _root_.Skein.SimpleMulticurveClass.mk _ hc'.simple := by
  obtain ⟨e, he⟩ := (exists_equiv_homotopic h).2 (isIrreducible_pulledDiagram Φ himg hb hc).1
  refine Quot.sound (homotopicMulticurves_of_equiv c c' e fun i => ?_)
  have hM : ∀ p, Φ p ∈ (U : Set S)ᶜ ↔ p ∈ M.marked := fun p => by
    rw [mem_compl_iff, ← symm_notMem_marked_iff Φ himg, Φ.symm_apply_apply, not_not]
  have key : ∀ {m : ℕ} {a : Fin m → MarkedCurve (𝓡∂ 2) S (U : Set S)ᶜ}
      (ha : IsDiagramCurves a) (j : Fin m), ∃ b : MarkedCurve (𝓡∂ 2) M.carrier
        (M.marked : Set M.carrier), (b.loop = !(pulledDiagram Φ himg hb ha).isArc j) ∧
        EqOn b.toFun ((pulledDiagram Φ himg hb ha).curve j)
          (paramDomain ((pulledDiagram Φ himg hb ha).isArc j)) ∧
        b.loop = (a j).loop ∧ (a j).toFun = Φ ∘ b.toFun := by
    intro m a ha j
    obtain ⟨b, hbl, hbv⟩ := exists_markedCurve_of_diagram (pulledDiagram Φ himg hb ha) j
    have hl' : b.loop = (a j).loop := hbl.trans (Bool.not_not _)
    refine ⟨b, hbl, hbv, hl', funext fun t => ?_⟩
    have hval : ∀ s ∈ MarkedCurve.domain (a j).loop, (a j).toFun s = Φ (b.toFun s) := fun s hs => by
      rw [hbv (show s ∈ paramDomain (!(a j).loop) from (paramDomain_eq_domain _).symm ▸ hs)]
      exact (Φ.apply_symm_apply _).symm
    cases hj : (a j).loop
    · rw [hj] at hl' hval
      show (a j).toFun t = Φ (b.toFun t)
      exact ((a j).2.2.1 hj t).trans ((hval _ (projIcc 0 1 zero_le_one t).2).trans
        (congrArg Φ (b.2.2.1 hl' t).symm))
    · rw [hj] at hval
      exact hval t (mem_univ t)
  obtain ⟨x, hxl, hx, hxl', hxΦ⟩ := key hc i
  obtain ⟨x', hx'l, hx', hx'l', hx'Φ⟩ := key hc' (e i)
  exact homotopic_of_comp_diffeomorph Φ hM hxl'.symm hxΦ hx'l'.symm hx'Φ
    ((he i).2 x x' hxl hx hx'l hx')

/-- The coefficients of a combination of monomials are its weights. -/
theorem repr_sum_smul_monomial {k F E : Type*} [CommRing k] [Fintype F] {v : kˣ}
    {side : F → Fin 3 → E} (r : (E → ℤ) →₀ k) :
    (_root_.Skein.QuantumTorus.basis v (Surface.edgeForm side)).repr
      (r.sum fun a z => z • _root_.Skein.ChekhovFock.monomial v side a) = r := by
  conv_rhs => rw [← (_root_.Skein.QuantumTorus.basis v
    (Surface.edgeForm side)).repr_linearCombination r]
  rw [Finsupp.linearCombination_apply]
  refine congrArg _ (Finsupp.sum_congr fun a _ => ?_)
  rw [_root_.Skein.ChekhovFock.monomial_eq_e, _root_.Skein.QuantumTorus.basis_apply]

end Export

end
