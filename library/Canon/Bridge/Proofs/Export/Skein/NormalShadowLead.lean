/-
Injectivity from the leading terms over normal shadows.
-/
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Copies
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CrossingCalculusExists
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.InjectiveNormal

/-!
# Leading terms over normal shadows

The leading term criterion for maps of the Müller algebra, with the invariant of slid tangles
left out: it is enough that every irreducible diagram whose slid image is the shadow of a diagram
in normal position goes to an element with the numbers of crossings of this image as unit lead.

## Main results

* `Export.isSlideMotion_refl`
* `Export.isIrreducible_of_isIsotopic`
* `Export.injective_of_normalShadowLead`
* `Export.linearIndependent_of_normalShadowLead`
-/

noncomputable section

open Set MulOpposite
open scoped Manifold ContDiff

namespace Export

open Canon Canon.MarkedSurface Canon.BasedQuantumTorus

variable {S : Canon.MarkedSurface}

/-- The constant motion keeps the ends of a slid diagram on their landing intervals. -/
theorem isSlideMotion_refl (B : ShiftBoxes S) (D : CurveDiagram S) :
    B.IsSlideMotion D fun _ => Diffeomorph.refl _ _ _ :=
  ⟨contMDiff_snd, fun _ => rfl, fun i hi b _ =>
    show B.slideCurve D i (endParam b) ∈ B.landing _ from
      (B.slideCurve_end D hi b).symm ▸ B.edgePlace_mem_landing _ _⟩

/-- A diagram isotopic to an irreducible one is irreducible. -/
theorem isIrreducible_of_isIsotopic {D D' : CurveDiagram S} (hD : D.IsIrreducible)
    (h : D.IsIsotopic D') : D'.IsIrreducible := by
  obtain ⟨hD', ε, hε⟩ := h.exists_matching hD.1
  refine .of_single_isIsotopic
    (fun {_ _} hB _ h _ => CurveDiagram.exists_disc_of_isIsotopic hB h) hD hD' fun j =>
      ⟨ε.symm j, ?_⟩
  have := hε.single_isIsotopic (ε.symm j)
  rw [ε.apply_symm_apply] at this
  exact Relation.EqvGen.symm _ _ this

/-- A map of the Müller algebra is injective, and the classes of simple multicurves are
independent, if each simple multicurve with a normal slid image goes to an element with the
numbers of the crossings of this image as unit lead. -/
theorem injective_of_normalShadowLead {k : Type*} [CommRing k] {v : kˣ} (B : ShiftBoxes S)
    (T : Canon.IdealTriangulation S) (G : Canon.SurfaceGluing S)
    (Tp : ∀ j, Canon.IdealTriangulation (G.piece j))
    {π : ∀ j, Fin (Tp j).numEdges → Fin T.numEdges} (htri : ∀ j, (G.piece j).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π)
    (μ : MullerAlgebra S k v →ₐ[k] (T.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ)
    (hlead : ∀ (D : CurveDiagram S) (hD : D.IsCrossingless), D.IsIrreducible →
      ∀ (h : Fin hD.flatLink.numCurves → ℝ → ℝ) (_ : IsShiftHeight B hD.flatLink h),
      (∃ (α : Canon.Skein.StatedTangle S.punctured)
        (β : ∀ j, Canon.Skein.Tangle (G.piece j).punctured),
        G.IsNormal Tp α.toTangle β ∧ Prod.fst '' α.image = B.slidImage D) →
      HasUnitLead (unop (μ (MullerAlgebra.mk k v hD.flatLink)))
        fun e => (ShiftBoxes.edgePoints T (B.slidImage D) e : ℤ)) :
    Function.Injective μ ∧ LinearIndepOn k id (MullerAlgebra.mk k v ''
      {L : Link S | L.IsIrreducible ∧ ∀ i t, L.height i t = 0}) :=
  MullerAlgebra.injective_of_slideMotions B T (fun X => G.IsNormalShadow Tp X ∧
      ∀ D : CurveDiagram S, D.IsCrossingless → B.slidImage D = X → D.IsIrreducible) μ
    (MullerAlgebra.span_irreducible S k v fun _ hp => B.mem_boundary hp)
    (fun D hD => by
      obtain ⟨Φ, hΦ, hN⟩ := B.exists_isNormalShadow_slideMotion htri hG hD
      obtain ⟨D₁, -, hiso, himg, -⟩ :=
        B.exists_diagram_of_slide_motion Φ hΦ.1 hD.1 hΦ.2.1 hΦ.2.2
      refine ⟨Φ, hΦ, hN, fun D' hD' e => ?_⟩
      obtain ⟨hm, h0, hland⟩ := isSlideMotion_refl B D'
      exact isIrreducible_of_isIsotopic (isIrreducible_of_isIsotopic hD hiso)
        (Relation.EqvGen.symm _ _ (B.isIsotopic_of_slide_motion _ hm hD' h0 hland
          (by rw [himg, ← e]; exact image_id _))))
    (fun D hD hN => by
      obtain ⟨K, hK⟩ := exists_shiftField B hD.flatLink
      obtain ⟨α, β, -, -, hn, himg⟩ := hN.1 _
        (B.isPlus_shiftTangle hK.isShiftHeight.toIsLinkHeight)
        (B.isEmbeddedDiagram_shiftTangle (L := hD.flatLink) hD hK.isShiftHeight.toIsLinkHeight)
        (B.fst_image_shiftTangle hK.isShiftHeight.toIsLinkHeight)
      exact hlead D hD (hN.2 D hD rfl) _ hK.isShiftHeight ⟨α, β, hn, himg⟩)
    fun _ _ hD hD' hN hN' hcount =>
      B.exists_slideMotion_of_isNormalShadow htri hG hD hD' hN.1 hN'.1 hcount

/-- Under the same condition the classes of any family of irreducible diagrams, no two of them
isotopic, are independent. -/
theorem linearIndependent_of_normalShadowLead {k : Type*} [CommRing k] {v : kˣ} (B : ShiftBoxes S)
    (T : Canon.IdealTriangulation S) (G : Canon.SurfaceGluing S)
    (Tp : ∀ j, Canon.IdealTriangulation (G.piece j))
    {π : ∀ j, Fin (Tp j).numEdges → Fin T.numEdges} (htri : ∀ j, (G.piece j).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π)
    (μ : MullerAlgebra S k v →ₐ[k] (T.gluing.ChekhovFockAlgebra v⁻¹)ᵐᵒᵖ)
    (hlead : ∀ (D : CurveDiagram S) (hD : D.IsCrossingless), D.IsIrreducible →
      ∀ (h : Fin hD.flatLink.numCurves → ℝ → ℝ) (_ : IsShiftHeight B hD.flatLink h),
      (∃ (α : Canon.Skein.StatedTangle S.punctured)
        (β : ∀ j, Canon.Skein.Tangle (G.piece j).punctured),
        G.IsNormal Tp α.toTangle β ∧ Prod.fst '' α.image = B.slidImage D) →
      HasUnitLead (unop (μ (MullerAlgebra.mk k v hD.flatLink)))
        fun e => (ShiftBoxes.edgePoints T (B.slidImage D) e : ℤ))
    {ι : Type*} (D : ι → CurveDiagram S) (hD : ∀ i, (D i).IsIrreducible)
    (hne : Pairwise fun i j => ¬(D i).IsIsotopic (D j)) :
    LinearIndependent k fun i => MullerAlgebra.mk k v (hD i).1.flatLink := by
  have hex : ∀ i, ∃ (D₁ : CurveDiagram S) (h₁ : D₁.IsCrossingless), (D i).IsIsotopic D₁ ∧
      G.IsNormalShadow Tp (B.slidImage D₁) := fun i => by
    obtain ⟨Φ, ⟨hΦ, h0, hland⟩, hN⟩ := B.exists_isNormalShadow_slideMotion htri hG (hD i)
    obtain ⟨D₁, h₁, hiso, himg, -⟩ := B.exists_diagram_of_slide_motion Φ hΦ (hD i).1 h0 hland
    exact ⟨D₁, h₁, hiso, himg ▸ hN⟩
  choose D₁ h₁ hiso hN using hex
  have hlead₁ : ∀ i, HasUnitLead (unop (μ (MullerAlgebra.mk k v (hD i).1.flatLink)))
      fun e => (ShiftBoxes.edgePoints T (B.slidImage (D₁ i)) e : ℤ) := fun i => by
    rw [MullerAlgebra.mk_eq_of_isHomotopic
      (CurveDiagram.IsCrossingless.flatLink_isHomotopic_of_isIsotopic (hiso i) (hD i).1 (h₁ i))]
    obtain ⟨K, hK⟩ := exists_shiftField B (h₁ i).flatLink
    obtain ⟨α, β, -, -, hn, himg⟩ := hN i _
      (B.isPlus_shiftTangle hK.isShiftHeight.toIsLinkHeight)
      (B.isEmbeddedDiagram_shiftTangle (L := (h₁ i).flatLink) (h₁ i)
        hK.isShiftHeight.toIsLinkHeight)
      (B.fst_image_shiftTangle hK.isShiftHeight.toIsLinkHeight)
    exact hlead (D₁ i) (h₁ i) (isIrreducible_of_isIsotopic (hD i) (hiso i)) _ hK.isShiftHeight
      ⟨α, β, hn, himg⟩
  have hind := (basis v⁻¹ T.gluing.skewAdjacency).linearIndependent_of_isUnit_lead
    (m := fun i e => (ShiftBoxes.edgePoints T (B.slidImage (D₁ i)) e : ℤ))
    (fun i j h => by_contra fun hij => by
      obtain ⟨Φ, ⟨hΦ, h0, hland⟩, himg⟩ := B.exists_slideMotion_of_isNormalShadow htri hG
        (h₁ i) (h₁ j) (hN i) (hN j) (funext fun e => Int.ofNat.inj (congrFun h e))
      exact hne hij (Relation.EqvGen.trans _ _ _ (hiso i)
        (Relation.EqvGen.trans _ _ _ (B.isIsotopic_of_slide_motion Φ hΦ (h₁ i) h0 hland himg)
          (Relation.EqvGen.symm _ _ (hiso j)))))
    (fun i => (hlead₁ i).1) fun i => (hlead₁ i).2
  exact LinearIndependent.of_comp ((opLinearEquiv k).symm.toLinearMap ∘ₗ μ.toLinearMap) hind

end Export

end
