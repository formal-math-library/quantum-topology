/-
Diagrams that differ by a handleslide are plus equivalent.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.SpinIsotopy
import Canon.Lemmas.FloerAnalysis.HS.SlideQuadruples
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.Proofs.SlideTopDegree

/-!
# Plus equivalence along handleslides

A slide of an upper circle has a model quadruple with pairs isotopic to the diagrams before and
after it, whose first top has periodic classes of all jumps and top degree.  As slides keep hat
homology the quadruple gives a map of the counts of every multiplicity on the generators with a
label that isotopies and the triangles through the top keep, and the reverse slide, which is one
too, gives a map back.  A slide of a lower circle is one of an upper circle of the interchanged
diagrams (Ozsváth and Szabó, Theorem 9.5).

## Main definitions

* `FloerAnalysis.FlavourLevels.RespectsSlides D L`: the triangles of slide models keep a label.

## Main results

* `FloerAnalysis.FlavourLevels.hasPlusMap_of_upperSlide`: a slide of an upper circle gives a map.
* `FloerAnalysis.FlavourLevels.IsStepLabel.arePlusEquivalentOn_of_upperSlide`,
  `FloerAnalysis.FlavourLevels.IsStepLabel.arePlusEquivalentOn_of_lowerSlide`: slides on a label.
* `FloerAnalysis.FlavourLevels.arePlusEquivalent_of_isHandleslide`: handleslides.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.FlavourLevels

open Isotopy

/-- The classes of triangles through the top corners of every slide model on the pointed surface
of `D` keep the label `L`, the models being those without triple points whose two families of upper
circles are isotopic to the ends of a slide. -/
def RespectsSlides (D : PointedDiagram)
    (L : (Fin D.d → Circle → D.Surface) → (Fin D.d → Circle → D.Surface) →
      Set (SymmetricProductSpace D.Surface D.d)) : Prop :=
  ∀ {a₀ c₀ : Fin D.d → Circle → D.Surface} (ha₀ : IsDiagramFamily D a₀)
    (hc₀ : IsDiagramFamily D c₀) (hx₀ : CurveFamily.Crosses a₀ c₀) {K : Set D.Surface}
    (B : HS.SlideBase (withCircles ha₀ hc₀ hx₀) K) (η : ℝ) (a : Fin D.d → Circle → D.Surface)
    (top : Fin D.d → D.Surface), range D.w ⊆ K →
    (∀ i, IsDiagramFamily D (B.families a η i)) →
    (∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j)) →
    B.IsTopCorners top →
    (∀ i j k, range (a i) ∩ range (B.coreCurve j) ∩ range (B.slidFamily k) = ∅) →
    (∃ c c', IsDiagramFamily D c ∧ IsDiagramFamily D c' ∧
      IsSmoothCircleIsotopy (range D.w) c B.coreCurve ∧ IsSmoothHandleslide (range D.w) c c' ∧
      IsSmoothCircleIsotopy (range D.w) c' B.slidFamily) →
    ∀ x y : SymmetricProductSpace D.Surface D.d,
    x ∈ torus (range ∘ a) ∩ torus (range ∘ B.coreCurve) →
    y ∈ torus (range ∘ a) ∩ torus (range ∘ B.slidFamily) →
    Nonempty (TriangleClass (torus (range ∘ a)) (torus (range ∘ B.coreCurve))
      (torus (range ∘ B.slidFamily)) x (SymmetricProductSpace.mk top) y) →
    (x ∈ L a B.coreCurve ↔ y ∈ L a B.slidFamily)

/-- Circles renumbered along an equality of their numbers slide as before. -/
theorem isSmoothHandleslide_cast {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {A : Set S} {n m : ℕ} {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S}
    (h : IsSmoothHandleslide A γ γ') (hnm : n = m) :
    IsSmoothHandleslide A (fun i => γ (Fin.cast hnm.symm i)) γ' := by
  subst hnm
  exact h

/-- A pair of a quadruple of families is the diagram of the two families. -/
theorem pair_familiesQuadruple {D : PointedDiagram} {a c : Fin D.d → Circle → D.Surface}
    (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c) (hx : CurveFamily.Crosses a c)
    {f : Fin 4 → Fin D.d → Circle → D.Surface} (hG : ∀ i, IsDiagramFamily D (f i))
    (hcF : ∀ i, IsDiagramFamily (withCircles ha hc hx) (f i))
    (hxF : ∀ i j, i ≠ j → CurveFamily.Crosses (f i) (f j))
    (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
      range (f i m) ∩ range (f j m') ∩ range (f l m'') = ∅) (i j : Fin 4) (hij : i ≠ j) :
    (HS.familiesQuadruple (withCircles ha hc hx) f hcF hxF h3).pair i j hij =
      withCircles (hG i) (hG j) (hxF i j hij) :=
  rfl

variable
  (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface),
    M.IsAdmissible → (∀ p ∈ u, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
    (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ u, φ p = 0) →
    Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M u J K)
  (hbands : ∀ (D : PointedDiagram) (z : Finset D.Surface) (Q : Set D.Surface)
    (G : Fin D.d → ℝ × ℝ → D.Surface) (r φ η₀ : ℝ), 0 < r → r < 1 → 0 < η₀ →
    Real.sin φ ≠ 0 → (∀ p ∈ z, p ∉ circleSet D.lower) →
    ∀ h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
        ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))],
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀, BandComputations (h η hη))
  (hslides : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface)
    (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface),
    (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
    D.IsAdmissible → D'.IsAdmissible → e '' range D.w = range D'.w →
    e '' (z : Set D.Surface) = (z' : Set D'.Surface) →
    range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower) →
    IsSmoothHandleslide (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.upper i) D'.upper →
    ∃ (B : HS.SlideBase D' (range D'.w ∪ (z' : Set D'.Surface))) (η : ℝ)
      (a : Fin D'.d → Circle → D'.Surface)
      (hc : ∀ i, Isotopy.IsDiagramFamily D' (B.families a η i))
      (hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j))
      (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
        range (B.families a η i m) ∩ range (B.families a η j m') ∩
          range (B.families a η l m'') = ∅),
      η ∈ Ioc 0 (1 / 16) ∧
      IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.lower i) a ∧
      IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.upper i)
        B.coreCurve ∧
      IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) D'.upper B.slidFamily ∧
      (HS.familiesQuadruple D' (B.families a η) hc hx h3).IsAdmissible ∧
      ∀ Δ : MultiAnalyticData (HS.familiesQuadruple D' (B.families a η) hc hx h3),
        ∃ O θ θ' θ'', HS.QuadrupleModel Δ z' O θ θ' θ'' ∧
          HS.HasPrescribedJumps (HS.familiesQuadruple D' (B.families a η) hc hx h3) θ ∧
          ∃ top, B.IsTopCorners top ∧ θ.1 = SymmetricProductSpace.mk top)
  (hends : HasLevelEnds)

include htri hbands hslides in
/-- As slides keep hat homology, the pairs of a quadruple isotopic to the two ends of a slide have
equivalent hat complexes. -/
theorem areHatEquivalent_pairs_of_slide {D D' : PointedDiagram} {M : MultiDiagram 4}
    (Δ : MultiAnalyticData M) (hiD : D.IsIsotopic ∅ (M.pair 0 1 (by decide)) ∅)
    (hiD' : D'.IsIsotopic ∅ (M.pair 0 2 (by decide)) ∅) (hadm : M.IsAdmissible)
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) (h : D.IsHandleslide ∅ D' ∅) :
    AreHatEquivalentForGenericPaths (Δ.pairData 0 1 (by decide)) ∅
      (Δ.pairData 0 2 (by decide)) ∅ := by
  have hiso : ∀ (E E' : PointedDiagram) (z : Finset E.Surface) (z' : Finset E'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (E.lower i) ∪ range (E.upper i)) →
      E.IsAdmissible → E'.IsAdmissible →
      E.IsIsotopic (z : Set E.Surface) E' (z' : Set E'.Surface) →
      ∀ (A : AnalyticData E) (A' : AnalyticData E'), AreHatEquivalentForGenericPaths A z A' z' :=
    fun E E' z z' hz hE hE' h => Isotopy.areEquivalent_of_isIsotopic
      areEquivalentForGenericPaths_of_offCurves MinusMoves.holdsForGenericPath_hatSquare htri
      (hasBandModels_of_computations hbands) hz hE hE' h
  have hquadruples : HS.HasQuadruples :=
    HS.hasQuadruples_of_models MinusMoves.holdsForGenericPath_hatSquare htri
      fun E E' z z' f hz hE hE' hfw hfz hfl hfu => by
        obtain ⟨B, η, a, hc, hx, h3, -, g₀, g₁, g₂, gadm, gmodel⟩ :=
          hslides E E' z z' f hz hE hE' hfw hfz hfl hfu
        refine ⟨_, hc, hx, h3, g₀, g₁, g₂, gadm, fun Δ => ?_⟩
        obtain ⟨O, θ, θ', θ'', M, -⟩ := gmodel Δ
        exact ⟨O, θ, θ', θ'', M⟩
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  obtain ⟨A'⟩ := Diag.nonempty_analyticData D'
  exact ((hiso _ _ ∅ ∅ (by simp) hD (hadm.pair (by decide)) (by simpa using hiD) A
      (Δ.pairData 0 1 (by decide))).symm.comp
    (HS.areEquivalentForGenericPaths_of_isHandleslide hiso hquadruples (z := ∅) (z' := ∅)
      (by simp) hD hD' (by simpa using h) A A')).comp
    (hiso _ _ ∅ ∅ (by simp) hD' (hadm.pair (by decide)) (by simpa using hiD') A'
      (Δ.pairData 0 2 (by decide)))

include htri hbands hslides hends in
/-- **A slide of an upper circle gives a map** of the counts of every multiplicity on a label that
isotopies and slides keep. -/
theorem hasPlusMap_of_upperSlide {D : PointedDiagram} (hk : D.k = 1)
    {L : (Fin D.d → Circle → D.Surface) → (Fin D.d → Circle → D.Surface) →
      Set (SymmetricProductSpace D.Surface D.d)}
    (hL : IsStepLabel D L) (hS : RespectsSlides D L)
    {a a' c c' : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (ha' : IsDiagramFamily D a') (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c')
    (hx : CurveFamily.Crosses a c) (hx' : CurveFamily.Crosses a' c')
    (hD : (withCircles ha hc hx).IsAdmissible) (hD' : (withCircles ha' hc' hx').IsAdmissible)
    (hl : range (range ∘ a) = range (range ∘ a')) (hu : IsSmoothHandleslide (range D.w) c c') :
    HasPlusMap (withCircles ha hc hx) (Subtype.val ⁻¹' L a c)
      (withCircles ha' hc' hx') (Subtype.val ⁻¹' L a' c') := by
  obtain ⟨B, η, a₀, hcF, hxF, h3, hη, h₀, h₁, h₂, hadm, hmodel⟩ :=
    hslides (withCircles ha hc hx) (withCircles ha' hc' hx') ∅ ∅
      (Diffeomorph.refl 𝓘(ℂ) D.Surface ∞) (by simp) hD hD' (image_id _) (by simp) hl
      (by simpa using hu)
  set F := HS.familiesQuadruple (withCircles ha' hc' hx') (B.families a₀ η) hcF hxF h3 with hF
  obtain ⟨Δ⟩ := F.nonempty_multiAnalyticData
  obtain ⟨O, θ, θ', θ'', hq, hjumps, top, htop, hθ⟩ := hmodel Δ
  simp only [Finset.coe_empty] at h₀ h₁ h₂
  have hiD : (withCircles ha hc hx).IsIsotopic ∅ (F.pair 0 1 (by decide)) ∅ :=
    ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, image_empty _, h₀, h₁⟩
  have hiD' : (withCircles ha' hc' hx').IsIsotopic ∅ (F.pair 0 2 (by decide)) ∅ :=
    ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, image_empty _,
      HS.isSmoothCircleIsotopy_of_range_eq_left h₀ hl.symm ha.disjoint ha'.disjoint, h₂⟩
  simp only [union_empty] at h₀ h₁ h₂
  have hG : ∀ i, IsDiagramFamily D (B.families a₀ η i) := fun i =>
    ⟨(hcF i).1, (hcF i).2, (hcF i).3, (hcF i).4⟩
  have h₀' : IsSmoothCircleIsotopy (range D.w) a' a₀ :=
    HS.isSmoothCircleIsotopy_of_range_eq_left h₀ hl.symm ha.disjoint ha'.disjoint
  have hp₁ : (withCircles (hG 0) (hG 1) (hxF 0 1 (by decide))).IsAdmissible :=
    pair_familiesQuadruple ha' hc' hx' hG hcF hxF h3 0 1 (by decide) ▸ hadm.pair (by decide)
  have hp₂ : (withCircles (hG 0) (hG 2) (hxF 0 2 (by decide))).IsAdmissible :=
    pair_familiesQuadruple ha' hc' hx' hG hcF hxF h3 0 2 (by decide) ▸ hadm.pair (by decide)
  have e := hL.arePlusEquivalentOn_of_familyIsotopy htri hbands hends hk ha hc hx hD (hG 0) (hG 1)
    (hxF 0 1 (by decide)) hp₁ h₀ h₁
  have e' := hL.arePlusEquivalentOn_of_familyIsotopy htri hbands hends hk ha' hc' hx' hD' (hG 0)
    (hG 2) (hxF 0 2 (by decide)) hp₂ h₀' h₂
  have hhat := areHatEquivalent_pairs_of_slide htri hbands hslides Δ hiD hiD' hadm hD hD'
    ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, image_empty _,
      Or.inl ⟨hl, by simpa using hu⟩⟩
  exact hasPlusMap_of_quadrupleModel htri MinusMoves.holdsForGenericPath_hatSquare hends
    (M := F) hk hadm hq hjumps (B.isTopOfDegree_of_isTopCorners hη subset_union_left hcF hxF h3
      htop hθ) hhat (hL.closed (hG 0) (hG 1) (hxF 0 1 (by decide)))
    (hL.closed (hG 0) (hG 2) (hxF 0 2 (by decide)))
    (fun x y hne => hS ha' hc' hx' B η a₀ top subset_union_left hG hxF htop
      (fun i j k => h3 0 1 2 (by decide) (by decide) (by decide) i j k)
      ⟨c, c', hc, hc', h₁, by simpa using hu, h₂⟩ x.1 y.1 x.2 y.2 (hθ ▸ hne)) e e'

include htri hbands hslides hends in
/-- **A slide of an upper circle keeps a label**: the reverse of a slide is one too. -/
theorem IsStepLabel.arePlusEquivalentOn_of_upperSlide {D : PointedDiagram} (hk : D.k = 1)
    {L : (Fin D.d → Circle → D.Surface) → (Fin D.d → Circle → D.Surface) →
      Set (SymmetricProductSpace D.Surface D.d)}
    (hL : IsStepLabel D L) (hS : RespectsSlides D L)
    {a a' c c' : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (ha' : IsDiagramFamily D a') (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c')
    (hx : CurveFamily.Crosses a c) (hx' : CurveFamily.Crosses a' c')
    (hD : (withCircles ha hc hx).IsAdmissible) (hD' : (withCircles ha' hc' hx').IsAdmissible)
    (hl : range (range ∘ a) = range (range ∘ a')) (hu : IsSmoothHandleslide (range D.w) c c') :
    ArePlusEquivalentOn (withCircles ha hc hx) (Subtype.val ⁻¹' L a c)
      (withCircles ha' hc' hx') (Subtype.val ⁻¹' L a' c') := by
  refine arePlusEquivalentOn_of_hasPlusMap
    (hasPlusMap_of_upperSlide htri hbands hslides hends hk hL hS ha ha' hc hc' hx hx' hD hD' hl hu)
    (hasPlusMap_of_upperSlide htri hbands hslides hends hk hL hS ha' ha hc' hc hx' hx hD' hD
      hl.symm ?_)
  have := MOV.isSmoothHandleslide_pullback rfl
    (MOV.realDiffeomorph (Diffeomorph.refl 𝓘(ℂ) D.Surface ∞))
    (show IsSmoothHandleslide (range D.w)
      (fun i => MOV.realDiffeomorph (Diffeomorph.refl 𝓘(ℂ) D.Surface ∞) ∘ c i) c' from hu)
  rwa [show ⇑(MOV.realDiffeomorph (Diffeomorph.refl 𝓘(ℂ) D.Surface ∞)).symm = id from rfl,
    image_id] at this

include htri hbands hslides hends in
/-- **A slide of a lower circle keeps a label**: it is one of an upper circle of the interchanged
diagrams. -/
theorem IsStepLabel.arePlusEquivalentOn_of_lowerSlide {D : PointedDiagram} (hk : D.k = 1)
    {L : (Fin D.d → Circle → D.Surface) → (Fin D.d → Circle → D.Surface) →
      Set (SymmetricProductSpace D.Surface D.d)}
    (hL : IsStepLabel D L) (hS : RespectsSlides D fun a c => L c a)
    {a a' c c' : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (ha' : IsDiagramFamily D a') (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c')
    (hx : CurveFamily.Crosses a c) (hx' : CurveFamily.Crosses a' c')
    (hD : (withCircles ha hc hx).IsAdmissible) (hD' : (withCircles ha' hc' hx').IsAdmissible)
    (hl : IsSmoothHandleslide (range D.w) a a') (hu : range (range ∘ c) = range (range ∘ c')) :
    ArePlusEquivalentOn (withCircles ha hc hx) (Subtype.val ⁻¹' L a c)
      (withCircles ha' hc' hx') (Subtype.val ⁻¹' L a' c') :=
  ArePlusEquivalentOn.of_dual (D := withCircles ha hc hx) (D' := withCircles ha' hc' hx')
    (hL.swap.arePlusEquivalentOn_of_upperSlide htri hbands hslides hends hk hS hc hc' ha ha'
      (crosses_swap hx) (crosses_swap hx') (Duality.isAdmissible_dual _ hD)
      (Duality.isAdmissible_dual _ hD') hu hl)

include htri hbands hslides hends in
/-- **Admissible diagrams with one basepoint that differ by a handleslide are plus
equivalent.** -/
theorem arePlusEquivalent_of_isHandleslide {D D' : PointedDiagram} (hk : D.k = 1)
    (hD : D.IsAdmissible) (hD' : D'.IsAdmissible) (h : D.IsHandleslide ∅ D' ∅) :
    ArePlusEquivalent D D' := by
  obtain ⟨e, hw, -, h⟩ := h
  have hd := MOV.d_eq_of_equiv e.toHomeomorph hw
  have hk' : D'.k = 1 := (k_eq_of_image_range_eq e.injective hw).trans hk
  have e₀ := arePlusEquivalent_of_biholomorphism (σ := e) (D' := withCircles
      (isDiagramFamily_carried e hw hd (isDiagramFamily_lower D))
      (isDiagramFamily_carried e hw hd (isDiagramFamily_upper D)) (crosses_carried e hd))
    (fun _ => arePlusEquivalent_refl) (range_carried e hd D.lower) (range_carried e hd D.upper)
    hw hk hD
  refine e₀.trans (hk'.symm ▸ Nat.one_pos) ?_
  rcases h with ⟨hl, hu⟩ | ⟨hu, hl⟩
  · exact (isStepLabel_univ D').arePlusEquivalentOn_of_upperSlide htri hbands hslides hends hk'
      (fun {_ _} _ _ _ {_} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => iff_of_true trivial trivial)
      _ (isDiagramFamily_lower D') _ (isDiagramFamily_upper D') _ D'.transverse
      (isAdmissible_carried e hw hd hD) hD' ((range_carried e hd D.lower).symm.trans hl)
      (isSmoothHandleslide_cast (by simpa using hu) hd)
  · exact (isStepLabel_univ D').arePlusEquivalentOn_of_lowerSlide htri hbands hslides hends hk'
      (fun {_ _} _ _ _ {_} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => iff_of_true trivial trivial)
      _ (isDiagramFamily_lower D') _ (isDiagramFamily_upper D') _ D'.transverse
      (isAdmissible_carried e hw hd hD) hD' (isSmoothHandleslide_cast (by simpa using hl) hd)
      ((range_carried e hd D.upper).symm.trans hu)

end FloerAnalysis.FlavourLevels
