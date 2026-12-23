/-
Closure properties of pulling back.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Agreement
import Canon.Bridge.Proofs.ClarkMorrisonWalker.TrackEnds
import Canon.Bridge.Proofs.LevineZemke.Pullback
import Canon.Bridge.Proofs.LevineZemke.ValueChains
import Canon.Lemmas.Combinatorics.SaddleGraphPullback

/-!
# Closure properties of pulling back

Every cobordism between frames has as disoriented value the lift of a multiple of the class of a
formal map.  Pulling back passes along isotopies and to stacks, where the graphs compose.  A
cobordism that its reverse undoes pulls back along a map of the components as soon as its map
intertwines the variables.

## Main results

* `Knot.exists_isDisorientedValue_liftClass`;
* `Knot.HasPullback.of_isotopicB`, `Knot.HasPullback.stack`;
* `Knot.hasPullback_ofMap`.
-/

noncomputable section

open CategoryTheory
open scoped Manifold

attribute [local instance] Mat_.linear

namespace Canon.LinkHomology

open MvPolynomial

variable {R : Type*} [CommRing R] {Z W : DrawnDiagram}

/-- A map that intertwines the variables intertwines the polynomials. -/
theorem eqOnHomology_componentAction_rename (e : Fin W.link.numComponents → Fin Z.link.numComponents)
    {F : Chains R Z.diagram →ₗ[R] Chains R W.diagram}
    (h : ∀ j, EqOnHomology R (componentAction R W (MvPolynomial.X j) ∘ₗ F)
      (F ∘ₗ componentAction R Z (MvPolynomial.X (e j))))
    (q : MvPolynomial (Fin W.link.numComponents) ℤ) :
    EqOnHomology R (componentAction R W q ∘ₗ F) (F ∘ₗ componentAction R Z (rename e q)) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine EqOnHomology.of_eq ?_
    refine LinearMap.ext fun v => ?_
    simp [← algebraMap_eq, -zsmul_eq_mul]
  | add p q hp hq =>
    simpa only [map_add, LinearMap.add_comp, LinearMap.comp_add] using hp.add hq
  | mul_X p j hp =>
    rw [map_mul (componentAction R W), map_mul, rename_X, map_mul (componentAction R Z),
      Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc]
    refine ((h j).comp_left (khovanovDifferential_comp_componentAction R W p)).trans ?_
    rw [← LinearMap.comp_assoc]
    exact hp.comp_right (khovanovDifferential_comp_componentAction R Z _)

/-- A map that intertwines the variables and has an inverse on homology up to a scalar pulls the
polynomials back by renaming. -/
theorem eqOnHomology_conj_componentAction (e : Fin W.link.numComponents → Fin Z.link.numComponents)
    {F : Chains R Z.diagram →ₗ[R] Chains R W.diagram}
    {F' : Chains R W.diagram →ₗ[R] Chains R Z.diagram}
    (hF' : khovanovDifferential R Z.diagram ∘ₗ F' = F' ∘ₗ khovanovDifferential R W.diagram)
    (h : ∀ j, EqOnHomology R (componentAction R W (MvPolynomial.X j) ∘ₗ F)
      (F ∘ₗ componentAction R Z (MvPolynomial.X (e j))))
    {c : R} (hinv : EqOnHomology R (c • (F' ∘ₗ F)) LinearMap.id)
    (q : MvPolynomial (Fin W.link.numComponents) ℤ) :
    EqOnHomology R (c • (F' ∘ₗ componentAction R W q ∘ₗ F))
      (componentAction R Z (rename e q)) := by
  refine (((eqOnHomology_componentAction_rename e h q).comp_left hF').smul c).trans ?_
  rw [← LinearMap.comp_assoc, ← LinearMap.smul_comp]
  exact (hinv.comp_right (khovanovDifferential_comp_componentAction R Z _)).trans
    (EqOnHomology.of_eq (LinearMap.id_comp _))

end Canon.LinkHomology

namespace Knot

open Canon Canon.ClarkMorrisonWalker Canon.LinkHomology
open Canon.VirtualTangleDiagram (gaussianClass gaussianClass_comp)
open LinkCobordism (isIsotopicRelBoundary_toSlab isDisorientedValue_stack)

variable {X Y Z : Σ P : Diagram.PD, P.Orientation}
  {κ : ∀ Z : Canon.DrawnDiagram,
    FormalComparison (plainFunctor GaussianInt gaussianUnitI) Z.drawing.isPlanar_ofLinkDiagram}
  {F : Frame X} {G : Frame Y} {H : Frame Z}

/-- **Every cobordism between frames has as value the lift of a multiple of a formal class.** -/
theorem exists_isDisorientedValue_liftClass
    (hκ : ∀ Z : Canon.DrawnDiagram, (∀ B, (κ Z).IsColouredAt (windingColour Z) B) ∧
      (κ Z).IsTwistedAt (Canon.VirtualTangleDiagram.ofLinkDiagram Z.diagram).orientedLayer.1
        (windingCycle Z).colour)
    (S : LinkCobordism F.link G.link) :
    ∃ (φ : Canon.LinkCobordism.drawnBracket F.drawnDiagram ⟶
        Canon.LinkCobordism.drawnBracket G.drawnDiagram) (c : GaussianInt),
      S.toSlab.IsDisorientedValue F.toDrawing G.toDrawing
      ((κ F.drawnDiagram).liftClass (κ G.drawnDiagram) (c • gaussianClass φ)) := by
  obtain ⟨Φ, T, J, φ', hT, hφ', rfl⟩ :=
    Canon.LinkCobordism.exists_isDisorientedValue S.toSlab F.toDrawing G.toDrawing
  obtain ⟨ψ, c, -, -, -, hlift⟩ := J.exists_gaussianClass_liftClass
    Canon.LinkHomology.windingCycle κ
    (Canon.ClarkMorrisonWalker.exists_isNormalisedStep_of_isMovieStep hκ
      (Canon.ClarkMorrisonWalker.exists_isLiftUpToUnit_and_hasValueOne hκ))
    (fun _ _ _ ⟨_, _, _, _, _, hab, hsub, hX, hY, hswept⟩ _ hψ =>
      hswept.isUnit_colourPairing hab hsub hX hY hψ) subset_rfl hφ'
  exact ⟨ψ, c, T, J, φ', hT, hφ', hlift.symm⟩

/-- The chains of a formal map commute with the differentials. -/
theorem khovanovDifferential_comp_formalChains {Z W : Canon.DrawnDiagram}
    (φ : Canon.LinkCobordism.drawnBracket Z ⟶ Canon.LinkCobordism.drawnBracket W) :
    khovanovDifferential GaussianInt W.diagram ∘ₗ formalChains GaussianInt φ =
      formalChains GaussianInt φ ∘ₗ khovanovDifferential GaussianInt Z.diagram :=
  formalChains_comm φ (isPlanar_diagram Z) (isPlanar_diagram W)

variable {S S' : LinkCobordism F.link G.link} {T : LinkCobordism G.link H.link}
  {g : SaddleGraph (Fin F.n) (Fin G.n)} {g' : SaddleGraph (Fin G.n) (Fin H.n)}

/-- Pulling back passes along isotopies. -/
theorem HasPullback.of_isotopicB (h : HasPullback κ F G S g) (hS : S.IsotopicB S') :
    HasPullback κ F G S' g := by
  obtain ⟨φ, φ', c, c', hv, hv', hq⟩ := h
  exact ⟨φ, φ', c, c', hv.of_isotopic (isIsotopicRelBoundary_toSlab hS.symm),
    hv'.of_isotopic (isIsotopicRelBoundary_toSlab hS.reverse.symm), hq⟩

/-- Pulling back passes to stacks, along the composite graph. -/
theorem HasPullback.stack (h : HasPullback κ F G S g) (h' : HasPullback κ G H T g') :
    HasPullback κ F H (S.stack T) (g.comp g') := by
  obtain ⟨φ, φ', c, c', hv, hv', hq⟩ := h
  obtain ⟨ψ, ψ', d, d', hw, hw', hr⟩ := h'
  refine ⟨φ ≫ ψ, ψ' ≫ φ', c * d, d' * c', ?_, ?_, fun q => ?_⟩
  · rw [gaussianClass_comp,
      show (c * d) • (gaussianClass φ ≫ gaussianClass ψ) =
          (c • gaussianClass φ) ≫ (d • gaussianClass ψ) by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul],
      ← FormalComparison.liftClass_comp]
    exact isDisorientedValue_stack hv hw
  · rw [gaussianClass_comp,
      show (d' * c') • (gaussianClass ψ' ≫ gaussianClass φ') =
          (d' • gaussianClass ψ') ≫ (c' • gaussianClass φ') by
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul],
      ← FormalComparison.liftClass_comp]
    exact (isDisorientedValue_stack hw' hv').of_isotopic
      (isIsotopicRelBoundary_toSlab (LinkCobordism.isotopic_reverse_stack S T))
  · refine EqOnHomology.trans ?_ ((hq (g'.pullback q)).trans
      (EqOnHomology.of_eq (congrArg _ (SaddleGraph.pullback_comp g g' q).symm)))
    have e := (((hr q).comp_right (khovanovDifferential_comp_formalChains φ)).comp_left
      (khovanovDifferential_comp_formalChains φ')).smul (c * c')
    refine EqOnHomology.trans (EqOnHomology.of_eq ?_) e
    rw [formalChains_comp, formalChains_comp, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
      show c * d * (d' * c') = c * c' * (d * d') by ring]
    rfl

/-- A cobordism that its reverse undoes has maps that cancel on homology. -/
theorem eqOnHomology_of_stack_reverse (hS : (LinkCobordism.cylinder F.link).IsotopicB
      (S.stack S.reverse))
    {φ : Canon.LinkCobordism.drawnBracket F.drawnDiagram ⟶
      Canon.LinkCobordism.drawnBracket G.drawnDiagram}
    {φ' : Canon.LinkCobordism.drawnBracket G.drawnDiagram ⟶
      Canon.LinkCobordism.drawnBracket F.drawnDiagram} {c c' : GaussianInt}
    (hv : S.toSlab.IsDisorientedValue F.toDrawing G.toDrawing
      ((κ F.drawnDiagram).liftClass (κ G.drawnDiagram) (c • gaussianClass φ)))
    (hv' : S.reverse.toSlab.IsDisorientedValue G.toDrawing F.toDrawing
      ((κ G.drawnDiagram).liftClass (κ F.drawnDiagram) (c' • gaussianClass φ'))) :
    EqOnHomology GaussianInt ((c * c') • (formalChains GaussianInt φ' ∘ₗ formalChains GaussianInt φ))
      LinearMap.id := by
  have e := (Canon.LinkCobordism.IsDisorientedValue.of_isCylinder
    (LinkCobordism.isCylinder_toSlab F.link) F.toDrawing).eq
      ((isDisorientedValue_stack hv hv').of_isotopic (isIsotopicRelBoundary_toSlab hS))
  replace e := ((((κ F.drawnDiagram).liftClass_id (h := isSquareZero _ _ _)).trans e).trans
    ((κ F.drawnDiagram).liftClass_comp (κ G.drawnDiagram) (κ F.drawnDiagram) _ _))
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← gaussianClass_comp,
    show 𝟙 _ = (1 : GaussianInt) • gaussianClass
        (𝟙 (Canon.LinkCobordism.drawnBracket F.drawnDiagram)) by
      rw [one_smul, gaussianClass, Canon.VirtualTangleDiagram.changeRingHom_id]
      exact ((HomotopyCategory.quotient _ _).map_id _).symm] at e
  have e' := (κ F.drawnDiagram).eqOnHomology_of_liftClass_eq (κ F.drawnDiagram)
    (isPlanar_diagram _) (isPlanar_diagram _) e.symm
  rwa [formalChains_comp, formalChains_id, one_smul] at e'

/-- A cobordism that its reverse undoes and whose map intertwines the variables pulls back along
the map of the components. -/
theorem hasPullback_ofMap (hS : (LinkCobordism.cylinder F.link).IsotopicB (S.stack S.reverse))
    {φ : Canon.LinkCobordism.drawnBracket F.drawnDiagram ⟶
      Canon.LinkCobordism.drawnBracket G.drawnDiagram}
    {φ' : Canon.LinkCobordism.drawnBracket G.drawnDiagram ⟶
      Canon.LinkCobordism.drawnBracket F.drawnDiagram} {c c' : GaussianInt}
    (hv : S.toSlab.IsDisorientedValue F.toDrawing G.toDrawing
      ((κ F.drawnDiagram).liftClass (κ G.drawnDiagram) (c • gaussianClass φ)))
    (hv' : S.reverse.toSlab.IsDisorientedValue G.toDrawing F.toDrawing
      ((κ G.drawnDiagram).liftClass (κ F.drawnDiagram) (c' • gaussianClass φ')))
    (e : Fin G.n → Fin F.n)
    (he : ∀ j, EqOnHomology GaussianInt
      (componentAction GaussianInt G.drawnDiagram (MvPolynomial.X j) ∘ₗ formalChains GaussianInt φ)
      (formalChains GaussianInt φ ∘ₗ
        componentAction GaussianInt F.drawnDiagram (MvPolynomial.X (e j)))) :
    HasPullback κ F G S (SaddleGraph.ofMap e) := by
  refine ⟨φ, φ', c, c', hv, hv', fun q => EqOnHomology.trans ?_
    (EqOnHomology.of_eq (congrArg _ (SaddleGraph.pullback_ofMap e q).symm))⟩
  have hinv := eqOnHomology_of_stack_reverse hS hv hv'
  have hF' := khovanovDifferential_comp_formalChains φ'
  have hconj := @eqOnHomology_conj_componentAction GaussianInt _ F.drawnDiagram G.drawnDiagram e
  exact hconj hF' he hinv q

end Knot

end
