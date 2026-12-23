import Canon.Bridge.Proofs.CGP.State.Pants.Differ
import Canon.Bridge.Proofs.CGP.State.Pants.TurnableDrawings
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Semisimple
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Unique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsExistence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Colours
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Evaluation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.MovedCollars
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Space
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Substitution
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsVector

/-!
# Iterated pants differ in one cube

The two iterated pants from three spheres to one differ in one cube as the two nested diagrams:
this is the last step of their associativity in the theory, read before the diagrams are evaluated.

## Main results

* `Canon.DecoratedCobordism.differInCube_pants_assoc`
-/

noncomputable section

open Set Metric Function Module
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface Canon.Manifold
open Skein (IsPositiveEmbedding SpacePicture RibbonPicture closedBox columnBox IsDrawing IsTurnable)
open RoundPants

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

namespace RoundPants

variable {k l p n : ℤ}

/-- Cobordisms over the regions of the two nestings, which moved onto the nest show two diagrams
in one cube of the upper half and agree off it, differ in one cube as the diagrams. -/
theorem differInCube_of_nest
    {R R' : DecoratedCobordism (threeSpheres k l p r) (gradingSphere r n)} {ι : R.Carrier → E3}
    {ι' : R'.Carrier → E3}
    (hι : R.IsPlanarIn leftRegion.closed ι)
    (hι' : R'.IsPlanarIn (closedBall 0 4 \ ⋃ i, ball (planePoint (rightCentres i) 0) (1 / 4)) ι')
    (hw : R.weight = R'.weight) (hcolour : ∀ e, Nontrivial (R.graph.strandColour e).obj)
    (hin : ∀ q, leftMove (ι (R.bordism.inFace q)) = nestDomain.val (nestBordism.inFace q))
    (hout : ∀ y, leftMove (ι (R.bordism.outFace y)) = nestDomain.val (nestBordism.outFace y))
    (hin' : ∀ q, rightMove (ι' (R'.bordism.inFace q)) = nestDomain.val (nestBordism.inFace q))
    (hout' : ∀ y, rightMove (ι' (R'.bordism.outFace y)) = nestDomain.val (nestBordism.outFace y))
    (hR : R.HasAdaptedCollar ∧ R.HasAdaptedInCollar)
    (hR' : R'.HasAdaptedCollar ∧ R'.HasAdaptedInCollar)
    (hcollar : ∀ y z', ∃ z, leftMove (ι (R.bordism.outCollar (y, z))) =
        nestDomain.val (nestBordism.outCollar (y, z')) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
        differential (collarModel 2) (𝓡 3) (leftMove ∘ ι) (R.bordism.outCollar (y, z))
            (differential (collarModel 2) (collarModel 2) R.bordism.outCollar (y, z) (v, w)) =
          differential (collarModel 2) (𝓡 3) nestDomain.val (nestBordism.outCollar (y, z'))
            (differential (collarModel 2) (collarModel 2) nestBordism.outCollar (y, z')
              (v, a • w)))
    (hinCollar : ∀ y z', ∃ z, leftMove (ι (R.bordism.inCollar (y, z))) =
        nestDomain.val (nestBordism.inCollar (y, z')) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
        differential (collarModel 2) (𝓡 3) (leftMove ∘ ι) (R.bordism.inCollar (y, z))
            (differential (collarModel 2) (collarModel 2) R.bordism.inCollar (y, z) (v, w)) =
          differential (collarModel 2) (𝓡 3) nestDomain.val (nestBordism.inCollar (y, z'))
            (differential (collarModel 2) (collarModel 2) nestBordism.inCollar (y, z')
              (v, a • w)))
    (hcollar' : ∀ y z', ∃ z, rightMove (ι' (R'.bordism.outCollar (y, z))) =
        nestDomain.val (nestBordism.outCollar (y, z')) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
        differential (collarModel 2) (𝓡 3) (rightMove ∘ ι') (R'.bordism.outCollar (y, z))
            (differential (collarModel 2) (collarModel 2) R'.bordism.outCollar (y, z) (v, w)) =
          differential (collarModel 2) (𝓡 3) nestDomain.val (nestBordism.outCollar (y, z'))
            (differential (collarModel 2) (collarModel 2) nestBordism.outCollar (y, z')
              (v, a • w)))
    (hinCollar' : ∀ y z', ∃ z, rightMove (ι' (R'.bordism.inCollar (y, z))) =
        nestDomain.val (nestBordism.inCollar (y, z')) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
        differential (collarModel 2) (𝓡 3) (rightMove ∘ ι') (R'.bordism.inCollar (y, z))
            (differential (collarModel 2) (collarModel 2) R'.bordism.inCollar (y, z) (v, w)) =
          differential (collarModel 2) (𝓡 3) nestDomain.val (nestBordism.inCollar (y, z'))
            (differential (collarModel 2) (collarModel 2) nestBordism.inCollar (y, z')
              (v, a • w)))
    {φ : E3 → E3} (hφ : IsPositiveEmbedding (standardOrientation 3) φ)
    (hm : range φ ⊆ nestDomain.carrier) (hz : ∀ w ∈ closedBox, 0 < φ w 2)
    {s t : List (TangleEnd (UnrolledWeightModule r))}
    {d d' : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
    (hP : ∃ e ∈ s ++ t, CategoryTheory.Projective e.1)
    {δ : ℝ} (hδ : 0 < δ) {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
    {P P' : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hP₀ : IsDrawing (P.restrict closedBox) d ∧ Skein.IsStraightRow P s x (-(1 + δ)) (-1) ∧
      Skein.IsStraightRow P t x' 1 (1 + δ) ∧
      (((RibbonPicture.ofGraph R.graph).map (leftMove ∘ ι) :
        SpacePicture _ _).restrict (φ '' columnBox (-(1 + δ)) (1 + δ))) = P.map φ)
    (hP₁ : IsDrawing (P'.restrict closedBox) d' ∧ Skein.IsStraightRow P' s x (-(1 + δ)) (-1) ∧
      Skein.IsStraightRow P' t x' 1 (1 + δ) ∧
      (((RibbonPicture.ofGraph R'.graph).map (rightMove ∘ ι') :
        SpacePicture _ _).restrict (φ '' columnBox (-(1 + δ)) (1 + δ))) = P'.map φ)
    (hT : IsTurnable (P.restrict closedBox) ∧ IsTurnable (P'.restrict closedBox))
    (hoff : ((RibbonPicture.ofGraph R.graph).map (leftMove ∘ ι) :
        SpacePicture _ _).restrict (φ '' closedBox)ᶜ =
      ((RibbonPicture.ofGraph R'.graph).map (rightMove ∘ ι') :
        SpacePicture _ _).restrict (φ '' closedBox)ᶜ)
    (hcoupons : ∀ c ∈ ((RibbonPicture.ofGraph R.graph).map (leftMove ∘ ι) :
        SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))).coupons,
      ∀ q, c.1 q ∈ φ '' closedBox)
    {K K' : DecoratedCobordism (threeSpheres k l p r) (gradingSphere r n)}
    (hK : K.IsDiffeomorphic R)
    (hK' : K'.IsDiffeomorphic R') : K.DifferInCube K' d d' := by
  have hv : ContMDiff (collarModel 2) (𝓡 3) ∞ nestDomain.val := nestDomain.contMDiff_val
  have hvd := fun x ↦ (nestDomain.bijective_differential_val x).1
  obtain ⟨ψ₀, o₀, i₀, u₀, c₀⟩ := exists_diffeomorph_nest leftMove
    isOrientationPreserving_leftMove hι image_leftMove hin hout
  obtain ⟨ψ₁, o₁, i₁, u₁, c₁⟩ := exists_diffeomorph_nest rightMove
    isOrientationPreserving_rightMove hι' image_rightMove hin' hout'
  obtain ⟨φ₀, hφ₀, hval⟩ := exists_lift_chart hv nestDomain.val_injective hvd
    nestDomain.isOrientationPreserving_val hφ (hm.trans nestDomain.range_val.ge)
  have hpic₀ : ((RibbonPicture.ofGraph (mapGraph ψ₀)).map nestDomain.val : SpacePicture _ _) =
      (RibbonPicture.ofGraph R.graph).map (leftMove ∘ ι) :=
    (congrArg (RibbonPicture.map nestDomain.val) (ofGraph_transportAlong ψ₀ o₀ i₀ u₀)).trans
      ((RibbonPicture.map_map _ (ψ₀.mdifferentiable (by simp))
        (hv.mdifferentiable (by simp))).trans
          (congrArg (fun g ↦ (RibbonPicture.ofGraph R.graph).map g) (funext c₀)))
  have hpic₁ : ((RibbonPicture.ofGraph (mapGraph ψ₁)).map nestDomain.val : SpacePicture _ _) =
      (RibbonPicture.ofGraph R'.graph).map (rightMove ∘ ι') :=
    (congrArg (RibbonPicture.map nestDomain.val) (ofGraph_transportAlong ψ₁ o₁ i₁ u₁)).trans
      ((RibbonPicture.map_map _ (ψ₁.mdifferentiable (by simp))
        (hv.mdifferentiable (by simp))).trans
          (congrArg (fun g ↦ (RibbonPicture.ofGraph R'.graph).map g) (funext c₁)))
  have hvar := isVariation_transports hι hι' hw hcolour ψ₀ o₀ i₀ u₀ c₀ ψ₁ o₁ i₁ u₁ c₁
    hφ₀ hval hz hpic₀ hpic₁ hoff hcoupons
  exact ⟨transportAlong ψ₀ o₀ i₀ u₀, transportAlong ψ₁ o₁ i₁ u₁,
    Diffeomorph.refl (collarModel 2) nestDomain.Space ∞, φ₀, δ, x, x', P, P', ⟨hφ₀, hvar,
    showsInCube_of_space hv nestDomain.val_injective hvd hφ₀ hval hpic₀ hP₀.2.2.2 hP₀.1 hP₀.2.1
      hP₀.2.2.1,
    showsInCube_of_space hv nestDomain.val_injective hvd hφ₀ hval hpic₁ hP₁.2.2.2 hP₁.1 hP₁.2.1
      hP₁.2.2.1⟩, hT, hδ, hP,
    ⟨hasAdaptedCollar_transportAlong ψ₀ o₀ i₀ u₀ hR.1 (hv.mdifferentiable (by simp))
      nestDomain.val_injective hvd c₀ hcollar,
    hasAdaptedInCollar_transportAlong ψ₀ o₀ i₀ u₀ hR.2 (hv.mdifferentiable (by simp))
      nestDomain.val_injective hvd c₀ hinCollar⟩,
    ⟨hasAdaptedCollar_transportAlong ψ₁ o₁ i₁ u₁ hR'.1 (hv.mdifferentiable (by simp))
      nestDomain.val_injective hvd c₁ hcollar',
    hasAdaptedInCollar_transportAlong ψ₁ o₁ i₁ u₁ hR'.2 (hv.mdifferentiable (by simp))
      nestDomain.val_injective hvd c₁ hinCollar'⟩,
    hK.trans (isDiffeomorphic_transportAlong ψ₀ o₀ i₀ u₀),
    hK'.trans (isDiffeomorphic_transportAlong ψ₁ o₁ i₁ u₁)⟩

end RoundPants

/-- The radii along the collars of the inner spheres start at one quarter, increase and are not
below those of the collar of round pants shrunk four times. -/
private theorem nestRadius_spec {ρ : Fin 3 → ℝ → ℝ}
    (h : ∀ i, ρ i = RadialCollar.radius (1 / 4) (1 / 4) ∨
      ρ i = fun u ↦ shellRadius (collarProfile u)) :
    (∀ i, ρ i 0 = 1 / 4) ∧ (∀ i, Differentiable ℝ (ρ i)) ∧ (∀ i u, 0 < deriv (ρ i) u) ∧
      ∀ i u, 0 ≤ u → RadialCollar.radius (1 / 4) (1 / 4) u ≤ ρ i u := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i u ↦ ?_, fun i u hu ↦ ?_⟩ <;>
    rcases h i with e | e <;> rw [e]
  · exact RadialCollar.radius_zero
  · exact shellProfile_zero
  · exact RadialCollar.differentiable_radius
  · exact differentiable_shellProfile
  · rw [RadialCollar.deriv_radius]
    have := deriv_collarProfile_pos u
    positivity
  · exact deriv_shellProfile_pos u
  · exact le_shellProfile hu

/-- Pants composed with pants in the second place, the target of any equal degree. -/
private theorem exists_nestRight_degree {k l p n : ℤ} (hn : n = k + (l + p)) :
    ∃ (M : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r (l + p)))
        (gradingSphere r n))
      (R : DecoratedCobordism ((gradingSphere r k).disjointUnion
        ((gradingSphere r l).disjointUnion (gradingSphere r p))) (gradingSphere r n))
      (ι : R.Carrier → EuclideanSpace ℝ (Fin 3)),
      M.IsPants k (l + p) ∧
      IsComposite ((gradingSphere r k).identityCylinder.disjointSum (cobordism l p r)) M R ∧
      R.IsPlanarIn (closedBall 0 4 \ ⋃ i, ball (planePoint (rightCentres i) 0) (1 / 4)) ι ∧
      R.weight = 0 ∧ R.HasAdaptedCollar ∧ R.HasAdaptedInCollar ∧
      ((RibbonPicture.ofGraph R.graph).map ι : SpacePicture _ _) = nestRightPicture k l p r ∧
      (∀ q z, ι (R.bordism.inCollar (q, z)) =
        planePoint (rightCentres (nestHole ((Equiv.sumAssoc _ _ _).symm q)).1) 0 +
          rightRates (nestHole ((Equiv.sumAssoc _ _ _).symm q)).1 (halfLineCoord z) •
            ((nestHole ((Equiv.sumAssoc _ _ _).symm q)).2 : EuclideanSpace ℝ (Fin 3))) ∧
      ∀ y, ι (R.bordism.outCollar y) = RadialCollar.halfCollar 0 (-1 / 4) 4 y := by
  subst hn
  obtain ⟨R, ι, h⟩ := exists_nestRight r k l p
  exact ⟨cobordism k (l + p) r, R, ι, isPants_cobordism k (l + p) r, h⟩

open UnrolledWeightModule in
/-- The two iterated pants differ in one cube as the two nested diagrams. -/
theorem DecoratedCobordism.differInCube_pants_assoc
    {k l p kl lp n : ℤ}
    {Q₁ : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r kl)}
    {Q₂ : DecoratedCobordism ((gradingSphere r kl).disjointUnion (gradingSphere r p))
      (gradingSphere r n)}
    {Q₁' : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r p))
      (gradingSphere r lp)}
    {Q₂' : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r lp))
      (gradingSphere r n)} {R R'}
    (h₁ : Q₁.IsPants k l) (h₂ : Q₂.IsPants kl p) (h₁' : Q₁'.IsPants l p)
    (h₂' : Q₂'.IsPants k lp)
    (hR : IsComposite (Q₁.disjointSum (gradingSphere r p).identityCylinder) Q₂ R)
    (hR' : IsComposite ((gradingSphere r k).identityCylinder.disjointSum Q₁') Q₂' R') :
    DifferInCube R (R'.relabelIn (Relabelling.sumAssoc _ _ _))
      (nestLeftDiagram r [(highestWeightModule r 0, false)] [(highestWeightModule r 0, true)]
        (highestWeightModule r 0, true) (highestWeightModule r 0, true) k l p)
      (nestRightDiagram r [(highestWeightModule r 0, false)] [(highestWeightModule r 0, true)]
        (highestWeightModule r 0, true) (highestWeightModule r 0, true) k l p) := by
  obtain rfl : kl = k + l := h₁.1
  obtain rfl : lp = l + p := h₁'.1
  have hn : n = k + (l + p) := h₂'.1
  obtain rfl : n = k + l + p := h₂.1
  obtain ⟨R₀, ι, hc₀, hι, hw, ha, ha', hpic, hin, hout⟩ := exists_nestLeft r k l p
  obtain ⟨M, R₁, ι', hM, hc₁, hι', hw', hb, hb', hpic', hin', hout'⟩ :=
    exists_nestRight_degree (r := r) hn
  have hK : R.IsDiffeomorphic R₀ :=
    ((hR.of_isDiffeomorphic ((h₁.isDiffeomorphic (isPants_cobordism k l r)).disjointSum
      (isDiffeomorphic_refl _)) (h₂.isDiffeomorphic (isPants_cobordism (k + l) p r))
        (isDiffeomorphic_refl R))).isDiffeomorphic hc₀
  have hK' : (R'.relabelIn (Relabelling.sumAssoc _ _ _)).IsDiffeomorphic
      (R₁.relabelIn (Relabelling.sumAssoc _ _ _)) :=
    IsDiffeomorphic.relabelIn ((hR'.of_isDiffeomorphic ((isDiffeomorphic_refl _).disjointSum
      (h₁'.isDiffeomorphic (isPants_cobordism l p r))) (h₂'.isDiffeomorphic hM)
        (isDiffeomorphic_refl R')).isDiffeomorphic hc₁) _
  obtain ⟨φ, δ, x, x', A, A', hδ, hφ, hm, hz, hA, hA', hT, hoff, hcp⟩ :=
    exists_turnable_nest_drawing k l p r
  let R₁' := R₁.relabelIn (Relabelling.sumAssoc (gradingSphere r k) (gradingSphere r l)
    (gradingSphere r p))
  let ι'' : R₁'.Carrier → EuclideanSpace ℝ (Fin 3) := ι'
  have hi' : ∀ q z, ι'' (R₁'.bordism.inCollar (q, z)) =
      planePoint (rightCentres (nestHole q).1) 0 +
        rightRates (nestHole q).1 (halfLineCoord z) •
          ((nestHole q).2 : EuclideanSpace ℝ (Fin 3)) := fun q z ↦ by
    rcases q with (q | q) | q
    exacts [hin' (.inl q) z, hin' (.inr (.inl q)) z, hin' (.inr (.inr q)) z]
  obtain ⟨hρ0, hρ, hρd, hρle⟩ := nestRadius_spec (ρ := leftRates)
    (by intro i; fin_cases i <;> first | exact .inl rfl | exact .inr rfl)
  obtain ⟨hρ0', hρ', hρd', hρle'⟩ := nestRadius_spec (ρ := rightRates)
    (by intro i; fin_cases i <;> first | exact .inl rfl | exact .inr rfl)
  have hL : ((RibbonPicture.ofGraph R₀.graph).map (leftMove ∘ ι) : SpacePicture _ _) =
      (nestLeftPicture k l p r).map leftMove :=
    ((RibbonPicture.map_map _ (hι.1.mdifferentiable (by simp))
      (leftMove.mdifferentiable (by simp))).symm).trans (congrArg (RibbonPicture.map leftMove) hpic)
  have hR₁ : ((RibbonPicture.ofGraph R₁'.graph).map (rightMove ∘ ι'') : SpacePicture _ _) =
      (nestRightPicture k l p r).map rightMove :=
    ((RibbonPicture.map_map _ (hι'.1.mdifferentiable (by simp))
      (rightMove.mdifferentiable (by simp))).symm).trans
        (congrArg (RibbonPicture.map rightMove) hpic')
  rw [← hL] at hA hoff hcp
  rw [← hR₁] at hA' hoff
  have hΦ := fun i (w : EuclideanSpace ℝ (Fin 3)) (hw : ‖w‖ ≤ 29 / 100) ↦
    leftMove_centre_add i hw
  have hΦ' := fun i (w : EuclideanSpace ℝ (Fin 3)) (hw : ‖w‖ ≤ 29 / 100) ↦
    rightMove_centre_add i hw
  exact differInCube_of_nest (R' := R₁') (ι' := ι'') hι (hι'.relabelIn _) (hw.trans hw'.symm)
    (nontrivial_strandColour (σ := true) hpic)
    (moved_inFace hΦ hρ0 hin) (moved_outFace (fun _ ↦ leftMove_of_far) hout)
    (moved_inFace hΦ' hρ0' hi') (moved_outFace (fun _ ↦ rightMove_of_far) hout')
    ⟨ha, ha'⟩ ⟨hb.relabelIn _, hb'.relabelIn _⟩
    (exists_outCollar_moved hι.1 (fun _ ↦ leftMove_of_far) hout)
    (exists_inCollar_moved hι.1 hΦ hρ0 hin hρ hρd hρle)
    (exists_outCollar_moved hι'.1 (fun _ ↦ rightMove_of_far) hout')
    (exists_inCollar_moved hι'.1 hΦ' hρ0' hi' hρ' hρd' hρle')
    hφ hm hz
    ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_singleton_self _))), by
        simpa using UnrolledWeightModule.projective_highestWeightModule_of_mul (r := r) 0⟩
    hδ hA hA' hT hoff hcp hK hK'

end Canon

end
