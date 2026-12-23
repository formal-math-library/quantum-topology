/-
Values of triples are values of their readings.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.Insert
import Canon.Bridge.Proofs.CGP.State.ValueModification.ModelTransfer
import Canon.Bridge.Proofs.CGP.State.ValueTranslation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Invariant

/-!
# Values of triples in the other part of the library

Two readings of one triple are diffeomorphic by the identity.  So a value of a triple, from a
surgery presentation or from a local modification, is a value of the invariant of every
admissible reading of a diffeomorphic triple.

## Main results

* `CGP.IsTripleReading.isDiffeomorphic`: readings of one triple are diffeomorphic.
* `CGP.IsTripleDiffeomorphism.isExtendedCGPInvariant`: values of triples are values of readings.
-/

open CategoryTheory Set AlgebraicTopology QuantumGroup UnrolledSl2
open scoped Manifold ContDiff

noncomputable section

namespace CGP

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {X₀ : Canon.ClosedOrientedManifold 3}
  {T : RibbonGraphB.InManifold (WeightModuleB r) (Manifold.Orientation.ofOther X₀.orientation)}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- **Two readings of one triple are diffeomorphic.** -/
theorem IsTripleReading.isDiffeomorphic
    {G G' : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) X₀.carrier}
    {hG : G.numEnds = 0} {hG' : G'.numEnds = 0}
    {θ : Canon.singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {θ' : Canon.singularHomology 1 ↥G'.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : IsTripleReading ⟨X₀, G, hG, θ⟩ T w) (h' : IsTripleReading ⟨X₀, G', hG', θ'⟩ T w) :
    Canon.ColouredTriple.IsDiffeomorphic ⟨X₀, G, hG, θ⟩ ⟨X₀, G', hG', θ'⟩ := by
  have hi : G.image = T.support := h.image_eq
  have hi' : G'.image = T.support := h'.image_eq
  obtain ⟨P, R, hP, hc, hω⟩ := h
  obtain ⟨P', R', hP', hc', hω'⟩ := h'
  have hfig : RibbonGraphB.Figure.image (𝓡 3) P.chart P.diagram.figure =
      RibbonGraphB.Figure.image (𝓡 3) P'.chart P'.diagram.figure := by
    rw [← P.figure_graph, ← P'.figure_graph, hP, hP']
  have hE := RibbonGraphB.Diagram.Realisation.isCarriedBy_of_image_eq
    (D' := P.diagram) (D := P'.diagram) (Λ' := weightLabelling P.diagram.colouring)
    (Λ := weightLabelling P'.diagram.colouring) Bridge.toOtherObj (fun _ => rfl) (fun _ => rfl)
    (fun c c' he ha => (Bridge.transfer r).labelling_lab_eq _ _ he ha) R R' P.isEmbeddingOn
    P.support_subset_nhd P.diagram.not_isFree_empty P.preservesAt_chart P'.isEmbeddingOn
    P'.support_subset_nhd P'.diagram.not_isFree_empty P'.preservesAt_chart hfig
  have hinj : ∀ y : X₀.carrier, Function.Injective (Canon.differential (𝓡 3) (𝓡 3) id y) :=
    fun y => by
      rw [Canon.differential, mfderiv_id]
      exact fun _ _ h => h
  have hcar : Canon.EmbeddedRibbonGraph.IsCarriedBy id G G' :=
    (hc.trans contMDiff_id contMDiff_id hinj hE).trans contMDiff_id contMDiff_id hinj
      (Canon.EmbeddedRibbonGraph.IsCarriedBy.symm
        (φ := Diffeomorph.refl (𝓡 3) X₀.carrier ∞) hc')
  let f : C(↥G.imageᶜ, ↥G'.imageᶜ) :=
    ⟨fun p => ⟨p, fun hp => p.2 (hi.superset (hi'.subset hp))⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hcomp : θ'.comp (Canon.singularHomologyMap 1 f) = θ := by
    refine Canon.addMonoidHom_ext_closedCurveClass fun γ => ?_
    rw [Canon.closedCurveClass_eq_loopHomologyClass]
    let γ' : C(Circle, ↥(T.support)ᶜ) :=
      ⟨fun z => ⟨γ z, fun hz => (γ z).2 (hi.superset hz)⟩,
        (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
    show θ' (Canon.singularHomologyMap 1 f (Canon.loopHomologyClass γ)) = _
    rw [Canon.singularHomologyMap_loopHomologyClass]
    exact (hω' (f.comp γ) γ' fun _ => rfl).trans (hω γ γ' fun _ => rfl).symm
  exact ⟨Diffeomorph.refl _ _ _, Canon.isOrientationPreserving_id _, hcar, f, fun _ => rfl,
    DFunLike.congr_fun hcomp⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  [IsManifold (𝓡∂ (2 + 1)) ∞ M] {o : Manifold.Orientation (𝓡∂ (2 + 1)) M}
  {U : RibbonGraphB.InManifold (WeightModuleB r) o}
  {u : singularCohomologyB ℤ ↥(U.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- **A value of a triple is a value of every admissible reading** of a diffeomorphic compatible
triple, also a value from a local modification. -/
theorem IsTripleDiffeomorphism.isExtendedCGPInvariant {Z : Canon.ColouredTriple r}
    {T₀ : RibbonGraphB.InManifold (WeightModuleB r)
      (Manifold.Orientation.ofOther Z.manifold.orientation)}
    {w₀ : singularCohomologyB ℤ ↥(T₀.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {f : M ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ Z.manifold.carrier}
    (h : IsTripleDiffeomorphism f U u T₀ w₀) (hZ : IsTripleReading Z T₀ w₀)
    (hcon : ConnectedSpace Z.manifold.carrier) (hadm : Z.IsAdmissible)
    (hc : IsCompatible r T₀ w₀) {x : ℂ} (hx : IsTripleValue U u x) :
    Z.IsExtendedCGPInvariant x := by
  rcases hx with hx | ⟨-, U', u', hmod, hx⟩
  · exact ⟨hcon, hadm, Or.inl (h.isCGPInvariant_of_isSurgeryValue hZ hx)⟩
  obtain ⟨T', w', hmod', h'⟩ := h.exists_isModelModification hmod
  obtain ⟨G₀, hG₀, θ₀, G₁, hG₁, θ₁, G, hG, ω', hread₀, -, hdiff, hloc, hread⟩ :=
    exists_isLocalModification_reading (X₀ := Z.manifold) (hZ.imp fun P ⟨_, hP, _⟩ => hP) hc hmod'
  have hval : Canon.ColouredTriple.IsCGPInvariant ⟨Z.manifold, G, hG, ω'⟩ x :=
    IsTripleDiffeomorphism.isCGPInvariant_of_isSurgeryValue (Z := ⟨Z.manifold, G, hG, ω'⟩) h'
      hread hx
  have hZ₀ : Z.IsDiffeomorphic ⟨Z.manifold, G₀, hG₀, θ₀⟩ := hZ.isDiffeomorphic hread₀
  have hadm₁ : Canon.ColouredTriple.IsAdmissible ⟨Z.manifold, G₁, hG₁, θ₁⟩ :=
    (hadm.of_isDiffeomorphic hZ₀ hcon).of_isDiffeomorphic hdiff hcon
  have hr : ¬ 4 ∣ r := hx.1
  exact Canon.ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic hr _ _ _ hZ₀.symm
    (Canon.ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic hr _ _ _ hdiff.symm
      ⟨hcon, hadm₁, Or.inr ⟨G, hG, ω', hloc, hval⟩⟩)

end CGP

end
