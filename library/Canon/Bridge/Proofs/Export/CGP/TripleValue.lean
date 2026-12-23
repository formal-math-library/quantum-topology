/-
Values of the invariant of connected admissible triples on closed manifolds in the charts of a
half space: existence, uniqueness, and agreement with surgery values.
-/
import Canon.Bridge.Proofs.CGP.State.Value.ExistenceIntegral
import Canon.Bridge.Proofs.CGP.State.Value.ExistsPart
import Canon.Bridge.Proofs.CGP.State.ValueModification.Exists
import Canon.Bridge.Proofs.CGP.State.ValueModification.ExtendedValue
import Canon.Bridge.Proofs.CGP.SurgeryValueUnique
import Canon.Bridge.Proofs.CGP.Graph.Strands
import Canon.CGP.AdmissibleTriple
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphId

/-!
# The invariant of connected admissible triples on closed manifolds

A compact manifold without boundary points, charted on the half space, has a closed model charted
on space.  The triple on the model is read by a coloured triple of the other part of the library, which is
admissible when the triple is, and two values of the triple are values of this coloured triple.

## Main results

* `Export.CGPTriple.exists_closedTriple`: the closed model of a triple.
* `Export.CGPTriple.exists_isTripleValue`, `Export.CGPTriple.isTripleValue_unique`.
* `Export.CGPTriple.isSurgeryValue_unique`: uniqueness for a class that is not integral.
-/

open CategoryTheory AlgebraicTopology QuantumGroup UnrolledSl2 RibbonGraphB Set
open scoped Manifold ContDiff

noncomputable section

namespace Export.CGPTriple

open CGP

attribute [local instance] CGP.Bridge.weightRibbon

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X]

/-- A compact manifold without boundary points over the half space is orientation-preservingly
diffeomorphic to a closed oriented manifold over space. -/
theorem exists_closedModel [T2Space X] [CompactSpace X] [BoundarylessManifold (𝓡∂ (2 + 1)) X]
    (o : Manifold.Orientation (𝓡∂ (2 + 1)) X) :
    ∃ (C : Canon.ClosedOrientedManifold 3) (f : X ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ C.carrier),
      o.Preserves (Manifold.Orientation.ofOther C.orientation) f := by
  let d := Manifold.OverVectorSpace.diffeomorph (𝓡∂ (2 + 1)) X ∞
  have : CompactSpace (Manifold.OverVectorSpace (𝓡∂ (2 + 1)) X) := d.toHomeomorph.compactSpace
  have : T2Space (Manifold.OverVectorSpace (𝓡∂ (2 + 1)) X) := d.toHomeomorph.t2Space
  refine ⟨(⟨Manifold.OverVectorSpace (𝓡∂ (2 + 1)) X, Manifold.OverVectorSpace.orientation o⟩ :
    BordismB.ClosedOrientedManifold 3).toOther, d, ?_⟩
  exact Manifold.OverVectorSpace.preserves_equiv o

variable {r : ℕ} [NeZero r] {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}
  {T : InManifold (WeightModuleB r) o}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- The triple moved to a closed model. -/
theorem exists_closedTriple [T2Space X] [CompactSpace X] [BoundarylessManifold (𝓡∂ (2 + 1)) X]
    (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    ∃ (C : Canon.ClosedOrientedManifold 3) (f : X ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ C.carrier)
      (T₀ : InManifold (WeightModuleB r) (Manifold.Orientation.ofOther C.orientation))
      (w₀ : singularCohomologyB ℤ ↥(T₀.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      IsTripleDiffeomorphism f T w T₀ w₀ := by
  obtain ⟨C, f, hf⟩ := exists_closedModel o
  obtain ⟨ℓ, -, hℓ⟩ := exists_isTripleDiffeomorphism_map f hf
    (InManifold.carries_mapDiffeomorph T f hf) (ContinuousMap.id ↥(T.support)ᶜ) w
  rw [singularCohomologyB.map_id, LinearMap.id_apply] at hℓ
  exact ⟨C, f, _, _, hℓ⟩

/-- A ribbon graph with a coloured point of colour `V` has, in every drawing, a ribbon of that
colour. -/
theorem exists_ribbon_of_mem_strands {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o₀ : Manifold.Orientation (𝓡 3) M} (P : InManifold.Drawing (WeightModuleB r) o₀)
    {z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × WeightModuleB r}
    (hz : z ∈ P.graph.strands) : ∃ ρ, P.diagram.colouring.ribbon ρ = z.2.2.2 := by
  obtain ⟨y, ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩ := hz
  exact ⟨ρ, rfl⟩

/-- An admissible triple on a connected manifold is compatible and has a closed curve with a
non-integral value or a coloured point of projective colour. -/
theorem exists_circle_or_projective [ConnectedSpace X] (h : IsAdmissible r T w) :
    (∃ γ : C(Circle, ↥(T.support)ᶜ), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
      ∃ z ∈ T.strands, Projective z.2.2.2 := by
  rcases h.2 (Classical.arbitrary X) with ⟨y, γ, -, hγ⟩ | ⟨z, hz, -, hp⟩
  · refine Or.inl ?_
    by_contra hne
    push Not at hne
    obtain ⟨k, hk⟩ := singularCohomologyB.exists_int_eq_evalLoop_of_circle hne y γ
    exact hγ k hk
  · exact Or.inr ⟨z, hz, hp⟩

/-- A coloured point of projective colour gives one in the closed model. -/
theorem exists_projective_of_carries {C : Canon.ClosedOrientedManifold 3}
    {f : X ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ C.carrier}
    {T₀ : InManifold (WeightModuleB r) (Manifold.Orientation.ofOther C.orientation)}
    {w₀ : singularCohomologyB ℤ ↥(T₀.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hf : IsTripleDiffeomorphism f T w T₀ w₀) (h : ∃ z ∈ T.strands, Projective z.2.2.2) :
    ∃ z ∈ T₀.strands, Projective z.2.2.2 := by
  obtain ⟨z, hz, hp⟩ := h
  refine ⟨_, ((InManifold.carries_iff.1 hf.2.1).1).superset ⟨z, hz, rfl⟩, hp⟩

variable [r.AtLeastTwo]

/-- A ribbon of projective colour gives the embedded graph of a drawing a strand of projective
colour. -/
theorem exists_projective_strand {C : Canon.ClosedOrientedManifold 3}
    {o₀ : Manifold.Orientation (𝓡 3) C.carrier} (P : InManifold.Drawing (WeightModuleB r) o₀)
    (R : P.diagram.Realisation) {ψ : ℝ × ℝ × ℝ → C.carrier}
    (hψ : IsEmbeddingOn (𝓡 3) ψ P.nhd) (ρ : Fin P.diagram.graph.ribbons)
    (hρ : Projective (P.diagram.colouring.ribbon ρ)) :
    ∃ a, Projective ((R.embedded (weightLabelling P.diagram.colouring) hψ P.support_subset_nhd
      P.diagram.not_isFree_empty).1.strandColour a) := by
  obtain ⟨a, -, -, ha, -⟩ := R.exists_strand_embedded (weightLabelling P.diagram.colouring) hψ
    P.support_subset_nhd P.diagram.not_isFree_empty ρ (s := 0) ⟨le_rfl, zero_le_one⟩
  refine ⟨a, ?_⟩
  rw [Diagram.Realisation.strandColour_embedded, ha]
  exact (CGP.Bridge.projective_toOtherObj_iff _).2 hρ

/-- The coloured triple of a drawing is admissible when the class is not integral on a closed
curve or a ribbon has a projective colour. -/
theorem isAdmissible_embedded {C : Canon.ClosedOrientedManifold 3} [ConnectedSpace C.carrier]
    {o₀ : Manifold.Orientation (𝓡 3) C.carrier} {P : InManifold.Drawing (WeightModuleB r) o₀}
    {w₀ : singularCohomologyB ℤ ↥(P.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {R : P.diagram.Realisation} {ψ : ℝ × ℝ × ℝ → C.carrier} {hψ : IsEmbeddingOn (𝓡 3) ψ P.nhd}
    {θ : Canon.singularHomology 1 ↥(R.embedded (weightLabelling P.diagram.colouring) hψ
      P.support_subset_nhd P.diagram.not_isFree_empty).1.imageᶜ →+
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hK : (R.embedded (weightLabelling P.diagram.colouring) hψ P.support_subset_nhd
      P.diagram.not_isFree_empty).1.image = P.graph.support)
    (hθ : ∀ (γ : C(Circle, ↥(R.embedded (weightLabelling P.diagram.colouring) hψ
        P.support_subset_nhd P.diagram.not_isFree_empty).1.imageᶜ))
      (γ' : C(Circle, ↥(P.graph.support)ᶜ)), (∀ u, (γ' u : C.carrier) = γ u) →
        θ (Canon.loopHomologyClass γ) =
          singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
            (FundamentalGroup.circleLoop γ') w₀)
    (hY : Canon.ColouredTriple.IsCompatible ⟨C, _, (R.embedded
      (weightLabelling P.diagram.colouring) hψ P.support_subset_nhd
        P.diagram.not_isFree_empty).2, θ⟩)
    (h : (∃ γ : C(Circle, ↥(P.graph.support)ᶜ), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w₀ ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
      ∃ z ∈ P.graph.strands, Projective z.2.2.2) :
    Canon.ColouredTriple.IsAdmissible ⟨C, _, (R.embedded (weightLabelling P.diagram.colouring)
      hψ P.support_subset_nhd P.diagram.not_isFree_empty).2, θ⟩ := by
  refine ⟨hY, fun x => ?_⟩
  rcases h with ⟨γ, hγ⟩ | ⟨z, hz, hp⟩
  · refine Or.inr ⟨⟨fun u => ⟨(γ u : C.carrier), fun hu => (γ u).2 (hK.subset hu)⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩, ?_,
      fun m e => hγ m ((hθ _ γ fun _ => rfl).symm.trans e)⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial
  · obtain ⟨ρ, hρ⟩ := exists_ribbon_of_mem_strands P hz
    obtain ⟨a, ha⟩ := exists_projective_strand P R hψ ρ (hρ.symm ▸ hp)
    refine Or.inl ⟨a, ha, ?_⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial

/-- A compatible triple on a connected closed manifold with a curve of non-integral value or a
point of projective colour is read by an admissible coloured triple of the other part of the library. -/
theorem exists_admissible_reading {C : Canon.ClosedOrientedManifold 3}
    [ConnectedSpace C.carrier]
    {T₀ : InManifold (WeightModuleB r) (Manifold.Orientation.ofOther C.orientation)}
    {w₀ : singularCohomologyB ℤ ↥(T₀.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hc : IsCompatible r T₀ w₀)
    (h : (∃ γ : C(Circle, ↥(T₀.support)ᶜ), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w₀ ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
      ∃ z ∈ T₀.strands, Projective z.2.2.2) :
    ∃ (G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
        (Canon.CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) C.carrier)
      (hG : G.numEnds = 0)
      (θ : Canon.singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      IsTripleReading ⟨C, G, hG, θ⟩ T₀ w₀ ∧
        Canon.ColouredTriple.IsAdmissible ⟨C, G, hG, θ⟩ := by
  obtain ⟨P, rfl⟩ := T₀.exists_graph_eq
  obtain ⟨R⟩ := P.diagram.exists_realisation
  have he : Canon.IsOrientationPreserving C.orientation
      (Manifold.Orientation.ofOther C.orientation).toOther
      (Diffeomorph.refl (𝓡 3) C.carrier ∞) := by
    rw [Manifold.Orientation.toOther_ofOther]
    exact Canon.isOrientationPreserving_id _
  obtain ⟨θ, hK, hθ, hY⟩ := exists_compatible_colouredTriple he P R
    (weightLabelling P.diagram.colouring) (fun _ => rfl) hc
  exact ⟨_, _, θ, ⟨P, R, rfl, Canon.EmbeddedRibbonGraph.isCarriedBy_id _, hθ⟩,
    isAdmissible_embedded (by simpa using hK) hθ hY h⟩

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [BoundarylessManifold (𝓡∂ (2 + 1)) X]

/-- **An admissible triple on a closed connected manifold has a value.** -/
theorem exists_isTripleValue (h4 : ¬ 4 ∣ r) (h : IsAdmissible r T w) :
    ∃ x, IsTripleValue T w x := by
  obtain ⟨C, f, T₀, w₀, hf⟩ := exists_closedTriple T w
  have : ConnectedSpace C.carrier := f.surjective.connectedSpace f.continuous
  by_cases hloop : ∃ γ : C(Circle, ↥(T.support)ᶜ), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  · exact hf.exists_isTripleValue_of_notIntegral h4 h.1 hloop
  obtain ⟨P, rfl⟩ := T₀.exists_graph_eq
  obtain ⟨z, hz, hp⟩ := exists_projective_of_carries hf
    ((exists_circle_or_projective h).resolve_left hloop)
  obtain ⟨ρ, hρ⟩ := exists_ribbon_of_mem_strands P hz
  push Not at hloop
  obtain ⟨T', w', hmod⟩ := exists_isModelModification (X₀ := C) (hf.isCompatible_iff.2 h.1) P rfl ρ
    (hρ ▸ hp)
  exact hf.exists_isTripleValue_of_isModelModification h4
    (singularCohomologyB.exists_int_eq_evalLoop_of_circle hloop) hmod

/-- **Two values of an admissible triple on a closed connected manifold agree.** -/
theorem isTripleValue_unique (h4 : ¬ 4 ∣ r) (h : IsAdmissible r T w) {x y : ℂ}
    (hx : IsTripleValue T w x) (hy : IsTripleValue T w y) : x = y := by
  obtain ⟨C, f, T₀, w₀, hf⟩ := exists_closedTriple T w
  have : ConnectedSpace C.carrier := f.surjective.connectedSpace f.continuous
  have h₀ : (∃ γ : C(Circle, ↥(T₀.support)ᶜ), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w₀ ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
      ∃ z ∈ T₀.strands, Projective z.2.2.2 := by
    refine (exists_circle_or_projective h).imp (fun ⟨γ, hγ⟩ => ?_) (exists_projective_of_carries hf)
    exact ⟨⟨fun u => ⟨f (γ u), hf.2.2.choose (γ u).2⟩,
      (f.continuous.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩,
      fun k => by rw [hf.evalLoop_eq γ _ fun _ => rfl]; exact hγ k⟩
  have hc := hf.isCompatible_iff.2 h.1
  obtain ⟨G, hG, θ, hR, hA⟩ := exists_admissible_reading hc h₀
  exact (Canon.ColouredTriple.existsUnique_isExtendedCGPInvariant h4 ⟨C, G, hG, θ⟩ this hA).unique
    (IsTripleDiffeomorphism.isExtendedCGPInvariant (Z := ⟨C, G, hG, θ⟩) hf hR this hA hc hx)
    (IsTripleDiffeomorphism.isExtendedCGPInvariant (Z := ⟨C, G, hG, θ⟩) hf hR this hA hc hy)

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] [BoundarylessManifold (𝓡∂ (2 + 1)) X]
  [r.AtLeastTwo] in
/-- A value of the invariant of admissible triples of a class that is not integral is a value of
the surgery formula. -/
theorem isSurgeryValue_of_isTripleValue {x : ℂ} (hx : IsTripleValue T w x)
    (hw : ∃ (y : ↥(T.support)ᶜ) (γ : Path y y), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w ≠
        ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) : IsSurgeryValue r T w x := by
  obtain ⟨y, γ, hγ⟩ := hw
  exact hx.resolve_right fun h => (h.1 y γ).elim hγ

omit [ConnectedSpace X] in
/-- **Two surgery values of a triple on a closed connected manifold agree.** -/
theorem isSurgeryValue_unique {x y : ℂ} (hx : IsSurgeryValue r T w x)
    (hy : IsSurgeryValue r T w y) : x = y := by
  obtain ⟨C, f, T₀, w₀, hf⟩ := exists_closedTriple T w
  exact ((hf.isSurgeryValue_iff x).2 hx).eq_of_hasValue
    (figuresHaveValues_of_wordsAreDrawn (wordsAreDrawn r)) ((hf.isSurgeryValue_iff y).2 hy)

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] [BoundarylessManifold (𝓡∂ (2 + 1)) X] in
/-- A compatible triple on a closed manifold is read by a coloured triple. -/
theorem exists_reading {C : Canon.ClosedOrientedManifold 3} [Nonempty C.carrier]
    {T₀ : InManifold (WeightModuleB r) (Manifold.Orientation.ofOther C.orientation)}
    {w₀ : singularCohomologyB ℤ ↥(T₀.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hc : IsCompatible r T₀ w₀) :
    ∃ (G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
        (Canon.CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) C.carrier)
      (hG : G.numEnds = 0)
      (θ : Canon.singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      IsTripleReading ⟨C, G, hG, θ⟩ T₀ w₀ := by
  obtain ⟨P, rfl⟩ := T₀.exists_graph_eq
  obtain ⟨R⟩ := P.diagram.exists_realisation
  have he : Canon.IsOrientationPreserving C.orientation
      (Manifold.Orientation.ofOther C.orientation).toOther
      (Diffeomorph.refl (𝓡 3) C.carrier ∞) := by
    rw [Manifold.Orientation.toOther_ofOther]
    exact Canon.isOrientationPreserving_id _
  obtain ⟨θ, -, hθ, -⟩ := exists_compatible_colouredTriple he P R
    (weightLabelling P.diagram.colouring) (fun _ => rfl) hc
  exact ⟨(R.embedded (weightLabelling P.diagram.colouring) P.isEmbeddingOn P.support_subset_nhd
    P.diagram.not_isFree_empty).1, (R.embedded (weightLabelling P.diagram.colouring)
    P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty).2, θ,
    ⟨P, R, rfl, Canon.EmbeddedRibbonGraph.isCarriedBy_id _, hθ⟩⟩

omit [ConnectedSpace X] in
/-- A manifold whose triple has a surgery value is connected. -/
theorem connectedSpace_of_isSurgeryValue {x : ℂ} (hx : IsSurgeryValue r T w x) :
    ConnectedSpace X := by
  obtain ⟨-, hc, n, L, Tb, φ, -⟩ := id hx
  have : Nonempty X := ⟨φ ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨C, f, T₀, w₀, hf⟩ := exists_closedTriple T w
  have : Nonempty C.carrier := this.map f
  obtain ⟨G, hG, θ, hR⟩ := exists_reading (hf.isCompatible_iff.2 hc)
  obtain ⟨-, -, D, g, Lk, Ω, y, ⟨num, G', τ, ψ, σ, -, -, hgl, -⟩, -⟩ :=
    IsTripleDiffeomorphism.isCGPInvariant_of_isSurgeryValue (Z := ⟨C, G, hG, θ⟩) hf hR hx
  have : ConnectedSpace C.carrier := hgl.connectedSpace
  exact f.symm.surjective.connectedSpace f.symm.continuous

omit [ConnectedSpace X] in
/-- **Values from modifications along a projective edge are surgery values** of the triple, when
its class is not integral. -/
theorem isSurgeryValue_of_isProjectiveModification {v : ℂ} (hc : IsCompatible r T w)
    (hw : ∃ γ : C(Circle, ↥(T.support)ᶜ), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    {T' : InManifold (WeightModuleB r) o}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hmod : IsProjectiveModification T w T' w') (hv : IsSurgeryValue r T' w' v) :
    IsSurgeryValue r T w v := by
  have := connectedSpace_of_isSurgeryValue hv
  have h4 : ¬ 4 ∣ r := hv.1
  obtain ⟨C, f, T₀, w₀, hf⟩ := exists_closedTriple T w
  have : ConnectedSpace C.carrier := f.surjective.connectedSpace f.continuous
  obtain ⟨x, hx⟩ := hf.exists_isSurgeryValue_of_notIntegral h4 hc hw
  have hc₀ := hf.isCompatible_iff.2 hc
  have h₀ : ∃ γ : C(Circle, ↥(T₀.support)ᶜ), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w₀ ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
    obtain ⟨γ, hγ⟩ := hw
    exact ⟨⟨fun u => ⟨f (γ u), hf.2.2.choose (γ u).2⟩,
      (f.continuous.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩,
      fun k => by rw [hf.evalLoop_eq γ _ fun _ => rfl]; exact hγ k⟩
  obtain ⟨G, hG, θ, hR, hA⟩ := exists_admissible_reading hc₀ (Or.inl h₀)
  obtain ⟨T'', w'', hmod', h'⟩ := hf.exists_isModelModification hmod
  obtain ⟨G₀, hG₀, θ₀, G₁, hG₁, θ₁, G', hG', ω', hread₀, -, hdiff, hloc, hread⟩ :=
    exists_isLocalModification_reading (X₀ := C) (hR.imp fun P ⟨_, hP, _⟩ => hP) hc₀ hmod'
  have hval : Canon.ColouredTriple.IsCGPInvariant ⟨C, G', hG', ω'⟩ v :=
    IsTripleDiffeomorphism.isCGPInvariant_of_isSurgeryValue (Z := ⟨C, G', hG', ω'⟩) h' hread hv
  have hd₀ : Canon.ColouredTriple.IsDiffeomorphic ⟨C, G, hG, θ⟩ ⟨C, G₀, hG₀, θ₀⟩ :=
    hR.isDiffeomorphic hread₀
  have hA₁ : Canon.ColouredTriple.IsAdmissible ⟨C, G₁, hG₁, θ₁⟩ :=
    (hA.of_isDiffeomorphic hd₀ this).of_isDiffeomorphic hdiff this
  have hvZ : Canon.ColouredTriple.IsExtendedCGPInvariant ⟨C, G, hG, θ⟩ v :=
    Canon.ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic h4 _ _ _ hd₀.symm
      (Canon.ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic h4 _ _ _ hdiff.symm
        ⟨this, hA₁, Or.inr ⟨G', hG', ω', hloc, hval⟩⟩)
  have hxZ : Canon.ColouredTriple.IsExtendedCGPInvariant ⟨C, G, hG, θ⟩ x :=
    ⟨this, hA, Or.inl (IsTripleDiffeomorphism.isCGPInvariant_of_isSurgeryValue
      (Z := ⟨C, G, hG, θ⟩) hf hR hx)⟩
  rwa [(Canon.ColouredTriple.existsUnique_isExtendedCGPInvariant h4 ⟨C, G, hG, θ⟩ this hA).unique
    hvZ hxZ]

omit [r.AtLeastTwo] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [BoundarylessManifold (𝓡∂ (2 + 1)) X] in
/-- A loop with a non-integral value gives a closed curve with one. -/
theorem exists_circle_of_loop
    (hw : ∃ (y : ↥(T.support)ᶜ) (γ : Path y y), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w ≠
        ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ∃ γ : C(Circle, ↥(T.support)ᶜ), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  obtain ⟨y, γ, hγ⟩ := hw
  by_contra hne
  push Not at hne
  obtain ⟨k, hk⟩ := singularCohomologyB.exists_int_eq_evalLoop_of_circle hne y γ
  exact hγ k hk

end Export.CGPTriple

end
