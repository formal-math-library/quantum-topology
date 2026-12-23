/-
Every closed decorated cobordism has a value.
-/
import Canon.Bridge.Proofs.CGP.State.Value.ExistenceIntegral
import Canon.Bridge.Proofs.CGP.State.Value.ExistsPart
import Canon.Bridge.Proofs.CGP.State.ValueModification.Exists
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents

/-!
# Existence of values of closed decorated cobordisms

At a level `r ≥ 2` not divisible by `4` every decorated cobordism between surfaces without points
has a value of `Z`: the triple of each component is compatible, and its class is not integral on
some closed curve or some ribbon of it has a projective colour, along which it can be modified.

## Main results

* `CGP.DecoratedCobordism.exists_isValue`
-/

open Set TopologicalSpace AlgebraicTopology QuantumGroup UnrolledSl2
open scoped Manifold ContDiff

noncomputable section

namespace CGP.DecoratedCobordism

open BordismB RibbonGraphB

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {E E' : DecoratedSurface r} [IsEmpty E.surface.carrier]
  [IsEmpty E'.surface.carrier]

/-- The triple of a clopen connected part has a value of the invariant of admissible triples. -/
private theorem exists_isTripleValue_part (hr : ¬ 4 ∣ r) (X : DecoratedCobordism E E')
    (U : Opens X.toBordismB.carrier) (hU : IsClosed (U : Set X.toBordismB.carrier))
    (hUc : IsConnected (U : Set X.toBordismB.carrier)) :
    ∃ (v : ℂ) (T : InManifold (WeightModuleB r) (X.toBordismB.orientation.restrictOpens U))
      (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      (ManifoldFigure.map Subtype.val T.figure).IsSame (X.graph.figure.part U) ∧
      (∃ ι : C(↥(T.support)ᶜ, ↥(X.graph.support)ᶜ),
        (∀ y, (ι y : X.toBordismB.carrier) = ((y : U) : X.toBordismB.carrier)) ∧
        singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι
          (relativeCohomology.forget ℤ ↥(X.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
            X.graph.basePoints 1 X.cohomologyClass) = -w) ∧
      IsTripleValue T w v := by
  have : Nonempty U := hUc.nonempty.to_subtype
  have : Nonempty X.toBordismB.carrier := hUc.nonempty.to_subtype.map Subtype.val
  obtain ⟨C, _, f, hf⟩ := X.toBordismB.exists_partModel U hU hUc
  obtain ⟨ι, hι⟩ := X.exists_partInclusion U hU
  obtain ⟨w, hw⟩ : ∃ w : singularCohomologyB ℤ ↥((X.graph.partDrawing U hU).graph.support)ᶜ
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
      singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι
        (relativeCohomology.forget ℤ ↥(X.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          X.graph.basePoints 1 X.cohomologyClass) = -w := ⟨_, (neg_neg _).symm⟩
  have hc := X.isCompatible_part U hU hι hw f hf
  obtain ⟨ℓ, -, hℓ⟩ := exists_isTripleDiffeomorphism_map f hf
    (InManifold.carries_mapDiffeomorph (X.graph.partDrawing U hU).graph f hf) (ContinuousMap.id ↥((X.graph.partDrawing U hU).graph.support)ᶜ) w
  rw [singularCohomologyB.map_id, LinearMap.id_apply] at hℓ
  suffices h : ∃ v, IsTripleValue (X.graph.partDrawing U hU).graph w v by
    obtain ⟨v, hv⟩ := h
    exact ⟨v, (X.graph.partDrawing U hU).graph, w, X.graph.isSame_partDrawing U hU, ⟨ι, hι, hw⟩, hv⟩
  by_cases hloop : ∃ γ : C(Circle, ↥((X.graph.partDrawing U hU).graph.support)ᶜ), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  · exact hℓ.exists_isTripleValue_of_notIntegral hr hc hloop
  obtain ⟨ρ, hρ⟩ := (X.exists_loop_or_projective U hU hι hw hUc).resolve_left hloop
  push Not at hloop
  obtain ⟨T', w', hmod⟩ := exists_isModelModification (X₀ := C.toOther) (hℓ.isCompatible_iff.2 hc)
    ((X.graph.partDrawing U hU).mapDiffeomorph f hf)
    (InManifold.Drawing.mapDiffeomorph_graph _ f hf) ρ hρ
  exact hℓ.exists_isTripleValue_of_isModelModification hr
    (singularCohomologyB.exists_int_eq_evalLoop_of_circle hloop) hmod

/-- **Every closed decorated cobordism has a value of `Z`.** -/
theorem exists_isValue (hr : ¬ 4 ∣ r) (X : DecoratedCobordism E E') : ∃ z, X.IsValue z := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) X.toBordismB.carrier
  obtain ⟨κ, hκ, U, hcov, hdis, hUc⟩ := Canon.exists_connected_opens X.toBordismB.carrier
  have := Fintype.ofFinite κ
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  have hcl : ∀ i, IsClosed (U i : Set X.toBordismB.carrier) := fun i =>
    have := (hUc i).1
    (isCompact_iff_compactSpace.2 inferInstance).isClosed
  choose v T w hT hι hv using fun i => exists_isTripleValue_part hr X (U i) (hcl i)
    (isConnected_iff_connectedSpace.2 (hUc i).2)
  refine ⟨_, Nat.AtLeastTwo.prop, hr, Fintype.card κ, fun k => U (e k), fun k => v (e k),
    fun k => isConnected_iff_connectedSpace.2 (hUc _).2,
    fun k l hkl => Opens.coe_disjoint.1 (hdis (e.injective.ne hkl)), ?_,
    fun k => ⟨_, T (e k), w (e k), X.toBordismB.orientation.restrictOpens_preserves _, hT _,
      hι _, hv _⟩, rfl⟩
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨i, hi⟩ := hcov x
  exact mem_iUnion.2 ⟨e.symm i, show x ∈ U (e (e.symm i)) by rwa [e.apply_symm_apply]⟩

end CGP.DecoratedCobordism

end
