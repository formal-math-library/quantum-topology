/-
Surgery diagrams and multiplicative SO(3) values of the components of a closed oriented manifold.
-/
import Canon.Bridge.Proofs.Export.Invariant.SO3Invariant
import Canon.Bridge.Proofs.Manifold.ClopenParts
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Bridge.Proofs.Surgery.LickorishWallace
import Canon.Bridge.Proofs.TuraevViro.Values
import Canon.Lemmas.WRT.LinkValue

/-!
# The components of a closed oriented manifold and the multiplicative SO(3) value

Every connected component of a closed oriented 3-manifold, in any universe, has a surgery diagram,
and values of the components give the multiplicative value of the other development at the same
root of unity, which is unique there.

## Main results

* `Export.SO3Colours.exists_isSurgeryDiagram`
* `Export.SO3Colours.exists_components`
* `Export.SO3Colours.isMultiplicativeSO3RTInvariant_of_components`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Canon TopologicalSpace

universe u

namespace Export.SO3Colours

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A connected closed oriented 3-manifold, in any universe, has a surgery diagram. -/
theorem exists_isSurgeryDiagram [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (oM : Manifold.Orientation (𝓡 3) M) :
    ∃ (P : Diagram.PD) (o : P.Orientation) (f : P.Component → ℤ),
      WRT.IsSurgeryDiagram P o f M oM := by
  obtain ⟨T, Φ, hΦ⟩ := oM.exists_closedOrientedManifold_other finrank_euclideanSpace_fin
  have : ConnectedSpace T.carrier :=
    Φ.toHomeomorph.surjective.connectedSpace Φ.toHomeomorph.continuous
  obtain ⟨F, N, hF, hTN⟩ := Canon.lickorish_wallace_proved T
  obtain ⟨g, hg⟩ := hTN.symm
  have : ConnectedSpace N.carrier := g.symm.surjective.connectedSpace g.symm.continuous
  obtain ⟨Ψ, hΨ⟩ := Canon.exists_diffeomorph_of_homeomorph _ _ g hg
  have hL := ((hF.isSurgery_ofPeriodOne (Equiv.refl _)).of_diffeomorphic
    ⟨Ψ, (Manifold.Orientation.preserves_ofOther_iff N.orientation T.orientation Ψ).2 hΨ⟩
      ).of_diffeomorphic ⟨Φ.symm, hΦ.diffeomorph_symm⟩
  obtain ⟨P, o, f, hP⟩ := WRT.exists_isFramedDiagramOfSphere
    (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere
  exact ⟨P, o, f, _, _, hP, hL⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A compact manifold is the union of finitely many disjoint connected open closed sets. -/
theorem exists_components [CompactSpace M] :
    ∃ (k : ℕ) (U : Fin k → Opens M), (∀ i, IsConnected (U i : Set M)) ∧
      (∀ x, ∃! i, x ∈ U i) ∧ ∀ i, IsClosed (U i : Set M) := by
  classical
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents M)
  let V : ConnectedComponents M → Opens M := fun c =>
    ⟨ConnectedComponents.mk ⁻¹' {c},
      (isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe⟩
  refine ⟨k, fun i => V (e.symm i), fun i => ?_, fun x => ⟨e (ConnectedComponents.mk x),
    by simp [V], fun j hj => ?_⟩, fun i => ?_⟩
  · obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (e.symm i)
    show IsConnected (ConnectedComponents.mk ⁻¹' {e.symm i})
    rw [← hx, connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  · simp only [V] at hj
    have : ConnectedComponents.mk x = e.symm j := hj
    rw [this, Equiv.apply_symm_apply]
  · exact (isClosed_discrete {e.symm i}).preimage ConnectedComponents.continuous_coe

/-- Values of the components give the multiplicative value of the other development on every
orientation-preservingly homeomorphic manifold there. -/
theorem isMultiplicativeSO3RTInvariant_of_components {r : ℕ} {a : ℂˣ} (hr : Odd r) (h3 : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r)) {oM : Manifold.Orientation (𝓡 3) M} {k : ℕ}
    {U : Fin k → Opens M} {w : Fin k → ℂ} (hcover : ∀ x, ∃! i, x ∈ U i)
    (hval : ∀ i, ∀ T : ClosedOrientedManifold 3,
      AreOrientedHomeomorphic (oM.restrictOpens (U i)).toOther T.orientation →
        T.IsSO3RTInvariant r a (w i))
    {X : ClosedOrientedManifold 3} (hX : AreOrientedHomeomorphic oM.toOther X.orientation) :
    X.IsMultiplicativeSO3RTInvariant r a (∏ i, w i) := by
  obtain ⟨g, hg⟩ := hX
  let V : Fin k → Opens X.carrier := fun i =>
    ⟨g.symm ⁻¹' (U i : Set M), (U i).isOpen.preimage g.symm.continuous⟩
  have hdisj : Pairwise fun i j => Disjoint (V i : Set X.carrier) (V j) := fun i j hij =>
    Set.disjoint_left.2 fun x hi hj => hij ((hcover (g.symm x)).unique hi hj)
  have hclosed : ∀ i, IsClosed (V i : Set X.carrier) := fun i => by
    refine isOpen_compl_iff.1 ?_
    have : (V i : Set X.carrier)ᶜ = ⋃ j ∈ {j | j ≠ i}, (V j : Set X.carrier) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion₂, Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun hx => (hcover (g.symm x)).exists.imp fun j hj => ⟨fun e => hx (e ▸ hj), hj⟩,
        fun ⟨j, hji, hj⟩ hi => hji ((hcover (g.symm x)).unique hj hi)⟩
    rw [this]
    exact isOpen_biUnion fun j _ => (V j).isOpen
  refine ⟨⟨h3, hr, ha⟩, k, fun i => X.part (V i) (hclosed i), w,
    X.areOrientedHomeomorphic_foldr_part V hclosed hdisj
      (fun x => (hcover (g.symm x)).exists), fun i => hval i _ ?_, rfl⟩
  rw [Manifold.Orientation.toOther_restrictOpens]
  have hmem : ∀ x : U i, g x ∈ V i := fun x => by
    show g.symm (g x) ∈ U i
    rw [g.symm_apply_apply]
    exact x.2
  let gi : U i ≃ₜ V i :=
    { toFun := fun x => ⟨g x, hmem x⟩
      invFun := fun y => ⟨g.symm y, y.2⟩
      left_inv := fun x => Subtype.ext (g.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (g.apply_symm_apply y)
      continuous_toFun := (g.continuous.comp continuous_subtype_val).subtype_mk hmem
      continuous_invFun := (g.symm.continuous.comp continuous_subtype_val).subtype_mk fun y => y.2 }
  exact ⟨gi, hg.restrict (U i) (V i) gi fun _ => rfl⟩

end Export.SO3Colours

end
