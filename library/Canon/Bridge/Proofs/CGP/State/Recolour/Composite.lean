import Canon.Bridge.Proofs.CGP.State.Recolour.Cobordism
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedCollar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.MappingCylinderUnique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelIn
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelSum
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnionCongr

/-!
# Recolourings of composites and sums

Recolouring is compatible with the operations on decorated cobordisms: a composite goes to a
composite, a cobordism with relabelled ends to one with relabelled ends, a sum to the sum up to
the reading of the colours of a union of surfaces, and an identity cylinder to an identity
cylinder. An adapted collar stays adapted.

## Main definitions

* `Canon.DecoratedSurface.Relabelling.recolour`;
* `Canon.DecoratedSurface.Relabelling.recolourUnion`.

## Main results

* `Canon.DecoratedCobordism.IsComposite.recolour`;
* `Canon.DecoratedCobordism.recolour_relabel`, `Canon.DecoratedCobordism.recolour_relabelIn`;
* `Canon.DecoratedCobordism.isDiffeomorphic_recolour_disjointSum`;
* `Canon.DecoratedCobordism.isDiffeomorphic_recolour_identityCylinder`;
* `Canon.DecoratedCobordism.HasAdaptedCollar.recolour`,
  `Canon.DecoratedCobordism.HasAdaptedInCollar.recolour`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open UnrolledWeightModule (Recolouring)

variable {r : ℕ} [r.AtLeastTwo]

namespace EmbeddedRibbonGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) I M)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] (θ : Recolouring r)

omit [FiniteDimensional ℝ E] [TopologicalSpace N] [ChartedSpace H' N] in
/-- The coupons of a recoloured graph are those of the graph with the new labels. -/
lemma couponsAlong_recolourAlong (f : M → N) :
    (T.recolourAlong θ).couponsAlong f =
      (fun q ↦ (q.1.mapLabel θ.colour (θ.coupon q.1.box), q.2)) '' T.couponsAlong f := by
  rw [couponsAlong, couponsAlong, ← range_comp]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The strands of a recoloured graph are those of the graph with the new colours. -/
lemma strandsAlong_recolourAlong (f : M → N) (U : Set M) :
    (T.recolourAlong θ).strandsAlong J f U =
      (fun q ↦ (θ.colour q.1, q.2)) '' T.strandsAlong J f U := by
  ext q
  constructor
  · rintro ⟨e, t, ht, hU, rfl⟩
    exact ⟨_, ⟨e, t, ht, hU, rfl⟩, by rcases e with i | i <;> rfl⟩
  · rintro ⟨_, ⟨e, t, ht, hU, rfl⟩, rfl⟩
    exact ⟨e, t, ht, hU, by rcases e with i | i <;> rfl⟩

end EmbeddedRibbonGraph

namespace DecoratedSurface.Relabelling

variable {S T : DecoratedSurface r}

/-- A relabelling of surfaces relabels the recoloured surfaces. -/
def recolour (L : Relabelling S T) (θ : Recolouring r) :
    Relabelling (S.recolour θ) (T.recolour θ) where
  toDiffeomorph := L.toDiffeomorph
  preserves := L.preserves
  pointEquiv := L.pointEquiv
  range_basePoint := L.range_basePoint
  point_eq := L.point_eq
  sign_eq := L.sign_eq
  colour_eq p := congrArg θ.colour (L.colour_eq p)
  omega_eq := L.omega_eq
  lagrangian_eq := L.lagrangian_eq

set_option smartUnfolding false in
/-- The recoloured union of two surfaces as the union of the recoloured surfaces. -/
def recolourUnion (S T : DecoratedSurface r) (θ : Recolouring r) :
    Relabelling ((S.disjointUnion T).recolour θ)
      ((S.recolour θ).disjointUnion (T.recolour θ)) where
  toDiffeomorph := Diffeomorph.refl _ _ _
  preserves := isOrientationPreserving_id _
  pointEquiv := Equiv.refl _
  range_basePoint := image_id _
  point_eq p := by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    exact (DFunLike.congr_fun (mfderiv_id (I := 𝓡 2) (x := (S.sumPoint T p).proj)) _).symm
  sign_eq _ := rfl
  colour_eq p := by
    show Sum.elim (θ.colour ∘ S.colour) (θ.colour ∘ T.colour) (finSumFinEquiv.symm p) =
      θ.colour (Sum.elim S.colour T.colour (finSumFinEquiv.symm p))
    rcases finSumFinEquiv.symm p with i | i <;> rfl
  omega_eq g h hg := by
    refine (RelativeCohomologyOne.map_congr (g := ContinuousMap.id _)
      (ContinuousMap.ext fun y ↦ Subtype.ext (hg y)) h (mapsTo_id _) _).trans ?_
    exact RelativeCohomologyOne.map_id _
  lagrangian_eq := by
    refine Eq.trans (Submodule.comap_id _).symm (congrArg (Submodule.comap · _) ?_)
    refine LinearMap.ext fun u ↦ AddMonoidHom.ext fun a ↦ ?_
    exact congrArg u (singularHomologyMap_id a).symm

end DecoratedSurface.Relabelling

namespace DecoratedCobordism

open DecoratedSurface

variable {S T U : DecoratedSurface r} (θ : Recolouring r)

/-- A gluing goes to a gluing under recolouring. -/
theorem IsGluing.recolour {M₁ : DecoratedCobordism S T} {M₂ : DecoratedCobordism T U}
    {M : DecoratedCobordism S U} (h : IsGluing M₁ M₂ M) :
    IsGluing (M₁.recolour θ) (M₂.recolour θ) (M.recolour θ) := by
  obtain ⟨hw, j₁, j₂, h₁, h₂, hu, hi, hmid, hin, hout, himg, hcp, hst, hc⟩ := h
  refine ⟨hw, j₁, j₂, h₁, h₂, hu, hi, hmid, hin, hout, himg, ?_, ?_, hc⟩
  · show (M.graph.recolourAlong θ).couponsAlong id = (M₁.graph.recolourAlong θ).couponsAlong j₁ ∪
      (M₂.graph.recolourAlong θ).couponsAlong j₂
    simp only [EmbeddedRibbonGraph.couponsAlong_recolourAlong, hcp]
    exact image_union _ _ _
  · show (M.graph.recolourAlong θ).strandsAlong (collarModel 2) id univ =
      (M₁.graph.recolourAlong θ).strandsAlong (collarModel 2) j₁ univ ∪
        (M₂.graph.recolourAlong θ).strandsAlong (collarModel 2) j₂ univ
    simp only [EmbeddedRibbonGraph.strandsAlong_recolourAlong, hst, image_union]

/-- A composite goes to a composite under recolouring. -/
theorem IsComposite.recolour {M₁ : DecoratedCobordism S T} {M₂ : DecoratedCobordism T U}
    {M : DecoratedCobordism S U} (h : IsComposite M₁ M₂ M) :
    IsComposite (M₁.recolour θ) (M₂.recolour θ) (M.recolour θ) :=
  let ⟨N₁, N₂, N, h₁, h₂, hN, hg⟩ := h
  ⟨N₁.recolour θ, N₂.recolour θ, N.recolour θ, h₁.recolour θ, h₂.recolour θ, hN.recolour θ,
    hg.recolour θ⟩

/-- Recolouring commutes with relabelling the outgoing surface. -/
theorem recolour_relabel {T' : DecoratedSurface r} (M : DecoratedCobordism S T)
    (L : Relabelling T T') : (M.relabel L).recolour θ = (M.recolour θ).relabel (L.recolour θ) :=
  rfl

/-- Recolouring commutes with relabelling the incoming surface. -/
theorem recolour_relabelIn {S' : DecoratedSurface r} (M : DecoratedCobordism S T)
    (L : Relabelling S' S) :
    (M.relabelIn L).recolour θ = (M.recolour θ).relabelIn (L.recolour θ) :=
  rfl

/-- The class of a cobordism with both ends relabelled, pulled back, is the class pulled back. -/
private lemma map_omega_relabelled {S' T' : DecoratedSurface r} (M : DecoratedCobordism S T)
    (L : Relabelling T T') (L' : Relabelling S' S) {X : Type} [TopologicalSpace X] {s : Set X}
    (f : C(X, M.Complement))
    (h : MapsTo f s (Subtype.val ⁻¹' ((M.relabel L).relabelIn L').basePoints))
    (h' : MapsTo f s (Subtype.val ⁻¹' M.basePoints)) :
    RelativeCohomologyOne.map f h ((M.relabel L).relabelIn L').omega =
      RelativeCohomologyOne.map f h' M.omega :=
  (RelativeCohomologyOne.map_map _ _ _ _ _).trans ((RelativeCohomologyOne.map_map _ _ _ _ _).trans
    (RelativeCohomologyOne.map_congr (ContinuousMap.ext fun _ ↦ rfl) _ _ _))

/-- The recoloured sum is the sum of the recoloured cobordisms, up to the readings of the colours
of the two unions of surfaces. -/
theorem isDiffeomorphic_recolour_disjointSum {S' T' : DecoratedSurface r}
    (M : DecoratedCobordism S T) (N : DecoratedCobordism S' T') :
    ((((M.disjointSum N).recolour θ).relabel (Relabelling.recolourUnion T T' θ)).relabelIn
      (Relabelling.recolourUnion S S' θ).symm).IsDiffeomorphic
        ((M.recolour θ).disjointSum (N.recolour θ)) := by
  obtain ⟨hw, φ, hφ, hin, hout, himg, hcp, hst, ⟨j, hj, hjv, hjω⟩, k, hk, hkv, hkω⟩ :=
    M.isDisjointUnion_disjointSum N
  refine IsDisjointUnion.isDiffeomorphic_disjointSum
    ⟨hw, φ, hφ, hin, hout, himg, ?_, ?_, ⟨j, fun p hp ↦ ?_, hjv, ?_⟩, k, fun p hp ↦ ?_, hkv, ?_⟩
  · show ((M.disjointSum N).graph.recolourAlong θ).couponsAlong φ =
      (M.graph.recolourAlong θ).couponsAlong (Sum.inl : M.Carrier → M.Carrier ⊕ N.Carrier) ∪
        (N.graph.recolourAlong θ).couponsAlong (Sum.inr : N.Carrier → M.Carrier ⊕ N.Carrier)
    simp only [EmbeddedRibbonGraph.couponsAlong_recolourAlong, hcp]
    exact image_union _ _ _
  · show ((M.disjointSum N).graph.recolourAlong θ).strandsAlong (collarModel 2) φ univ =
      (M.graph.recolourAlong θ).strandsAlong (collarModel 2)
          (Sum.inl : M.Carrier → M.Carrier ⊕ N.Carrier) univ ∪
        (N.graph.recolourAlong θ).strandsAlong (collarModel 2)
          (Sum.inr : N.Carrier → M.Carrier ⊕ N.Carrier) univ
    simp only [EmbeddedRibbonGraph.strandsAlong_recolourAlong, hst]
    exact image_union _ _ _
  · refine (precomp_basePoints _ _).superset ((postcomp_basePoints _ _).superset ?_)
    exact hj hp
  · exact (map_omega_relabelled ((M.disjointSum N).recolour θ)
      (Relabelling.recolourUnion T T' θ) (Relabelling.recolourUnion S S' θ).symm j _ hj).trans
        hjω
  · refine (precomp_basePoints _ _).superset ((postcomp_basePoints _ _).superset ?_)
    exact hk hp
  · exact (map_omega_relabelled ((M.disjointSum N).recolour θ)
      (Relabelling.recolourUnion T T' θ) (Relabelling.recolourUnion S S' θ).symm k _ hk).trans
        hkω

/-- A recoloured identity cylinder is the identity cylinder of the recoloured surface. -/
theorem isDiffeomorphic_recolour_identityCylinder :
    (S.identityCylinder.recolour θ).IsDiffeomorphic (S.recolour θ).identityCylinder :=
  IsMappingCylinder.isDiffeomorphic
    ⟨(S.recolour θ).carriesDecorations_refl, S.isIdentity_identityCylinder.2⟩
    (S.recolour θ).isIdentity_identityCylinder

variable {M : DecoratedCobordism S T}

/-- An adapted collar is adapted after recolouring. -/
theorem HasAdaptedCollar.recolour (hM : M.HasAdaptedCollar) :
    (M.recolour θ).HasAdaptedCollar where
  isOpenEmbedding := hM.isOpenEmbedding
  isLocalDiffeomorph := hM.isLocalDiffeomorph
  isOrientationReversing := hM.isOrientationReversing
  face := hM.face
  range_subset := hM.range_subset
  line_mem := hM.line_mem
  coupon_notMem := hM.coupon_notMem
  loop_notMem := hM.loop_notMem
  strand e t ht hr := by
    obtain ⟨j, z, w, hline, hcol, hvel, hw⟩ := hM.strand e t ht hr
    refine ⟨j, z, w, hline, ?_, hvel, hw⟩
    rcases e with i | i <;> exact congrArg θ.colour hcol
  framing := hM.framing

/-- An adapted incoming collar is adapted after recolouring. -/
theorem HasAdaptedInCollar.recolour (hM : M.HasAdaptedInCollar) :
    (M.recolour θ).HasAdaptedInCollar where
  isOpenEmbedding := hM.isOpenEmbedding
  isLocalDiffeomorph := hM.isLocalDiffeomorph
  isOrientationReversing := hM.isOrientationReversing
  face := hM.face
  range_subset := hM.range_subset
  line_mem := hM.line_mem
  coupon_notMem := hM.coupon_notMem
  loop_notMem := hM.loop_notMem
  strand e t ht hr := by
    obtain ⟨j, z, w, hline, hcol, hvel, hw⟩ := hM.strand e t ht hr
    refine ⟨j, z, w, hline, ?_, hvel, hw⟩
    rcases e with i | i <;> exact congrArg θ.colour hcol
  framing := hM.framing

end DecoratedCobordism

end Canon

end
