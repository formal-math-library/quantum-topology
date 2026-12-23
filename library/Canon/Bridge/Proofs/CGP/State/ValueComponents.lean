/-
The pieces of the closed image of a decorated cobordism read the parts of the cobordism.
-/
import Canon.Bridge.Proofs.CGP.State.ValueClosed
import Canon.Bridge.Proofs.CGP.State.ValueReading
import Canon.Bridge.Proofs.CGP.State.ValueRestrictCover
import Canon.CGP.ZInvariant
import Canon.Lemmas.CGP.TripleDiffeomorphism
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Components

/-!
# Components of closed images

A closed decorated cobordism of the other part of the library is the image of a decorated cobordism between
surfaces without points when it has its manifold, orientation, weight and graph, and minus its
class.  Then each component of the one is a component of the other, and the triple of the
component in the other part of the library reads the component of this library.

## Main definitions

* `CGP.DecoratedCobordism.IsClosedImage`: the relation.

## Main results

* `CGP.DecoratedCobordism.IsClosedImage.exists_index`: components go onto components.
* `CGP.DecoratedCobordism.IsClosedImage.exists_reading`: the reading of a component.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2 BordismB RibbonGraphB

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {E E' : DecoratedSurface r}
  [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]

namespace DecoratedCobordism

/-- `C` is the **closed image** of `X` under `J`. -/
structure IsClosedImage (X : DecoratedCobordism E E')
    (C : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r)
      (Canon.DecoratedSurface.empty r))
    (J : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ C.Carrier) : Prop where
  preserves : X.toBordismB.orientation.Preserves
    (Manifold.Orientation.ofOther C.bordism.orientation) J
  weight : C.weight = X.weight
  graph : ∀ [Nonempty X.toBordismB.carrier], ∃ (R : X.graph.diagram.Realisation)
      (h : IsEmbeddingOn (Canon.collarModel 2) (J ∘ X.graph.totalChart) X.graph.nhd),
    Canon.EmbeddedRibbonGraph.IsCarriedBy id C.graph
      (R.embedded (weightLabelling X.graph.diagram.colouring) h
        X.graph.support_diagram_subset_nhd X.graph.not_isFree).1
  omega : ∀ (γ : C(Circle, ↥C.graph.imageᶜ)) (γ' : C(Circle, ↥(X.graph.support)ᶜ)),
    (∀ z, (γ z : C.Carrier) = J (γ' z)) →
      Canon.RelativeCohomologyOne.toHomologyHom C.omega (Canon.loopHomologyClass γ) =
        -relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
          (FundamentalGroup.circleLoop γ') X.cohomologyClass

namespace IsClosedImage

variable {X : DecoratedCobordism E E'}
  {C : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) (Canon.DecoratedSurface.empty r)}
  {J : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ C.Carrier}
  {n : ℕ} {Y : Fin n → Canon.ColouredTriple r} {ι : ∀ i, (Y i).manifold.carrier → C.Carrier}

omit [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] in
/-- A clopen connected part goes onto a component. -/
theorem exists_index (hd : C.IsComponentDecomposition Y ι)
    (U : Opens X.toBordismB.carrier) (hU : IsClosed (U : Set X.toBordismB.carrier))
    (hUc : IsConnected (U : Set X.toBordismB.carrier)) :
    ∃ k, range (ι k) = J '' U := by
  obtain ⟨x, hx⟩ := hUc.nonempty
  obtain ⟨k, y, hy⟩ := hd.exists_apply_eq (J x)
  have hUx : connectedComponent x = U :=
    Subset.antisymm (IsClopen.connectedComponent_subset ⟨hU, U.isOpen⟩ hx)
      (hUc.isPreconnected.subset_connectedComponent hx)
  refine ⟨k, ?_⟩
  rw [hd.range_eq k y, hy, ← hUx]
  refine Subset.antisymm (fun z hz => ?_)
    (J.continuous.image_connectedComponent_subset x)
  exact ⟨J.symm z, J.symm_apply_apply x ▸
    J.symm.continuous.image_connectedComponent_subset (J x) (mem_image_of_mem _ hz),
    J.apply_symm_apply z⟩

variable (h : X.IsClosedImage C J) (hd : C.IsComponentDecomposition Y ι)
  (U : Opens X.toBordismB.carrier) {k : Fin n} (hk : range (ι k) = J '' U)

include h hd hk in
/-- A component is diffeomorphic to its part, over the comparison. -/
theorem exists_diffeomorph :
    ∃ g : (Y k).manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ U,
      (∀ y, J (g y).1 = ι k y) ∧
      (Manifold.Orientation.ofOther (Y k).manifold.orientation).Preserves
        (X.toBordismB.orientation.restrictOpens U) g := by
  have hmem : ∀ y, J.symm (ι k y) ∈ U := fun y => by
    obtain ⟨x, hx, he⟩ := hk.subset (mem_range_self y)
    rw [← he, J.symm_apply_apply]
    exact hx
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ fun y => J.symm (ι k y) := fun y =>
    (hd.isLocalDiffeomorph k y).comp _ _ (J.symm.isLocalDiffeomorph _)
  have hg := Manifold.isLocalDiffeomorph_codRestrict_opens hl U hmem
  have hb : Bijective fun y => (⟨J.symm (ι k y), hmem y⟩ : U) := by
    refine ⟨fun a b e => hd.injective k (J.symm.injective (congrArg Subtype.val e)), fun x => ?_⟩
    obtain ⟨y, hy⟩ := hk.superset (mem_image_of_mem J x.2)
    exact ⟨y, Subtype.ext ((congrArg J.symm hy).trans (J.symm_apply_apply _))⟩
  refine ⟨IsLocalDiffeomorph.diffeomorphOfBijective hg hb, fun y => J.apply_symm_apply _,
    fun y => ?_⟩
  have hι : (Manifold.Orientation.ofOther (Y k).manifold.orientation).Preserves
      (Manifold.Orientation.ofOther C.bordism.orientation) (ι k) :=
    (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 (hd.isOrientationPreserving k)
  have hdι : MDifferentiableAt (𝓡 3) (Canon.collarModel 2) (ι k) y :=
    (hd.isLocalDiffeomorph k y).mdifferentiableAt (by simp)
  obtain ⟨A, hA, hAo⟩ := (h.preserves.diffeomorph_symm (ι k y)).comp (hι y)
    (J.symm.mdifferentiable (by simp) _) hdι
  refine ⟨A, fun v => (hA v).trans ?_, hAo⟩
  have e := mfderiv_comp y
    ((contMDiff_subtype_val (n := 1) (I := 𝓡∂ (2 + 1)) (U := U)).mdifferentiableAt one_ne_zero)
    ((hg y).mdifferentiableAt (by simp))
  rw [Manifold.mfderiv_opens_subtype_val] at e
  exact DFunLike.congr_fun e v

include h hd hk in
/-- **The triple of a component reads the component**, up to the diffeomorphism. -/
theorem exists_reading (hU : IsClosed (U : Set X.toBordismB.carrier))
    (g : (Y k).manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ (2 + 1)⟯ U)
    (hg : ∀ y, J (g y).1 = ι k y)
    (hgo : (Manifold.Orientation.ofOther (Y k).manifold.orientation).Preserves
      (X.toBordismB.orientation.restrictOpens U) g)
    {T : InManifold (WeightModuleB r) (X.toBordismB.orientation.restrictOpens U)}
    (hT : (ManifoldFigure.map Subtype.val T.figure).IsSame (X.graph.figure.part U))
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {j : C(↥(T.support)ᶜ, ↥(X.graph.support)ᶜ)}
    (hj : ∀ y, (j y : X.toBordismB.carrier) = ((y : U) : X.toBordismB.carrier))
    (hw : singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 j
      (relativeCohomology.forget ℤ ↥(X.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        X.graph.basePoints 1 X.cohomologyClass) = -w) :
    ∃ (T₀ : InManifold (WeightModuleB r)
        (Manifold.Orientation.ofOther (Y k).manifold.orientation))
      (w₀ : singularCohomologyB ℤ ↥(T₀.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      IsTripleReading (Y k) T₀ w₀ ∧ IsTripleDiffeomorphism g.symm T w T₀ w₀ := by
  have := hd.connectedSpace k
  have : Nonempty U := ⟨g (Classical.arbitrary _)⟩
  have : Nonempty X.toBordismB.carrier := ⟨(Classical.arbitrary U).1⟩
  obtain rfl := X.graph.eq_partDrawing_graph U hU T hT
  let P := X.graph.partDrawing U hU
  have hgs := hgo.diffeomorph_symm
  have hs : (P.graph.mapDiffeomorph g.symm hgs).support = g.symm '' P.graph.support :=
    InManifold.mapDiffeomorph_support _ _ _
  have hm : MapsTo g.symm (P.graph.support)ᶜ (P.graph.mapDiffeomorph g.symm hgs).supportᶜ := by
    intro x hx hx'
    rw [hs] at hx'
    obtain ⟨y, hy, he⟩ := hx'
    exact hx (g.symm.injective he ▸ hy)
  have hm' : MapsTo g (P.graph.mapDiffeomorph g.symm hgs).supportᶜ (P.graph.support)ᶜ :=
    fun y hy hy' => hy (hs ▸ ⟨_, hy', g.symm_apply_apply y⟩)
  let F : C(↥(P.graph.mapDiffeomorph g.symm hgs).supportᶜ, ↥(P.graph.support)ᶜ) :=
    ⟨hm'.restrict g _ _, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let w₀ := singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 F w
  refine ⟨P.graph.mapDiffeomorph g.symm hgs, w₀, ?_,
    hgs, InManifold.carries_mapDiffeomorph _ _ _, hm, ?_⟩
  swap
  · refine Eq.trans (DFunLike.congr_fun (singularCohomologyB.map_comp ℤ _ 1 F _).symm w) ?_
    rw [show F.comp _ = ContinuousMap.id _ from ContinuousMap.ext fun x =>
        Subtype.ext (by exact g.apply_symm_apply x.1), singularCohomologyB.map_id,
      LinearMap.id_apply]
  obtain ⟨R, hψ, hR⟩ := h.graph
  let D := X.graph.diagram
  have hK := X.graph.separates_preimage U hU
  -- the drawing in the piece, and its image in the cobordism
  let Q := P.mapDiffeomorph g.symm hgs
  let R' : Q.diagram.Realisation := R.restrict hK X.graph.not_isFree
  have hιQ : ∀ p ∈ Q.nhd, ι k (Q.chart p) = J (X.graph.totalChart p) := fun p hp => by
    show ι k (g.symm (X.graph.partChart U p)) = _
    rw [← hg, g.apply_symm_apply, X.graph.coe_partChart U hp.2]
  have hψ' : IsEmbeddingOn (Canon.collarModel 2) (J ∘ X.graph.totalChart) Q.nhd :=
    ⟨Q.isOpen_nhd, hψ.smooth.mono inter_subset_left, hψ.injOn.mono inter_subset_left,
      fun p hp => hψ.immersed p hp.1⟩
  set P' := (R'.embedded (weightLabelling Q.diagram.colouring) hψ' Q.support_subset_nhd
    Q.diagram.not_isFree_empty).1
  set Y' := (R'.embedded (weightLabelling Q.diagram.colouring) Q.isEmbeddingOn Q.support_subset_nhd
    Q.diagram.not_isFree_empty).1
  have hclop := hd.isClopen_range k
  have hUK : ∀ p ∈ D.support, (J ∘ X.graph.totalChart) p ∈ range (ι k) ↔
      p ∈ X.graph.totalChart ⁻¹' U := fun p _ => by
    rw [hk]
    exact ⟨fun ⟨y, hy, he⟩ => mem_preimage.2 (J.injective he ▸ hy),
      fun hp => ⟨_, hp, rfl⟩⟩
  -- the part of the graph of the cobordism, in the two forms
  obtain ⟨P₀, hs₀, hc₀, hcar⟩ := hd.exists_part k
  have hPP : Canon.EmbeddedRibbonGraph.IsCarriedBy id P₀.1 P' :=
    hR.restrict_clopen_of_contMDiffOn C.numEnds_eq_zero rfl isOpen_univ (subset_univ _)
      contMDiffOn_id (fun x _ => by
        rw [Canon.differential, mfderiv_id]
        exact fun a b e => e) hclop hclop (fun x _ => Iff.rfl) hs₀ hc₀
      (R.strandsAlong_restrict hK X.graph.not_isFree hψ X.graph.support_diagram_subset_nhd hψ'
        Q.support_subset_nhd hUK hclop :)
      (R.couponsAlong_restrict hK X.graph.not_isFree hψ X.graph.support_diagram_subset_nhd hψ'
        Q.support_subset_nhd hUK :)
  have hYP : Canon.EmbeddedRibbonGraph.IsCarriedBy (ι k) (Y k).graph P' :=
    hcar.trans (g := id) (hd.isLocalDiffeomorph k).contMDiff contMDiff_id
      (fun y => by
        rw [Canon.differential, mfderiv_id]
        exact fun a b e => e) hPP
  have hcomp : ∀ p ∈ Q.nhd, (ι k ∘ Q.chart) =ᶠ[𝓝 p] (J ∘ X.graph.totalChart) := fun p hp =>
    Filter.eventuallyEq_of_mem (Q.isOpen_nhd.mem_nhds hp) hιQ
  have hQP : Canon.EmbeddedRibbonGraph.IsCarriedBy (ι k) Y' P' := by
    have hb : ∀ i t, Q.diagram.strand i (dirParam (Q.diagram.graph.dir i) t) ∈ Q.nhd →
        tangentMap (𝓡 3) (Canon.collarModel 2) (ι k) (R'.band (𝓡 3) Q.chart i t) =
          R'.band (Canon.collarModel 2) (J ∘ X.graph.totalChart) i t := fun i t hq => by
      refine (tangentMap_comp_at _ ((hd.isLocalDiffeomorph k _).mdifferentiableAt (by simp))
        ((Q.contMDiffOn_chart.contMDiffAt (Q.isOpen_nhd.mem_nhds hq)).mdifferentiableAt
          (by simp))).symm.trans ?_
      refine Bundle.TotalSpace.ext (hιQ _ hq) (heq_of_eq ?_)
      exact DFunLike.congr_fun (hcomp _ hq).mfderiv_eq _
    refine .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)
      (fun i t => hb _ _ (Q.support_subset_nhd (Q.diagram.strand_mem_support_or _
        (Or.inl (Diagram.Realisation.loopIndex Q.diagram i).2))))
      (fun i t ht => hb _ _ (Q.support_subset_nhd (Q.diagram.strand_mem_support_or _
        (Or.inr (dirParam_mem_Icc ht))))) fun c p hp => ?_
    have hp' : p ∈ unitSquare := ⟨⟨hp.1.1, hp.2.1⟩, hp.1.2, hp.2.2⟩
    show ι k (R'.coupon Q.isEmbeddingOn Q.support_subset_nhd c p) =
      R'.coupon hψ' Q.support_subset_nhd c p
    rw [R'.coupon_eq _ _ c hp', R'.coupon_eq _ _ c hp']
    exact hιQ _ (Q.support_subset_nhd (Or.inr (mem_iUnion.2 ⟨c, _,
      (bijOn_shear (R'.isSquareShear.contDiff c) (R'.isSquareShear.side c)
        (R'.isSquareShear.pos c)).mapsTo hp', rfl⟩)))
  refine ⟨Q, R', InManifold.Drawing.mapDiffeomorph_graph _ _ _,
    Canon.EmbeddedRibbonGraph.isCarriedBy_id_of_injOn isOpen_univ (hd.injective k).injOn
      (fun x _ => hd.isLocalDiffeomorph k x) (subset_univ _) (subset_univ _) hYP hQP,
    fun γ γ' hγ => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, hclass⟩ := id hd
  obtain ⟨i, hi, hω⟩ := hclass k
  rw [hω, Canon.singularHomologyMap_loopHomologyClass,
    h.omega (i.comp γ) ((j.comp F).comp γ') fun z => (hi (γ z)).trans ?_]
  · show _ = singularCohomologyB.evalLoop ℤ _ _
      (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 F w)
    rw [show w = -singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 j
      (relativeCohomology.forget ℤ ↥(X.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        X.graph.basePoints 1 X.cohomologyClass) from by rw [hw, neg_neg],
      map_neg, map_neg, singularCohomologyB.evalLoop_map, singularCohomologyB.evalLoop_map,
      singularCohomologyB.evalLoop_forget]
    rfl
  · show _ = J (j (F (γ' z))).1
    rw [hj, ← hg]
    exact congrArg (fun y => J (g y).1) (hγ z).symm

end IsClosedImage

end DecoratedCobordism

end CGP

end
