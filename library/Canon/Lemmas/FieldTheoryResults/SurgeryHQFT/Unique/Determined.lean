/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingTheory
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.ClosedSplit
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Empty
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.FillingWitness

/-!
# The surgery HQFT is determined up to isomorphism

Two surgery HQFTs of one crossed category have corresponding spanning vectors: these are respected
by cobordisms and disjoint unions, and on closed fillings the surgery formula fixes their values,
component by component.

## Main results

* `FieldTheoryResults.HQFTUnique.unitIso_vector_of_isEmpty`: the empty filling has the value `1`.
* `FieldTheoryResults.HQFTUnique.exists_hom_bijective_of_isSurgeryHQFT`: the isomorphism.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.HQFTUnique

/-- An open and closed piece has its components among those of the space. -/
theorem injective_connectedComponentsMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {i : A → B} (hi : IsOpenEmbedding i) (hr : IsClosed (range i)) :
    Function.Injective hi.continuous.connectedComponentsMap := by
  intro a b hab
  induction a using Quotient.inductionOn' with | h a => ?_
  induction b using Quotient.inductionOn' with | h b => ?_
  change hi.continuous.connectedComponentsMap (ConnectedComponents.mk a) =
    hi.continuous.connectedComponentsMap (ConnectedComponents.mk b) at hab
  rw [Continuous.connectedComponentsMap_mk, Continuous.connectedComponentsMap_mk,
    ConnectedComponents.coe_eq_coe'] at hab
  change ConnectedComponents.mk a = ConnectedComponents.mk b
  rw [ConnectedComponents.coe_eq_coe']
  have hsub : connectedComponent (i b) ⊆ range i :=
    IsClopen.connectedComponent_subset ⟨hr, hi.isOpen_range⟩ (mem_range_self b)
  exact (isPreconnected_connectedComponent.preimage_of_isOpenMap hi.injective hi.isOpenMap
    hsub).subset_connectedComponent (mem_connectedComponent (x := i b)) hab

/-- A compact manifold has finitely many components. -/
theorem finite_connectedComponents (W : HQFT.Cobordism.{0} 2) :
    Finite (ConnectedComponents W.W) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) W.W
  have : DiscreteTopology (ConnectedComponents W.W) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  exact finite_of_compact_of_discrete

/-- An open and closed piece with a point outside it has fewer components. -/
theorem card_connectedComponents_piece_lt {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Finite (ConnectedComponents B)] {i : A → B} (hi : IsOpenEmbedding i) (hr : IsClosed (range i))
    {b : B} (hb : b ∉ range i) :
    Nat.card (ConnectedComponents A) < Nat.card (ConnectedComponents B) := by
  have hinj := injective_connectedComponentsMap hi hr
  have : Finite (ConnectedComponents A) := Finite.of_injective _ hinj
  have := Fintype.ofFinite (ConnectedComponents A)
  have := Fintype.ofFinite (ConnectedComponents B)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem _ hinj (b := ConnectedComponents.mk b) ?_
  rintro ⟨a, ha⟩
  induction a using Quotient.inductionOn' with | h a => ?_
  change hi.continuous.connectedComponentsMap (ConnectedComponents.mk a) = _ at ha
  rw [Continuous.connectedComponentsMap_mk, eq_comm, ConnectedComponents.coe_eq_coe'] at ha
  exact hb (IsClopen.connectedComponent_subset ⟨hr, hi.isOpen_range⟩ (mem_range_self a) ha)

section Empty

variable {Y : Type*} [TopologicalSpace Y] {y : Y} {n : ℕ}

/-- An X-manifold is its union with an empty one. -/
def unionEmptyRight (M N : XManifold.{0} Y y n) (hN : IsEmpty N.M) : M.DisjointUnion N M where
  i := id
  j m := hN.elim m
  isLocalDiffeomorph_i := (Diffeomorph.refl (𝓡 n) M.M ∞).isLocalDiffeomorph
  isLocalDiffeomorph_j m := hN.elim m
  injective_i := Function.injective_id
  injective_j m := hN.elim m
  isPreserving_i := M.orientation.isPreserving_id
  isPreserving_j m := hN.elim m
  isCompl_range := by
    rw [range_id, range_eq_empty]
    exact isCompl_top_bot
  basepoints := by
    rw [image_id, eq_empty_of_isEmpty N.basepoints, image_empty, union_empty]
  charMap_i _ := rfl
  charMap_j m := hN.elim m

/-- An X-cobordism is its union with an empty one. -/
def cobordismUnionEmptyRight (W V : XCobordism.{0} Y y n) (hV : IsEmpty V.W) :
    W.DisjointUnion V W where
  i := id
  j w := hV.elim w
  isLocalDiffeomorph_i := (Diffeomorph.refl (𝓡∂ (n + 1)) W.W ∞).isLocalDiffeomorph
  isLocalDiffeomorph_j w := hV.elim w
  injective_i := Function.injective_id
  injective_j w := hV.elim w
  isPreserving_i := W.orientation.isPreserving_id
  isPreserving_j w := hV.elim w
  isCompl_range := by
    rw [range_id, range_eq_empty]
    exact isCompl_top_bot
  charMap_i _ := rfl
  charMap_j w := hV.elim w
  base₀ := unionEmptyRight W.xBase₀ V.xBase₀ ⟨fun m => hV.elim (V.incl₀ m)⟩
  base₁ := unionEmptyRight W.xBase₁ V.xBase₁ ⟨fun m => hV.elim (V.incl₁ m)⟩
  incl₀_i _ := rfl
  incl₀_j m := hV.elim (V.incl₀ m)
  incl₁_i _ := rfl
  incl₁_j m := hV.elim (V.incl₁ m)

end Empty

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- An empty filling has the value `1` under vectors that span and respect disjoint unions. -/
theorem unitIso_vector_of_isEmpty (H : HQFT.{0} X x 2 k) (v : ∀ P : Filling S φ, H.space P.surface)
    (hspan : ∀ M : XManifold.{0} X x 2, Submodule.span k
      {y | ∃ (P : Filling S φ) (e : P.surface.XHomeomorph M), y = H.act e (v P)} = ⊤)
    (hunion : ∀ (P P' Q : Filling S φ) (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare)
      (D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface)
      (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j),
      (∀ m, D₁.i m = D₀.base₁.i m) → (∀ m, D₁.j m = D₀.base₁.j m) →
      IsCompl (range F.index) (range F'.index) → H.tensorIso D₁ (v Q) = v P ⊗ₜ v P')
    (P : Filling S φ) (h : IsEmpty P.surface.M) (hW : IsEmpty P.bare.W) :
    H.unitIso P.surface h (v P) = 1 := by
  have hc : IsEmpty (Fin P.graph.coupons) := ⟨fun c => hW.elim (P.graph.coupon c 0)⟩
  have key : ∀ Q : Filling S φ, H.unitIso P.surface h (v P) • v Q = v Q := by
    intro Q
    let D₁ := unionEmptyRight Q.surface P.surface h
    let F : Q.GraphImage Q id :=
      { index := id
        index_injective := Function.injective_id
        size_eq := fun _ => rfl
        perm_eq := fun _ => rfl
        coupon_eq := fun _ _ _ => rfl
        arc_eq := fun _ _ _ => rfl
        map_eq := fun _ _ _ => rfl
        arcTrack_eq := fun _ _ => rfl
        couponTrack_eq := fun _ _ => rfl
        colour_eq := fun _ => rfl
        hom_eq := fun _ => ⟨rfl, rfl, by simp⟩ }
    let F' : P.GraphImage Q (cobordismUnionEmptyRight Q.bare P.bare hW).j :=
      { index := fun c => hc.elim c
        index_injective := fun c => hc.elim c
        size_eq := fun c => hc.elim c
        perm_eq := fun a => (hc.false a.1).elim
        coupon_eq := fun c => hc.elim c
        arc_eq := fun a => (hc.false a.1).elim
        map_eq := fun w => hW.elim w
        arcTrack_eq := fun a => (hc.false a.1).elim
        couponTrack_eq := fun c => hc.elim c
        colour_eq := fun a => (hc.false a.1).elim
        hom_eq := fun c => hc.elim c }
    have hD := hunion Q P Q (cobordismUnionEmptyRight Q.bare P.bare hW) D₁ F F' (fun _ => rfl)
      (fun m => h.elim m) (by
        show IsCompl (range id) (range F'.index)
        rw [range_id, range_eq_empty]
        exact isCompl_top_bot)
    have hu := LinearMap.congr_fun (H.tensorIso_unit_right D₁ h
      (XManifold.XHomeomorph.refl Q.surface) fun _ => rfl) (v Q)
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hD,
      TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul] at hu
    rw [hu, ← act_symm_apply, act_eq_refl H _ fun _ => rfl]
  have hle : (⊤ : Submodule k (H.space P.surface)) ≤ LinearMap.eqLocus
      (H.unitIso P.surface h (v P) • LinearMap.id) LinearMap.id := by
    rw [← hspan P.surface, Submodule.span_le]
    rintro _ ⟨Q, e, rfl⟩
    show H.unitIso P.surface h (v P) • H.act e (v Q) = H.act e (v Q)
    rw [← map_smul, key]
  have h' : H.unitIso P.surface h (v P) • (H.unitIso P.surface h).symm 1 =
      (H.unitIso P.surface h).symm 1 := hle Submodule.mem_top
  simpa using congrArg (H.unitIso P.surface h) h'

variable [RightRigidCategory C] [PivotalCategoryB C] {D : k}

/-- **The surgery HQFT is determined up to isomorphism by its definition.** -/
theorem exists_hom_bijective_of_isSurgeryHQFT {H H' : HQFT.{0} X x 2 k}
    (hH : IsSurgeryHQFT S D φ H) (hH' : IsSurgeryHQFT S D φ H') :
    ∃ f : HQFT.Hom H H', ∀ M, Function.Bijective (f.app M) := by
  obtain ⟨-, hmod, -, -, v, hspan, hglue, hunion, hclosed⟩ := hH
  obtain ⟨-, -, -, -, v', hspan', hglue', hunion', hclosed'⟩ := hH'
  obtain ⟨N, R, hR⟩ := hmod.1.exists_representativeSet
  -- the values on closed fillings
  have hval : ∀ c (P : Filling S φ) (h : IsEmpty P.surface.M),
      Nat.card (ConnectedComponents P.bare.W) = c →
      H.unitIso P.surface h (v P) = H'.unitIso P.surface h (v' P) := by
    intro c
    induction c using Nat.strong_induction_on with | _ c ih => ?_
    intro P h hc
    rcases isEmpty_or_nonempty P.bare.W with hW | hW
    · rw [unitIso_vector_of_isEmpty H v hspan hunion P h hW,
        unitIso_vector_of_isEmpty H' v' hspan' hunion' P h hW]
    by_cases hconn : ConnectedSpace P.bare.W
    · obtain ⟨⟨Q⟩, hq⟩ := hclosed P h hconn
      obtain ⟨-, hq'⟩ := hclosed' P h hconn
      rw [hq Q N R fun a => hR.isRepresentativeSimples a,
        hq' Q N R fun a => hR.isRepresentativeSimples a]
    obtain ⟨p⟩ := hW
    have := finite_connectedComponents P.bare.toCobordism
    have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) P.bare.W
    have hne : connectedComponent p ≠ univ := fun he =>
      hconn { toPreconnectedSpace := ⟨he ▸ isPreconnected_connectedComponent⟩, toNonempty := ⟨p⟩ }
    obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem _).1 hne
    let V : TopologicalSpace.Opens P.bare.W := ⟨connectedComponent p, isOpen_connectedComponent⟩
    obtain ⟨P₁, P₂, D₀, D₁, F, F', h₁, h₂, hi, hj, hcompl, hrange⟩ :=
      exists_split P h V isClosed_connectedComponent
    have hopen : IsOpenEmbedding D₀.i := IsLocalHomeomorph.isOpenEmbedding_of_injective
      D₀.isLocalDiffeomorph_i.isLocalHomeomorph D₀.injective_i
    have hopen' : IsOpenEmbedding D₀.j := IsLocalHomeomorph.isOpenEmbedding_of_injective
      D₀.isLocalDiffeomorph_j.isLocalHomeomorph D₀.injective_j
    have hcl : IsClosed (range D₀.i) := (isCompact_range hopen.continuous).isClosed
    have hcl' : IsClosed (range D₀.j) := (isCompact_range hopen'.continuous).isClosed
    have hp : p ∉ range D₀.j := fun h' =>
      disjoint_left.1 D₀.isCompl_range.disjoint ((Set.ext_iff.1 hrange p).2 mem_connectedComponent)
        h'
    have e₁ := ih _ (hc ▸ card_connectedComponents_piece_lt hopen hcl
      fun h' => hq ((Set.ext_iff.1 hrange q).1 h')) P₁ h₁ rfl
    have e₂ := ih _ (hc ▸ card_connectedComponents_piece_lt hopen' hcl' hp) P₂ h₂ rfl
    have t := hunion P₁ P₂ P D₀ D₁ F F' hi hj hcompl
    have t' := hunion' P₁ P₂ P D₀ D₁ F F' hi hj hcompl
    calc H.unitIso P.surface h (v P)
        = H.unitIso P.surface h ((H.tensorIso D₁).symm (v P₁ ⊗ₜ v P₂)) := by
          rw [← t, LinearEquiv.symm_apply_apply]
      _ = H'.unitIso P.surface h ((H'.tensorIso D₁).symm (v' P₁ ⊗ₜ v' P₂)) := by
          rw [unitIso_tensorIso_symm H D₁ h₁ h₂ h, unitIso_tensorIso_symm H' D₁ h₁ h₂ h, e₁, e₂]
      _ = H'.unitIso P.surface h (v' P) := by rw [← t', LinearEquiv.symm_apply_apply]
  -- cobordisms
  have hτ : ∀ (W : XCobordism.{0} X x 2) (P : Filling S φ) (f : P.surface.XHomeomorph W.xBase₀),
      (H.τ W (H.act f (v P)), H'.τ W (H'.act f (v' P))) ∈
        vectorRelation Filling.surface v v' W.xBase₁ := by
    intro W P f
    obtain ⟨Q, g, e, F, he, hb, hmap⟩ := exists_filling_glued P W f
    refine Submodule.subset_span ⟨Q, e.symm, Prod.ext ?_ ?_⟩
    · exact (((congrArg (H.act e.symm) (hglue P W Q f g e F he hb hmap)).trans
        (act_symm_apply H e _)).trans ((H.act e).symm_apply_apply _)).symm
    · exact (((congrArg (H'.act e.symm) (hglue' P W Q f g e F he hb hmap)).trans
        (act_symm_apply H' e _)).trans ((H'.act e).symm_apply_apply _)).symm
  -- disjoint unions
  have htensor : ∀ {M N L : XManifold.{0} X x 2} (D : M.DisjointUnion N L) (P P' : Filling S φ)
      (e : P.surface.XHomeomorph M) (e' : P'.surface.XHomeomorph N),
      ((H.tensorIso D).symm (H.act e (v P) ⊗ₜ H.act e' (v P')),
        (H'.tensorIso D).symm (H'.act e (v' P) ⊗ₜ H'.act e' (v' P'))) ∈
        vectorRelation Filling.surface v v' L := by
    intro M N L D P P' e e'
    obtain ⟨Q, D₀, D₁, F, F', hi, hj, hcompl⟩ := exists_filling_sum P P'
    obtain ⟨g, hgi, hgj⟩ := exists_xHomeomorph_of_unions D₁ D e e'
    refine Submodule.subset_span ⟨Q, g, Prod.ext ?_ ?_⟩
    · refine (LinearEquiv.symm_apply_eq _).2 ?_
      refine Eq.trans ?_ (LinearMap.congr_fun (H.tensorIso_natural D₁ D e e' g hgi hgj) (v Q)).symm
      simp [hunion P P' Q D₀ D₁ F F' hi hj hcompl]
    · refine (LinearEquiv.symm_apply_eq _).2 ?_
      refine Eq.trans ?_
        (LinearMap.congr_fun (H'.tensorIso_natural D₁ D e e' g hgi hgj) (v' Q)).symm
      simp [hunion' P P' Q D₀ D₁ F F' hi hj hcompl]
  obtain ⟨f, hf, -⟩ := exists_hom_bijective_of_spanning Filling.surface v v' hspan hspan'
    hτ htensor fun M hM P e => by
      have h : IsEmpty P.surface.M := e.toDiffeomorph.toEquiv.isEmpty
      rw [unitIso_act H e h hM, unitIso_act H' e h hM]
      exact hval _ P h rfl
  exact ⟨f, hf⟩

end FieldTheoryResults.HQFTUnique

end
