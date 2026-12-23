/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Cylinder.IsotopyDiffeo
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Bridge.Gluing
import Canon.DefectTQFT.HQFT.Surgery.Proofs.RTTheory.Plain
import Canon.DefectTQFT.HQFT.Surgery.Proofs.RTTheory.Surfaces
import Canon.Lemmas.HQFT.StateSum.Cylinder.Compare

/-!
# The maps of a graph functor on weighted X-cobordisms

Forgetting the map, a weighted X-cobordism is a decorated cobordism without ribbons.  Its map is
natural, turns gluings with the corrected weight into composites and disjoint unions into tensor
products, and is the identity on cylinders; hence isotopic isomorphisms act alike.

## Main definitions

* `ShortProofs.SurgeryHQFT.rtCobordism`, `rtMap`: the cobordism and its map.

## Main results

* `ShortProofs.SurgeryHQFT.rtMap_natural`, `rtMap_gluing`, `rtMap_union`, `rtMap_cylinder`,
  `operator_rtIso_isotopic`.
-/

open CategoryTheory MonoidalCategory DGGPR BordismB HQFT DefectTQFT AlgebraicTopology
open DefectTQFT.SurgeryHQFT DefectTQFT.MappingCylinder InstantonFloer
open scoped ContDiff

universe w v u v'

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

/-- A weighted X-cobordism as a decorated cobordism without ribbons. -/
def rtCobordism (W : WeightedXCobordism X x) :
    DecoratedCobordism (rtSurface (C := C) W.base₀) (rtSurface W.base₁) :=
  DecoratedCobordism.plain rfl rfl (cobordismBordism W.toXCobordism) W.weight

section

open scoped Manifold

/-- A gluing of bordisms with the corrected weight glues the cobordisms without ribbons. -/
theorem isGluing_plain {S T U : DecoratedSurface C} (hS : S.marks = ∅) (hT : T.marks = ∅)
    (hT' : T.marks = ∅) (hU : U.marks = ∅) (hS' : S.marks = ∅) (hU' : U.marks = ∅)
    {V₁ : BordismB S.surface T.surface} {V₂ : BordismB T.surface U.surface}
    {V : BordismB S.surface U.surface} {n₁ n₂ n : ℤ} {j₁ : V₁.carrier → V.carrier}
    {j₂ : V₂.carrier → V.carrier} (hg : BordismB.IsGluing V₁ V₂ V j₁ j₂)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1)}
    (hβ : T.surface.IsCupPairing (p := 1) (q := 1) ℝ β)
    (hn : n = n₁ + n₂ - β.maslovIndexB (V₁.pushLagrangian S.lagrangian) T.lagrangian
      (V₂.pullLagrangian U.lagrangian)) :
    (DecoratedCobordism.plain hS hT V₁ n₁).IsGluing (DecoratedCobordism.plain hT' hU V₂ n₂)
      (DecoratedCobordism.plain hS' hU' V n) := by
  refine ⟨j₁, j₂, hg, ?_, ?_, ?_, β, hβ, hn⟩
  · exact (CobordismGraph.support_withoutRibbons hS' hU' V).trans ((congrArg₂ (· ∪ ·)
      ((congrArg (j₁ '' ·) (CobordismGraph.support_withoutRibbons hS hT V₁)).trans
        (Set.image_empty _))
      ((congrArg (j₂ '' ·) (CobordismGraph.support_withoutRibbons hT' hU V₂)).trans
        (Set.image_empty _))).trans (Set.empty_union _)).symm
  · show {z ∈ (CobordismGraph.withoutRibbons hS' hU' V).figure.1 | _} =
      (BordismFigure.map j₁ (CobordismGraph.withoutRibbons hS hT V₁).figure).1 ∪
        (BordismFigure.map j₂ (CobordismGraph.withoutRibbons hT' hU V₂).figure).1
    rw [CobordismGraph.figure_withoutRibbons, CobordismGraph.figure_withoutRibbons,
      CobordismGraph.figure_withoutRibbons]
    simp [BordismFigure.map]
  · show (CobordismGraph.withoutRibbons hS' hU' V).figure.2 =
      (BordismFigure.map j₁ (CobordismGraph.withoutRibbons hS hT V₁).figure).2 ∪
        (BordismFigure.map j₂ (CobordismGraph.withoutRibbons hT' hU V₂).figure).2
    rw [CobordismGraph.figure_withoutRibbons, CobordismGraph.figure_withoutRibbons,
      CobordismGraph.figure_withoutRibbons]
    simp [BordismFigure.map]

/-- Restricting in two steps is restricting along the composite. -/
theorem map_map_map_of_comp {S T U : Type} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace U] {f : C(T, U)} {i : C(S, T)} {j : C(S, U)} (h : ∀ p, f (i p) = j p)
    (V : Submodule ℝ (singularCohomologyB ℝ U ℝ 1)) :
    (V.map (singularCohomologyB.map ℝ ℝ 1 f)).map (singularCohomologyB.map ℝ ℝ 1 i) =
      V.map (singularCohomologyB.map ℝ ℝ 1 j) := by
  obtain rfl : f.comp i = j := ContinuousMap.ext h
  rw [← Submodule.map_comp, ← singularCohomologyB.map_comp]

/-- The composite of the underlying cobordisms of a gluing. -/
theorem isGluing_rtCobordism {W₀ W₁ W : WeightedXCobordism X x} (f : W₀.base₁.Iso W₁.base₀)
    (g : XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f.toXHomeomorph)
    (h : WeightedXCobordism.IsGluing W₀ W₁ W f g) :
    (rtCobordism (C := C) W₀).IsGluing
      (DecoratedCobordism.plain (S := rtSurface W₀.base₁) (S' := rtSurface W₁.base₁) rfl rfl
        (attachedBordism f.toXHomeomorph) W₁.weight)
      (DecoratedCobordism.plain (S := rtSurface W₀.base₀) (S' := rtSurface W₁.base₁) rfl rfl
        (gluedBordism g) W.weight) := by
  obtain ⟨j₀, j₁, hg, -⟩ :=
    exists_bordismGluing g (K := ∅) isClosed_empty (Set.empty_disjoint _)
  obtain ⟨-, -, β, hβ, hw⟩ := h
  refine isGluing_plain rfl rfl rfl rfl rfl rfl (S := rtSurface (C := C) W₀.base₀)
    (T := rtSurface W₀.base₁) (U := rtSurface W₁.base₁) hg hβ ?_
  refine hw.trans ?_
  have hin : (attachedBordism f.toXHomeomorph).inEnd =
      (⟨W₁.toXCobordism.incl₀, W₁.toXCobordism.isClosedEmbedding₀.continuous⟩ :
        C(W₁.toXCobordism.xBase₀.M, W₁.toXCobordism.W)).comp
        ⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩ :=
    ContinuousMap.ext fun y => cobordismBordism_inCollar W₁.toXCobordism _
  have hout : (attachedBordism f.toXHomeomorph).outEnd =
      (⟨W₁.toXCobordism.incl₁, W₁.toXCobordism.isClosedEmbedding₁.continuous⟩ :
        C(W₁.toXCobordism.xBase₁.M, W₁.toXCobordism.W)) :=
    ContinuousMap.ext fun y => cobordismBordism_outCollar W₁.toXCobordism _
  have hin₀ : (cobordismBordism W₀.toXCobordism).inEnd =
      (⟨W₀.toXCobordism.incl₀, W₀.toXCobordism.isClosedEmbedding₀.continuous⟩ :
        C(W₀.toXCobordism.xBase₀.M, W₀.toXCobordism.W)) :=
    ContinuousMap.ext fun y => cobordismBordism_inCollar W₀.toXCobordism _
  have hout₀ : (cobordismBordism W₀.toXCobordism).outEnd =
      (⟨W₀.toXCobordism.incl₁, W₀.toXCobordism.isClosedEmbedding₁.continuous⟩ :
        C(W₀.toXCobordism.xBase₁.M, W₀.toXCobordism.W)) :=
    ContinuousMap.ext fun y => cobordismBordism_outCollar W₀.toXCobordism _
  show _ = W₀.weight + W₁.weight - β.maslovIndexB
    ((W₀.lagrangian₀.comap (singularCohomologyB.map ℝ ℝ 1
      (cobordismBordism W₀.toXCobordism).inEnd)).map (singularCohomologyB.map ℝ ℝ 1
      (cobordismBordism W₀.toXCobordism).outEnd)) W₀.lagrangian₁
    ((W₁.lagrangian₁.comap (singularCohomologyB.map ℝ ℝ 1
      (attachedBordism f.toXHomeomorph).outEnd)).map (singularCohomologyB.map ℝ ℝ 1
      (attachedBordism f.toXHomeomorph).inEnd))
  rw [hin, hout, hin₀, hout₀]
  exact congrArg (fun P => W₀.weight + W₁.weight -
    β.maslovIndexB W₀.pushLagrangian W₀.lagrangian₁ P) (map_map_map_of_comp (fun _ => rfl) _)

/-- Isotopic isomorphisms differ by a diffeomorphism of the cylinder fixing its bottom. -/
theorem exists_cylinderDiffeo_isotopic {M N : ExtendedXSurface X x} (f g : M.Iso N)
    (h : f.toXHomeomorph.Isotopic g.toXHomeomorph) :
    ∃ Φ : OrientedCylinder.Space 2 M.toXManifold.M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯
        OrientedCylinder.Space 2 M.toXManifold.M,
      (cobordismBordism M.toXManifold.cylinderCobordism).orientation.Preserves
        (cobordismBordism M.toXManifold.cylinderCobordism).orientation Φ ∧
      (∀ m, Φ (M.toXManifold.slice ⊥ m) = M.toXManifold.slice ⊥ m) ∧
      ∀ m, Φ (M.toXManifold.slice ⊤ m) = M.toXManifold.slice ⊤
        (f.toXHomeomorph.toDiffeomorph.symm (g.toXHomeomorph.toDiffeomorph m)) := by
  obtain ⟨F, hF, hF₀, hF₁, hFt⟩ := h
  let φ := f.toXHomeomorph.toDiffeomorph
  obtain ⟨Φ, h₀, h₁, hor, -⟩ := exists_diffeomorph_homotopicRel_isotopyTrack
    (⟨fun p => φ.symm (F p), φ.symm.continuous.comp hF⟩ : C(_, M.toXManifold.M))
    (fun t => by
      obtain ⟨h, hh⟩ := hFt t
      exact φ.symm.bijective.comp (funext hh ▸ h.toDiffeomorph.bijective))
    (fun m => (congrArg φ.symm (hF₀ m)).trans (φ.symm_apply_apply m))
    (g.toXHomeomorph.toDiffeomorph.trans φ.symm) (fun m => congrArg φ.symm (hF₁ m))
  exact ⟨Φ, (ManifoldOrientation.isPreserving_iff_preservesAt _ _).1
    (hor M.toXManifold.orientation), h₀, h₁⟩

/-- The sum of two bordisms with the sum of the weights is their disjoint union. -/
theorem isDisjointUnion_plain {S S' T T' : DecoratedSurface C} (hS : S.marks = ∅)
    (hT : T.marks = ∅) (hS' : S'.marks = ∅) (hT' : T'.marks = ∅) (hS₂ : (S.sum S').marks = ∅)
    (hT₂ : (T.sum T').marks = ∅) (V : BordismB S.surface T.surface)
    (V' : BordismB S'.surface T'.surface) (n n' : ℤ) :
    (DecoratedCobordism.plain hS hT V n).IsDisjointUnion (DecoratedCobordism.plain hS' hT' V' n')
      (DecoratedCobordism.plain hS₂ hT₂ (V.sum V') (n + n')) := by
  refine ⟨Diffeomorph.refl _ _ _,
    ⟨Manifold.Orientation.Preserves.id _, ⟨1, one_pos, fun _ _ => rfl⟩,
    ⟨1, one_pos, fun _ _ => rfl⟩⟩, ?_, ?_, rfl⟩
  · refine (congrArg Prod.fst (CobordismGraph.figure_withoutRibbons hS₂ hT₂ (V.sum V'))).trans ?_
    simp only [DecoratedCobordism.plain, CobordismGraph.figure_withoutRibbons, BordismFigure.map]
    exact ((congrArg₂ (· ∪ ·) (Set.image_empty _) (Set.image_empty _)).trans
      (Set.empty_union _)).symm
  · refine (congrArg Prod.snd (CobordismGraph.figure_withoutRibbons hS₂ hT₂ (V.sum V'))).trans ?_
    simp only [DecoratedCobordism.plain, CobordismGraph.figure_withoutRibbons, BordismFigure.map]
    exact ((congrArg₂ (· ∪ ·) (Set.image_empty _) (Set.image_empty _)).trans
      (Set.empty_union _)).symm

/-- The bordism of a disjoint union is the sum of the bordisms of the pieces. -/
theorem exists_unionDiffeo {W₁ W₂ W : XCobordism.{0} X x 2} (D : W₁.DisjointUnion W₂ W) :
    ∃ Φ : ((cobordismBordism W₁).sum (cobordismBordism W₂)).carrier
        ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (cobordismBordism W).carrier,
      ((cobordismBordism W₁).sum (cobordismBordism W₂)).orientation.Preserves
        (cobordismBordism W).orientation Φ ∧ ⇑Φ = Sum.elim D.i D.j := by
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_eq_sumElim_iff.2
    ⟨D.isLocalDiffeomorph_i, D.isLocalDiffeomorph_j, D.injective_i, D.injective_j,
      D.isCompl_range⟩
  refine ⟨Φ, ?_, hΦ⟩
  refine (Manifold.Orientation.preserves_sum_iff _ _ _ _).2 ⟨?_, ?_⟩
  · exact (congrArg (Manifold.Orientation.Preserves (cobordismBordism W₁).orientation
      (cobordismBordism W).orientation) (funext fun y => congrFun hΦ (Sum.inl y))).mpr
        ((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 D.isPreserving_i)
  · exact (congrArg (Manifold.Orientation.Preserves (cobordismBordism W₂).orientation
      (cobordismBordism W).orientation) (funext fun y => congrFun hΦ (Sum.inr y))).mpr
        ((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 D.isPreserving_j)

end

variable (map) in
/-- The map of a weighted X-cobordism. -/
def rtMap (W : WeightedXCobordism X x) : obj (rtSurface W.base₀) ⟶ obj (rtSurface W.base₁) :=
  map (rtCobordism W)

variable (hZ : IsGraphFunctor obj map μ ε)

/-- The maps are natural. -/
theorem rtMap_natural {W W' : WeightedXCobordism X x} (F : W.Iso W') :
    (operator hZ (rtIso F.base₀)).hom ≫ rtMap map W' =
      rtMap map W ≫ (operator hZ (rtIso F.base₁)).hom :=
  map_plain_natural hZ rfl rfl rfl rfl F.weight_eq _ _ F.toXHomeomorph.toDiffeomorph
    ((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 F.toXHomeomorph.isPreserving)
    (fun y => (congrArg F.toXHomeomorph.toDiffeomorph
        (cobordismBordism_inCollar W.toXCobordism y)).trans
      ((F.toXHomeomorph.incl₀_comp y).trans (cobordismBordism_inCollar W'.toXCobordism _).symm))
    fun y => (congrArg F.toXHomeomorph.toDiffeomorph
        (cobordismBordism_outCollar W.toXCobordism y)).trans
      ((F.toXHomeomorph.incl₁_comp y).trans (cobordismBordism_outCollar W'.toXCobordism _).symm)

open scoped Manifold in
/-- A gluing with the corrected weight is sent to the composite. -/
theorem rtMap_gluing {W₀ W₁ W : WeightedXCobordism X x} (f : W₀.base₁.Iso W₁.base₀)
    (g : XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f.toXHomeomorph)
    (e₀ : W₀.base₀.Iso W.base₀) (e₁ : W₁.base₁.Iso W.base₁) (h₀ : e₀.toXHomeomorph = g.base₀)
    (h₁ : e₁.toXHomeomorph = g.base₁) (h : WeightedXCobordism.IsGluing W₀ W₁ W f g) :
    CategoryStruct.comp (operator hZ (rtIso e₀)).hom (rtMap map W) =
      CategoryStruct.comp (rtMap map W₀) (CategoryStruct.comp (operator hZ (rtIso f)).hom
        (CategoryStruct.comp (rtMap map W₁) (operator hZ (rtIso e₁)).hom)) := by
  have hatt := map_plain_natural hZ (S := rtSurface W₀.base₁) (T := rtSurface W₁.base₁)
    (S' := rtSurface W₁.base₀) (T' := rtSurface W₁.base₁) rfl rfl rfl rfl
    (W := attachedBordism f.toXHomeomorph) (W' := cobordismBordism W₁.toXCobordism)
    (rfl : W₁.weight = W₁.weight) (rtIso f) (SurfaceIso.refl _) (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _) (fun _ => rfl) fun _ => rfl
  rw [operator_refl, Iso.refl_hom, Category.comp_id] at hatt
  have hglue := map_plain_natural hZ (S := rtSurface W₀.base₀) (T := rtSurface W₁.base₁)
    (S' := rtSurface W.base₀) (T' := rtSurface W.base₁) rfl rfl rfl rfl
    (W := gluedBordism g) (W' := cobordismBordism W.toXCobordism)
    (rfl : W.weight = W.weight) (rtIso e₀) (rtIso e₁) (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _)
    (fun y => congrArg (cobordismBordism W.toXCobordism).inEnd
      (congrArg (fun e => e.toDiffeomorph y) h₀.symm))
    fun y => congrArg (cobordismBordism W.toXCobordism).outEnd
      (congrArg (fun e => e.toDiffeomorph y) h₁.symm)
  refine hglue.trans ?_
  rw [hZ.map_comp _ _ _ (isGluing_rtCobordism f g h), ← hatt]
  simp only [Category.assoc]
  rfl

/-- A disjoint union is sent to the tensor product. -/
theorem rtMap_union {W₁ W₂ W : WeightedXCobordism X x}
    (D : W₁.toXCobordism.DisjointUnion W₂.toXCobordism W.toXCobordism)
    (D₀ : W₁.base₀.DisjointUnion W₂.base₀ W.base₀) (D₁ : W₁.base₁.DisjointUnion W₂.base₁ W.base₁)
    (h₀ : D₀.toDisjointUnion = D.base₀) (h₁ : D₁.toDisjointUnion = D.base₁)
    (hw : W.weight = W₁.weight + W₂.weight) :
    (rtTensor hZ D₀).hom ≫ rtMap map W =
      (rtMap map W₁ ⊗ₘ rtMap map W₂) ≫ (rtTensor hZ D₁).hom := by
  have hm : ∀ M N : ExtendedXSurface X x,
      ((rtSurface (C := C) M).sum (rtSurface N)).marks = ∅ := fun M N =>
    (congrArg₂ (· ∪ ·) (Set.image_empty _) (Set.image_empty _)).trans (Set.empty_union _)
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_unionDiffeo D
  have hsum := hZ.μ_natural _ _ _ (isDisjointUnion_plain (S := rtSurface (C := C) W₁.base₀)
    (T := rtSurface W₁.base₁) (S' := rtSurface W₂.base₀) (T' := rtSurface W₂.base₁) rfl rfl rfl rfl
    (hm _ _) (hm _ _) (cobordismBordism W₁.toXCobordism) (cobordismBordism W₂.toXCobordism)
    W₁.weight W₂.weight)
  simp only [rtTensor, Iso.trans_hom, Category.assoc]
  unfold rtMap rtCobordism
  rw [reassoc_of% hsum]
  refine congrArg (_ ≫ ·) (map_plain_natural hZ (hm _ _) (hm _ _) rfl rfl hw.symm (rtUnion D₀)
    (rtUnion D₁) Φ hΦ ?_ ?_)
  · rintro (y | y)
    · exact ((congrFun hΦ' (Sum.inl ((cobordismBordism W₁.toXCobordism).inEnd y))).trans
        ((congrArg D.i (cobordismBordism_inCollar _ y)).trans
        (D.incl₀_i y))).trans (((congrArg W.toXCobordism.incl₀ ((rtUnion_inl D₀ y).trans
          (congrArg (fun e => e.i y) h₀))).symm).trans (cobordismBordism_inCollar _ _).symm)
    · exact ((congrFun hΦ' (Sum.inr ((cobordismBordism W₂.toXCobordism).inEnd y))).trans
        ((congrArg D.j (cobordismBordism_inCollar _ y)).trans
        (D.incl₀_j y))).trans (((congrArg W.toXCobordism.incl₀ ((rtUnion_inr D₀ y).trans
          (congrArg (fun e => e.j y) h₀))).symm).trans (cobordismBordism_inCollar _ _).symm)
  · rintro (y | y)
    · exact ((congrFun hΦ' (Sum.inl ((cobordismBordism W₁.toXCobordism).outEnd y))).trans
        ((congrArg D.i (cobordismBordism_outCollar _ y)).trans
        (D.incl₁_i y))).trans (((congrArg W.toXCobordism.incl₁ ((rtUnion_inl D₁ y).trans
          (congrArg (fun e => e.i y) h₁))).symm).trans (cobordismBordism_outCollar _ _).symm)
    · exact ((congrFun hΦ' (Sum.inr ((cobordismBordism W₂.toXCobordism).outEnd y))).trans
        ((congrArg D.j (cobordismBordism_outCollar _ y)).trans
        (D.incl₁_j y))).trans (((congrArg W.toXCobordism.incl₁ ((rtUnion_inr D₁ y).trans
          (congrArg (fun e => e.j y) h₁))).symm).trans (cobordismBordism_outCollar _ _).symm)

/-- A cylinder of weight zero is sent to the identity. -/
theorem rtMap_cylinder {M : ExtendedXSurface X x} {W : WeightedXCobordism X x}
    (Z : M.toXManifold.Cylinder W.toXCobordism) (e₀ : M.Iso W.base₀) (e₁ : M.Iso W.base₁)
    (h₀ : e₀.toXHomeomorph = Z.base₀) (h₁ : e₁.toXHomeomorph = Z.base₁) (hw : W.weight = 0) :
    (operator hZ (rtIso e₀)).hom ≫ rtMap map W = (operator hZ (rtIso e₁)).hom := by
  obtain ⟨g, g₀, g₁, e, he₀, he₁, -⟩ := Z.exists_xHomeomorph_cylinderCobordism
  have h := map_plain_natural hZ (S := rtSurface M) (T := rtSurface M)
    (S' := rtSurface W.base₀) (T' := rtSurface W.base₁) rfl rfl rfl rfl
    (W := cobordismBordism M.toXManifold.cylinderCobordism)
    (W' := cobordismBordism W.toXCobordism) hw.symm (rtIso e₀) (rtIso e₁) e.toDiffeomorph
    ((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 e.isPreserving)
    (fun y => (congrArg e.toDiffeomorph
        (cobordismBordism_inCollar M.toXManifold.cylinderCobordism y)).trans
      ((e.incl₀_comp y).trans ((congrArg W.toXCobordism.incl₀ ((he₀ y).trans
        (congrArg (fun d => d.toDiffeomorph y) h₀.symm))).trans
        (cobordismBordism_inCollar W.toXCobordism _).symm)))
    fun y => (congrArg e.toDiffeomorph
        (cobordismBordism_outCollar M.toXManifold.cylinderCobordism y)).trans
      ((e.incl₁_comp y).trans ((congrArg W.toXCobordism.incl₁ ((he₁ y).trans
        (congrArg (fun d => d.toDiffeomorph y) h₁.symm))).trans
        (cobordismBordism_outCollar W.toXCobordism _).symm))
  refine h.trans ?_
  rw [show map (DecoratedCobordism.plain _ _ (cobordismBordism M.toXManifold.cylinderCobordism) 0) =
      𝟙 (obj (rtSurface M)) from map_plain_cylinder M.toXManifold hZ M.isLagrangian]
  exact Category.id_comp _

/-- Isotopic isomorphisms act alike. -/
theorem operator_rtIso_isotopic {M N : ExtendedXSurface X x} (f g : M.Iso N)
    (h : f.toXHomeomorph.Isotopic g.toXHomeomorph) :
    operator hZ (rtIso f) = operator hZ (rtIso g) := by
  obtain ⟨Φ, hΦ, h₀, h₁⟩ := exists_cylinderDiffeo_isotopic f g h
  let V := cobordismBordism M.toXManifold.cylinderCobordism
  let d := (rtIso (C := C) g).trans (rtIso f).symm
  have hcyl : map (DecoratedCobordism.plain (S := rtSurface M) (S' := rtSurface M) rfl rfl V 0) =
      𝟙 (obj (rtSurface M)) := map_plain_cylinder M.toXManifold hZ M.isLagrangian
  have hd := map_plain_natural hZ (S := rtSurface M) (T := rtSurface M) (S' := rtSurface M)
    (T' := rtSurface M) rfl rfl rfl rfl (W := V) (W' := V) (rfl : (0 : ℤ) = 0)
    (SurfaceIso.refl _) d Φ hΦ
    (fun y => (congrArg Φ (cobordismBordism_inCollar M.toXManifold.cylinderCobordism y)).trans
      ((h₀ y).trans (cobordismBordism_inCollar M.toXManifold.cylinderCobordism y).symm))
    fun y => (congrArg Φ (cobordismBordism_outCollar M.toXManifold.cylinderCobordism y)).trans
      ((h₁ y).trans (cobordismBordism_outCollar M.toXManifold.cylinderCobordism _).symm)
  rw [operator_refl, Iso.refl_hom, hcyl, Category.id_comp, Category.id_comp] at hd
  have e : rtIso (C := C) g = d.trans (rtIso f) :=
    SurfaceIso.ext_apply fun a => ((rtIso f).toDiffeomorph.apply_symm_apply _).symm
  rw [e, operator_trans]
  refine Iso.ext ?_
  rw [Iso.trans_hom, ← hd, Category.id_comp]

end ShortProofs.SurgeryHQFT

end
