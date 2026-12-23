/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Relabel
import Canon.DefectTQFT.RT.Theory
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Bridge.Carry
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Bridge.Gluing
import Canon.DGGPR.Proofs.ClosedInvariant.TradePush
import Canon.DGGPR.Proofs.LawsHold.SupportClosed
import Canon.Lemmas.Bordism.ComponentRestriction
import Canon.Lemmas.CGP.VoidGluing
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Decorated

/-!
# The vector of a glued filling in a graph theory

In a graph theory, gluing a weighted cobordism without graph to a filling with a graph inside
applies the map of the cobordism to the vector of the filling, the weights being corrected by the
Maslov index.

## Main definitions

* `ShortProofs.SurgeryHQFT.baseSurface`: an extended surface without marked points.
* `ShortProofs.SurgeryHQFT.isoTransport`: the action of an isomorphism of extended surfaces.

## Main results

* `ShortProofs.SurgeryHQFT.fillingVector_glued`: the vector of a glued filling.
-/

open CategoryTheory MonoidalCategory AlgebraicTopology HQFT DefectTQFT DefectTQFT.SurgeryHQFT
open BordismB DGGPR RibbonGraphB Set Function
open scoped Manifold ContDiff Topology

noncomputable section

universe v' v u

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {C : Type u}

/-- An extended surface as a decorated surface without marked points. -/
abbrev baseSurface (C : Type u) (M : ExtendedXSurface X x) : DecoratedSurface C :=
  DecoratedSurface.ofExtended ⟨toClosedSurface M.toXManifold, M.lagrangian, M.isLagrangian⟩

/-- An isomorphism of extended surfaces keeps the Lagrangian subspace. -/
theorem keepsLagrangian_iso {M N : ExtendedXSurface X x} (e : M.Iso N) :
    KeepsLagrangian (baseSurface C M) (baseSurface C N) e.toXHomeomorph.toDiffeomorph := by
  let f := e.toXHomeomorph.toDiffeomorph
  have hinj : Injective (singularCohomologyB.map ℝ ℝ 1
      (⟨f, f.continuous⟩ : C(M.toXManifold.M, N.toXManifold.M))) := fun a b h => by
    have key : ∀ c, singularCohomologyB.map ℝ ℝ 1
        (⟨f.symm, f.symm.continuous⟩ : C(N.toXManifold.M, M.toXManifold.M))
        (singularCohomologyB.map ℝ ℝ 1 (⟨f, f.continuous⟩ : C(M.toXManifold.M, N.toXManifold.M)) c)
        = c := fun c => by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
      rw [show ((⟨f, f.continuous⟩ : C(M.toXManifold.M, N.toXManifold.M)).comp
          ⟨f.symm, f.symm.continuous⟩) = ContinuousMap.id _ from
        ContinuousMap.ext f.apply_symm_apply, singularCohomologyB.map_id]
      rfl
    rw [← key a, h, key b]
  show M.lagrangian.comap _ = N.lagrangian
  rw [← e.map_lagrangian]
  exact Submodule.comap_map_eq_of_injective hinj _

/-- The bordism under a weighted cobordism out of the empty base, between decorated surfaces. -/
abbrev outletBordism (C : Type u) (W : WeightedXCobordism X x)
    [IsEmpty W.toXCobordism.base₀.M] :
    BordismB (DecoratedSurface.empty : DecoratedSurface C).surface
      (baseSurface C W.base₁).surface :=
  (baseOutlet W.toXCobordism).bordism

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {k : Type v} [Field k]
  {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Nothing is marked, so nothing moves. -/
theorem image_marks_empty {S T : DecoratedSurface C} (hS : S.marks = ∅) (hT : T.marks = ∅)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier) :
    MarkedPoint.map f '' S.marks = T.marks := by
  rw [hS, hT, image_empty]

/-- The action of an isomorphism of extended surfaces on the spaces of a graph theory. -/
def isoTransport {M N : ExtendedXSurface X x} (e : M.Iso N) :
    obj (baseSurface C M) ≅ obj (baseSurface C N) :=
  diffeoTransport hZ (S := baseSurface C M) (T := baseSurface C N) e.toXHomeomorph.toDiffeomorph
    (preserves_xHomeomorph e.toXHomeomorph) (image_marks_empty rfl rfl _)
    (Or.inr (keepsLagrangian_iso e))

include hZ

/-- On an isomorphism that keeps the Lagrangian subspaces the transport is the operator of its
mapping cylinder. -/
theorem diffeoTransport_eq_operator {S T : DecoratedSurface C} (g : SurfaceIso S T) :
    diffeoTransport hZ g.toDiffeomorph g.preserves g.image_marks (Or.inr g.comap_lagrangian) =
      MappingCylinder.operator hZ g := by
  obtain ⟨A, hA, hmap⟩ := exists_cylinder_diffeoTransport hZ g
  exact Iso.ext (hmap.symm.trans (MappingCylinder.map_eq_operator hZ hA))

/-- An isomorphism of extended surfaces acts by the operator of its mapping cylinder. -/
theorem isoTransport_eq_operator {M N : ExtendedXSurface X x} (e : M.Iso N) :
    isoTransport hZ e = MappingCylinder.operator hZ
      (⟨e.toXHomeomorph.toDiffeomorph, preserves_xHomeomorph e.toXHomeomorph,
        image_marks_empty rfl rfl _, keepsLagrangian_iso e⟩ :
          SurfaceIso (baseSurface C M) (baseSurface C N)) :=
  diffeoTransport_eq_operator hZ (S := baseSurface C M) (T := baseSurface C N)
    ⟨e.toXHomeomorph.toDiffeomorph, preserves_xHomeomorph e.toXHomeomorph,
      image_marks_empty rfl rfl _, keepsLagrangian_iso e⟩

/-- A theory sees of a graph its figure alone. -/
theorem map_eq_of_figure {S T : DecoratedSurface C} {W : BordismB S.surface T.surface}
    {G G' : CobordismGraph (S := S) (S' := T) W} (h : G.figure = G'.figure) (n : ℤ) :
    map ⟨W, G, n⟩ = map ⟨W, G', n⟩ :=
  hZ.map_congr _ _ ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl W,
    (BordismFigure.map_id_eq _).trans h, rfl⟩

omit hZ

/-- The points of a graph without marked points are read off its figure. -/
theorem support_eq_of_figure {S T : DecoratedSurface C} (hS : S.marks = ∅) (hT : T.marks = ∅)
    {W : BordismB S.surface T.surface} (G : CobordismGraph (S := S) (S' := T) W) :
    G.support = Sigma.fst '' G.figure.1 ∪ ⋃ w ∈ G.figure.2, range w.1 := by
  rw [support_eq_of_marks_empty hS hT, G.iUnion_chart_image_support_eq]

/-- A map carrying the figures carries the points. -/
theorem support_eq_image_of_figure {S T S' T' : DecoratedSurface C} (hS : S.marks = ∅)
    (hT : T.marks = ∅) (hS' : S'.marks = ∅) (hT' : T'.marks = ∅)
    {W : BordismB S.surface T.surface} {W' : BordismB S'.surface T'.surface}
    {G : CobordismGraph (S := S) (S' := T) W} {G' : CobordismGraph (S := S') (S' := T') W'}
    {j : W.carrier → W'.carrier} (h : G'.figure = G.figure.map j) :
    G'.support = j '' G.support := by
  rw [support_eq_of_figure hS hT, support_eq_of_figure hS' hT', h, image_union, image_image,
    BordismFigure.map, image_image, image_iUnion₂, biUnion_image]
  simp only [range_comp]

include hZ

/-- **The vector of a glued filling.**  A weighted cobordism without graph glued along `f` to a
filling with a graph applies its map to the vector of the filling. -/
theorem fillingVector_glued {W₀ W₁ W : WeightedXCobordism X x}
    [IsEmpty W₀.toXCobordism.base₀.M] [IsEmpty W.toXCobordism.base₀.M]
    (f : W₀.base₁.Iso W₁.base₀)
    (g : XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f.toXHomeomorph)
    (hg : WeightedXCobordism.IsGluing W₀ W₁ W f g) (e : W₁.base₁.Iso W.base₁)
    (he : ∀ m, e.toXHomeomorph.toDiffeomorph m = g.base₁.toDiffeomorph m)
    (G : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := baseSurface C W₀.base₁) (outletBordism C W₀))
    (G' : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := baseSurface C W.base₁) (outletBordism C W))
    (hfig : G'.figure = G.figure.map g.j₀) :
    fillingVector map ε ⟨(outletBordism C W), G', W.weight⟩ =
      (isoTransport hZ e).hom.hom
        ((map (DecoratedCobordism.plain (S := baseSurface C W₁.base₀) (S' := baseSurface C W₁.base₁)
            rfl rfl (cobordismBordism W₁.toXCobordism) W₁.weight)).hom
          ((isoTransport hZ f).hom.hom
            (fillingVector map ε ⟨(outletBordism C W₀), G, W₀.weight⟩))) := by
  let E : DecoratedSurface C := DecoratedSurface.empty
  have hE : IsEmpty E.surface.carrier := DecoratedSurface.isEmpty_surface_empty
  -- the second piece, read on the first
  obtain ⟨G₁, hG₁, hG₁s, hmap₁⟩ := exists_relabelIn hZ (R := baseSurface C W₀.base₁)
    (S := baseSurface C W₁.base₀) (T := baseSurface C W₁.base₁) f.toXHomeomorph.toDiffeomorph
    (preserves_xHomeomorph f.toXHomeomorph) (image_marks_empty rfl rfl _)
    (Or.inr (keepsLagrangian_iso f))
    (CobordismGraph.withoutRibbons (S := baseSurface C W₁.base₀) (S' := baseSurface C W₁.base₁)
      rfl rfl (cobordismBordism W₁.toXCobordism))
  -- the composite, read on the second piece
  have hP := (preserves_xHomeomorph e.toXHomeomorph).diffeomorph_symm
  have hKe : KeepsLagrangian (baseSurface C W.base₁) (baseSurface C W₁.base₁)
      e.toXHomeomorph.toDiffeomorph.symm :=
    ((⟨e.toXHomeomorph.toDiffeomorph, preserves_xHomeomorph e.toXHomeomorph,
      image_marks_empty rfl rfl _, keepsLagrangian_iso e⟩ :
        SurfaceIso (baseSurface C W₁.base₁) (baseSurface C W.base₁))).symm.comap_lagrangian
  obtain ⟨G₂, hG₂, hG₂s, hmap₂⟩ := exists_relabelOut hZ (S := E)
    (T := baseSurface C W.base₁) (U := baseSurface C W₁.base₁)
    e.toXHomeomorph.toDiffeomorph.symm hP (image_marks_empty rfl rfl _) (Or.inr hKe) G'
  -- the gluing near the graph
  have hK : Disjoint G.support ((𝓡∂ (2 + 1)).boundary W₀.toXCobordism.W) := by
    refine disjoint_left.2 fun w hw' hb => ?_
    have hw := (support_eq_of_marks_empty (S := E) (S' := baseSurface C W₀.base₁) rfl rfl G).subset hw'
    obtain ⟨h, q, ⟨hq, hqc⟩, rfl⟩ := mem_iUnion.1 hw
    have hb' : G.chart h q ∈ (𝓡∂ (2 + 1)).boundary (outletBordism C W₀).carrier := hb
    rw [← BordismB.range_boundaryMap] at hb'
    obtain ⟨y, hy⟩ := hb'
    exact G.chart_ne_boundaryMap h (G.support_subset_nhd ⟨hq, hqc⟩) y hy.symm
  obtain ⟨j₀, j₁, ⟨hcont, hinj, hun, h₀, h₁, hbi, -, hout⟩, hnear⟩ :=
    exists_bordismGluing g (G.isClosed_support (S := E)) hK
  let B := BordismB.relabelOut (N' := (baseSurface C W₁.base₁).surface) (outletBordism C W)
    e.toXHomeomorph.toDiffeomorph.symm hP
  have hgl : BordismB.IsGluing (outletBordism C W₀)
      (attachedBordism f.toXHomeomorph) B j₀ j₁ := by
    refine ⟨hcont, hinj, hun, h₀, h₁, hbi, ⟨1, one_pos, fun p => (IsEmpty.false p.2).elim⟩, ?_⟩
    obtain ⟨δ, hδ, h⟩ := hout
    refine ⟨δ, hδ, fun p hp => (h p hp).trans ?_⟩
    show (cobordismBordism W.toXCobordism).outCollar _ =
      (cobordismBordism W.toXCobordism).outCollar _
    exact congrArg _ (Prod.ext rfl (he p.2).symm)
  have hG'fig : G'.figure = G.figure.map j₀ := by
    refine hfig.trans (BordismFigure.map_congr (fun z hz => ?_) fun w hw q => ?_).symm
    · exact hnear _ (G.fst_mem_of_mem_figure hz).1
    · refine (hnear _ ?_).eq_of_nhds
      rw [support_eq_of_figure rfl rfl]
      exact Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩)
  have hG₁f : G₁.figure = (∅, ∅) := hG₁.trans (CobordismGraph.figure_withoutRibbons rfl rfl _)
  have hG₁e : G₁.support = ∅ := hG₁s.trans (CobordismGraph.support_withoutRibbons rfl rfl _)
  have hsupp : G'.support = j₀ '' G.support :=
    support_eq_image_of_figure (S := E) (T := baseSurface C W₀.base₁) (S' := E)
      (T' := baseSurface C W.base₁) (G := G) (G' := G') rfl rfl rfl rfl hG'fig
  let V₁ : BordismB (baseSurface C W₀.base₁).surface (baseSurface C W₁.base₁).surface :=
    attachedBordism f.toXHomeomorph
  have hcomp := hZ.map_comp ⟨(outletBordism C W₀), G, W₀.weight⟩
    ⟨V₁, G₁, W₁.weight⟩ ⟨B, G₂, W.weight⟩ ?_
  · have h₂ := hcomp.symm.trans (hmap₂ W.weight)
    rw [show map (⟨V₁, G₁, W₁.weight⟩ : DecoratedCobordism _ _) = _ from hmap₁ W₁.weight] at h₂
    have hcancel : (diffeoTransport hZ (S := baseSurface C W.base₁) (T := baseSurface C W₁.base₁)
        e.toXHomeomorph.toDiffeomorph.symm hP (image_marks_empty rfl rfl _) (Or.inr hKe)).hom ≫
          (isoTransport hZ e).hom = 𝟙 _ := by
      have h := diffeoTransport_trans hZ (R := baseSurface C W.base₁)
        (S := baseSurface C W₁.base₁) (T := baseSurface C W.base₁)
        (f := e.toXHomeomorph.toDiffeomorph.symm) (g := e.toXHomeomorph.toDiffeomorph)
        (e := Diffeomorph.refl (𝓡 2) (baseSurface C W.base₁).surface.carrier ∞)
        (fun a => (e.toXHomeomorph.toDiffeomorph.apply_symm_apply a).symm)
        hP (image_marks_empty rfl rfl _) (preserves_xHomeomorph e.toXHomeomorph)
        (image_marks_empty rfl rfl _) (SurfaceIso.refl _).preserves
        (SurfaceIso.refl _).image_marks (Or.inr hKe) (Or.inr (keepsLagrangian_iso e))
        (Or.inr (keepsLagrangian_refl _))
      exact (congrArg Iso.hom h).symm.trans
        (congrArg Iso.hom (diffeoTransport_refl hZ (fun _ => rfl) _ _ _))
    have h₃ : map ⟨(outletBordism C W), G', W.weight⟩ =
        map ⟨(outletBordism C W₀), G, W₀.weight⟩ ≫
          ((isoTransport hZ f).hom ≫ map (DecoratedCobordism.plain (S := baseSurface C W₁.base₀)
            (S' := baseSurface C W₁.base₁) rfl rfl (cobordismBordism W₁.toXCobordism)
            W₁.weight)) ≫ (isoTransport hZ e).hom := by
      refine (Category.comp_id _).symm.trans ?_
      rw [← hcancel, ← Category.assoc, ← h₂, Category.assoc]
      rfl
    simp only [fillingVector, h₃]
    rfl
  refine ⟨j₀, j₁, hgl, ?_, ?_, ?_, ?_⟩
  · exact ((hG₂s.trans hsupp).trans (union_empty _).symm).trans
      (congrArg (j₀ '' G.support ∪ ·) ((congrArg (j₁ '' ·) hG₁e).trans (image_empty j₁)).symm)
  · refine Eq.trans (Set.ext fun z => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩) (((congrArg Prod.fst
      (hG₂.trans hG'fig)).trans (union_empty _).symm).trans (congrArg _
        ((congrArg (fun F : BordismFigure C V₁.carrier => (BordismFigure.map (X := V₁.carrier) (Y := B.carrier) j₁ F).1) hG₁f).trans
          (image_empty _)).symm))
    rintro ⟨y, hy⟩
    obtain ⟨z₀, hz₀, rfl⟩ := (congrArg Prod.fst (hG₂.trans hG'fig)).subset h
    exact disjoint_left.1 hK (G.fst_mem_of_mem_figure hz₀).1
      (hinj.1 hy ▸ W₀.toXCobordism.range_union.subset
        (Or.inr ⟨y, (baseOutlet_collar W₀.toXCobordism y).symm⟩))
  · exact ((congrArg Prod.snd (hG₂.trans hG'fig)).trans (union_empty _).symm).trans (congrArg _
      ((congrArg (fun F : BordismFigure C V₁.carrier => (BordismFigure.map (X := V₁.carrier) (Y := B.carrier) j₁ F).2) hG₁f).trans
        (image_empty _)).symm)
  · obtain ⟨-, -, β, hβ, hw⟩ := hg
    refine ⟨β, hβ, hw.trans ?_⟩
    have : Subsingleton (singularCohomologyB ℝ E.surface.carrier ℝ 1) :=
      singularCohomologyB.subsingleton_of_isEmpty ℝ ℝ 1
    have : IsEmpty W₀.toXCobordism.xBase₀.M := ‹IsEmpty W₀.toXCobordism.base₀.M›
    have : Subsingleton (singularCohomologyB ℝ W₀.toXCobordism.xBase₀.M ℝ 1) :=
      singularCohomologyB.subsingleton_of_isEmpty ℝ ℝ 1
    refine congrArg (W₀.weight + W₁.weight - ·)
      (congrArg₂ (fun L L' => β.maslovIndexB L W₀.lagrangian₁ L') ?_ ?_)
    · rw [BordismB.pushLagrangian, WeightedXCobordism.pushLagrangian,
        Subsingleton.elim E.lagrangian ⊤, Subsingleton.elim W₀.lagrangian₀ ⊤, Submodule.comap_top,
        Submodule.comap_top]
      exact congrArg (fun p : C(W₀.toXCobordism.xBase₁.M, W₀.toXCobordism.W) =>
        Submodule.map (singularCohomologyB.map ℝ ℝ 1 p) ⊤)
        (ContinuousMap.ext fun y => (cobordismBordism_outCollar W₀.toXCobordism y).symm)
    · refine ((Submodule.map_comp _ _ _).symm.trans
        (congrArg (fun L => Submodule.map L _) (singularCohomologyB.map_comp _ _ _ _ _).symm)).trans ?_
      refine congrArg₂ (fun (p : C(W₀.toXCobordism.xBase₁.M, W₁.toXCobordism.W))
          (q : C(W₁.toXCobordism.xBase₁.M, W₁.toXCobordism.W)) =>
        (W₁.lagrangian₁.comap (singularCohomologyB.map ℝ ℝ 1 q)).map
          (singularCohomologyB.map ℝ ℝ 1 p))
        (ContinuousMap.ext fun y => (cobordismBordism_inCollar W₁.toXCobordism _).symm)
        (ContinuousMap.ext fun y => (cobordismBordism_outCollar W₁.toXCobordism y).symm)

end ShortProofs.SurgeryHQFT

end
