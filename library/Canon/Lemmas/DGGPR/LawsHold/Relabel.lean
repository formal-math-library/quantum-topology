/-
Reading the ends of a decorated cobordism coloured by a category through isomorphisms of surfaces.
-/
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.Bordism.IntersectionFormDiffeomorph
import Canon.Lemmas.CGP.CylinderLagrangian
import Canon.Lemmas.DGGPR.Universal.SurfaceIso
import Canon.Lemmas.LinearAlgebra.MaslovEquiv

/-!
# Relabelling the ends

An isomorphism of decorated surfaces onto the incoming surface of a decorated cobordism, or from
its outgoing surface, turns it into a decorated cobordism between the new surfaces with the same
manifold, graph and weight.  This respects diffeomorphisms, admissibility and gluing, and the
middle surface of a gluing may be read through an isomorphism.

## Main definitions

* `DGGPR.DecoratedCobordism.relabelIn M g`, `DGGPR.DecoratedCobordism.relabelOut M g`.

## Main results

* `DGGPR.DecoratedCobordism.IsGluing.relabelIn`, `IsGluing.relabelOut`,
  `IsGluing.relabel_middle`: gluings of relabelled cobordisms.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory Set Manifold

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u}

/-- A product end over the image of a marked point `p` under a diffeomorphism `f` is a product
end over `p` itself, for the collar read through `f`. -/
theorem IsProductEnd.relabel {F F' : ClosedOrientedManifold 2} {X : Type*}
    {c : EuclideanHalfSpace 1 × F'.carrier → X} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
    {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (f : F.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F'.carrier) {p : MarkedPoint C F}
    (h : IsProductEnd c N φ top a (MarkedPoint.map f p)) :
    IsProductEnd (c ∘ Prod.map id f) N φ top a p := by
  obtain ⟨hc, hd, g, k, U, δ, hU, haU, hδ, hk, hk2, hk3, hg, hdg, hform⟩ := h
  have hg' : g a.1 = f p.pt := hg
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 := by
    by_contra hnd
    rw [mfderiv_zero_of_not_mdifferentiableAt hnd] at hdg
    exact (MarkedPoint.map f p).vec_ne_zero hdg.symm
  have hs : MDifferentiableAt (𝓡 2) (𝓡 2) f.symm (g a.1) :=
    f.symm.mdifferentiable (by simp) _
  have h3 := mfderiv_comp a.1 hs hgd
  have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => f.symm (g q)) a.1 a.2.1 =
      mfderiv (𝓡 2) (𝓡 2) f.symm (g a.1) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a.1 a.2.1) :=
    congrArg (fun L => L a.2.1) h3
  have key : ∀ (y : F'.carrier), y = f p.pt → ∀ v : TangentSpace (𝓡 2) y,
      v = mfderiv (𝓡 2) (𝓡 2) f p.pt p.vec → mfderiv (𝓡 2) (𝓡 2) f.symm y v = p.vec := by
    rintro y rfl v rfl
    exact CGP.mfderiv_symm_apply_mfderiv f p.pt p.vec
  refine ⟨hc, hd, fun q => f.symm (g q), k, U, δ, hU, haU, hδ, hk, hk2, hk3, ?_, ?_, ?_⟩
  · show f.symm (g a.1) = p.pt
    rw [hg']
    exact f.symm_apply_apply p.pt
  · rw [h4]
    exact key _ hg' _ hdg
  · intro q hq u hu
    obtain ⟨h1, h2⟩ := hform q hq u hu
    refine ⟨h1, ?_⟩
    rw [h2]
    show c (Manifold.halfLineMk u, g q) = c (Manifold.halfLineMk u, f (f.symm (g q)))
    rw [f.apply_symm_apply]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {R S T U : DecoratedSurface C}

namespace CobordismGraph

variable {W : BordismB S.surface T.surface}

/-- A graph, as a graph in the bordism whose incoming end is read through an isomorphism. -/
def relabelIn (G : CobordismGraph (S := S) (S' := T) W) (g : SurfaceIso R S) :
    CobordismGraph (S := R) (S' := T) (W.relabelIn g.toDiffeomorph g.preserves) where
  bottom := G.bottom
  top := G.top
  diagram := G.diagram
  nhd := G.nhd
  chart := G.chart
  isOpen_nhd := G.isOpen_nhd
  support_subset_nhd := G.support_subset_nhd
  contMDiffOn_chart := G.contMDiffOn_chart
  injOn_chart := G.injOn_chart
  preservesAt_chart := G.preservesAt_chart
  bottom_end a ha := by
    obtain ⟨p', hp', h, hend⟩ := G.bottom_end a ha
    rw [← g.image_marks] at hp'
    obtain ⟨p, hp, rfl⟩ := hp'
    exact ⟨p, hp, h, hend.relabel g.toDiffeomorph⟩
  marks_bottom p hp := by
    obtain ⟨a, ha, h, hend⟩ := G.marks_bottom _ (g.image_marks ▸ mem_image_of_mem _ hp)
    exact ⟨a, ha, h, hend.relabel g.toDiffeomorph⟩
  top_end := G.top_end
  marks_top := G.marks_top

/-- A graph, as a graph in the bordism whose outgoing end is read through an isomorphism. -/
def relabelOut (G : CobordismGraph (S := S) (S' := T) W) (g : SurfaceIso T U) :
    CobordismGraph (S := S) (S' := U) (W.relabelOut g.toDiffeomorph g.preserves) where
  bottom := G.bottom
  top := G.top
  diagram := G.diagram
  nhd := G.nhd
  chart := G.chart
  isOpen_nhd := G.isOpen_nhd
  support_subset_nhd := G.support_subset_nhd
  contMDiffOn_chart := G.contMDiffOn_chart
  injOn_chart := G.injOn_chart
  preservesAt_chart := G.preservesAt_chart
  bottom_end := G.bottom_end
  marks_bottom := G.marks_bottom
  top_end a ha := by
    obtain ⟨p', hp', h, hend⟩ := G.top_end a ha
    rw [← g.symm.image_marks] at hp'
    obtain ⟨p, hp, rfl⟩ := hp'
    exact ⟨p, hp, h, hend.relabel g.symm.toDiffeomorph⟩
  marks_top p hp := by
    obtain ⟨a, ha, h, hend⟩ := G.marks_top _ (g.symm.image_marks ▸ mem_image_of_mem _ hp)
    exact ⟨a, ha, h, hend.relabel g.symm.toDiffeomorph⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- An isomorphism carries the positions of the marked points onto those of the marked
points. -/
theorem image_pt (g : SurfaceIso R S) :
    g.toDiffeomorph '' (MarkedPoint.pt '' R.marks) = MarkedPoint.pt '' S.marks := by
  rw [← g.image_marks, image_image, image_image]
  rfl

/-- Relabelling the incoming end keeps the points. -/
theorem support_relabelIn (G : CobordismGraph (S := S) (S' := T) W) (g : SurfaceIso R S) :
    (G.relabelIn g).support = G.support := by
  have h : (W.relabelIn g.toDiffeomorph g.preserves).inEnd '' (MarkedPoint.pt '' R.marks) =
      W.inEnd '' (MarkedPoint.pt '' S.marks) := by
    rw [← image_pt g]
    simp only [image_image]
    rfl
  unfold CobordismGraph.support
  rw [h]
  rfl

/-- Relabelling the outgoing end keeps the points. -/
theorem support_relabelOut (G : CobordismGraph (S := S) (S' := T) W) (g : SurfaceIso T U) :
    (G.relabelOut g).support = G.support := by
  have h : (W.relabelOut g.toDiffeomorph g.preserves).outEnd '' (MarkedPoint.pt '' U.marks) =
      W.outEnd '' (MarkedPoint.pt '' T.marks) := by
    rw [← image_pt g.symm]
    simp only [image_image]
    rfl
  unfold CobordismGraph.support
  rw [h]
  rfl

end CobordismGraph

namespace DecoratedCobordism

/-- The decorated cobordism `M` with its incoming end read through `g`. -/
def relabelIn (M : DecoratedCobordism S T) (g : SurfaceIso R S) : DecoratedCobordism R T :=
  ⟨M.toBordismB.relabelIn g.toDiffeomorph g.preserves, M.graph.relabelIn g, M.weight⟩

/-- The decorated cobordism `M` with its outgoing end read through `g`. -/
def relabelOut (M : DecoratedCobordism S T) (g : SurfaceIso T U) : DecoratedCobordism S U :=
  ⟨M.toBordismB.relabelOut g.toDiffeomorph g.preserves, M.graph.relabelOut g, M.weight⟩

variable (M : DecoratedCobordism S T)

/-- Relabelling the incoming end twice is relabelling along the composite. -/
theorem relabelIn_relabelIn (g : SurfaceIso R S) (h : SurfaceIso U R) :
    (M.relabelIn g).relabelIn h = M.relabelIn (h.trans g) := rfl

/-- Relabelling the outgoing end twice is relabelling along the composite. -/
theorem relabelOut_relabelOut {V : DecoratedSurface C} (g : SurfaceIso T U) (h : SurfaceIso U V) :
    (M.relabelOut g).relabelOut h = M.relabelOut (g.trans h) := rfl

/-- The two relabellings commute. -/
theorem relabelOut_relabelIn {V : DecoratedSurface C} (g : SurfaceIso R S) (h : SurfaceIso T V) :
    (M.relabelIn g).relabelOut h = (M.relabelOut h).relabelIn g := rfl

/-- Relabelling the incoming end along the identity does nothing. -/
theorem relabelIn_refl : M.relabelIn (SurfaceIso.refl S) = M := rfl

/-- Relabelling the outgoing end along the identity does nothing. -/
theorem relabelOut_refl : M.relabelOut (SurfaceIso.refl T) = M := rfl

/-- Relabelling along an isomorphism and back. -/
theorem relabelIn_relabelIn_symm (g : SurfaceIso R S) :
    (M.relabelIn g).relabelIn g.symm = M := by
  rw [relabelIn_relabelIn, g.symm_trans, relabelIn_refl]

/-- Relabelling along an isomorphism and back. -/
theorem relabelOut_relabelOut_symm (g : SurfaceIso T U) :
    (M.relabelOut g).relabelOut g.symm = M := by
  rw [relabelOut_relabelOut, g.trans_symm, relabelOut_refl]

variable {M}

/-- Relabelling the incoming end keeps admissibility. -/
theorem IsAdmissible.relabelIn (h : M.IsAdmissible) (g : SurfaceIso R S) :
    (M.relabelIn g).IsAdmissible := by
  intro x hx
  refine h x ?_
  have hr : range (M.relabelIn g).toBordismB.inEnd = range M.toBordismB.inEnd :=
    g.toDiffeomorph.surjective.range_comp M.toBordismB.inEnd
  rwa [hr] at hx

/-- Relabelling the outgoing end keeps admissibility. -/
theorem IsAdmissible.relabelOut (h : M.IsAdmissible) (g : SurfaceIso T U) :
    (M.relabelOut g).IsAdmissible := h

variable {M' : DecoratedCobordism S T}

/-- Relabelling the incoming end respects diffeomorphisms. -/
theorem IsDiffeomorphic.relabelIn (h : M.IsDiffeomorphic M') (g : SurfaceIso R S) :
    (M.relabelIn g).IsDiffeomorphic (M'.relabelIn g) := by
  obtain ⟨ψ, ⟨hψ, ⟨ε, hε, hin⟩, hout⟩, hfig, hw⟩ := h
  exact ⟨ψ, ⟨hψ, ⟨ε, hε, fun p hp => hin (p.1, g.toDiffeomorph p.2) hp⟩, hout⟩, hfig, hw⟩

/-- Relabelling the outgoing end respects diffeomorphisms. -/
theorem IsDiffeomorphic.relabelOut (h : M.IsDiffeomorphic M') (g : SurfaceIso T U) :
    (M.relabelOut g).IsDiffeomorphic (M'.relabelOut g) := by
  obtain ⟨ψ, ⟨hψ, hin, ⟨ε, hε, hout⟩⟩, hfig, hw⟩ := h
  exact ⟨ψ, ⟨hψ, hin, ⟨ε, hε, fun p hp => hout (p.1, g.toDiffeomorph.symm p.2) hp⟩⟩, hfig, hw⟩

/-- A mapping cylinder with its incoming end read through `g` is a mapping cylinder of the
composite. -/
theorem IsMappingCylinder.relabelIn {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (h : M.IsMappingCylinder f) (g : SurfaceIso R S) :
    (M.relabelIn g).IsMappingCylinder (g.toDiffeomorph.trans f) := by
  obtain ⟨ψ, ⟨hψ, ε, hε, hin, hout⟩, hfig, hw⟩ := h
  exact ⟨ψ, ⟨hψ, ε, hε, fun p hp => hin (p.1, g.toDiffeomorph p.2) hp, hout⟩, hfig, hw⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The Lagrangian subspace at the middle read through an isomorphism. -/
theorem map_lagrangian (g : SurfaceIso S T) :
    T.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩) =
      S.lagrangian := by
  rw [← g.comap_lagrangian, Submodule.map_comap_eq_of_surjective]
  exact CGP.surjective_map_of_leftInverse ⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩
    ⟨g.toDiffeomorph.symm, g.toDiffeomorph.symm.continuous⟩ g.toDiffeomorph.symm_apply_apply

variable {S' : DecoratedSurface C} {N : DecoratedCobordism T U} {X : DecoratedCobordism S U}

/-- Relabelling the incoming end of a gluing. -/
theorem IsGluing.relabelIn (h : M.IsGluing N X) (g : SurfaceIso R S) :
    (M.relabelIn g).IsGluing N (X.relabelIn g) := by
  obtain ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, β, hβ, hw⟩ := h
  refine ⟨j₁, j₂, hg.relabelIn g.toDiffeomorph g.preserves, ?_, hfig₁, hfig₂, β, hβ, ?_⟩
  · show (X.graph.relabelIn g).support = j₁ '' (M.graph.relabelIn g).support ∪ _
    rw [X.graph.support_relabelIn g, M.graph.support_relabelIn g]
    exact hsupp
  · have hpush : (M.relabelIn g).toBordismB.pushLagrangian R.lagrangian =
        M.toBordismB.pushLagrangian S.lagrangian := by
      show (R.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 (M.toBordismB.inEnd.comp
        ⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩))).map _ = _
      rw [singularCohomologyB.map_comp, Submodule.comap_comp, g.comap_lagrangian]
      rfl
    show X.weight = _
    rw [hw, hpush]
    rfl

/-- Relabelling the outgoing end of a gluing. -/
theorem IsGluing.relabelOut (h : M.IsGluing N X) (g : SurfaceIso U R) :
    M.IsGluing (N.relabelOut g) (X.relabelOut g) := by
  obtain ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, β, hβ, hw⟩ := h
  refine ⟨j₁, j₂, hg.relabelOut g.toDiffeomorph g.preserves, ?_, hfig₁, hfig₂, β, hβ, ?_⟩
  · show (X.graph.relabelOut g).support = _ ∪ j₂ '' (N.graph.relabelOut g).support
    rw [X.graph.support_relabelOut g, N.graph.support_relabelOut g]
    exact hsupp
  · have hpull : (N.relabelOut g).toBordismB.pullLagrangian R.lagrangian =
        N.toBordismB.pullLagrangian U.lagrangian := by
      show (R.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 (N.toBordismB.outEnd.comp
        ⟨g.toDiffeomorph.symm, g.toDiffeomorph.symm.continuous⟩))).map _ = _
      rw [singularCohomologyB.map_comp, Submodule.comap_comp, ← g.symm.comap_lagrangian]
      rfl
    show X.weight = _
    rw [hw, hpull]
    rfl

/-- **The middle surface of a gluing read through an isomorphism.** -/
theorem IsGluing.relabel_middle (h : M.IsGluing N X) (g : SurfaceIso S' T) :
    (M.relabelOut g.symm).IsGluing (N.relabelIn g) X := by
  obtain ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, β', hβ', hw⟩ := h
  obtain ⟨β, hβ, -⟩ := S'.isLagrangian
  set f := g.toDiffeomorph
  have hrange : range (j₁ ∘ M.toBordismB.outEnd) =
      range (j₁ ∘ (M.relabelOut g.symm).toBordismB.outEnd) :=
    (f.surjective.range_comp (j₁ ∘ M.toBordismB.outEnd)).symm
  have hbord : BordismB.IsGluing (M.relabelOut g.symm).toBordismB (N.relabelIn g).toBordismB
      X.toBordismB j₁ j₂ := by
    refine (BordismB.IsGluing.relabelOut_left_iff g.symm.toDiffeomorph g.symm.preserves).2 ?_
    have key : ∀ (e : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
        (_ : e = Diffeomorph.refl (𝓡 2) T.surface.carrier ∞)
        (h : T.surface.orientation.Preserves T.surface.orientation e),
        BordismB.IsGluing M.toBordismB (N.toBordismB.relabelIn e h) X.toBordismB j₁ j₂ := by
      rintro e rfl h
      exact hg
    exact key (f.symm.trans f) f.symm_trans_self
      (Manifold.Orientation.Preserves.diffeomorph_trans g.symm.preserves g.preserves)
  refine ⟨j₁, j₂, hbord, ?_, hrange ▸ hfig₁, hfig₂, β, hβ, ?_⟩
  · show _ = j₁ '' (M.graph.relabelOut g.symm).support ∪ j₂ '' (N.graph.relabelIn g).support
    rw [M.graph.support_relabelOut g.symm, N.graph.support_relabelIn g]
    exact hsupp
  · have he : Function.Bijective (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) := by
      refine Function.bijective_iff_has_inverse.2
        ⟨singularCohomologyB.map ℝ ℝ 1 ⟨f.symm, f.symm.continuous⟩, fun a => ?_, fun a => ?_⟩
      · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
        have hi : (⟨f, f.continuous⟩ : C(S'.surface.carrier, T.surface.carrier)).comp
            ⟨f.symm, f.symm.continuous⟩ = ContinuousMap.id _ :=
          ContinuousMap.ext f.apply_symm_apply
        rw [hi, singularCohomologyB.map_id, LinearMap.id_apply]
      · rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
        have hi : (⟨f.symm, f.symm.continuous⟩ : C(T.surface.carrier, S'.surface.carrier)).comp
            ⟨f, f.continuous⟩ = ContinuousMap.id _ :=
          ContinuousMap.ext f.symm_apply_apply
        rw [hi, singularCohomologyB.map_id, LinearMap.id_apply]
    have hβe : β' = β.compl₁₂ (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)
        (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) := by
      refine LinearMap.ext₂ fun a b => ?_
      exact (ClosedOrientedManifold.IsCupPairing.apply_map_map (k := 1) hβ hβ' f g.preserves a
        b).symm
    have hpush : (M.toBordismB.pushLagrangian S.lagrangian).map
        (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) =
          (M.relabelOut g.symm).toBordismB.pushLagrangian S.lagrangian := by
      show ((S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 M.toBordismB.inEnd)).map
          (singularCohomologyB.map ℝ ℝ 1 M.toBordismB.outEnd)).map _ =
        (S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 M.toBordismB.inEnd)).map
          (singularCohomologyB.map ℝ ℝ 1 (M.toBordismB.outEnd.comp ⟨f, f.continuous⟩))
      rw [singularCohomologyB.map_comp, Submodule.map_comp]
    have hpull : (N.toBordismB.pullLagrangian U.lagrangian).map
        (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) =
          (N.relabelIn g).toBordismB.pullLagrangian U.lagrangian := by
      show ((U.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 N.toBordismB.outEnd)).map
          (singularCohomologyB.map ℝ ℝ 1 N.toBordismB.inEnd)).map _ =
        (U.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 N.toBordismB.outEnd)).map
          (singularCohomologyB.map ℝ ℝ 1 (N.toBordismB.inEnd.comp ⟨f, f.continuous⟩))
      rw [singularCohomologyB.map_comp, Submodule.map_comp]
    rw [hw, hβe, LinearMap.BilinForm.maslovIndexB_compl₁₂ β _ he, hpush, hpull,
      map_lagrangian g]
    rfl

end DecoratedCobordism

end DGGPR

end
