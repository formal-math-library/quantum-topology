/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Bridge.GluedVector
import Canon.Lemmas.Manifold.UnionDiffeomorph

/-!
# The vector of a disjoint union of fillings in a graph theory

A disjoint union of fillings with graphs inside is, up to a change of collars away from the
graphs, the disjoint union of the decorated cobordisms; its vector is the product of theirs, read
through the decomposition of the boundary surface.

## Main results

* `ShortProofs.SurgeryHQFT.fillingVector_union`: the vector of a disjoint union.
-/

open CategoryTheory MonoidalCategory AlgebraicTopology HQFT DefectTQFT DefectTQFT.SurgeryHQFT
open BordismB DGGPR RibbonGraphB Set Function Manifold
open scoped Manifold ContDiff Topology TensorProduct

noncomputable section

universe v' v u

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {C : Type u}

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {k : Type v} [Field k]
  {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)

include hZ

/-- In a graph theory the product of the vectors of two fillings is the vector of a filling whose
incoming sum of empty surfaces makes it their disjoint union. -/
theorem fillingVector_of_union {S T : DecoratedSurface C}
    {M : DecoratedCobordism DecoratedSurface.empty S}
    {N : DecoratedCobordism DecoratedSurface.empty T}
    {U : DecoratedCobordism DecoratedSurface.empty (S.sum T)}
    (hU : M.IsDisjointUnion N (U.relabelIn (SurfaceIso.emptySum DecoratedSurface.empty))) :
    fillingVector map ε U =
      (μ S T).hom.hom (fillingVector map ε M ⊗ₜ[k] fillingVector map ε N) := by
  let e := SurfaceIso.emptySum (DecoratedSurface.empty : DecoratedSurface C)
  obtain ⟨L, -, hL⟩ := DecoratedCobordism.exists_isMappingCylinder e
  have hunit : (𝟙_ (ModuleCat.{v} k) ◁ ε.hom) ≫ (ε.hom ▷ obj DecoratedSurface.empty) ≫
      (μ DecoratedSurface.empty DecoratedSurface.empty).hom ≫
        (MappingCylinder.operator hZ e).hom = (λ_ (𝟙_ (ModuleCat.{v} k))).hom ≫ ε.hom := by
    rw [← MappingCylinder.map_eq_operator hZ hL, ← hZ.left_unitality _ L hL, leftUnitor_naturality]
  have key : ((ε.hom ≫ map M) ⊗ₘ (ε.hom ≫ map N)) ≫ (μ S T).hom =
      (λ_ (𝟙_ (ModuleCat.{v} k))).hom ≫ ε.hom ≫ map U := by
    rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, hZ.μ_natural M N _ hU,
      MappingCylinder.map_relabelIn hZ U e, MonoidalCategory.tensorHom_def, Category.assoc,
      ← whisker_exchange_assoc, reassoc_of% hunit]
  have h := congrArg (fun r : 𝟙_ (ModuleCat.{v} k) ⊗ 𝟙_ (ModuleCat.{v} k) ⟶ _ =>
    r.hom ((1 : k) ⊗ₜ[k] (1 : k))) key
  simpa [fillingVector] using h.symm

/-- **The vector of a disjoint union**: fillings with graphs inside, the weights added, have the
product of the vectors. -/
theorem fillingVector_union {P P' Q : WeightedXCobordism X x}
    [IsEmpty P.toXCobordism.base₀.M] [IsEmpty P'.toXCobordism.base₀.M]
    [IsEmpty Q.toXCobordism.base₀.M]
    (D₀ : XCobordism.DisjointUnion P.toXCobordism P'.toXCobordism Q.toXCobordism)
    (D₁ : P.base₁.DisjointUnion P'.base₁ Q.base₁)
    (hi : ∀ m, D₁.toDisjointUnion.i m = D₀.base₁.i m)
    (hj : ∀ m, D₁.toDisjointUnion.j m = D₀.base₁.j m)
    (hn : Q.weight = P.weight + P'.weight)
    (G : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := baseSurface C P.base₁) (outletBordism C P))
    (G' : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := baseSurface C P'.base₁) (outletBordism C P'))
    (H : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := baseSurface C Q.base₁) (outletBordism C Q))
    (h₁ : H.figure.1 = (G.figure.map D₀.i).1 ∪ (G'.figure.map D₀.j).1)
    (h₂ : H.figure.2 = (G.figure.map D₀.i).2 ∪ (G'.figure.map D₀.j).2)
    (σ : ((baseSurface C P.base₁).sum (baseSurface C P'.base₁)).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (baseSurface C Q.base₁).surface.carrier)
    (hσi : ∀ m, σ (Sum.inl m) = D₁.toDisjointUnion.i m)
    (hσj : ∀ m, σ (Sum.inr m) = D₁.toDisjointUnion.j m)
    (hσ : ((baseSurface C P.base₁).sum (baseSurface C P'.base₁)).surface.orientation.Preserves
      (baseSurface C Q.base₁).surface.orientation σ)
    (hσm : MarkedPoint.map σ '' ((baseSurface C P.base₁).sum (baseSurface C P'.base₁)).marks =
      (baseSurface C Q.base₁).marks)
    (hσL : KeepsLagrangian ((baseSurface C P.base₁).sum (baseSurface C P'.base₁))
      (baseSurface C Q.base₁) σ) :
    fillingVector map ε ⟨outletBordism C Q, H, Q.weight⟩ =
      (diffeoTransport hZ σ hσ hσm (Or.inr hσL)).hom.hom
        ((μ (baseSurface C P.base₁) (baseSurface C P'.base₁)).hom.hom
          (fillingVector map ε ⟨outletBordism C P, G, P.weight⟩ ⊗ₜ[k]
            fillingVector map ε ⟨outletBordism C P', G', P'.weight⟩)) := by
  let E : DecoratedSurface C := DecoratedSurface.empty
  let g : SurfaceIso ((baseSurface C P.base₁).sum (baseSurface C P'.base₁)) (baseSurface C Q.base₁) :=
    ⟨σ, hσ, hσm, hσL⟩
  obtain ⟨H₁, hH₁, -, hmap⟩ := exists_relabelOut hZ (S := E) (T := baseSurface C Q.base₁)
    (U := (baseSurface C P.base₁).sum (baseSurface C P'.base₁)) σ.symm g.symm.preserves
    g.symm.image_marks (Or.inr g.symm.comap_lagrangian) H
  -- the manifold is the sum of the parts
  obtain ⟨ψ, hψ⟩ := exists_diffeomorph_eq_sumElim_iff.2
    ⟨D₀.isLocalDiffeomorph_i, D₀.isLocalDiffeomorph_j, D₀.injective_i, D₀.injective_j,
      D₀.isCompl_range⟩
  have hψo : (P.toXCobordism.orientation.toOrientation.sum
      P'.toXCobordism.orientation.toOrientation).Preserves
        Q.toXCobordism.orientation.toOrientation ψ :=
    (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
      ⟨by rw [hψ]; exact (ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 D₀.isPreserving_i,
        by rw [hψ]; exact (ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 D₀.isPreserving_j⟩
  let V : BordismB E.surface ((baseSurface C P.base₁).sum (baseSurface C P'.base₁)).surface :=
    BordismB.relabelOut (N' := ((baseSurface C P.base₁).sum (baseSurface C P'.base₁)).surface)
      (outletBordism C Q) σ.symm g.symm.preserves
  let U₀ := (outletBordism C P).sum (outletBordism C P')
  -- change the collars away from the graphs
  let K : Set Q.toXCobordism.W := D₀.i '' G.support ∪ D₀.j '' G'.support
  have hKcl : IsClosed K :=
    ((G.isClosed_support (S := E)).isCompact.image
        D₀.isLocalDiffeomorph_i.contMDiff.continuous).isClosed.union
      ((G'.isClosed_support (S := E)).isCompact.image
        D₀.isLocalDiffeomorph_j.contMDiff.continuous).isClosed
  have hout : ∀ y : ((baseSurface C P.base₁).sum (baseSurface C P'.base₁)).surface.carrier,
      ψ (U₀.outCollar (halfLineMk 0, y)) = V.outCollar (halfLineMk 0, y) := by
    rintro (y | y)
    · refine (congrFun hψ _).trans ((congrArg D₀.i (baseOutlet_collar P.toXCobordism y)).trans
        ((D₀.incl₁_i y).trans ?_))
      exact (congrArg Q.toXCobordism.incl₁ ((hi y).symm.trans (hσi y).symm)).trans
        (baseOutlet_collar Q.toXCobordism _).symm
    · refine (congrFun hψ _).trans ((congrArg D₀.j (baseOutlet_collar P'.toXCobordism y)).trans
        ((D₀.incl₁_j y).trans ?_))
      exact (congrArg Q.toXCobordism.incl₁ ((hj y).symm.trans (hσj y).symm)).trans
        (baseOutlet_collar Q.toXCobordism _).symm
  have hKout : ∀ y, V.outCollar (halfLineMk 0, y) ∉ K := by
    rintro (y | y) hmem
    · have e : D₀.i ((outletBordism C P).outEnd y) = V.outCollar (halfLineMk 0, Sum.inl y) :=
        (congrFun hψ _).symm.trans (hout (Sum.inl y))
      rcases hmem with ⟨w, hw, he⟩ | ⟨w, -, he⟩
      · obtain rfl := D₀.injective_i (he.trans e.symm)
        exact notMem_empty _ (image_empty MarkedPoint.pt ▸ (G.outEnd_mem_support_iff y).1 hw)
      · exact Set.disjoint_left.1 D₀.isCompl_range.disjoint ⟨_, rfl⟩
          ⟨w, he.trans e.symm⟩
    · have e : D₀.j ((outletBordism C P').outEnd y) = V.outCollar (halfLineMk 0, Sum.inr y) :=
        (congrFun hψ _).symm.trans (hout (Sum.inr y))
      rcases hmem with ⟨w, -, he⟩ | ⟨w, hw, he⟩
      · exact Set.disjoint_left.1 D₀.isCompl_range.disjoint ⟨w, rfl⟩
          ⟨_, (he.trans e.symm).symm⟩
      · obtain rfl := D₀.injective_j (he.trans e.symm)
        exact notMem_empty _ (image_empty MarkedPoint.pt ▸ (G'.outEnd_mem_support_iff y).1 hw)
  obtain ⟨Φ, hΦ, hΦout, hΦK⟩ := exists_diffeomorph_straightening_collar
    (c := ψ ∘ U₀.outCollar) (c' := V.outCollar)
    (fun p => IsLocalDiffeomorphAt.comp _ _ (U₀.isLocalDiffeomorph_outCollar p)
      (ψ.isLocalDiffeomorph _))
    (ψ.injective.comp U₀.injective_outCollar) V.isLocalDiffeomorph_outCollar V.injective_outCollar
    hout (Manifold.Orientation.neg_preserves_iff.2 V.reverses_outCollar) hKcl hKout
  have hΦleft : ∀ w ∈ G.support, ((ψ.trans Φ) ∘ Sum.inl) =ᶠ[𝓝 w] D₀.i := fun w hw => by
    filter_upwards [(D₀.isLocalDiffeomorph_i.contMDiff.continuous.tendsto w).eventually
      (hΦK _ (Or.inl ⟨w, hw, rfl⟩))] with z hz
    show Φ (ψ (Sum.inl z)) = D₀.i z
    rw [congrFun hψ]
    exact hz
  have hΦright : ∀ w ∈ G'.support, ((ψ.trans Φ) ∘ Sum.inr) =ᶠ[𝓝 w] D₀.j := fun w hw => by
    filter_upwards [(D₀.isLocalDiffeomorph_j.contMDiff.continuous.tendsto w).eventually
      (hΦK _ (Or.inr ⟨w, hw, rfl⟩))] with z hz
    show Φ (ψ (Sum.inr z)) = D₀.j z
    rw [congrFun hψ]
    exact hz
  have hunion : (⟨outletBordism C P, G, P.weight⟩ : DecoratedCobordism E _).IsDisjointUnion
      (⟨outletBordism C P', G', P'.weight⟩ : DecoratedCobordism E _)
      ((⟨V, H₁, Q.weight⟩ : DecoratedCobordism E _).relabelIn (SurfaceIso.emptySum E)) := by
    have : IsEmpty (E.sum E).surface.carrier :=
      (inferInstance : IsEmpty (E.surface.carrier ⊕ E.surface.carrier))
    have hfigL : G.figure.map ((ψ.trans Φ) ∘ Sum.inl) = G.figure.map D₀.i := by
      refine BordismFigure.map_congr (fun z hz => ?_) fun w hw q => ?_
      · exact hΦleft _ (G.fst_mem_of_mem_figure hz).1
      · refine (hΦleft _ ?_).eq_of_nhds
        rw [support_eq_of_figure rfl rfl]
        exact Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩)
    have hfigR : G'.figure.map ((ψ.trans Φ) ∘ Sum.inr) = G'.figure.map D₀.j := by
      refine BordismFigure.map_congr (fun z hz => ?_) fun w hw q => ?_
      · exact hΦright _ (G'.fst_mem_of_mem_figure hz).1
      · refine (hΦright _ ?_).eq_of_nhds
        rw [support_eq_of_figure rfl rfl]
        exact Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩)
    refine ⟨ψ.trans Φ, ⟨(hψo).diffeomorph_trans hΦ,
      ⟨1, one_pos, fun p => (this.false p.2).elim⟩, hΦout⟩, ?_, ?_, hn⟩
    · exact ((congrArg Prod.fst hH₁).trans h₁).trans
        (congrArg₂ (· ∪ ·) (congrArg Prod.fst hfigL).symm (congrArg Prod.fst hfigR).symm)
    · exact ((congrArg Prod.snd hH₁).trans h₂).trans
        (congrArg₂ (· ∪ ·) (congrArg Prod.snd hfigL).symm (congrArg Prod.snd hfigR).symm)
  have key := fillingVector_of_union hZ hunion
  rw [← key]
  have hc : (diffeoTransport hZ σ.symm g.symm.preserves g.symm.image_marks
      (Or.inr g.symm.comap_lagrangian)).hom ≫ (diffeoTransport hZ σ hσ hσm (Or.inr hσL)).hom =
      𝟙 _ := by
    have h := diffeoTransport_trans hZ
      (R := baseSurface C Q.base₁)
      (S := (baseSurface C P.base₁).sum (baseSurface C P'.base₁)) (T := baseSurface C Q.base₁)
      (f := σ.symm) (g := σ)
      (e := Diffeomorph.refl (𝓡 2) (baseSurface C Q.base₁).surface.carrier ∞)
      (fun a => (σ.apply_symm_apply a).symm) g.symm.preserves g.symm.image_marks hσ hσm
      (SurfaceIso.refl _).preserves (SurfaceIso.refl _).image_marks
      (Or.inr g.symm.comap_lagrangian) (Or.inr hσL) (Or.inr (keepsLagrangian_refl _))
    exact (congrArg Iso.hom h).symm.trans
      (congrArg Iso.hom (diffeoTransport_refl hZ (fun _ => rfl) _ _ _))
  have h₃ : map (⟨outletBordism C Q, H, Q.weight⟩ : DecoratedCobordism E _) =
      map (⟨V, H₁, Q.weight⟩ : DecoratedCobordism E _) ≫
        (diffeoTransport hZ σ hσ hσm (Or.inr hσL)).hom := by
    rw [show map (⟨V, H₁, Q.weight⟩ : DecoratedCobordism E _) = _ from hmap Q.weight,
      Category.assoc, hc, Category.comp_id]
  simp only [fillingVector, h₃]
  rfl

end ShortProofs.SurgeryHQFT

end
