/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Operator
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Bordism
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.CGP.CylinderMap
import Canon.Lemmas.HQFT.StateSum.Cylinder.Construct

/-!
# Graph functors on cobordisms without ribbons

The map of a cobordism without ribbons only depends on the manifold, the parametrisations of its
two ends and the weight, and that of a cylinder is the identity.

## Main results

* `ShortProofs.SurgeryHQFT.isDiffeomorphic_plain`: collars do not matter.
* `ShortProofs.SurgeryHQFT.map_plain_natural`: naturality in diffeomorphisms.
* `ShortProofs.SurgeryHQFT.map_plain_cylinder`: the cylinder over an X-surface.
-/

open CategoryTheory MonoidalCategory DGGPR BordismB Manifold Set HQFT DefectTQFT
open DefectTQFT.SurgeryHQFT DefectTQFT.MappingCylinder InstantonFloer
open scoped Manifold ContDiff Topology

universe w v u v'

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  {S T S' T' : DecoratedSurface C}

/-- A diffeomorphism that respects the parametrisations of the ends identifies cobordisms without
ribbons of one weight, whatever their collars. -/
theorem isDiffeomorphic_plain {A B : DecoratedCobordism S T}
    (hA : A.graph.figure = (∅, ∅)) (hB : B.graph.figure = (∅, ∅)) (hw : A.weight = B.weight)
    (Φ : A.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.toBordismB.carrier)
    (hΦ : A.toBordismB.orientation.Preserves B.toBordismB.orientation Φ)
    (hin : ∀ y, Φ (A.toBordismB.inEnd y) = B.toBordismB.inEnd y)
    (hout : ∀ y, Φ (A.toBordismB.outEnd y) = B.toBordismB.outEnd y) : A.IsDiffeomorphic B := by
  obtain ⟨ψ, hψ⟩ := BordismB.equiv_of_boundary Φ hΦ hin hout
  refine ⟨ψ, hψ, ?_, hw⟩
  rw [hA, hB]
  exact Prod.ext (image_empty _) (image_empty _)

/-- The maps of cobordisms without ribbons are natural in diffeomorphisms of the cobordisms. -/
theorem map_plain_natural (hZ : IsGraphFunctor obj map μ ε) (hS : S.marks = ∅) (hT : T.marks = ∅)
    (hS' : S'.marks = ∅) (hT' : T'.marks = ∅) {W : BordismB S.surface T.surface}
    {W' : BordismB S'.surface T'.surface} {n n' : ℤ} (hn : n = n') (g : SurfaceIso S S')
    (h : SurfaceIso T T') (Φ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
    (hΦ : W.orientation.Preserves W'.orientation Φ)
    (hin : ∀ y, Φ (W.inEnd y) = W'.inEnd (g.toDiffeomorph y))
    (hout : ∀ y, Φ (W.outEnd y) = W'.outEnd (h.toDiffeomorph y)) :
    (operator hZ g).hom ≫ map (DecoratedCobordism.plain hS' hT' W' n') =
      map (DecoratedCobordism.plain hS hT W n) ≫ (operator hZ h).hom := by
  rw [← map_relabelIn hZ, ← map_relabelOut hZ]
  refine (hZ.map_congr _ _ (isDiffeomorphic_plain ?_ ?_ hn Φ hΦ (fun y => hin y) fun y => ?_)).symm
  · exact CobordismGraph.figure_withoutRibbons hS hT W
  · exact CobordismGraph.figure_withoutRibbons hS' hT' W'
  · exact (hout _).trans (congrArg W'.outEnd (h.toDiffeomorph.apply_symm_apply y))

/-- The identity operators act trivially on both sides. -/
theorem map_plain_congr (hZ : IsGraphFunctor obj map μ ε) (hS : S.marks = ∅) (hT : T.marks = ∅)
    {W W' : BordismB S.surface T.surface} (n : ℤ)
    (Φ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
    (hΦ : W.orientation.Preserves W'.orientation Φ) (hin : ∀ y, Φ (W.inEnd y) = W'.inEnd y)
    (hout : ∀ y, Φ (W.outEnd y) = W'.outEnd y) :
    map (DecoratedCobordism.plain hS hT W n) = map (DecoratedCobordism.plain hS hT W' n) :=
  hZ.map_congr _ _ (isDiffeomorphic_plain (CobordismGraph.figure_withoutRibbons hS hT W)
    (CobordismGraph.figure_withoutRibbons hS hT W') rfl Φ hΦ hin hout)

/-- A cylinder without ribbons acts by the identity. -/
theorem map_plain_bordismCylinder (hZ : IsGraphFunctor obj map μ ε) (hS : S.marks = ∅) :
    map (DecoratedCobordism.plain hS hS (BordismB.cylinder S.surface) 0) = 𝟙 (obj S) := by
  refine hZ.map_id S _ ⟨cylinderDiffeomorph S.surface, ?_, ?_, rfl⟩
  · exact CGP.isCylinderMap_cylinder S.surface
  · refine (CobordismGraph.figure_withoutRibbons hS hS _).trans (Prod.ext ?_ rfl)
    refine (eq_empty_of_forall_notMem ?_).symm
    rintro z ⟨p, hp, -⟩
    rw [hS] at hp
    exact hp

variable {X : Type v'} [TopologicalSpace X] {x : X} (M : XManifold.{0} X x 2)

/-- On the cylinder over an X-surface the orientation of the X-cobordism is the product
orientation. -/
theorem preserves_id_cylinderCobordism :
    (cobordismBordism M.cylinderCobordism).orientation.Preserves
      (BordismB.cylinder (toClosedSurface M)).orientation id := by
  set V := cobordismBordism M.cylinderCobordism
  set V' := BordismB.cylinder (toClosedSurface M)
  have hbot : ∀ y : M.M, V.inCollar (halfLineMk 0, y) = V'.inCollar (halfLineMk 0, y) := fun y =>
    (cobordismBordism_inCollar M.cylinderCobordism y).trans
      (OrientedCylinder.inEnd_cylinder (toClosedSurface M) y).symm
  obtain ⟨Ψ, ε, hε, hnear, -, hor⟩ := exists_diffeomorph_comp_collar_eq
    V.isLocalDiffeomorph_inCollar V.injective_inCollar V'.isLocalDiffeomorph_inCollar
    V'.injective_inCollar hbot
  have hbase : ∀ y : M.M, V.orientation.PreservesAt V'.orientation id
      (V.inCollar (halfLineMk 0, y)) := by
    intro y
    have hd := V'.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (by simp) (halfLineMk 0, y)
    have hd' := Ψ.symm.mdifferentiable (by simp) (V'.inCollar (halfLineMk 0, y))
    have h := ((hor _ _ V'.preserves_inCollar).diffeomorph_symm
      (V'.inCollar (halfLineMk 0, y))).comp (V'.preserves_inCollar (halfLineMk 0, y)) hd' hd
    refine (V.preserves_inCollar (halfLineMk 0, y)).of_comp_right (h.congr_of_eventuallyEq ?_)
      mdifferentiableAt_id
      (V.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (by simp) _)
    have hc : Continuous fun p : EuclideanHalfSpace 1 × M.M => halfLineCoord p.1 :=
      continuous_halfLineCoord.comp continuous_fst
    have h0 : ∀ᶠ p in 𝓝 ((halfLineMk 0, y) : EuclideanHalfSpace 1 × M.M), halfLineCoord p.1 < ε :=
      hc.continuousAt.eventually_lt_const
        (show halfLineCoord (halfLineMk 0) < ε by rwa [halfLineCoord_mk_of_nonneg le_rfl])
    filter_upwards [h0] with p hp
    exact Ψ.toEquiv.symm_apply_eq.2 (hnear p hp).symm
  refine fun q : OrientedCylinder.Space 2 M.M => ?_
  obtain ⟨t, m, rfl⟩ : ∃ t m, M.slice t m = q :=
    ⟨(ProdOverHalfSpace.toProd (m := 2) q).1, (ProdOverHalfSpace.toProd (m := 2) q).2, rfl⟩
  have hU : IsPreconnected (range fun s : Icc (0 : ℝ) 1 => M.slice s m) :=
    isPreconnected_range ((ModelChange.homeomorph _ _ _).continuous.comp
      (continuous_id.prodMk continuous_const))
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (n := ∞) (by simp) hU
    (o := V.orientation) (o' := V'.orientation)
    (fun p _ => (Diffeomorph.refl (𝓡∂ (2 + 1)) V.carrier ∞).isLocalDiffeomorph p)
    (x₀ := M.slice ⊥ m) ⟨⊥, rfl⟩ ?_ ⟨t, rfl⟩
  have e : V.inCollar (halfLineMk 0, m) = M.slice ⊥ m :=
    cobordismBordism_inCollar M.cylinderCobordism m
  exact e ▸ hbase m

/-- The cylinder over an X-surface acts by the identity. -/
theorem map_plain_cylinder (hZ : IsGraphFunctor obj map μ ε)
    {L : Submodule ℝ (AlgebraicTopology.singularCohomologyB ℝ M.M ℝ 1)}
    (hL : (toClosedSurface M).IsLagrangianB L) :
    map (DecoratedCobordism.plain (C := C)
      (S := DecoratedSurface.ofExtended ⟨toClosedSurface M, L, hL⟩)
      (S' := DecoratedSurface.ofExtended ⟨toClosedSurface M, L, hL⟩) rfl rfl
      (cobordismBordism M.cylinderCobordism) 0) = 𝟙 (obj _) := by
  refine Eq.trans (map_plain_congr hZ rfl rfl 0 (W' := BordismB.cylinder (toClosedSurface M))
    (Diffeomorph.refl (𝓡∂ (2 + 1)) _ ∞) (preserves_id_cylinderCobordism M) (fun y => ?_)
    fun y => ?_) (map_plain_bordismCylinder hZ rfl)
  · exact (cobordismBordism_inCollar M.cylinderCobordism y).trans
      (OrientedCylinder.inEnd_cylinder (toClosedSurface M) y).symm
  · exact (cobordismBordism_outCollar M.cylinderCobordism y).trans
      (OrientedCylinder.outEnd_cylinder (toClosedSurface M) y).symm

end ShortProofs.SurgeryHQFT

end
