/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Spaces

/-!
# Graphs read through diffeomorphisms of the ends

A graph in a bordism, read through a diffeomorphism of one end that carries orientations and
marked points, has the map of the graph composed with the transport of the diffeomorphism.

## Main results

* `DefectTQFT.SurgeryHQFT.exists_relabelIn`: the incoming end.
* `DefectTQFT.SurgeryHQFT.exists_relabelOut`: the outgoing end.
-/

open CategoryTheory MonoidalCategory DGGPR BordismB
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

open MappingCylinder

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε) {R S T U : DecoratedSurface C}
  {W : BordismB S.surface T.surface}

include hZ

/-- The incoming end read through a diffeomorphism composes with its transport. -/
theorem exists_relabelIn (f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hf : R.surface.orientation.Preserves S.surface.orientation f)
    (hm : MarkedPoint.map f '' R.marks = S.marks)
    (h : IgnoresWeights map ∨ KeepsLagrangian R S f) (G : CobordismGraph (S := S) (S' := T) W) :
    ∃ G' : CobordismGraph (S := R) (S' := T) (W.relabelIn f hf),
      G'.figure = G.figure ∧ G'.support = G.support ∧ ∀ n,
        map ⟨W.relabelIn f hf, G', n⟩ = (diffeoTransport hZ f hf hm h).hom ≫ map ⟨W, G, n⟩ := by
  unfold diffeoTransport
  split_ifs with hw
  · let g := pushIso f hf hm
    let G₁ : CobordismGraph (S := rechoose S _ (isLagrangianB_comap R S f hf)) (S' := T) W :=
      rereadGraph (hL := isLagrangianB_comap R S f hf) (L' := T.lagrangian)
        (hL' := T.isLagrangian) G
    refine ⟨G₁.relabelIn g, rfl, (G₁.support_relabelIn g).trans rfl, fun n => ?_⟩
    have hr := MappingCylinder.map_reread hZ hw _ (isLagrangianB_comap R S f hf) T.lagrangian
      T.isLagrangian ⟨W, G, n⟩ (SurfaceIso.refl S).image_marks (SurfaceIso.refl T).image_marks
      (SurfaceIso.refl S).preserves (SurfaceIso.refl T).preserves
    let M₁ : DecoratedCobordism (rechoose S _ (isLagrangianB_comap R S f hf)) T := ⟨W, G₁, n⟩
    refine (map_relabelIn hZ M₁ g).trans ?_
    rw [show map M₁ = _ from hr]
    erw [freeOperator_refl hZ hw (S := T) (SurfaceIso.refl T).image_marks
      (SurfaceIso.refl T).preserves]
    erw [Category.comp_id]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine congrArg (· ≫ map ⟨W, G, n⟩) ?_
    rw [← freeOperator_surfaceIso hZ hw g]
    exact (congrArg Iso.hom (freeOperator_trans hZ hw (R := R) (S := rechoose S _ (isLagrangianB_comap R S f hf)) (T := S)
      (f := f) (h := Diffeomorph.refl _ _ _) hf (SurfaceIso.refl S).preserves hm
      (SurfaceIso.refl S).image_marks (f.trans_refl.symm ▸ hf) (f.trans_refl.symm ▸ hm))).symm.trans
      (congrArg Iso.hom (by congr 1))
  · let g : SurfaceIso R S := ⟨f, hf, hm, h.resolve_left hw⟩
    exact ⟨G.relabelIn g, rfl, G.support_relabelIn g, fun n => map_relabelIn hZ ⟨W, G, n⟩ g⟩

/-- The outgoing end read through a diffeomorphism composes with its transport. -/
theorem exists_relabelOut (f : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.surface.carrier)
    (hf : T.surface.orientation.Preserves U.surface.orientation f)
    (hm : MarkedPoint.map f '' T.marks = U.marks)
    (h : IgnoresWeights map ∨ KeepsLagrangian T U f) (G : CobordismGraph (S := S) (S' := T) W) :
    ∃ G' : CobordismGraph (S := S) (S' := U) (W.relabelOut f hf),
      G'.figure = G.figure ∧ G'.support = G.support ∧ ∀ n,
        map ⟨W.relabelOut f hf, G', n⟩ = map ⟨W, G, n⟩ ≫ (diffeoTransport hZ f hf hm h).hom := by
  unfold diffeoTransport
  split_ifs with hw
  · let g := pushIso f hf hm
    let G₁ := G.relabelOut g
    let U₁ := rechoose U _ (isLagrangianB_comap T U f hf)
    let G' : CobordismGraph (S := S) (S' := U) (W.relabelOut f hf) :=
      rereadGraph (S := S) (T := U₁) (L := S.lagrangian) (hL := S.isLagrangian)
        (L' := U.lagrangian) (hL' := U.isLagrangian) G₁
    refine ⟨G', rfl, Eq.trans rfl (G.support_relabelOut g), fun n => ?_⟩
    have hr := MappingCylinder.map_reread hZ hw S.lagrangian S.isLagrangian (T := U₁) U.lagrangian
      U.isLagrangian ⟨W.relabelOut f hf, G₁, n⟩ (SurfaceIso.refl S).image_marks
      (SurfaceIso.refl (rechoose U _ (isLagrangianB_comap T U f hf))).image_marks
      (SurfaceIso.refl S).preserves
      (SurfaceIso.refl (rechoose U _ (isLagrangianB_comap T U f hf))).preserves
    refine (show map ⟨W.relabelOut f hf, G', n⟩ = _ from hr).trans ?_
    erw [freeOperator_refl hZ hw (S := S) (SurfaceIso.refl S).image_marks
      (SurfaceIso.refl S).preserves]
    erw [Category.id_comp, show map (S := S) (T := U₁) ⟨W.relabelOut f hf, G₁, n⟩ = _ from map_relabelOut hZ ⟨W, G, n⟩ g]
    refine (Category.assoc _ _ _).trans ?_
    refine congrArg (map ⟨W, G, n⟩ ≫ ·) ?_
    rw [← freeOperator_surfaceIso hZ hw g]
    exact (congrArg Iso.hom (freeOperator_trans hZ hw (R := T) (S := rechoose U _ (isLagrangianB_comap T U f hf)) (T := U)
      (f := f) (h := Diffeomorph.refl _ _ _) hf (SurfaceIso.refl U).preserves hm
      (SurfaceIso.refl U).image_marks (f.trans_refl.symm ▸ hf) (f.trans_refl.symm ▸ hm))).symm.trans
      (congrArg Iso.hom (by congr 1))
  · let g : SurfaceIso T U := ⟨f, hf, hm, h.resolve_left hw⟩
    exact ⟨G.relabelOut g, rfl, G.support_relabelOut g, fun n => map_relabelOut hZ ⟨W, G, n⟩ g⟩

end DefectTQFT.SurgeryHQFT

end
