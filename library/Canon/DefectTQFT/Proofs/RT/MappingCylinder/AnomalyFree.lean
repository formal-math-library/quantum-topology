/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Operator

/-!
# Mapping cylinders without anomaly

In a graph functor whose maps do not depend on the weight the Lagrangian subspaces do not matter:
changing them is an isomorphism of spaces, through which every cobordism is read, and all
diffeomorphisms carrying the marked points act by isomorphisms that compose with no scalar.

## Main definitions

* `DefectTQFT.MappingCylinder.freeOperator`: the isomorphism of a diffeomorphism.

## Main results

* `DefectTQFT.MappingCylinder.map_reread_gluing`: gluings, read with any Lagrangian subspaces.
* `DefectTQFT.MappingCylinder.map_reread`: a cobordism read with other Lagrangian subspaces.
* `DefectTQFT.MappingCylinder.freeOperator_trans`, `freeOperator_refl`, `freeOperator_sum`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe w v u

namespace DefectTQFT.MappingCylinder

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)
  (hfree : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (n : ℤ),
    map (reweight M n) = map M)
  {R S T S' T' : DecoratedSurface C}

include hZ hfree

/-- A gluing, read with any Lagrangian subspaces on the three surfaces, goes to the composite. -/
theorem map_reread_gluing {M : DecoratedCobordism R S} {N : DecoratedCobordism S T}
    {Y : DecoratedCobordism R T} (h : M.IsGluing N Y)
    (L : Submodule ℝ (singularCohomologyB ℝ R.surface.carrier ℝ 1)) (hL : R.surface.IsLagrangianB L)
    (L' : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL' : S.surface.IsLagrangianB L')
    (L'' : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1))
    (hL'' : T.surface.IsLagrangianB L'') :
    map (reread L hL L'' hL'' Y) = map (reread L hL L' hL' M) ≫ map (reread L' hL' L'' hL'' N) := by
  obtain ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, β, hβ, -⟩ := h
  let Y₀ := reweight (reread L hL L'' hL'' Y)
    (M.weight + N.weight - β.maslovIndexB (M.toBordismB.pushLagrangian L) L'
      (N.toBordismB.pullLagrangian L''))
  have hY₀ : (reread L hL L' hL' M).IsGluing (reread L' hL' L'' hL'' N) Y₀ :=
    ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, β, hβ, rfl⟩
  rw [← hfree (reread L hL L'' hL'' Y), hZ.map_comp _ _ Y₀ hY₀]

/-- The cylinders of diffeomorphisms compose with no scalar. -/
theorem map_comp_cylinders_free {A : DecoratedCobordism R S} {B : DecoratedCobordism S T}
    {Y : DecoratedCobordism R T}
    {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {h : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : R.surface.orientation.Preserves S.surface.orientation f)
    (hh : S.surface.orientation.Preserves T.surface.orientation h)
    (hmf : MarkedPoint.map f '' R.marks = S.marks) (hmh : MarkedPoint.map h '' S.marks = T.marks)
    (hA : A.IsMappingCylinder f) (hB : B.IsMappingCylinder h)
    (hY : Y.IsMappingCylinder (f.trans h)) : map A ≫ map B = map Y := by
  rw [map_comp_cylinders hZ (c := 1) (fun M n => by rw [one_zpow, Units.val_one, one_smul, hfree])
    hf hh hmf hmh hA hB hY, one_zpow, Units.val_one, one_smul]

/-- The isomorphism of spaces of a diffeomorphism carrying orientation and marked points, whatever
the Lagrangian subspaces. -/
def freeOperator (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) : obj S ≅ obj T where
  hom := map (exists_cylinder f hf hm).choose
  inv := map (exists_cylinder f.symm (pushIso f hf hm).symm.preserves
    (pushIso f hf hm).symm.image_marks).choose
  hom_inv_id := by
    obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl S
    rw [map_comp_cylinders_free hZ hfree (f := f) (h := f.symm) hf
      (pushIso f hf hm).symm.preserves hm (pushIso f hf hm).symm.image_marks
      (exists_cylinder f hf hm).choose_spec
      (exists_cylinder (S := T) (T := S) f.symm (pushIso f hf hm).symm.preserves
        (pushIso f hf hm).symm.image_marks).choose_spec (f.self_trans_symm ▸ hI)]
    exact hZ.map_id S I hI
  inv_hom_id := by
    obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl T
    rw [map_comp_cylinders_free hZ hfree (f := f.symm) (h := f) (R := T) (S := S) (T := T)
      (pushIso f hf hm).symm.preserves hf (pushIso f hf hm).symm.image_marks hm
      (exists_cylinder (S := T) (T := S) f.symm (pushIso f hf hm).symm.preserves
        (pushIso f hf hm).symm.image_marks).choose_spec
      (exists_cylinder f hf hm).choose_spec (f.symm_trans_self ▸ hI)]
    exact hZ.map_id T I hI

/-- Every mapping cylinder has the map of the isomorphism. -/
theorem map_eq_freeOperator {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) {A : DecoratedCobordism S T}
    (hA : A.IsMappingCylinder f) : map A = (freeOperator hZ hfree f hf hm).hom :=
  map_eq_of_isMappingCylinder hZ hA (exists_cylinder f hf hm).choose_spec

/-- An isomorphism of decorated surfaces acts by its operator. -/
theorem freeOperator_surfaceIso (g : SurfaceIso S T) :
    freeOperator hZ hfree g.toDiffeomorph g.preserves g.image_marks = operator hZ g :=
  Iso.ext (map_eq_operator hZ (exists_cylinder _ g.preserves g.image_marks).choose_spec)

/-- The identity acts trivially. -/
theorem freeOperator_refl (hm : MarkedPoint.map (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ''
      S.marks = S.marks)
    (hf : S.surface.orientation.Preserves S.surface.orientation
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)) :
    freeOperator hZ hfree _ hf hm = Iso.refl (obj S) := by
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl S
  exact Iso.ext ((map_eq_freeOperator hZ hfree hf hm hI).symm.trans (hZ.map_id S I hI))

/-- Composites act by composites. -/
theorem freeOperator_trans {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {h : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : R.surface.orientation.Preserves S.surface.orientation f)
    (hh : S.surface.orientation.Preserves T.surface.orientation h)
    (hmf : MarkedPoint.map f '' R.marks = S.marks) (hmh : MarkedPoint.map h '' S.marks = T.marks)
    (hfh : R.surface.orientation.Preserves T.surface.orientation (f.trans h))
    (hmfh : MarkedPoint.map (f.trans h) '' R.marks = T.marks) :
    freeOperator hZ hfree (f.trans h) hfh hmfh =
      freeOperator hZ hfree f hf hmf ≪≫ freeOperator hZ hfree h hh hmh :=
  Iso.ext (map_comp_cylinders_free hZ hfree hf hh hmf hmh (exists_cylinder f hf hmf).choose_spec
    (exists_cylinder h hh hmh).choose_spec (exists_cylinder _ hfh hmfh).choose_spec).symm

/-- A cobordism read with other Lagrangian subspaces is conjugated by the changes of subspace. -/
theorem map_reread (L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1))
    (hL : S.surface.IsLagrangianB L)
    (L' : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1))
    (hL' : T.surface.IsLagrangianB L') (M : DecoratedCobordism S T)
    (hS : MarkedPoint.map (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) '' S.marks = S.marks)
    (hT : MarkedPoint.map (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞) '' T.marks = T.marks)
    (hS' : S.surface.orientation.Preserves S.surface.orientation
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞))
    (hT' : T.surface.orientation.Preserves T.surface.orientation
      (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞)) :
    map (reread L hL L' hL' M) =
      (freeOperator hZ hfree (S := rechoose S L hL) (T := S) (Diffeomorph.refl _ _ _) hS' hS).hom ≫
        map M ≫
        (freeOperator hZ hfree (S := T) (T := rechoose T L' hL') (Diffeomorph.refl _ _ _)
          hT' hT).hom := by
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl T
  obtain ⟨J, -, hJ⟩ := DecoratedCobordism.exists_isMappingCylinder_refl S
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M I
  obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing J X
  obtain ⟨ψ, hψ, hfig, hw⟩ :=
    (DecoratedCobordism.refl_gluing hJ hY).trans (DecoratedCobordism.gluing_refl hI hX)
  have hYM : (reread L hL L' hL' Y).IsDiffeomorphic (reread L hL L' hL' M) := ⟨ψ, hψ, hfig, hw⟩
  rw [← hZ.map_congr _ _ hYM,
    map_reread_gluing hZ hfree hY L hL S.lagrangian S.isLagrangian L' hL',
    map_reread_gluing hZ hfree hX S.lagrangian S.isLagrangian T.lagrangian T.isLagrangian L' hL']
  have hJ' : DecoratedCobordism.IsMappingCylinder (S := rechoose S L hL)
      (S' := rechoose S S.lagrangian S.isLagrangian) (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      (reread L hL S.lagrangian S.isLagrangian J) := hJ
  have hI' : DecoratedCobordism.IsMappingCylinder (S := rechoose T T.lagrangian T.isLagrangian)
      (S' := rechoose T L' hL') (Diffeomorph.refl (𝓡 2) T.surface.carrier ∞)
      (reread T.lagrangian T.isLagrangian L' hL' I) := hI
  rw [map_eq_freeOperator hZ hfree (S := rechoose S L hL) (T := rechoose S S.lagrangian _) hS' hS
      hJ',
    map_eq_freeOperator hZ hfree (S := rechoose T T.lagrangian _) (T := rechoose T L' hL') hT' hT
      hI']
  rfl

/-- On a disjoint union the isomorphisms act by tensor products. -/
theorem freeOperator_sum {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {h : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks)
    (hh : S'.surface.orientation.Preserves T'.surface.orientation h)
    (hm' : MarkedPoint.map h '' S'.marks = T'.marks)
    (hfh : (S.sum S').surface.orientation.Preserves (T.sum T').surface.orientation
      (ClosedOrientedManifold.sumCongr f h))
    (hmm : MarkedPoint.map (S' := (T.sum T').surface) (ClosedOrientedManifold.sumCongr f h) ''
      (S.sum S').marks = (T.sum T').marks) :
    ((freeOperator hZ hfree f hf hm).hom ⊗ₘ (freeOperator hZ hfree h hh hm').hom) ≫ (μ T T').hom =
      (μ S S').hom ≫ (freeOperator hZ hfree (S := S.sum S') (T := T.sum T')
        (ClosedOrientedManifold.sumCongr f h) hfh hmm).hom := by
  obtain ⟨A, hA⟩ := exists_cylinder f hf hm
  obtain ⟨B, hB⟩ := exists_cylinder h hh hm'
  obtain ⟨V, -, hV⟩ := DecoratedCobordism.exists_isDisjointUnion A B
  obtain ⟨Y, hY⟩ := exists_cylinder (S := S.sum S') (T := T.sum T')
    (ClosedOrientedManifold.sumCongr f h) hfh hmm
  rw [← map_eq_freeOperator hZ hfree hf hm hA, ← map_eq_freeOperator hZ hfree hh hm' hB,
    ← map_eq_freeOperator hZ hfree (S := S.sum S') (T := T.sum T') hfh hmm hY,
    hZ.μ_natural A B V hV,
    hZ.map_congr V Y (hV.isDiffeomorphic_congr (DecoratedCobordism.isDiffeomorphic_refl A)
      (DecoratedCobordism.isDiffeomorphic_refl B) (hA.isDisjointUnion hB hY))]

omit hZ hfree [MonoidalCategory C] [RightRigidCategory C] [Category.{v} C] in
/-- The hypotheses of `freeOperator_sum` on the union follow from those on the summands. -/
theorem preserves_image_marks_sum {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {h : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks)
    (hh : S'.surface.orientation.Preserves T'.surface.orientation h)
    (hm' : MarkedPoint.map h '' S'.marks = T'.marks) :
    (S.sum S').surface.orientation.Preserves (T.sum T').surface.orientation
        (ClosedOrientedManifold.sumCongr f h) ∧
      MarkedPoint.map (S' := (T.sum T').surface) (ClosedOrientedManifold.sumCongr f h) ''
        (S.sum S').marks = (T.sum T').marks :=
  ⟨ClosedOrientedManifold.preserves_sumCongr hf hh,
    ((pushIso f hf hm).sumCongr (pushIso h hh hm')).image_marks⟩

end DefectTQFT.MappingCylinder

end
