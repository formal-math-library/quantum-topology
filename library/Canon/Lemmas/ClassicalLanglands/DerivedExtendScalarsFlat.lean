import Canon.ClassicalLanglands.DerivedExtendScalars
import Canon.Lemmas.ClassicalLanglands.BoundedAboveResolution
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.BaseChange
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Derived extension of scalars of bounded above complexes of flat modules

For a bounded above complex `K` of flat modules, `- ⊗^L_A A'` is computed by termwise extension
of scalars: if `ψ : K ⟶ L` is linear over `φ : A ⟶ A'` and `K ⊗_A A' ⟶ L` is a
quasi-isomorphism, then `K ⊗^L_A A' ⟶ L` is an isomorphism in the derived category.

## Main results

* `ModuleCat.isIso_homEquiv_symm_of_flat`: the statement for complexes.
* `ModuleCat.isIso_homEquiv_symm_of_flat_of_iso`: the statement transported along isomorphisms
  in the derived categories.
-/

universe w w' u

open CategoryTheory Limits

namespace ModuleCat

variable {A A' : CommRingCat.{u}} (φ : A ⟶ A') [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} A')]

local instance extendScalars_additive_of_adj : (extendScalars.{u, u, u} φ.hom).Additive :=
  (extendRestrictScalarsAdj.{u, u, u} φ.hom).left_adjoint_additive

/-- On a K-projective complex `P`, the map `P ⊗^L_A A' ⟶ P ⊗_A A'` adjunct to the unit is an
isomorphism. -/
theorem isIso_homEquiv_symm_derivedUnitAt (P : CochainComplex (ModuleCat.{u} A) ℤ)
    [P.IsKProjective] :
    IsIso (((derivedExtendScalarsAdj φ).homEquiv _ _).symm
      ((extendRestrictScalarsAdj φ.hom).derivedUnitAt P)) := by
  let adj := derivedExtendScalarsAdj φ
  let η := (extendRestrictScalarsAdj φ.hom).derivedUnitAt P
  have hη := (extendRestrictScalarsAdj φ.hom).bijective_derivedUnitAt_comp P
  obtain ⟨b, hb⟩ := (hη ((derivedExtendScalars φ).obj (DerivedCategory.Q.obj P))).surjective
    (adj.homEquiv _ _ (𝟙 _))
  refine ⟨b, ?_, ?_⟩
  · apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
    exact hb
  · apply (hη _).injective
    change η ≫ (restrictScalars.{u} φ.hom).mapDerivedCategory.map
      (b ≫ (adj.homEquiv _ _).symm η) = η ≫ _
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Functor.map_comp, ← Category.assoc]
    refine (congrArg (· ≫ _) hb).trans ?_
    rw [← adj.homEquiv_naturality_right, Category.id_comp]
    exact Equiv.apply_symm_apply _ _

/-- If a map `ψ` from a bounded above complex of flat modules to the restriction of `L` has a
quasi-isomorphism as adjunct in the category of complexes, its adjunct in the derived category is
an isomorphism `K ⊗^L_A A' ⟶ L`. -/
theorem isIso_homEquiv_symm_of_flat {K : CochainComplex (ModuleCat.{u} A) ℤ}
    {L : CochainComplex (ModuleCat.{u} A') ℤ} (n : ℤ) [K.IsStrictlyLE n]
    (hK : ∀ i, Module.Flat A (K.X i))
    (ψ : K ⟶ ((restrictScalars.{u} φ.hom).mapHomologicalComplex _).obj L)
    [QuasiIso ((extendRestrictScalarsAdj φ.hom).transposeComplexHom ψ)] :
    IsIso (((derivedExtendScalarsAdj φ).homEquiv _ _).symm
      (DerivedCategory.Q.map ψ ≫
        (restrictScalars.{u} φ.hom).mapDerivedCategoryFactors.inv.app L)) := by
  obtain ⟨P, p, _, hP, _⟩ := K.exists_quasiIso_projective_of_isStrictlyLE n
  have := CochainComplex.isKProjective_of_projective P n
  have hPflat (i : ℤ) : Module.Flat A (P.X i) := by
    have := (IsProjective.iff_projective _).2 (hP i)
    infer_instance
  have : QuasiIso (((extendScalars.{u} φ.hom).mapHomologicalComplex (ComplexShape.up ℤ)).map p) :=
    CochainComplex.quasiIso_map_extendScalars φ.hom p n hPflat hK
  have h : (extendRestrictScalarsAdj φ.hom).transposeComplexHom (p ≫ ψ) =
      ((extendScalars.{u} φ.hom).mapHomologicalComplex _).map p ≫
        (extendRestrictScalarsAdj φ.hom).transposeComplexHom ψ := by
    ext i : 1
    exact (extendRestrictScalarsAdj φ.hom).homEquiv_naturality_left_symm _ _
  have : QuasiIso ((extendRestrictScalarsAdj φ.hom).transposeComplexHom (p ≫ ψ)) := by
    rw [h]; infer_instance
  have := isIso_homEquiv_symm_derivedUnitAt φ P
  have hP' : IsIso (((derivedExtendScalarsAdj φ).homEquiv _ _).symm
      (DerivedCategory.Q.map (p ≫ ψ) ≫
        (restrictScalars.{u} φ.hom).mapDerivedCategoryFactors.inv.app L)) := by
    have e := (extendRestrictScalarsAdj φ.hom).derivedUnitAt_comp
      ((extendRestrictScalarsAdj φ.hom).transposeComplexHom (p ≫ ψ))
    rw [Adjunction.untranspose_transpose] at e
    rw [← e, Adjunction.homEquiv_naturality_right_symm]
    infer_instance
  rw [Functor.map_comp, Category.assoc, Adjunction.homEquiv_naturality_left_symm] at hP'
  exact IsIso.of_isIso_comp_left
    ((derivedExtendScalars φ).map (DerivedCategory.Q.map p)) _

/-- `isIso_homEquiv_symm_of_flat` for objects isomorphic to the complexes in the derived
categories. -/
theorem isIso_homEquiv_symm_of_flat_of_iso {K : CochainComplex (ModuleCat.{u} A) ℤ}
    {L : CochainComplex (ModuleCat.{u} A') ℤ} (n : ℤ) [K.IsStrictlyLE n]
    (hK : ∀ i, Module.Flat A (K.X i))
    (ψ : K ⟶ ((restrictScalars.{u} φ.hom).mapHomologicalComplex _).obj L)
    [QuasiIso ((extendRestrictScalarsAdj φ.hom).transposeComplexHom ψ)]
    {X : DerivedCategory (ModuleCat.{u} A)} {Y : DerivedCategory (ModuleCat.{u} A')}
    (eX : DerivedCategory.Q.obj K ≅ X) (eY : DerivedCategory.Q.obj L ≅ Y)
    (t : X ⟶ (restrictScalars.{u} φ.hom).mapDerivedCategory.obj Y)
    (ht : eX.hom ≫ t = DerivedCategory.Q.map ψ ≫
      (restrictScalars.{u} φ.hom).mapDerivedCategoryFactors.inv.app L ≫
        (restrictScalars.{u} φ.hom).mapDerivedCategory.map eY.hom) :
    IsIso (((derivedExtendScalarsAdj φ).homEquiv _ _).symm t) := by
  have := isIso_homEquiv_symm_of_flat φ n hK ψ
  rw [← Category.assoc, ← Iso.eq_inv_comp] at ht
  rw [ht, Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm]
  infer_instance

end ModuleCat
