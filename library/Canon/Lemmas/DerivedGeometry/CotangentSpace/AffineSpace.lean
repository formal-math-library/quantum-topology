import Canon.Lemmas.DerivedGeometry.CotangentSpace.LineSelfIntersection
import Canon.Lemmas.DerivedGeometry.CotangentSpace.Products
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-!
# The cotangent space of affine space

The affine space with any set of coordinates is a product of affine lines, and its cotangent space
is the free module on the coordinates, in degree zero.  So it is not perfect when there are
infinitely many coordinates.

## Main results

* `MainEquivalence.isCotangentSpace_affineSpace`: the cotangent space.
* `MainEquivalence.nonempty_point_affineSpace`: the affine space has points over all algebras.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet DerivedGeometry LanglandsSpectral FurtherNotions
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open DerivedGeometry.Prestack (IsCotangentSpace)

noncomputable section

namespace MainEquivalence

variable (k : Type u) [CommRing k] (I : Type u)

instance hasProductsOfShape_over {B : SSet.{u + 1}} : HasProductsOfShape I (Over B) :=
  have : HasLimitsOfSize.{u, u} SSet.{u + 1} := inferInstance
  Over.ConstructProducts.over_product_of_widePullback

/-- The affine space with coordinates `I`, as a product of affine lines. -/
def affineSpace : Prestack k :=
  ⟨∏ᶜ fun _ : I => (affineLine k).obj,
    leftFibrations_of_isLimit (productIsProduct _) fun _ => (affineLine k).property⟩

variable {k I} {K : CommAlgCat.{u} k}

variable (K I) in
/-- The free module on the coordinates, as a complex in degree zero. -/
abbrev coordinateComplex : ChainComplex (ModuleCat.{u} K) ℤ :=
  (HomologicalComplex.single (ModuleCat.{u} K) (ComplexShape.down ℤ) 0).obj
    (ModuleCat.of K (I →₀ K))

/-- **The cotangent space of affine space** is free on the coordinates, at every point. -/
theorem isCotangentSpace_affineSpace {τ : (affineSpace k I).points _⦋0⦌}
    (hτ : (affineSpace k I).proj.app _ τ = pointVertex K) :
    IsCotangentSpace K (affineSpace k I) τ (coordinateComplex I K) := by
  refine isCotangentSpace_of_isLimit (Y := fun _ => affineLine k) (P := affineSpace k I)
    (productIsProduct fun _ : I => (affineLine k).obj) hτ (fun _ => rfl)
    (fun i => isCotangentSpace_affineLine ?_)
    (fun i => (HomologicalComplex.single _ _ 0).map (ModuleCat.ofHom (Finsupp.lsingle i)))
    (fun n T y => ?_) (fun n => ?_) ⟨0, fun n hn => ?_⟩
  · exact proj_app_map rfl hτ
  · obtain rfl | hn := eq_or_ne n 0
    · let e := HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) (0 : ℤ) (ModuleCat.of K K)
      let e' := HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) (0 : ℤ)
        (ModuleCat.of K (I →₀ K))
      have hs (i : I) : ModuleCat.ofHom (Finsupp.lsingle i) ≫
          ModuleCat.ofHom (Finsupp.lsum K fun i => (e.inv ≫ y i).hom) = e.inv ≫ y i :=
        ModuleCat.hom_ext (Finsupp.lsum_comp_lsingle _ _ _)
      have hj (i : I) : ((HomologicalComplex.single _ (ComplexShape.down ℤ) (0 : ℤ)).map
          (ModuleCat.ofHom (Finsupp.lsingle i))).f 0 =
            e.hom ≫ ModuleCat.ofHom (Finsupp.lsingle i) ≫ e'.inv :=
        HomologicalComplex.single_map_f_self _ _ _
      refine ⟨e'.hom ≫ ModuleCat.ofHom (Finsupp.lsum K fun i => (e.inv ≫ y i).hom), fun i => ?_,
        fun z hz => (Iso.inv_comp_eq _).1 (ModuleCat.hom_ext (Finsupp.lhom_ext' fun i => ?_))⟩
      · simp only [hj, Category.assoc, Iso.inv_hom_id_assoc, hs, Iso.hom_inv_id_assoc]
      · have h := hz i
        rw [hj, Category.assoc, Category.assoc, ← Iso.eq_inv_comp] at h
        exact congrArg ModuleCat.Hom.hom (h.trans (hs i).symm)
    · refine ⟨0, fun i => (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).eq_of_src _ _,
        fun z _ => (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).eq_of_src _ _⟩
  · obtain rfl | hn := eq_or_ne n 0
    · exact Projective.of_iso (HomologicalComplex.singleObjXSelf _ _ _).symm
        ((IsProjective.iff_projective (I →₀ K)).1 inferInstance)
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).projective
  · exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hn.ne

variable (k I) in
/-- The affine space has points: the origin, over all algebras. -/
theorem nonempty_point_affineSpace : Nonempty (Prestack.point k ⟶ affineSpace k I) := by
  obtain ⟨z, -⟩ := exists_point_affineLine (0 : k)
  exact ⟨ObjectProperty.homMk (Pi.lift fun _ => z.hom)⟩

/-- Over a field no complex of finite-dimensional spaces is the cotangent space when there are
infinitely many coordinates. -/
theorem not_finite_of_isCotangentSpace_affineSpace (hK : IsField K) [Infinite I]
    {τ : (affineSpace k I).points _⦋0⦌} {L : ChainComplex (ModuleCat.{u} K) ℤ}
    (hL : IsCotangentSpace K (affineSpace k I) τ L) : ¬ Module.Finite K (L.X 0) := by
  intro h
  let := hK.toField
  obtain ⟨e⟩ := nonempty_homotopyEquiv_of_isCotangentSpace hL (isCotangentSpace_affineSpace hL.1)
  have : Module.Finite K (L.cycles 0) := Module.Finite.of_injective (L.iCycles 0).hom
    ((ModuleCat.mono_iff_injective _).1 inferInstance)
  have : Module.Finite K (L.homology 0) := Module.Finite.of_surjective (L.homologyπ 0).hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)
  have : Module.Finite K (I →₀ K) := Module.Finite.equiv (e.toHomologyIso 0 ≪≫
    HomologicalComplex.singleObjHomologySelfIso _ 0 (ModuleCat.of K (I →₀ K))).toLinearEquiv
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := K) (ι := I))
  exact not_finite I

end MainEquivalence

end
