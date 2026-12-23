import Canon.DerivedGeometry.QuasiSmooth.Basic
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.SheafHomology
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.SmoothCharts
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.UnitForms

/-!
# Canonical sheaves of dimension zero

The forms of degree zero are the functions, so the canonical sheaf of dimension zero is trivial on
affine opens, compatibly with the restriction maps.  The structure sheaf is one exactly on smooth
schemes of dimension zero.

## Main results

* `DerivedGeometry.Prestack.IsCanonicalSheafInDegree.exists_trivialisation`
* `DerivedGeometry.Prestack.isCanonicalSheafInDegree_structureSheaf_zero_iff`
-/

universe u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The forms of degree zero are the functions. -/
theorem zeroEquiv_canonicalModuleMap {R S : Type u} [CommRing R] [CommRing S] [Algebra k R]
    [Algebra k S] (f : R →ₐ[k] S) (x : canonicalModule k R 0) :
    exteriorPower.zeroEquiv S Ω[S⁄k] (canonicalModuleMap f 0 x) =
      f (exteriorPower.zeroEquiv R Ω[R⁄k] x) := by
  let p : canonicalModule k R 0 →ₛₗ[f.toRingHom] S :=
    { toFun := fun x => exteriorPower.zeroEquiv S Ω[S⁄k] (canonicalModuleMap f 0 x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by rw [LinearMap.map_smulₛₗ, map_smul] }
  let q : canonicalModule k R 0 →ₛₗ[f.toRingHom] S :=
    { toFun := fun x => f (exteriorPower.zeroEquiv R Ω[R⁄k] x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by rw [map_smul, smul_eq_mul, map_mul]; rfl }
  refine canonicalModuleMap_ext (p := p) (q := q) (fun v => ?_) x
  show exteriorPower.zeroEquiv S Ω[S⁄k] (canonicalModuleMap f 0 _) =
    f (exteriorPower.zeroEquiv R Ω[R⁄k] _)
  rw [canonicalModuleMap_ιMulti, exteriorPower.zeroEquiv_ιMulti, exteriorPower.zeroEquiv_ιMulti,
    map_one]

/-- The constant function one is kept by every map. -/
theorem canonicalModuleMap_zeroForm {R S : Type u} [CommRing R] [CommRing S] [Algebra k R]
    [Algebra k S] (f : R →ₐ[k] S) :
    canonicalModuleMap f 0 ((exteriorPower.zeroEquiv R Ω[R⁄k]).symm 1) =
      (exteriorPower.zeroEquiv S Ω[S⁄k]).symm 1 := by
  rw [LinearEquiv.eq_symm_apply, zeroEquiv_canonicalModuleMap, LinearEquiv.apply_symm_apply,
    map_one]

/-- It generates the forms of degree zero freely. -/
theorem bijective_smul_zeroForm (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M]
    [Module R M] : Function.Bijective fun r : R => r • (exteriorPower.zeroEquiv R M).symm 1 := by
  refine (congrArg Function.Bijective (funext fun r => ?_)).mp
    (exteriorPower.zeroEquiv R M).symm.bijective
  rw [← map_smul, smul_eq_mul, mul_one]

namespace Prestack

variable [Algebra ℚ k] {Y : Prestack k} {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {n : ℤ}

/-- The canonical sheaf of dimension zero is trivial on affine opens, compatibly with the
restriction maps. -/
theorem IsCanonicalSheafInDegree.exists_trivialisation (h : IsCanonicalSheafInDegree Y 0 n F) :
    ∃ θ : ∀ y : AffineChart Y, (sheafHomologyAt F n y.1).module ≃ₗ[(sheafHomologyAt F n y.1).ring]
        (sheafHomologyAt F n y.1).ring,
      ∀ (y y' : AffineChart Y) (e : SSet.Edge y.1 y'.1) c,
        θ y' ((restrictHomology F n e).map c) = (restrictHomology F n e).ring.hom (θ y c) := by
  obtain ⟨-, θ, hθ⟩ := hasCanonicalHomology_iff.1 h.2
  refine ⟨fun y => (θ y.1 y.2).trans (exteriorPower.zeroEquiv _ _), fun y y' e c => ?_⟩
  exact (congrArg (exteriorPower.zeroEquiv _ _) (hθ y.1 y'.1 y.2 y'.2 e c)).trans
    (zeroEquiv_canonicalModuleMap _ _)

variable (Y) in
/-- **The structure sheaf is the canonical sheaf of dimension zero** of the smooth schemes of that
dimension. -/
theorem isCanonicalSheafInDegree_structureSheaf_zero_iff :
    IsCanonicalSheafInDegree Y 0 0 (structureSheaf Y) ↔ IsSmoothOfDimension Y 0 := by
  refine and_iff_left_of_imp fun h => ?_
  have hsec : sheafSection (structureSheaf Y) = dgPoints.algebra Y ≫ unitSection k :=
    (InfinityCat.homVertexEquiv _ _).symm_apply_apply _
  rw [hsec]
  refine hasCanonicalHomology_unitSection_of_generators _ _ (fun y hy m hm => ?_)
    (fun y _ => (exteriorPower.zeroEquiv _ _).symm 1) (fun y _ => bijective_smul_zeroForm _ _)
    fun y y' _ _ _ φ _ => canonicalModuleMap_zeroForm _
  refine subsingleton_of_forall_eq 0 fun c => ?_
  obtain ⟨c, rfl⟩ := CommDGAlgCat.toHomologyModule_surjective _ c
  exact (CommDGAlgCat.toHomologyModule_eq_zero_iff c).2
    (((isSmoothOfDimension_iff_charts.1 h).2.2 ⟨y, hy⟩).1 m hm c.2)

end Prestack

end DerivedGeometry

end
