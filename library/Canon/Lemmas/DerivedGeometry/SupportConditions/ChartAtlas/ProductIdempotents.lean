import Canon.Lemmas.DerivedGeometry.FlatDescent.ProductFactors
import Canon.Lemmas.DerivedGeometry.SmoothDescent.IdempotentDecomposition
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscreteLoci
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Products and complete orthogonal idempotents

A map that inverts an element universally is a localisation at it.  So maps that invert the
members of a complete family of orthogonal idempotents universally identify their source with the
product of their targets, and conversely the projections of a finite product do so.

## Main results

* `DerivedGeometry.InvertsUniversally.isLocalization`: universal inversion is localisation.
* `DerivedGeometry.bijective_pi_of_invertsUniversally`: idempotents give a product.
* `DerivedGeometry.exists_idempotents_of_bijective`: a product gives idempotents.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A map inverting an element universally is a localisation at it. -/
theorem InvertsUniversally.isLocalization {A B : CommAlgCat.{u} k} {f : A ⟶ B} {x : A}
    (h : InvertsUniversally f x) :
    letI := f.hom.toRingHom.toAlgebra; IsLocalization.Away x B := by
  let := f.hom.toRingHom.toAlgebra
  let L : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away x)
  let φ : A ⟶ L := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away x))
  have hφ : InvertsUniversally φ x := by
    refine InvertsUniversally.of_isLocalization φ x ?_
    exact (show φ.hom.toRingHom.toAlgebra =
      (inferInstance : Algebra A (Localization.Away x)) from Algebra.algebra_ext _ _ fun _ ↦ rfl) ▸
      (inferInstance : IsLocalization.Away x (Localization.Away x))
  obtain ⟨a, b, ha, hab, hba⟩ := h.exists_isIso hφ
  have hb : φ ≫ b = f := by rw [← ha, Category.assoc, hab, Category.comp_id]
  have : IsIso b := ⟨a, hba, hab⟩
  exact IsLocalization.isLocalization_of_algEquiv (R := A) (S := Localization.Away x) _
    { RingEquiv.ofBijective b.hom.toRingHom (ConcreteCategory.bijective_of_isIso b) with
      commutes' := fun r ↦ congrArg (fun F : A ⟶ B ↦ F.hom r) hb }

/-- **Maps inverting the members of a complete family of orthogonal idempotents universally** make
their source the product of their targets. -/
theorem bijective_pi_of_invertsUniversally {ι : Type} [Fintype ι] {A : CommAlgCat.{u} k}
    {B : ι → CommAlgCat.{u} k} {f : ∀ i, A ⟶ B i} {e : ι → A}
    (he : CompleteOrthogonalIdempotents e) (h : ∀ i, InvertsUniversally (f i) (e i)) :
    Function.Bijective fun (a : A) i ↦ (f i).hom a := by
  refine LinearMap.bijective_pi_of_idempotents (φ := fun i ↦ (f i).hom.toRingHom)
    (f := fun i ↦ (f i).hom.toRingHom.toSemilinearMap) he (fun i ↦ (h i).1) (fun i y ↦ ?_)
    fun i x hx ↦ ?_
  · let := (f i).hom.toRingHom.toAlgebra
    have := (h i).isLocalization
    obtain ⟨⟨x, ⟨_, m, rfl⟩⟩, hxy⟩ := IsLocalization.surj (Submonoid.powers (e i)) y
    refine ⟨m, x, ?_⟩
    show (f i).hom (e i) ^ m * y = (f i).hom x
    rw [← map_pow, mul_comm]
    exact hxy
  · let := (f i).hom.toRingHom.toAlgebra
    have := (h i).isLocalization
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (e i)) (B i) x).1
      hx
    exact ⟨m, hm⟩

/-- **The projections of a finite product** invert the members of a complete family of orthogonal
idempotents universally. -/
theorem exists_idempotents_of_bijective {ι : Type} [Fintype ι] {A : CommAlgCat.{u} k}
    {B : ι → CommAlgCat.{u} k} (f : ∀ i, A ⟶ B i)
    (h : Function.Bijective fun (a : A) i ↦ (f i).hom a) :
    ∃ e : ι → A, CompleteOrthogonalIdempotents e ∧ ∀ i, InvertsUniversally (f i) (e i) := by
  classical
  let E : A ≃+* ∀ i, B i := RingEquiv.ofBijective (RingHom.pi fun i ↦ (f i).hom.toRingHom) h
  let e : ι → A := fun i ↦ E.symm (Pi.single i 1)
  have hap : ∀ i j, (f j).hom (e i) = Pi.single (M := fun i ↦ B i) i 1 j := fun i j ↦
    congrFun (E.apply_symm_apply (Pi.single i 1)) j
  have he : CompleteOrthogonalIdempotents e :=
    (CompleteOrthogonalIdempotents.single fun i ↦ B i).map E.symm.toRingHom
  refine ⟨e, he, fun i ↦ InvertsUniversally.of_isLocalization _ _ ?_⟩
  let := (f i).hom.toRingHom.toAlgebra
  have h1 : (f i).hom (e i) = 1 := (hap i i).trans (Pi.single_eq_same _ _)
  refine IsLocalization.away_of_isIdempotentElem_of_mul (he.idem i) (fun x y ↦ ⟨fun hxy ↦ ?_,
    fun hxy ↦ ?_⟩) (RingHom.surjective_of_bijective_pi (fun i ↦ (f i).hom.toRingHom) h i)
  · refine h.1 (funext fun j ↦ ?_)
    show (f j).hom (e i * x) = (f j).hom (e i * y)
    rw [map_mul, map_mul]
    obtain rfl | hj := eq_or_ne j i
    · exact congrArg (_ * ·) hxy
    · rw [(hap i j).trans (Pi.single_eq_of_ne hj _), zero_mul, zero_mul]
  · have h' : (f i).hom (e i * x) = (f i).hom (e i * y) := congrArg _ hxy
    rw [map_mul, map_mul, h1, one_mul, one_mul] at h'
    exact h'

end DerivedGeometry

end
