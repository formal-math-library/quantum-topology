import Mathlib.Algebra.Homology.QuasiIso

/-!
# Periodic complexes

An endomorphism `f` of square zero gives a complex `⋯ ⟶ x ⟶ x ⟶ ⋯`, which is exact if the kernel
of `f` is its image.

## Main definitions

* `CochainComplex.periodic`

## Main results

* `CochainComplex.acyclic_map_periodic_iff`
* `CochainComplex.quasiIso_zero_iff`: a complex is exact exactly if its zero map is a
  quasi-isomorphism.
-/

open CategoryTheory Limits

namespace CochainComplex

variable {A : Type*} [Category A] [Preadditive A] {B : Type*} [Category B]

/-- The complex `⋯ ⟶ x ⟶ x ⟶ ⋯` with all differentials `f`. -/
def periodic {x : A} (f : x ⟶ x) (h : f ≫ f = 0) : CochainComplex A ℤ :=
  .of (fun _ => x) (fun _ => f) fun _ => h

/-- A functor makes a periodic complex exact if the kernel of the map is its image. -/
theorem acyclic_map_periodic_iff [Preadditive B] (F : A ⥤ B) [F.PreservesZeroMorphisms] {x : A}
    (f : x ⟶ x) (h : f ≫ f = 0) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (periodic f h)).Acyclic ↔
      (ShortComplex.mk (F.map f) (F.map f) (by rw [← F.map_comp, h, F.map_zero])).Exact := by
  have key : ∀ j i k : ℤ, i + 1 = j → j + 1 = k →
      (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (periodic f h)).ExactAt j ↔
      (ShortComplex.mk (F.map f) (F.map f) (by rw [← F.map_comp, h, F.map_zero])).Exact) := by
    rintro _ i _ rfl rfl
    rw [HomologicalComplex.exactAt_iff' _ i (i + 1) (i + 1 + 1) (by simp) (by simp)]
    have d : ∀ i : ℤ, (periodic f h).d i (i + 1) = f := of_d _ _
    exact ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (Iso.refl (F.obj x))
      (Iso.refl (F.obj x)) (Iso.refl (F.obj x))
      ((Category.id_comp _).trans ((congrArg F.map (d i)).symm.trans (Category.comp_id _).symm))
      ((Category.id_comp _).trans ((congrArg F.map (d _)).symm.trans (Category.comp_id _).symm)))
  exact ⟨fun H => (key 0 (-1) 1 (by simp) (by simp)).1 (H 0),
    fun H j => (key j (j - 1) (j + 1) (by simp) rfl).2 H⟩

/-- The zero map of a complex is a quasi-isomorphism exactly if the complex is exact. -/
theorem quasiIso_zero_iff [Abelian B] (K : CochainComplex B ℤ) :
    QuasiIso (0 : K ⟶ K) ↔ K.Acyclic := by
  refine ⟨fun h i => ?_, fun h => ⟨fun i => (quasiIsoAt_iff_exactAt _ i (h i)).2 (h i)⟩⟩
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  have e := (quasiIsoAt_iff_isIso_homologyMap (0 : K ⟶ K) i).1 inferInstance
  rw [HomologicalComplex.homologyMap_zero] at e
  rw [← IsIso.hom_inv_id (0 : K.homology i ⟶ K.homology i), zero_comp]

end CochainComplex
