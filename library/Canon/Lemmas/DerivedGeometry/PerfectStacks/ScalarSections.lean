import Canon.Lemmas.DerivedGeometry.PerfectStacks.SectionRing
import Mathlib.Algebra.Ring.Equiv
import Mathlib.CategoryTheory.Center.Basic
import Mathlib.CategoryTheory.Center.Preadditive
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Sections as scalars

Let a functor out of a monoidal category be bijective on sections of a commutative monoid `P`,
invert its unit, and land in a category on which a ring `R` acts with the endomorphisms of the
image of the unit free of rank one.  Then the ring of sections of `P` is `R`, a scalar `t` being
the section whose image is `t` times that of the unit; the product of sections need not be
computed, as multiplication by a section is read through the unit.

## Main definitions

* `DerivedGeometry.PerfectStacks.scalarSectionsEquiv`: the ring isomorphism.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj

universe w v v' u u'

namespace DerivedGeometry.PerfectStacks

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] {T : Type u'} [Category.{v'} T] [Preadditive T] (Φ : C ⥤ T) [Φ.Additive]
  {R : Type w} [CommRing R] (σ : R →+* CatCenter T) {P : C} [MonObj P] [IsCommMonObj P]
  (hP : Function.Bijective fun x : 𝟙_ C ⟶ P => Φ.map x) (hη : IsIso (Φ.map η[P]))
  (hσ : Function.Bijective fun t => (σ t).app (Φ.obj (𝟙_ C)))

/-- The section with image a multiple of that of the unit. -/
noncomputable def scalarSection (t : R) : Sections P :=
  (Equiv.ofBijective _ hP).symm ((σ t).app _ ≫ Φ.map η[P])

omit [MonoidalPreadditive C] [Preadditive C] [BraidedCategory C] [IsCommMonObj P] [Φ.Additive] in
/-- The image of a scalar section. -/
theorem map_scalarSection (t : R) :
    Φ.map (show 𝟙_ C ⟶ P from scalarSection Φ σ hP t) = (σ t).app _ ≫ Φ.map η[P] :=
  (Equiv.ofBijective _ hP).apply_symm_apply _

include hη in
omit [MonoidalPreadditive C] [Preadditive C] [BraidedCategory C] [IsCommMonObj P] [Φ.Additive] in
/-- Multiplication by a scalar section has image the scalar. -/
theorem map_mulBy_scalarSection (t : R) :
    Φ.map (mulBy (show 𝟙_ C ⟶ P from scalarSection Φ σ hP t)) = (σ t).app (Φ.obj P) := by
  have h : η[P] ≫ mulBy (show 𝟙_ C ⟶ P from scalarSection Φ σ hP t) =
      (show 𝟙_ C ⟶ P from scalarSection Φ σ hP t) := by
    generalize (show 𝟙_ C ⟶ P from scalarSection Φ σ hP t) = z
    rw [mulBy, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, MonObj.mul_one,
      rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]
  rw [← cancel_epi (Φ.map η[P]), ← Φ.map_comp, h, map_scalarSection]
  exact ((σ t).naturality _).symm

include hη hσ in
omit [MonoidalPreadditive C] [Preadditive C] [BraidedCategory C] [IsCommMonObj P] [Φ.Additive] in
/-- Every section is a scalar section, for one scalar. -/
theorem scalarSection_bijective : Function.Bijective (scalarSection Φ σ hP) := by
  refine (Equiv.ofBijective _ hP).symm.bijective.comp ⟨fun s t h => ?_, fun g => ?_⟩
  · exact hσ.1 ((cancel_mono (Φ.map η[P])).1 h)
  · obtain ⟨t, ht⟩ := hσ.2 (g ≫ inv (Φ.map η[P]))
    exact ⟨t, (congrArg (· ≫ _) ht).trans (by simp)⟩

/-- **The ring of sections is the ring of scalars.** -/
noncomputable def scalarSectionsEquiv : R ≃+* Sections P :=
  RingEquiv.ofBijective
    ({ toFun := scalarSection Φ σ hP
       map_one' := hP.1 ((map_scalarSection Φ σ hP 1).trans (by simp [map_one]; rfl))
       map_mul' := fun s t => hP.1 (by
        refine (map_scalarSection Φ σ hP (s * t)).trans (Eq.symm ?_)
        show Φ.map (Sections.mul (scalarSection Φ σ hP s) (scalarSection Φ σ hP t)) = _
        have hn : Φ.map η[P] ≫ (σ s).app (Φ.obj P) = (σ s).app _ ≫ Φ.map η[P] :=
          (σ s).naturality _
        rw [Sections.mul, ← comp_mulBy, Φ.map_comp, map_scalarSection,
          map_mulBy_scalarSection Φ σ hP hη, Category.assoc, hn, map_mul, ← Category.assoc]
        rfl)
       map_zero' := hP.1 ((map_scalarSection Φ σ hP 0).trans (by
        rw [map_zero]
        exact Limits.zero_comp.trans (Φ.map_zero _ _).symm))
       map_add' := fun s t => hP.1 (by
        refine (map_scalarSection Φ σ hP (s + t)).trans (Eq.symm ?_)
        show Φ.map ((show 𝟙_ C ⟶ P from scalarSection Φ σ hP s) +
          (show 𝟙_ C ⟶ P from scalarSection Φ σ hP t)) = _
        rw [Φ.map_add, map_scalarSection, map_scalarSection, map_add, ← Preadditive.add_comp]
        rfl) } : R →+* Sections P)
    (scalarSection_bijective Φ σ hP hη hσ)

/-- The image of a scalar under the identification. -/
theorem map_scalarSectionsEquiv (t : R) :
    Φ.map (show 𝟙_ C ⟶ P from scalarSectionsEquiv Φ σ hP hη hσ t) = (σ t).app _ ≫ Φ.map η[P] :=
  map_scalarSection Φ σ hP t

end DerivedGeometry.PerfectStacks
