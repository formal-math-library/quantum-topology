import Canon.Lemmas.DerivedGeometry.DGModule.Restriction
import Canon.Lemmas.DerivedGeometry.StableSheaves.ModulePresentable

/-!
# Base change of modules between presentable categories

The modules over a semifree algebra over a field of characteristic zero are presentable, and base
change along a map of semifree algebras has a right adjoint, restriction of scalars.

## Main results

* `DerivedGeometry.exists_isPresentable_moduleCategory`: the modules are presentable.
* `DerivedGeometry.exists_adjunction_baseChange`: the right adjoint of base change.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- **The modules over a semifree algebra are presentable.** -/
theorem exists_isPresentable_moduleCategory (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h :=
  ⟨_, @StableSheaves.isPresentable_moduleCategory _ _ _ R (quasicategory_moduleCategory R)⟩

/-- Base change has a right adjoint, restriction of scalars. -/
theorem exists_adjunction_baseChange (R S : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (φ : R.1 ⟶ S.1) :
    ∃ (F : (Mod (algebraVertex R) : SSet.{u + 1}) ⟶ Mod (algebraVertex S))
      (F₁ : moduleCategory R ⟶ moduleCategory S) (G : moduleCategory S ⟶ moduleCategory R),
      IsAssociatedFunctor (moduleFamilyToAlgebra k) (algebraEdge φ) F ∧
        F₁ ≫ (underlying (modProj (algebraVertex S))).ι =
          (underlying (modProj (algebraVertex R))).ι ≫ F ∧
        ∃ (hR : Quasicategory (moduleCategory R)) (hS : Quasicategory (moduleCategory S)),
          Nonempty (InfinityCat.Adjunction (C := ⟨moduleCategory R, hR⟩)
            (D := ⟨moduleCategory S, hS⟩) (InducedCategory.homMk F₁)
              (InducedCategory.homMk G)) := by
  obtain ⟨F, F₁, G, hF, -, hF₁, -, h⟩ := exists_transport_restriction (R := R) (S := S) φ
  exact ⟨F, F₁, G, hF, hF₁, h⟩

end DerivedGeometry
