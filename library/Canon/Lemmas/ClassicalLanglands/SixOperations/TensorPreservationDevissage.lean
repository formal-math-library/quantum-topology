import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedDevissage
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicFamily
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationExact

/-!
# The derived tensor product of holonomic complexes is checked on modules

If the derived tensor product over `O` of any two holonomic modules in degree zero is a bounded
complex with holonomic cohomology, so is that of any two holonomic complexes: the complexes with
this property in one variable, the other fixed, are closed under triangles.

## Main results

* `ClassicalLanglands.holonomicComplexes_derivedTensorProduct_of_modules`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

variable {X} in
/-- A triangulated property of the holonomic modules in degree zero is one of all holonomic
complexes. -/
theorem prop_of_holonomicComplexes_of_single
    (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (h : ∀ M, IsHolonomicDModule M → P ((DerivedCategory.singleFunctor _ 0).obj M))
    {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hA : holonomicComplexes X A) : P A := by
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hH⟩ := hA
  refine DerivedCategory.prop_of_homology_mem P (IsHolonomicDModule (X := X)) (fun n M hM => ?_)
    A a b fun i _ _ => hH i
  exact P.prop_of_iso
    (((DerivedCategory.singleFunctors _).shiftIso (-n) n 0 (by omega)).app M)
    (P.le_shift (-n) _ (h M hM))

/-- The derived tensor product over `O` keeps holonomic complexes as soon as it does so for
holonomic modules in degree zero. -/
theorem holonomicComplexes_derivedTensorProduct_of_modules
    (h : ∀ M N, IsHolonomicDModule M → IsHolonomicDModule N →
      holonomicComplexes X ((derivedTensorProduct X).obj
        ((DerivedCategory.singleFunctor _ 0).obj M, (DerivedCategory.singleFunctor _ 0).obj N))) :
    ∀ A B, holonomicComplexes X A → holonomicComplexes X B →
      holonomicComplexes X ((derivedTensorProduct X).obj (A, B)) := by
  intro A B hA hB
  have := isTriangulated_inverseImage_derivedTensorProduct_left (holonomicComplexes X) B
  refine prop_of_holonomicComplexes_of_single
    ((holonomicComplexes X).inverseImage (Prod.sectL _ B ⋙ derivedTensorProduct X))
    (fun M hM => ?_) hA
  have := isTriangulated_inverseImage_derivedTensorProduct_right (holonomicComplexes X)
    ((DerivedCategory.singleFunctor _ 0).obj M)
  exact prop_of_holonomicComplexes_of_single
    ((holonomicComplexes X).inverseImage (Prod.sectR _ _ ⋙ derivedTensorProduct X))
    (fun N hN => h M N hM hN) hB

end ClassicalLanglands
