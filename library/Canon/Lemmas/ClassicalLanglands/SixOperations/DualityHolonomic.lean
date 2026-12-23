import Canon.ClassicalLanglands.DModule.HolonomicComplexes
import Canon.Lemmas.ClassicalLanglands.DModule.DualityConcentration
import Canon.Lemmas.ClassicalLanglands.DModule.DualityHolonomicH0
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Iso
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityTriangulated
import Canon.Lemmas.ClassicalLanglands.SixOperations.HolonomicClosure

/-!
# Duality on complexes with holonomic cohomology

Duality keeps bounded complexes with holonomic cohomology and is an involution of them.

## Main results

* `ClassicalLanglands.holonomicComplexes_duality`
* `ClassicalLanglands.nonempty_duality_duality_iso`
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry Opposite Pretriangulated

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **Duality keeps bounded complexes with holonomic cohomology.** -/
theorem holonomicComplexes_duality
    (A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (hA : holonomicComplexes X A) : holonomicComplexes X ((duality X).obj (op A)) := by
  let S : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) :=
    DerivedCategory.boundedHomologyIn IsHolonomicDModule
  let P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) :=
    fun K => S ((duality X).obj (op K))
  have : P.IsTriangulated := isTriangulated_duality_preimage X S
  have : P.IsClosedUnderIsomorphisms :=
    ⟨fun e h => S.prop_of_iso ((duality X).mapIso e.symm.op) h⟩
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hH⟩ := hA
  refine DerivedCategory.prop_of_homology_mem P IsHolonomicDModule (fun n M hM => ?_) A a b
    fun i _ _ => hH i
  let K := (duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M))
  have hK : S K := by
    refine ⟨⟨⟨0, ?_⟩, 0, ?_⟩, fun i => ?_⟩
    · exact (DerivedCategory.isGE_iff K 0).2 fun i hi => isZero_homology_duality_single hM hi.ne
    · exact (DerivedCategory.isLE_iff K 0).2 fun i hi =>
        isZero_homology_duality_single hM hi.ne'
    · rcases eq_or_ne i 0 with rfl | hi
      · exact isHolonomicDModule_homology_duality hM
      · exact (IsHolonomicDModule (X := X)).prop_of_isZero (isZero_homology_duality_single hM hi)
  obtain ⟨e⟩ := nonempty_iso_obj_shift (duality X) (exists_distinguished_duality_map X)
    ((DerivedCategory.singleFunctor _ 0).obj M) (-n)
  let a := ((DerivedCategory.singleFunctors
    (SheafOfModules.{u} (differentialOperatorSheaf X))).shiftIso (-n) n 0 (by omega)).app M
  exact S.prop_of_iso (e.symm ≪≫ (duality X).mapIso a.op.symm) (S.le_shift (- -n) _ hK)

/-- **Duality is an involution** on bounded complexes with holonomic cohomology. -/
theorem nonempty_duality_duality_iso :
    Nonempty ((holonomicComplexes X).ι ⋙ (duality X).rightOp ⋙ duality X ≅
      (holonomicComplexes X).ι) := by
  have : ∀ A, IsIso ((Functor.whiskerLeft (holonomicComplexes X).ι (biduality X)).app A) :=
    fun A => isIso_biduality_app X A.obj ⟨A.property.1, fun i => (A.property.2 i).1⟩
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft (holonomicComplexes X).ι (biduality X))
  exact ⟨(asIso (Functor.whiskerLeft (holonomicComplexes X).ι (biduality X))).symm ≪≫
    Functor.rightUnitor _⟩

end ClassicalLanglands

end
