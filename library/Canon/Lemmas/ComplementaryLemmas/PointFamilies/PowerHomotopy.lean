import Canon.Lemmas.ComplementaryLemmas.PointFamilies.PowerAdjoint
import Canon.Lemmas.ComplementaryLemmas.PointFamilies.VectorShift
import Canon.Lemmas.CategoryTheory.SplitMonoGraded
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Cocomplete
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Suspensions
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Families in the derived infinity-category of vector spaces

The families of objects of the derived infinity-category of rational vector spaces that are indexed
by a set form a stable infinity-category.  Its homotopy category is the derived category of the
families of vector spaces, as a triangulated category.

## Main results

* `ComplementaryLemmas.PointFamilies.power.exists_homotopyCategory`
-/

universe w u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat SatakeTheory
  FurtherTheory.DerivedInfinityCategory InfinityCat.DerivedHo DerivedCategory

noncomputable section

namespace ComplementaryLemmas.PointFamilies.power

/-- The rational vector spaces form a Grothendieck abelian category. -/
instance : IsGrothendieckAbelian.{u} (ModuleCat.{u} ℚ) := IsGrothendieckAbelian.of_equivalence
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (ULift.ringEquiv.{0, u} (R := ℚ)).symm)

variable (X : Type u)

/-- Families of graded vector spaces as graded families of vector spaces. -/
def swap : (X → GradedObject ℤ (ModuleCat.{u} ℚ)) ⥤ GradedObject ℤ (VectorFamily X) where
  obj M n := Discrete.functor fun x => M x n
  map f n := Discrete.natTrans fun x => f x.as n

instance : (swap X).IsEquivalence where
  faithful := ⟨fun h => funext fun x => funext fun n => congrArg (fun f => (f n).app ⟨x⟩) h⟩
  full := ⟨fun f => ⟨fun x n => (f n).app ⟨x⟩, rfl⟩⟩
  essSurj := ⟨fun M => ⟨fun x n => (M n).obj ⟨x⟩,
    ⟨GradedObject.isoMk _ _ fun _ => Discrete.natIso fun _ => Iso.refl _⟩⟩⟩

/-- The functor from the homotopy category of the derived infinity-category to the derived category
commutes with the shift on isomorphism classes of objects. -/
theorem nonempty_toDerived_shift {A : Type (u + 1)} [Category.{u} A] [Abelian A]
    [HasDerivedCategory.{w} A] (hA : IsStableCategory (derivedInfinityCategory A))
    (Z : StableHomotopy hA) :
    Nonempty ((toDerived A).obj ((shiftFunctor (StableHomotopy hA) (1 : ℤ)).obj Z) ≅
      ((toDerived A).obj Z)⟦(1 : ℤ)⟧) := by
  obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Z
  obtain ⟨y, -, ⟨e⟩⟩ := exists_isSuspension_derived_iso z
  obtain ⟨i⟩ := StableHomotopy.nonempty_shift_iso hA (isShift_of_derived_iso e)
  exact ⟨(toDerived A).mapIso i ≪≫ toDerivedObjIso y ≪≫ e ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso (toDerivedObjIso z).symm⟩

variable {X} {C : SSet.{u + 1}} (hC : IsStableCategory C)
  {F : C ⟶ power (derivedInfinityCategory (ModuleCat.{u} ℚ)) X} (hF : InfinityCat.IsEquivalence F)
  [HasDerivedCategory.{w} (VectorFamily X)]
include hF

/-- **The homotopy category of families in the derived infinity-category of vector spaces** is the
derived category of the families of vector spaces. -/
theorem exists_homotopyCategory : ∃ E : StableHomotopy hC ≌ DerivedCategory (VectorFamily X),
    ∃ _ : E.functor.CommShift ℤ, E.functor.IsTriangulated := by
  let A := ModuleCat.{u} ℚ
  let := HasDerivedCategory.standard A
  have := ModuleCat.splitMonoCategory.{u} ℚ
  have hD := isStableCategory_derivedInfinityCategory A
  have := hC.quasicategory
  have := hD.quasicategory
  have hc := isCocomplete_derivedInfinityCategory.{u} A
  have hP := isStableCategory (X := X) hD
  have := isEquivalence_gradedHomologyFunctor A
  have := isEquivalence_gradedHomologyFunctor (VectorFamily X)
  have := isEquivalence_toDerived.{_, u} (A := A)
  have := isEquivalence_components (D := derivedInfinityCategory A) (X := X)
  have : (StableHomotopy.map hC hP F).IsEquivalence := StableHomotopy.isEquivalence_map hF
  let H := gradedHomologyFunctor (VectorFamily X)
  let G₀ : (X → hoFunctor.obj (derivedInfinityCategory A)) ⥤ GradedObject ℤ (VectorFamily X) :=
    Functor.pi (fun _ => toDerived A ⋙ gradedHomologyFunctor A) ⋙ swap X
  have : G₀.IsEquivalence := inferInstanceAs
    (Functor.pi (fun _ => toDerived A ⋙ gradedHomologyFunctor A) ⋙ swap X).IsEquivalence
  let G₁ : StableHomotopy hP ⥤ GradedObject ℤ (VectorFamily X) := components _ X ⋙ G₀
  have : G₁.IsEquivalence := inferInstanceAs (components _ X ⋙ G₀).IsEquivalence
  let E := StableHomotopy.map hC hP F ⋙ G₁ ⋙ H.inv
  have hE (Y) : Nonempty (E.obj (Y⟦(1 : ℤ)⟧) ≅ (E.obj Y)⟦(1 : ℤ)⟧) := by
    let M := StableHomotopy.map hC hP F
    obtain ⟨c, -⟩ := StableHomotopy.exists_isTriangulated_map.{u, u + 1} (hC := hC) (hD := hP)
      hF.preservesSmallColimits
    have hi (x : X) : Nonempty ((toDerived A).obj (components _ X |>.obj (M.obj (Y⟦(1 : ℤ)⟧)) x) ≅
        ((toDerived A).obj ((components _ X).obj (M.obj Y) x))⟦(1 : ℤ)⟧) := by
      obtain ⟨c', -⟩ := StableHomotopy.exists_isTriangulated_map.{u, u + 1} (hC := hP) (hD := hD)
        (preservesSmallColimits_π hc x)
      obtain ⟨i⟩ := nonempty_toDerived_shift hD ((StableHomotopy.map hP hD (π x)).obj (M.obj Y))
      exact ⟨(toDerived A).mapIso ((StableHomotopy.map hP hD (π x)).mapIso
        ((M.commShiftIso (1 : ℤ)).app Y) ≪≫
          ((StableHomotopy.map hP hD (π x)).commShiftIso (1 : ℤ)).app (M.obj Y)) ≪≫ i⟩
    let k (Z : StableHomotopy hP) : H.obj (H.inv.obj (G₁.obj Z)) ≅ G₁.obj Z :=
      H.asEquivalence.counitIso.app _
    let j : G₁.obj (M.obj (Y⟦(1 : ℤ)⟧)) ≅ H.obj ((E.obj Y)⟦(1 : ℤ)⟧) :=
      GradedObject.isoMk _ _ fun n =>
        (Discrete.natIso fun x => (homologyFunctor A n).mapIso (hi x.as).some ≪≫
          ((homologyFunctor A 0).shiftIso 1 n (1 + n) rfl).app _ :
            _ ≅ G₁.obj (M.obj Y) (1 + n)) ≪≫
        (GradedObject.eval (1 + n)).mapIso (k (M.obj Y)).symm ≪≫
        (((homologyFunctor (VectorFamily X) 0).shiftIso 1 n (1 + n) rfl).app _).symm
    exact ⟨H.preimageIso (k _ ≪≫ j)⟩
  obtain ⟨c, h⟩ := VectorFamily.exists_isTriangulated E hE
  exact ⟨E.asEquivalence, c, h⟩

end ComplementaryLemmas.PointFamilies.power
