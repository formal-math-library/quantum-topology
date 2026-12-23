import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack.LevelStructure
import Canon.AlgebraicTopology.Chromatic.Filtration
import Canon.AlgebraicTopology.Spectrum.Completion
import Mathlib.CategoryTheory.Square


universe v u

open CategoryTheory Limits

namespace AlgebraicGeometry.EllipticCurve

def IsSupersingular (p : ℕ) [Fact p.Prime] {R : CommRingCat.{u}} (_hR : IsField R) [CharP R p]
    (E : EllipticCurve R) : Prop :=
  Nonempty E.Coordinate ∧ ∀ c : E.Coordinate, c.law.HasHeight p 2

def LocalizedAt.supersingularNeighborhood (p : ℕ) [Fact p.Prime] :
    ObjectProperty (LocalizedAt.{u} p) := fun X =>
  IsNilpotent (p : X.obj.R) ∧
    ∀ (Y : Total.{u}) (_ : Y ⟶ X.obj) (hY : IsField Y.R) [CharP Y.R p], Y.E.IsSupersingular p hY

abbrev SupersingularNeighborhood (p : ℕ) [Fact p.Prime] : Type (u + 1) :=
  (LocalizedAt.supersingularNeighborhood.{u} p).FullSubcategory

end AlgebraicGeometry.EllipticCurve

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [HasProductsOfShape ℕ C]

noncomputable def PCompletion.chromaticFractureSquare {p : ℕ} [Fact p.Prime] {T : MooreTower C p}
    {X : C} (K : ℕ∞ → C)
    [Reflective (ObjectProperty.rightOrthogonal fun W => (1 : ℕ∞) ∉ chromaticSupport K W).ι]
    [Reflective (ObjectProperty.rightOrthogonal fun W => (2 : ℕ∞) ∉ chromaticSupport K W).ι]
    (Y : PCompletion T X) : Square C where
  f₁₂ := (reflectorAdjunction
    (ObjectProperty.rightOrthogonal fun W => (2 : ℕ∞) ∉ chromaticSupport K W).ι).unit.app Y.obj
  f₁₃ := (reflectorAdjunction
    (ObjectProperty.rightOrthogonal fun W => (1 : ℕ∞) ∉ chromaticSupport K W).ι).unit.app Y.obj
  f₂₄ := (reflectorAdjunction
    (ObjectProperty.rightOrthogonal fun W => (1 : ℕ∞) ∉ chromaticSupport K W).ι).unit.app _
  f₃₄ := (reflector
      (ObjectProperty.rightOrthogonal fun W => (1 : ℕ∞) ∉ chromaticSupport K W).ι ⋙
    (ObjectProperty.rightOrthogonal fun W => (1 : ℕ∞) ∉ chromaticSupport K W).ι).map
    ((reflectorAdjunction
      (ObjectProperty.rightOrthogonal fun W => (2 : ℕ∞) ∉ chromaticSupport K W).ι).unit.app Y.obj)
  fac := (reflectorAdjunction
    (ObjectProperty.rightOrthogonal fun W => (1 : ℕ∞) ∉ chromaticSupport K W).ι).unit.naturality _

end CategoryTheory.Pretriangulated
