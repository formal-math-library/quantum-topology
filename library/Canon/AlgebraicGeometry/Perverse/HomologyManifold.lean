import Canon.AlgebraicGeometry.Perverse.Lisse
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex


universe w v u u₁ v₁ u₂ v₂

open CategoryTheory

noncomputable section

namespace CategoryTheory.Sheaf

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {A : Type u₂}
  [Category.{v₂} A] [HasWeakSheafify J A]

def IsLocallyConstant (F : Sheaf J A) : Prop :=
  ∀ U : C, ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
    ∃ M : A, Nonempty (F.over V ≅ ((constantSheaf J A).obj M).over V)

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.Scheme

abbrev LocallyConstantEtaleSheaf (X : Scheme.{0}) (ℓ m : ℕ) : Type _ :=
  ObjectProperty.FullSubcategory
    fun F : Sheaf X.smallEtaleTopology (ModuleCat.{0} (ZMod (ℓ ^ m))) => F.IsLocallyConstant

end AlgebraicGeometry.Scheme

namespace TopCat.Sheaf

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type u} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
  (k : Type u) [Field k]

def boundedWhitneyConstructibleComplexes :
    ObjectProperty (CochainComplex ((TopCat.of M).Sheaf (ModuleCat.{u} k)) ℤ) :=
  fun K => (∃ a b : ℤ, K.IsGE a ∧ K.IsLE b) ∧
    ∀ i : ℤ, IsWhitneyConstructible (I := I) (K.homology i)

abbrev NaiveConstructibleDGCategory :=
  (boundedWhitneyConstructibleComplexes I M k).FullSubcategory

variable {I M k} in
abbrev NaiveConstructibleDGCategory.homComplex (K L : NaiveConstructibleDGCategory I M k) :
    CochainComplex AddCommGrpCat ℤ :=
  CochainComplex.HomComplex K.obj L.obj

end TopCat.Sheaf
