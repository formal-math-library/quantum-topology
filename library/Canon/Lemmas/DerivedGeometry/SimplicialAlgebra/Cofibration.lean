import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.Lemmas.DerivedGeometry.AnimatedDG.KanAddCommGrp
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Cofibrations of simplicial algebras

A map of simplicial commutative algebras is a cofibration when it lifts against the maps whose
underlying maps of simplicial sets are trivial fibrations, and an algebra is cofibrant when maps
out of it lift along them.

## Main definitions

* `DerivedGeometry.SimplicialAlgebra.underlying k`: the underlying simplicial set.
* `DerivedGeometry.SimplicialAlgebra.cofibrations k`,
  `DerivedGeometry.SimplicialAlgebra.isCofibrant k`.

See more: Goerss and Schemmerhorn, Model categories and simplicial methods, arXiv:math/0609537,
Theorem 4.17, Remark 1.4(2); Schwede, Shipley, Algebras and modules in monoidal model categories,
arXiv:math/9801082.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace DerivedGeometry.SimplicialAlgebra

variable (k : Type u) [CommRing k]

/-- The simplicial set underlying a simplicial algebra. -/
abbrev underlying : SimplicialObject (CommAlgCat.{u} k) ⥤ SSet.{u} :=
  (SimplicialObject.whiskering _ _).obj (forget (CommAlgCat.{u} k))

/-- The maps that lift against underlying trivial fibrations. -/
def cofibrations : MorphismProperty (SimplicialObject (CommAlgCat.{u} k)) :=
  (SSet.trivialFibrations.inverseImage (underlying k)).llp

/-- The algebras out of which maps lift along underlying trivial fibrations. -/
def isCofibrant : ObjectProperty (SimplicialObject (CommAlgCat.{u} k)) := fun A =>
  ∀ ⦃E B : SimplicialObject (CommAlgCat.{u} k)⦄ (π : E ⟶ B),
    SSet.trivialFibrations ((underlying k).map π) → ∀ f : A ⟶ B, ∃ g : A ⟶ E, g ≫ π = f

variable {k}

/-- The underlying simplicial set of a simplicial algebra is a Kan complex. -/
theorem kanComplex_underlying (A : SimplicialObject (CommAlgCat.{u} k)) :
    SSet.KanComplex ((underlying k).obj A) :=
  kanComplex_simplicialAddCommGrp
    (A ⋙ forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k) ⋙
      forget₂ (ModuleCat.{u} k) AddCommGrpCat)

/-- The target of a cofibration out of a cofibrant algebra is cofibrant. -/
theorem isCofibrant_of_cofibrations {A B : SimplicialObject (CommAlgCat.{u} k)} {i : A ⟶ B}
    (hi : cofibrations k i) (hA : isCofibrant k A) : isCofibrant k B := by
  intro E B' π hπ f
  obtain ⟨g, hg⟩ := hA π hπ (i ≫ f)
  have := hi π hπ
  have sq : CommSq g i π f := ⟨hg⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- The cobase change of a cofibration is a cofibration. -/
theorem cofibrations_of_isPushout {A B A' B' : SimplicialObject (CommAlgCat.{u} k)} {f : A ⟶ A'}
    {i : A ⟶ B} {i' : A' ⟶ B'} {f' : B ⟶ B'} (h : IsPushout f i i' f') (hi : cofibrations k i) :
    cofibrations k i' :=
  MorphismProperty.of_isPushout (P := (SSet.trivialFibrations.inverseImage (underlying k)).llp)
    h hi

end DerivedGeometry.SimplicialAlgebra
