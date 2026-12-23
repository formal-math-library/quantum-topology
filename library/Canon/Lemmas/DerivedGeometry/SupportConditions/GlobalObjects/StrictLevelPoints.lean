import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelPoints
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictPathDiagram
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.RelativeLocalization.Large

/-!
# The models of ordinary algebras

The semifree resolution of an ordinary algebra is its discrete animated algebra, naturally.

## Main results

* `DerivedGeometry.SupportConditions.exists_discreteComparison`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The semifree models, with lifted morphisms. -/
abbrev modelFunctor : CommDGAlgCat.{u} k ⥤ ULiftHom.{u + 1} (SemifreeAlgebraMaps k) :=
  semifreeResolutionMaps k ⋙ ULiftHom.up

variable (k) in
/-- The semifree models of algebras in degree zero. -/
abbrev discreteModelFunctor : CommAlgCat.{u} k ⥤ ULiftHom.{u + 1} (SemifreeAlgebraMaps k) :=
  degreeZeroAlgebras k ⋙ modelFunctor k

variable (k) in
/-- The animated algebras of the semifree models. -/
abbrev modelPoints : nerve (ULiftHom.{u + 1} (SemifreeAlgebraMaps k)) ⟶ animatedAlgebras k :=
  semifreeDiagram k ≫ toAnimated k

variable (k) in
/-- The nerve of ordinary algebras with lifted morphisms, as discrete animated algebras. -/
abbrev discretePoints : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⟶ animatedAlgebras k :=
  (RelativeLocalization.nerveDownIso (CommAlgCat.{u} k)).hom ≫ animatedAlgebras.ofAlgebraFunctor k

variable (k) in
/-- **A natural comparison** from discrete animated algebras to those of the semifree models. -/
theorem exists_discreteComparison :
    ∃ Φ : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k,
      ι₀ ≫ Φ = discretePoints k ∧
      ι₁ ≫ Φ = nerveMap (ULiftHom.down ⋙ discreteModelFunctor k) ≫ modelPoints k ∧
      IsInvertibleTransformation Φ := by
  have := animatedAlgebras.quasicategory k
  have h := ((areNaturallyEquivalent_resolvedPoints_toAnimated k).comp_left
    (RelativeLocalization.nerveDownIso (CommAlgCat.{u} k)).hom).symm
  rw [discreteModelFunctor]
  exact h

end DerivedGeometry.SupportConditions
