import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ValueTransformations
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.FirstLevels
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.ValuePoints

/-!
# The first algebras of the points given by a functor of two variables

The first algebra of the point of a simplex of a row is the algebra of the values of its first
vertex.

## Main results

* `ComparisonTheorems.TCPresentation.firstAlgebra_valuePoint`: the first algebra.
-/

universe u v w v' w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

open CategoryTheory Bicategory MonoidalCategory Opposite Simplicial SSet InfinityCat
open HigherCat (SegalGamma dropFunctor initFunctor rowsAmbient takeFunctor)
open CartesianMonoidalCategory (fst snd lift)
open Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

open StrongArrows

/-- A value at a vertex of a curried map. -/
theorem comp_curry_evalVertex {K S T V : SSet.{u}} (s : S ⟶ T) (f : K ⊗ T ⟶ V) (v : K _⦋0⦌) :
    s ≫ MonoidalClosed.curry f ≫ evalVertex V v = (s ≫ lift (SSet.const v) (𝟙 T)) ≫ f := by
  rw [StrongArrows.comp_evalVertex, MonoidalClosed.uncurry_curry, Category.assoc]

section

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u} [Category.{0} C] {D : Type u₂}
  [Bicategory.{w₂, v₂} D] (Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D)
  {b l : SimplexCategory} {S T : SSet.{u}}

/-- The first 1-cells of the values of a simplex of a row at a vertex. -/
theorem first_valueFamily (X : Diagram (SSet.stdSimplex.{u}.obj b) (Chains B l)) (Q : T ⟶ nerve C)
    (v : (SSet.stdSimplex.{u}.obj b) _⦋0⦌) (s : S ⟶ T) :
    Chains.first ((valueFamily Φ X Q).comap (s ≫ lift (SSet.const v) (𝟙 T))) =
      (valuesAt Φ (s ≫ Q) (X.obj v).as).as := by
  have h₁ : (s ≫ lift (SSet.const v) (𝟙 T)) ≫ fst _ _ = SSet.const v := by
    rw [Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.comp_const]
  have h₂ : (s ≫ lift (SSet.const v) (𝟙 T)) ≫ snd _ _ ≫ Q = s ≫ Q := by
    rw [Category.assoc, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
  refine (congrArg₂ (fun φ P => Chains.first (valueDiagram Φ (X.comap φ) P)) h₁ h₂).trans ?_
  exact congrArg Chains.first ((congrArg (fun Y => valueDiagram Φ Y (s ≫ Q))
    (comap_const X v)).trans (valueDiagram_const Φ (X.obj v).as (s ≫ Q)))

end

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type v} [Bicategory.{w, v'} D]
  {C : Type (max v w v')} [Category.{0} C]
  (Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D) {n : ℕ}
  {K : Fin (n + 1 + 1) → SimplexCategory}
  (X : Diagram (SSet.stdSimplex.{max v w v'}.obj ((takeFunctor (n + 1) 1).obj K (Fin.last n)))
    (Chains B ((dropFunctor (n + 1) 1).obj K 0)))
  (Q : gammaUnder.{max v w v'}.obj (op (1 : ℕ)) ⊗
    NDelta.over.{max v w v'} ((initFunctor n).obj ((takeFunctor (n + 1) 1).obj K)) ⟶ nerve C)

/-- **The first algebra of the point of a simplex of a row.** -/
theorem firstAlgebra_valuePoint : firstAlgebra (valuePoint Φ X Q) ≫ firstNerve _ _ =
    (valuesAt Φ (lift (SSet.const (gammaVertex (𝟙 _))) (𝟙 _) ≫ Q)
      (X.obj (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))).as).as.toHom := by
  refine (congrArg (· ≫ firstNerve _ _) ((firstAlgebra_eq_family _).trans
    ((congrArg (fun f => lift _ _ ≫ f ≫ evalVertex _ _) (family_valuePoint Φ X Q)).trans
      (comp_curry_evalVertex _ _ _)))).trans ?_
  refine (congrArg (· ≫ firstNerve _ _) (toHom_comap _ (valueFamily Φ X Q)).symm).trans ?_
  exact congrArg Diagram.toHom (first_valueFamily Φ X Q _ _)

end ComparisonTheorems.TCPresentation
