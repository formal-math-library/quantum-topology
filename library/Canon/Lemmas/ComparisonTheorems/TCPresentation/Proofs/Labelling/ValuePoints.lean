import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ValueCurry
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.StringCells
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.ValuePoints

/-!
# The values of the points given by a functor of two variables

The value, at the identity of `⟨1⟩`, of the point of a simplex of a row is the diagram of the values
of the simplex.

## Main results

* `ComparisonTheorems.TCPresentation.pointValue_valuePoint`: the value.
-/

universe v w v' w₁ v₁ u₁

noncomputable section

open CategoryTheory Bicategory MonoidalCategory Opposite Simplicial SSet InfinityCat
open HigherCat (SegalGamma dropFunctor initFunctor takeFunctor)
open HigherCat.Bridge (gammaIdentity)
open CartesianMonoidalCategory (fst snd lift)
open Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type v} [Bicategory.{w, v'} D]
  {C : Type (max v w v')} [Category.{0} C]
  (Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D) {n : ℕ}
  {K : Fin (n + 1 + 1) → SimplexCategory}
  (X : Diagram (SSet.stdSimplex.{max v w v'}.obj ((takeFunctor (n + 1) 1).obj K (Fin.last n)))
    (Chains B ((dropFunctor (n + 1) 1).obj K 0)))
  (Q : gammaUnder.{max v w v'}.obj (op (1 : ℕ)) ⊗
    NDelta.over.{max v w v'} ((initFunctor n).obj ((takeFunctor (n + 1) 1).obj K)) ⟶ nerve C)

/-- **The value of the point of a simplex of a row.** -/
theorem pointValue_valuePoint : pointValue (valuePoint Φ X Q) =
    (valuesOver Φ X (lift (SSet.const (gammaIdentity (1 : ℕ))) (𝟙 _) ≫ Q)).toHom := by
  refine (pointValue_eq_family _).trans ((congrArg (_ ≫ ·)
    ((congrArg MonoidalClosed.uncurry (family_valuePoint Φ X Q)).trans
      (MonoidalClosed.uncurry_curry _))).trans ?_)
  exact (toHom_comap _ (valueFamily Φ X Q)).symm

section Cells

variable {K : Fin (1 + 1 + 1) → SimplexCategory}
  (X : Diagram (SSet.stdSimplex.{max v w v'}.obj (K 1)) (Chains B (K 2)))
  (Q : gammaUnder.{max v w v'}.obj (op (1 : ℕ)) ⊗
    NDelta.over.{max v w v'} ((initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj K)) ⟶ nerve C)

/-- The diagram of the values of the point of a simplex of a row. -/
theorem cellDiagram_valuePoint : cellDiagram (valuePoint Φ (K := K) X Q) =
    valuesOver Φ X ((NDelta.overFunctor 1).map (firstIndex K).hom ≫
      lift (SSet.const (gammaIdentity (1 : ℕ))) (𝟙 _) ≫ Q) := by
  let Z := valuesOver Φ X (lift (SSet.const (gammaIdentity (1 : ℕ))) (𝟙 _) ≫ Q)
  have h : Diagram.homEquiv.symm (pointValue (valuePoint Φ (K := K) X Q)) = Z :=
    (congrArg Diagram.homEquiv.symm (pointValue_valuePoint Φ (K := K) X Q)).trans
      (Equiv.symm_apply_apply Diagram.homEquiv Z)
  have h' : cellDiagram (valuePoint Φ (K := K) X Q) = Z.comap (cellIncl K).hom :=
    (homEquiv_symm_comp _ _).trans (congrArg (Diagram.comap (cellIncl K).hom) h)
  exact h'.trans (comap_valuesOver Φ X _ _)

end Cells

end ComparisonTheorems.TCPresentation
