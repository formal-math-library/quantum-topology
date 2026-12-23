import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.StringSimplices
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ValueDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.AmbientPoints

/-!
# Points given by the values of a functor of two variables

Let `Φ` be a normal pseudofunctor of two variables, an object of a bicategory `B` and an object of
a category `C`.  A simplex of a row of `B`, together with the objects of `C` at the pointed finite
sets and multi-simplices, gives a point of the `Γ`-object of all maps into the powers of the rows of
the bicategory of the values.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.valuePoint`: the point.
* `ComparisonTheorems.TCPresentation.map_valuePoint`: it is natural.
-/

universe u v w v' w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

open CategoryTheory Bicategory MonoidalCategory Opposite Simplicial SSet InfinityCat
open HigherCat (SegalGamma dropFunctor initFunctor rowsAmbient takeFunctor)
open CartesianMonoidalCategory (fst snd)
open Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

open StrongArrows

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  {D : Type v} [Bicategory.{w, v'} D]

section

variable {C C' : Type u} [Category.{0} C] [Category.{0} C']
  (Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D)
  {Φ' : StrictlyUnitaryPseudofunctor (B' × LocallyDiscrete C') D}
  {b b' l l' : SimplexCategory} {T T' : SSet.{u}}

/-- The values of a simplex of a row at the objects of a category over a simplicial set. -/
def valueFamily (X : Diagram (SSet.stdSimplex.{u}.obj b) (Chains B l)) (Q : T ⟶ nerve C) :
    Diagram (SSet.stdSimplex.{u}.obj b ⊗ T) (Chains D l) :=
  valueDiagram Φ (X.comap (fst _ _)) (snd _ _ ≫ Q)

variable {Φ} {ρ : StrictlyUnitaryPseudofunctor B B'} {β : C' ⥤ C}

/-- The values of a restriction. -/
theorem valueFamily_restrictSimplex (h : IsBaseChange Φ Φ' ρ β) (g : b' ⟶ b) (c : l' ⟶ l)
    {φ : T' ⟶ T} {Q : T ⟶ nerve C} {Q' : T' ⟶ nerve C'} (hQ : Q' ≫ nerveMap β = φ ≫ Q)
    (X : Diagram (SSet.stdSimplex.{u}.obj b) (Chains B l)) :
    valueFamily Φ' (restrictSimplex ρ g c X) Q' =
      Chains.reindex c ((valueFamily Φ X Q).comap (SSet.stdSimplex.map g ⊗ₘ φ)) := by
  have h₁ : Chains.reindex c ((valueFamily Φ X Q).comap (SSet.stdSimplex.map g ⊗ₘ φ)) =
      Chains.reindex c (valueDiagram Φ ((X.comap (SSet.stdSimplex.map g)).comap (fst _ _))
        ((snd _ _ ≫ Q') ≫ nerveMap β)) := by
    rw [Category.assoc, hQ]
    rfl
  rw [h₁, ← h.valueDiagram_eq]
  rfl

end

variable {C C' : Type (max v w v')} [Category.{0} C] [Category.{0} C']
  (Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) D)
  {Φ' : StrictlyUnitaryPseudofunctor (B' × LocallyDiscrete C') D}
  {n : ℕ} {m m' : SegalGamma} {K K' : Fin (n + 1 + 1) → SimplexCategory}
  (X : Diagram (SSet.stdSimplex.{max v w v'}.obj ((takeFunctor (n + 1) 1).obj K (Fin.last n)))
    (Chains B ((dropFunctor (n + 1) 1).obj K 0)))
  (Q : gammaUnder.{max v w v'}.obj (op m) ⊗
    NDelta.over.{max v w v'} ((initFunctor n).obj ((takeFunctor (n + 1) 1).obj K)) ⟶ nerve C)

/-- The point of the ambient space that a simplex of a row gives. -/
def valuePoint : (((rowsAmbient (rows D) n).obj m).obj (op K)) _⦋0⦌ :=
  ambientPoint (𝒱 := rows D) (valueFamily Φ X Q).toHom

/-- The family of algebras of the point. -/
theorem family_valuePoint : family (chainMap (valuePoint Φ X Q)) =
    MonoidalClosed.curry (valueFamily Φ X Q).toHom :=
  family_chainMap_ambientPoint (𝒱 := rows D) (valueFamily Φ X Q).toHom

variable {Φ} {ρ : StrictlyUnitaryPseudofunctor B B'} {β : C' ⥤ C} {Q}

/-- **The point of a simplex of a row is natural.** -/
theorem map_valuePoint (h : IsBaseChange Φ Φ' ρ β) (f : m ⟶ m') (g : K' ⟶ K)
    {Q' : gammaUnder.{max v w v'}.obj (op m') ⊗
      NDelta.over.{max v w v'} ((initFunctor n).obj ((takeFunctor (n + 1) 1).obj K')) ⟶ nerve C'}
    (hQ : Q' ≫ nerveMap β = (gammaUnder.{max v w v'}.map f.op ⊗ₘ
      (NDelta.overFunctor.{max v w v'} n).map ((initFunctor n).map
        ((takeFunctor (n + 1) 1).map g))) ≫ Q) :
    (((rowsAmbient (rows D) n).map f).app (op K')).app _
        ((((rowsAmbient (rows D) n).obj m).map g.op).app _ (valuePoint Φ X Q)) =
      valuePoint Φ' (restrictSimplex ρ ((takeFunctor (n + 1) 1).map g (Fin.last n))
        ((dropFunctor (n + 1) 1).map g 0) X) Q' := by
  refine (congrArg _ (map_ambientPoint (𝒱 := rows D) (valueFamily Φ X Q).toHom g)).trans
    ((gammaMap_ambientPoint (𝒱 := rows D) _ f).trans (congrArg (ambientPoint (𝒱 := rows D)) ?_))
  rw [valueFamily_restrictSimplex h _ _ hQ]
  have key {A A' B B' C C' E : SSet.{max v w v'}} (a : A' ⟶ A) (b : B' ⟶ B) (c : C' ⟶ C)
      (e : A ⊗ (B ⊗ C) ⟶ E) : (𝟙 _ ⊗ₘ (b ⊗ₘ 𝟙 _)) ≫ (a ⊗ₘ (𝟙 _ ⊗ₘ c)) ≫ e =
        (a ⊗ₘ (b ⊗ₘ c)) ≫ e := by
    simp only [MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  refine (key _ _ _ _).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact congrArg (· ≫ (rows D).map ((dropFunctor (n + 1) 1).map g).op)
    (toHom_comap _ (valueFamily Φ X Q)).symm

end ComparisonTheorems.TCPresentation
