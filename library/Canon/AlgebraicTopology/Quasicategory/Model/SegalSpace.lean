import Canon.AlgebraicTopology.Quasicategory.Fundamental
import Canon.AlgebraicTopology.Quasicategory.Presentable
import Canon.AlgebraicTopology.Reedy.Latching
import Canon.AlgebraicTopology.ModelCategory.CofibrantlyGenerated
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Sites.Sheaf


universe w v u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory HomotopicalAlgebra

namespace CategoryTheory.Functor

variable {J : Type} [SmallCategory J] {ℳ : Type u} [Category.{v} ℳ]

def IsWeightedLocal (P : MorphismProperty ℳ) (S : MorphismProperty (Jᵒᵖ ⥤ Type))
    (X : Jᵒᵖ ⥤ ℳ) : Prop :=
  ∀ ⦃A B : Jᵒᵖ ⥤ Type⦄ (i : A ⟶ B), S i →
    ∃ (_ : HasWeightedLimit A X) (_ : HasWeightedLimit B X), P (weightedLimFlipObjMap i X)

noncomputable def leibnizWeightedLimMap {A B : Jᵒᵖ ⥤ Type} (i : A ⟶ B) {X Y : Jᵒᵖ ⥤ ℳ}
    (p : X ⟶ Y) [HasWeightedLimit A X] [HasWeightedLimit B X] [HasWeightedLimit A Y]
    [HasWeightedLimit B Y] [HasPullback (weightedLimFlipObjMap i Y) (A.weightedLimObjMap p)] :
    B.weightedLimObjObj X ⟶ pullback (weightedLimFlipObjMap i Y) (A.weightedLimObjMap p) :=
  pullback.lift (B.weightedLimObjMap p) (weightedLimFlipObjMap i X) (by
    ext
    simp only [Category.assoc, weightedLimObjObjMap_π, weightedLimObjMap_π,
      weightedLimObjObjMap_π_assoc])

def IsLeibnizWeightedLocal (P : MorphismProperty ℳ) (S : MorphismProperty (Jᵒᵖ ⥤ Type))
    {X Y : Jᵒᵖ ⥤ ℳ} (p : X ⟶ Y) : Prop :=
  ∀ ⦃A B : Jᵒᵖ ⥤ Type⦄ (i : A ⟶ B), S i →
    ∃ (_ : HasWeightedLimit A X) (_ : HasWeightedLimit B X) (_ : HasWeightedLimit A Y)
      (_ : HasWeightedLimit B Y) (_ : HasPullback (weightedLimFlipObjMap i Y)
        (A.weightedLimObjMap p)), P (leibnizWeightedLimMap i p)

end CategoryTheory.Functor

namespace SSet

def coherentIsoVertex : MorphismProperty SSet.{0} :=
  .ofHoms fun _ : Unit ↦ yonedaEquiv.symm coherentIso.x₀

def IsCoherentEquivalence {A B : SSet.{u}} (f : A ⟶ B) : Prop :=
  ∃ (g : B ⟶ A) (α : A ⟶ (ihom coherentIso.{u}).obj A) (β : B ⟶ (ihom coherentIso.{u}).obj B),
    α ≫ evalAt A coherentIso.x₀ = 𝟙 A ∧ α ≫ evalAt A coherentIso.x₁ = f ≫ g ∧
      β ≫ evalAt B coherentIso.x₀ = g ≫ f ∧ β ≫ evalAt B coherentIso.x₁ = 𝟙 B

end SSet

namespace CategoryTheory.SimplicialObject

variable {ℳ : Type u} [Category.{v} ℳ] (F T : MorphismProperty ℳ)

/-- `X` is Reedy fibrant for the class `F`: its limits weighted by the boundary and by the whole
of each standard simplex exist and the maps between them induced by the inclusions lie in `F`. -/
def IsReedyFibrantFor (X : SimplicialObject ℳ) : Prop :=
  Functor.IsWeightedLocal F SSet.modelCategoryQuillen.I.{0} X

abbrev IsReedyFibrantSpace (X : SimplicialObject SSet.{u}) : Prop :=
  X.IsReedyFibrantFor SSet.modelCategoryQuillen.J.rlp

/-- `X` is a Segal object for the classes `F` and `T`: it is Reedy fibrant for `F` and the maps
of weighted limits induced by the inner horn inclusions exist and lie in `T`. -/
def IsSegalObjectFor (X : SimplicialObject ℳ) : Prop :=
  X.IsReedyFibrantFor F ∧ Functor.IsWeightedLocal T SSet.innerHornInclusions X

/-- `X` is a Rezk object for the classes `F` and `T`: it is a Segal object for them and the map
of weighted limits induced by the source vertex of the coherent isomorphism lies in `T`. -/
def IsRezkObjectFor (X : SimplicialObject ℳ) : Prop :=
  X.IsSegalObjectFor F T ∧ Functor.IsWeightedLocal T SSet.coherentIsoVertex X

def IsRezkIsofibration {X Y : SimplicialObject ℳ} (p : X ⟶ Y) : Prop :=
  Functor.IsLeibnizWeightedLocal F SSet.modelCategoryQuillen.I.{0} p ∧
    Functor.IsLeibnizWeightedLocal T SSet.innerHornInclusions p ∧
      Functor.IsLeibnizWeightedLocal T SSet.coherentIsoVertex p

def IsRezkWeakEquivalence {U V : SimplicialObject ℳ} (w : U ⟶ V) : Prop :=
  ∀ X : SimplicialObject ℳ, X.IsRezkObjectFor F T →
    SSet.IsCoherentEquivalence (eHomWhiskerRight SSet w X)

def row0 : SimplicialObject SSet.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj ((evaluation _ _).obj (op ⦋0⦌))

section ModelCategory

variable [ModelCategory ℳ] (X : SimplicialObject ℳ)

/-- A simplicial object of a model category is *Reedy fibrant* if every matching map, the map
from its `m`-th term to its limit weighted by `∂Δ[m]`, exists and is a fibration.

See more: Goerss–Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537
Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.559.
See more: Goerss–Schemmerhorn, Model Categories and Simplicial Methods, arXiv:math/0609537 -/
def IsReedyFibrant : Prop :=
  X.IsReedyFibrantFor (fibrations ℳ)

/-- A simplicial object of a model category is a *Segal object* if it is Reedy fibrant and, for
each inner horn `Λ[n, k]`, restriction from its `n`-th term to its limit weighted by the horn is
a trivial fibration.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.559.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Proposition
2.2.9 and its proof; Riehl, Homotopical categories, arXiv:1904.00886; Riehl–Verity, The
comprehension construction, arXiv:1706.10023, Definition 3.1
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Proposition
2.2.9 and its proof; Riehl, Homotopical categories, arXiv:1904.00886; Riehl–Verity, The
comprehension construction, arXiv:1706.10023, Definition 3.1
Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.560.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Proposition
2.2.9 and its proof; Riehl, Homotopical categories, arXiv:1904.00886; Riehl–Verity, The
comprehension construction, arXiv:1706.10023, Definition 3.1 -/
def IsSegalObject : Prop :=
  X.IsReedyFibrant ∧ Functor.IsWeightedLocal (trivialFibrations ℳ) SSet.innerHornInclusions X

/-- A simplicial object of a model category is a *Rezk object* if it is a Segal object and
restriction from its limit weighted by the walking isomorphism to its `0`-th term, at the source
vertex, is a trivial fibration.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.559.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Proposition
2.2.9 and its proof; Riehl, Homotopical categories, arXiv:1904.00886; Riehl–Verity, The
comprehension construction, arXiv:1706.10023, Definition 3.1
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Proposition
2.2.9 and its proof; Riehl, Homotopical categories, arXiv:1904.00886; Riehl–Verity, The
comprehension construction, arXiv:1706.10023, Definition 3.1
Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.560.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Proposition
2.2.9 and its proof; Riehl, Homotopical categories, arXiv:1904.00886; Riehl–Verity, The
comprehension construction, arXiv:1706.10023, Definition 3.1 -/
def IsRezkObject : Prop :=
  X.IsSegalObject ∧ Functor.IsWeightedLocal (trivialFibrations ℳ) SSet.coherentIsoVertex X

end ModelCategory

end CategoryTheory.SimplicialObject

namespace HomotopicalAlgebra.ModelCategory

class IsCisinski (C : Type u) [Category.{v} C] [ModelCategory C] : Prop where
  isGrothendieckTopos : IsGrothendieckTopos C
  isCombinatorial : IsCombinatorial.{v} C
  cofibrations_eq : cofibrations C = MorphismProperty.monomorphisms C

end HomotopicalAlgebra.ModelCategory

def SimplexCategory.bisimplicialAdjunction :
    (Functor.whiskeringLeft _ _ (Type u)).obj (CategoryTheory.Prod.fst SimplexCategory _).op ⊣
      (Functor.whiskeringLeft _ _ (Type u)).obj ((𝟭 _).prod' ((Functor.const _).obj ⦋0⦌)).op :=
  (Adjunction.mkOfHomEquiv (F := CategoryTheory.Prod.fst SimplexCategory SimplexCategory)
    (G := (𝟭 _).prod' ((Functor.const _).obj ⦋0⦌))
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦ (f, isTerminalZero.from _)
          invFun := fun g ↦ g.1
          left_inv := fun _ ↦ rfl
          right_inv := fun g ↦ Prod.ext rfl (isTerminalZero.hom_ext _ _) } }).op.whiskerLeft _

namespace SSet

def rezkCodiscreteSimplex : SimplexCategory ⥤ SSet.{0} where
  obj n := nerve (Codiscrete (Fin (n.len + 1)))
  map f := nerveMap (Codiscrete.functorOfFun f.toOrderHom)
  map_id _ := rfl
  map_comp _ _ := rfl

def rezkNerve : SSet.{0} ⥤ SimplicialObject SSet.{0} :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj ((prodOpEquiv (C := SimplexCategory)
    (D := SimplexCategory)).inverse ⋙ (stdSimplex.prod rezkCodiscreteSimplex ⋙ tensor SSet).op) ⋙
      Functor.curry

structure ThetaShape where
  Θ : Type
  [cat : SmallCategory Θ]
  boundaries : MorphismProperty (Θᵒᵖ ⥤ Type)
  segal : MorphismProperty (Θᵒᵖ ⥤ Type)
  completeness : MorphismProperty (Θᵒᵖ ⥤ Type)

attribute [instance] ThetaShape.cat

def ThetaShape.IsSpace (S : ThetaShape) (X : S.Θᵒᵖ ⥤ SSet.{0}) : Prop :=
  X.IsWeightedLocal modelCategoryQuillen.J.rlp S.boundaries ∧
    X.IsWeightedLocal trivialFibrations S.segal ∧
      X.IsWeightedLocal trivialFibrations S.completeness

def pointBoundary :
    (Functor.const (Discrete PUnit.{1})ᵒᵖ).obj PEmpty.{1} ⟶ coyoneda.obj (op (op ⟨⟨⟩⟩)) where
  app _ := TypeCat.ofHom (fun x ↦ x.elim)
  naturality _ _ _ := by ext x; exact x.elim

def pointShape : ThetaShape where
  Θ := Discrete PUnit.{1}
  boundaries := MorphismProperty.ofHoms (fun _ : Unit ↦ pointBoundary)
  segal := ⊥
  completeness := ⊥

def deltaShape : ThetaShape :=
  ⟨SimplexCategory, modelCategoryQuillen.I.{0}, innerHornInclusions, coherentIsoVertex⟩

end SSet
