import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.AlgebraicTopology.Reedy.Latching
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.CategoryTheory.InfinityTwo.Basic

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.FinPointed

/-- A map of finite pointed sets is *inert* if every point of the target other than the base point
has exactly one preimage. -/
def inert : MorphismProperty FinPointed := fun _ b f =>
  ∀ j : Fin b, ∃! i, f.hom.toFun i = some j

/-- A map of finite pointed sets is *idle* if every point of the target other than the base point
has at most one preimage.  The map from `⟨0⟩` to `⟨1⟩` is idle and not inert. -/
def idle : MorphismProperty FinPointed := fun _ b f =>
  ∀ (j : Fin b) (i i'), f.hom.toFun i = some j → f.hom.toFun i' = some j → i = i'

end CategoryTheory.FinPointed

namespace SSet

abbrev finPointedNerve : SSet.{u} := uliftFunctor.obj (nerve FinPointed)

abbrev finPointedOpNerve : SSet.{u} := uliftFunctor.obj (nerve FinPointedᵒᵖ)

variable {C₁ C₂ X : SSet.{u}}

def PreservesCocartesianEdgesOver (W : X _⦋1⦌ → Prop) (q₁ : C₁ ⟶ X) (q₂ : C₂ ⟶ X)
    (F : C₁ ⟶ C₂) : Prop :=
  ∀ e : C₁ _⦋1⦌, W (q₁.app _ e) → IsCocartesianEdge q₁ e → IsCocartesianEdge q₂ (F.app _ e)

def PreservesCartesianEdgesOver (W : X _⦋1⦌ → Prop) (q₁ : C₁ ⟶ X) (q₂ : C₂ ⟶ X)
    (F : C₁ ⟶ C₂) : Prop :=
  ∀ e : C₁ _⦋1⦌, W (q₁.app _ e) → IsCartesianEdge q₁ e → IsCartesianEdge q₂ (F.app _ e)

/-- A map `q : C₁ ⟶ C₂` of simplicial sets is called an *isofibration* when it is an inner fibration and,
for every vertex `x` of `C₁`, each invertible edge of `C₂` that starts at `q x` is the image of
an invertible edge of `C₁` that starts at `x`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.113.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definition
6.2.7 -/
def IsIsofibration (q : C₁ ⟶ C₂) : Prop :=
  innerFibrations q ∧ ∀ (x : C₁ _⦋0⦌) (e : C₂ _⦋1⦌), C₂.δ 1 e = q.app _ x →
    C₂.IsInvertibleEdge e → ∃ e' : C₁ _⦋1⦌, C₁.δ 1 e' = x ∧ q.app _ e' = e ∧ C₁.IsInvertibleEdge e'

def IsSymmetricMonoidalFunctor (q₁ : C₁ ⟶ finPointedNerve) (q₂ : C₂ ⟶ finPointedNerve)
    (F : C₁ ⟶ C₂) : Prop :=
  F ≫ q₂ = q₁ ∧ PreservesCocartesianEdgesOver (fun _ => True) q₁ q₂ F

/-- A map over the nerve of the category of finite pointed sets is a *right-lax symmetric monoidal
functor*, in the sense of Gaitsgory and Rozenblyum (volume I, Chapter 9, 1.2.3), if it sends
coCartesian edges over idle maps to coCartesian edges.  The map from `⟨0⟩` to `⟨1⟩` is idle, so
such a functor preserves the unit up to equivalence, while it need not preserve tensor products.
What other authors call a lax symmetric monoidal functor need not preserve the unit: it is asked
for the inert maps only, and Gaitsgory and Rozenblyum call it non-unital right-lax.  A commutative
algebra whose unit is not invertible is lax in that sense and not in the present one. -/
def IsRightLaxSymmetricMonoidalFunctor (q₁ : C₁ ⟶ finPointedNerve)
    (q₂ : C₂ ⟶ finPointedNerve) (F : C₁ ⟶ C₂) : Prop :=
  F ≫ q₂ = q₁ ∧ PreservesCocartesianEdgesOver
    (fun e : finPointedNerve.{u} _⦋1⦌ => FinPointed.idle e.down.hom) q₁ q₂ F

/-- A map over the nerve of the opposite of the category of finite pointed sets is a *non-unital
left-lax symmetric monoidal functor* if it sends Cartesian edges over inert maps to Cartesian
edges.  Neither the unit nor tensor products need be preserved. -/
def IsNonUnitalLeftLaxSymmetricMonoidalFunctor (q₁ : C₁ ⟶ finPointedOpNerve)
    (q₂ : C₂ ⟶ finPointedOpNerve) (F : C₁ ⟶ C₂) : Prop :=
  F ≫ q₂ = q₁ ∧ PreservesCartesianEdgesOver
    (fun e : finPointedOpNerve.{u} _⦋1⦌ => FinPointed.inert e.down.hom.unop) q₁ q₂ F

end SSet

namespace CategoryTheory

structure SymmetricMonoidalInfinityTwoCategory where
  toGammaObject : GammaObject (SimplicialObject SSet.{u})
  isInfinityTwoCategory (n : FinPointed) : (toGammaObject.obj n).IsInfinityTwoCategory
  segal (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    SSet.IsCategoricalEquivalence ((toGammaObject.segalMap n).app k)

namespace SimplicialObject

def firstRowFunctor : SimplicialObject SSet.{u} ⥤ SSet.{u} :=
  (whiskering SSet.{u} (Type u)).obj ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))

def finPointedEdges (W : MorphismProperty FinPointed) :
    (firstRowFunctor.obj (SSet.toInfinityTwo SSet.finPointedNerve.{u})) _⦋1⦌ → Prop :=
  fun α => ∃ e : (SSet.finPointedNerve.{u} _⦋1⦌), W e.down.hom ∧
    α = (fst _ _ ≫ SSet.yonedaEquiv.symm e :
      SSet.stdSimplex.obj ⦋1⦌ ⊗ SSet.codiscreteSimplex.obj ⦋0⦌ ⟶ SSet.finPointedNerve.{u})

def IsJoyalReedyFibrant (E : SimplicialObject SSet.{u}) : Prop :=
  ∀ n : ℕ, SSet.IsIsofibration (matchingMap n E)

variable {E₁ E₂ : SimplicialObject SSet.{u}}

/-- A map over `Fin∗` between symmetric monoidal (∞,2)-categories is a *non-unital right-lax
symmetric monoidal functor* if it sends coCartesian 1-morphisms over inert maps to coCartesian
1-morphisms.  Neither the unit nor tensor products need be preserved. -/
def IsNonUnitalRightLaxSymmetricMonoidalTwoFunctor
    (p₁ : E₁ ⟶ SSet.toInfinityTwo SSet.finPointedNerve)
    (p₂ : E₂ ⟶ SSet.toInfinityTwo SSet.finPointedNerve) (F : E₁ ⟶ E₂) : Prop :=
  F ≫ p₂ = p₁ ∧
    SSet.PreservesCocartesianEdgesOver (finPointedEdges FinPointed.inert)
      (firstRowFunctor.map p₁) (firstRowFunctor.map p₂) (firstRowFunctor.map F)

end SimplicialObject

end CategoryTheory
