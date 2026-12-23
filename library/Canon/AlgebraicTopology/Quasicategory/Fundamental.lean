import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.Quasicategory.Colimit
import Canon.Logic.Universe.Grothendieck
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
/-!
# Subcategories, colimits of given shapes and pushouts of ∞-categories

Basic notions for an ∞-category `C`, given as a simplicial set: its subcategories, which come from
the subcategories of the homotopy category, its category of arrows, colimits of a family of shapes
and the functors that preserve them, and pushout squares.

The file also states, for Mathlib's model of set theory, the axiom that every set is an element of a
Grothendieck universe (`ZFSet.UniverseAxiom`).
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace ZFSet

/-- The *universe axiom* of Grothendieck and Verdier: every set is an element of some
(Grothendieck) universe. A proposition about Mathlib's model of ZFC, not an axiom of the library.
See more: Barwick, On the algebraic K-theory of higher categories, Axiom 1.1.
Original citation: Poonen, Rational Points on Varieties, §A.2.
See more: Shulman, Set theory for category theory, arXiv:0810.1279, §8; Loregian, Coend calculus,
arXiv:1501.02503, Axiom A.1.3; Johnson, Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition
1.1.1.
Catalogue: ht-def-grothendieck-universe-axiom. -/
def UniverseAxiom : Prop :=
  ∀ x : ZFSet.{u}, ∃ U : ZFSet.{u}, U.IsGrothendieckUniverse ∧ x ∈ U

end ZFSet

namespace CategoryTheory

/-- A *subcategory* of a category `C`: a set of objects and a class of morphisms between them,
containing the identity of each of its objects and closed under composition; neither full nor
replete in general.
See more: Barwick, On the algebraic K-theory of higher categories, Recollection 1.10.
See more: Barwick–Dotto–Glasman–Nardin–Shah, Exposé I, Recollection 4.1.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.2.6.
Catalogue: ht-con-1-full-subcategory-of-an-1-category. -/
structure Subcategory (C : Type*) [Category C] where
  /-- The objects of the subcategory. -/
  obj : Set C
  /-- The morphisms of the subcategory. -/
  hom : MorphismProperty C
  /-- Morphisms of the subcategory have their source in it. -/
  src_mem : ∀ ⦃x y : C⦄ (f : x ⟶ y), hom f → x ∈ obj
  /-- Morphisms of the subcategory have their target in it. -/
  tgt_mem : ∀ ⦃x y : C⦄ (f : x ⟶ y), hom f → y ∈ obj
  /-- The subcategory contains the identity of each of its objects. -/
  id_mem : ∀ x ∈ obj, hom (𝟙 x)
  /-- The subcategory is closed under composition. -/
  comp_mem : ∀ ⦃x y z : C⦄ (f : x ⟶ y) (g : y ⟶ z), hom f → hom g → hom (f ≫ g)

/-- The nerve `N(D) ⊆ N(C)` of a subcategory `D`: the `n`-simplices `x₀ → ⋯ → xₙ` of `N(C)` all of
whose objects `xᵢ` and arrows `xᵢ ⟶ xⱼ` (`i ≤ j`) lie in `D`.
See more: Barwick, On the algebraic K-theory of higher categories, Recollection 1.10.
See more: Barwick–Dotto–Glasman–Nardin–Shah, Exposé I, Recollection 4.1.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.2.6.
Catalogue: ht-con-1-full-subcategory-of-an-1-category. -/
def Subcategory.nerveSubcomplex {C : Type*} [Category C] (D : Subcategory C) :
    (nerve C).Subcomplex where
  obj _ := {σ | (∀ i, σ.obj i ∈ D.obj) ∧ ∀ ⦃i j⦄ (h : i ≤ j), D.hom (σ.map (homOfLE h))}
  map f _ hσ := ⟨fun _ ↦ hσ.1 _, fun _ _ h ↦ hσ.2 (f.unop.toOrderHom.monotone h)⟩

end CategoryTheory

namespace SSet

namespace Subcomplex

/-- A simplicial subset `A′ ⊆ A` is a *subcategory* if it is the pullback of the nerve
`N((hA)′) ⊆ N(hA)` of a subcategory `(hA)′` of the homotopy category along the unit `A ⟶ N(hA)`.
See more: Barwick, On the algebraic K-theory of higher categories, Recollection 1.10.
See more: Barwick–Dotto–Glasman–Nardin–Shah, Exposé I, Recollection 4.1.
See more: Gaitsgory–Rozenblyum, A Study in Derived Algebraic Geometry I, §1.2.6.
Catalogue: ht-con-1-full-subcategory-of-an-1-category. -/
def IsSubcategory {A : SSet.{u}} (A' : A.Subcomplex) : Prop :=
  ∃ D : Subcategory (hoFunctor.obj A),
    A' = D.nerveSubcomplex.preimage (nerveAdjunction.unit.app A)

/-- Invariance of a subcategory `A′` of `A` under equivalences: `A′` is cut out by a subcategory of
the homotopy category `hA` that contains every isomorphism of `hA` out of each of its objects.
See more: Barwick, On the algebraic K-theory of higher categories, Recollection 1.10.
Catalogue: ht-def-subcategory-stable-under-equivalences. -/
def IsStableUnderEquivalences {A : SSet.{u}} (A' : A.Subcomplex) : Prop :=
  ∃ D : Subcategory (hoFunctor.obj A),
    (∀ ⦃x y⦄ (f : x ⟶ y), IsIso f → x ∈ D.obj → D.hom f) ∧
      A' = D.nerveSubcomplex.preimage (nerveAdjunction.unit.app A)

end Subcomplex

/-- The *arrow ∞-category* `O(X) = Fun(Δ¹, X) = X^{Δ¹}`, with `O(X)ₙ = Mor(Δ¹ × Δⁿ, X)`.
See more: Barwick, On the algebraic K-theory of higher categories, Notation 1.15.
See more: Barwick–Dotto–Glasman–Nardin–Shah, Exposé I, Appendix A, unnumbered (glossary entry).
Original citation: Riehl, Categorical Homotopy Theory, §18.2.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 2.4.1.
See more: Barwick, On the algebraic K-theory of higher categories, Example 3.3, unnumbered.
Catalogue: ht-not-arrow-category. -/
noncomputable def arrowObj (X : SSet.{u}) : SSet.{u} :=
  (ihom Δ[1]).obj X

/-- `C` *admits all `K`-shaped colimits*: every diagram `p : K ⟶ C` has a colimit cocone, i.e.
the fibres of `Colim(K▷, C) ⟶ Fun(K, C)` are nonempty.
See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-cocompleteness-relative-to-a-diagram-shape. -/
def HasFatColimitsOfShape (K C : SSet.{u}) : Prop :=
  ∀ p : K ⟶ C, ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c

/-- `C` *admits all `𝔄`-shaped colimits* for a family `𝔄` of shapes.
See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-cocompleteness-relative-to-a-diagram-shape. -/
def HasFatColimitsOfShapes (𝔄 : Set SSet.{u}) (C : SSet.{u}) : Prop :=
  ∀ K ∈ 𝔄, HasFatColimitsOfShape K C

/-- A functor `f : C′ ⟶ C` *preserves `𝔄`-shaped colimits* if for every `K ∈ 𝔄` it sends each
colimit cocone under `p : K ⟶ C′` (apex `x`, legs `λ`) to a colimit cocone under `p ≫ f` (apex
`f x`, legs `f ∘ λ`).
See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-colimit-preserving-functor. -/
def PreservesFatColimitsOfShapes (𝔄 : Set SSet.{u}) {C' C : SSet.{u}} (f : C' ⟶ C) : Prop :=
  ∀ K ∈ 𝔄, ∀ (p : K ⟶ C') (c : (coconeSpace p) _⦋0⦌), IsColimitCocone c → MapsToColimit f c

/-- `Fun_𝔄(C′, C) ⊆ Fun(C′, C)`: the simplices of the functor category all of whose vertices are
functors `C′ ⟶ C` that preserve the colimits of every shape in `𝔄`.
See more: Barwick, On the algebraic K-theory of higher categories, Recollection 2.6.
Catalogue: ht-def-colimit-preserving-functor. -/
noncomputable def funPreservingFatColimits (𝔄 : Set SSet.{u}) (C' C : SSet.{u}) :
    ((ihom C').obj C).Subcomplex where
  obj n := {σ | ∀ v : ⦋0⦌ ⟶ n.unop, PreservesFatColimitsOfShapes 𝔄
    (lift (𝟙 C') (stdSimplex.isTerminalObj₀.from C') ≫
      uncurry (yonedaEquiv.symm (((ihom C').obj C).map v.op σ)))}
  map f σ hσ v := by
    have := hσ (v ≫ f.unop)
    rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at this

/-- A *pushout square* in an ∞-category `C`: a colimit cocone under a span `Λ²₀ ⟶ C`,
`X₁₀ ← X₀₀ → X₀₁`, with apex `X₁₁`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 2.5.
See more: Groth, A short course on ∞-categories, Definition 2.29(i).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 6.6.5.
See more: Lurie, Kerodon, Definition 7.6.3.1 (tag 03FF); Adámek, Herrlich, Strecker, Abstract and
Concrete Categories, 11.30.
Catalogue: ht-def-pushout-2. -/
def IsFatPushout {C : SSet.{u}} {p : (Λ[2, 0] : SSet.{u}) ⟶ C} (c : (coconeSpace p) _⦋0⦌) :
    Prop :=
  IsColimitCocone c

end SSet
