import Canon.AlgebraicTopology.Quasicategory.Comma
import Canon.CategoryTheory.Localization.Hammock
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.Op
import Mathlib.CategoryTheory.CodiscreteCategory


universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
  SimplicialCategory Opposite

namespace SSet

def IsCategoricalEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ A : SSet.{u}, (hoEHomMap A f).IsEquivalence

/-- Two vertices of a simplicial set are `VertexIso` when they are isomorphic in its homotopy
category. Such vertices lie in one connected component, and in a Kan complex the converse holds:
the relation is then that of two points of a space lying in the same component, which is how the
essential image of a map of spaces is read on points.

Convention: points of a space are compared up to path components, in the form of isomorphism in the homotopy category, stated for every simplicial set. -/
def VertexIso (X : SSet.{u}) (a b : X _⦋0⦌) : Prop :=
  Nonempty ((hoFunctor.obj.equiv X).symm a ≅ (hoFunctor.obj.equiv X).symm b)

/-- An edge `e` of a simplicial set `X` is *invertible* when there is an edge in the opposite
direction together with two `2`-simplices exhibiting both composites as degenerate edges. In an
∞-category (a quasicategory) these are the invertible morphisms: the morphisms with a right and a
left inverse, possibly different. In the nerve of a category they are the edges of isomorphisms.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.35.
See more: Ramero, ∞-Categories and Homotopical Algebra, Definition 2.5.4(iii)
Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.41.
See more: Ramero, ∞-Categories and Homotopical Algebra, Corollary 2.6.13(ii)
Convention: invertible morphism of Definition 1.5.1, in the form of Corollary 1.6.8 (one inverse for both sides; equivalent in an ∞-category); X is any simplicial set, where this form is the definition; it serves to form the cores which, levelwise, give the underlying (∞,1)-category of an (∞,2)-category. -/
def IsInvertibleEdge (X : SSet.{u}) (e : X _⦋1⦌) : Prop :=
  Nonempty (Edge.InvStruct (Edge.mk e rfl rfl))

/-- The subcomplex of a simplicial set `X` formed by the simplices all of whose edges are
invertible and all of whose vertices satisfy `P`. For `P` always true it is the *core* of `X`: for
an `(∞,1)`-category, a quasicategory, its ∞-groupoid core. For a general `P` it is the part of the
core on the vertices that satisfy `P`.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.375.
See more: Riehl and Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent
nerves, arXiv:1808.09834, Definition 2.2.5
Convention: `P` selects vertices, `P` always true giving the core; stated for every simplicial set, where a standard treatment takes a quasicategory. It is the part (−)_Spc of the underlying (∞,1)-category: S^(1-Cat) is this core in every level of Seq_•(S). -/
def isoSubcomplex (X : SSet.{u}) (P : X _⦋0⦌ → Prop) : X.Subcomplex where
  obj U := {σ | ∀ f : ⦋1⦌ ⟶ U.unop,
    P (X.δ 1 (X.map f.op σ)) ∧ X.IsInvertibleEdge (X.map f.op σ)}
  map i σ hσ f := by
    simpa only [Set.mem_ofPred_eq, op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using
      hσ (f ≫ i.unop)

abbrev isoCore (X : SSet.{u}) : X.Subcomplex := X.isoSubcomplex fun _ => True

def coreFunctor : SSet.{u} ⥤ SSet.{u} where
  obj X := X.isoCore
  map {X Y} g := Subcomplex.lift (X.isoCore.ι ≫ g) (by
    rintro U _ ⟨⟨x, hx⟩, rfl⟩ f
    obtain ⟨-, ⟨I⟩⟩ := hx f
    exact ⟨trivial, ⟨(I.map g).ofEq (NatTrans.naturality_apply g f.op x)⟩⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

def codiscreteSimplex : SimplexCategory ⥤ SSet.{u} :=
  forget SimplexCategory ⋙ CategoryTheory.uliftFunctor ⋙ Codiscrete.functorToCat ⋙
    nerveFunctor

def toInfinityTwoFunctor : SSet.{u} ⥤ SimplicialObject SSet.{u} :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj
    ((prodOpEquiv (C := SimplexCategory) (D := SimplexCategory)).inverse ⋙
      (stdSimplex.prod codiscreteSimplex ⋙ tensor SSet.{u}).op) ⋙ Functor.curry

abbrev toInfinityTwo (C : SSet.{u}) : SimplicialObject SSet.{u} :=
  toInfinityTwoFunctor.obj C

abbrev QCat.funCat (A B : QCat.{u}) : SSet.{u} := A ⟶[SSet] B

end SSet

namespace CategoryTheory.SimplicialObject

variable (E : SimplicialObject SSet.{u})

def IsInvertiblePoint (α : (E _⦋1⦌) _⦋0⦌) : Prop :=
  ∃ (β : (E _⦋1⦌) _⦋0⦌) (σ τ : (E _⦋2⦌) _⦋0⦌)
    (x y : (E _⦋0⦌) _⦋0⦌),
    (E _⦋1⦌).VertexIso ((E.δ 2).app _ σ) α ∧
    (E _⦋1⦌).VertexIso ((E.δ 0).app _ σ) β ∧
    (E _⦋1⦌).VertexIso ((E.δ 1).app _ σ) ((E.σ 0).app _ x) ∧
    (E _⦋1⦌).VertexIso ((E.δ 2).app _ τ) β ∧
    (E _⦋1⦌).VertexIso ((E.δ 0).app _ τ) α ∧
    (E _⦋1⦌).VertexIso ((E.δ 1).app _ τ) ((E.σ 0).app _ y)

/-- The full subspace of the space of arrows `E_1` on the invertible points: for a Segal space `E`
it is `(E_1)^invert`, formed by the simplices all of whose vertices are invertible. In general it
keeps only the invertible edges between them, so that it is a space when `E_1` is a quasicategory.

See more: gaitsgory-rozenblyum-vol1 p.469
See more: gaitsgory-rozenblyum-vol1 p.469
Convention: stated for every simplicial object of simplicial sets. On the source's domain, a Segal space, `E_1` is a Kan complex, so every edge is invertible and this is the full subspace; elsewhere it is the default inside the core of `E_1`, used for completeness. -/
abbrev invertibleOneMorphisms : (E _⦋1⦌).Subcomplex :=
  (E _⦋1⦌).isoSubcomplex E.IsInvertiblePoint

structure IsInfinityTwoCategory : Prop where
  quasicategory (n : SimplexCategoryᵒᵖ) : (E.obj n).Quasicategory
  kanComplex_zero : (E _⦋0⦌).KanComplex
  segal :
    ∀ n₁ n₂ : ℕ, ∃ s : E _⦋n₁ + n₂⦌ ⟶ SSet.comma
        (E.map (SimplexCategory.const ⦋0⦌ ⦋n₁⦌ (Fin.last n₁)).op)
          (E.map (SimplexCategory.const ⦋0⦌ ⦋n₂⦌ 0).op),
      s ≫ SSet.comma.toProd _ _ = lift
        (E.map (SimplexCategory.mkHom (⟨Fin.castLE (by omega), fun _ _ h => h⟩ :
          Fin (n₁ + 1) →o Fin (n₁ + n₂ + 1))).op)
        (E.map (SimplexCategory.mkHom
          (⟨Fin.natAdd n₁, fun _ _ h => Nat.add_le_add_left h _⟩ :
            Fin (n₂ + 1) →o Fin (n₁ + n₂ + 1))).op) ∧
      s ≫ SSet.comma.toArrow _ _ = E.map (SimplexCategory.const ⦋0⦌ ⦋n₁ + n₂⦌
        (Fin.natAdd n₁ (0 : Fin (n₂ + 1)))).op ≫ (E _⦋0⦌).toEHomStdSimplexZero ≫
          eHomWhiskerRight SSet
            (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) _ ∧
      SSet.IsCategoricalEquivalence s
  complete : ∃ g : E _⦋0⦌ ⟶ E.invertibleOneMorphisms.toSSet,
    g ≫ E.invertibleOneMorphisms.ι = E.σ 0 ∧ SSet.IsCategoricalEquivalence g

abbrev InfinityTwoCat := ObjectProperty.FullSubcategory (IsInfinityTwoCategory.{u})

def levelwiseCatEquiv : MorphismProperty (SimplicialObject SSet.{u}) :=
  fun _ _ f => ∀ n, SSet.IsCategoricalEquivalence (f.app n)

instance levelwiseCatEquiv_containsIdentities : levelwiseCatEquiv.{u}.ContainsIdentities :=
  ⟨fun X n A => by
    have : IsIso (eHomWhiskerLeft SSet A (𝟙 (X.obj n))) := by
      rw [eHomWhiskerLeft_id]; infer_instance
    exact (Cat.equivOfIso
      (asIso (SSet.hoFunctor.map (eHomWhiskerLeft SSet A (𝟙 (X.obj n)))))).isEquivalence_functor⟩

abbrev InfinityTwoCat.levelwiseEquiv : MorphismProperty InfinityTwoCat.{u} :=
  levelwiseCatEquiv.inverseImage (ObjectProperty.ι _)

abbrev InfinityTwoCat.homotopyCategory := InfinityTwoCat.levelwiseEquiv.{u}.Localization

abbrev InfinityTwoCat.simplicialLocalization :=
  InfinityTwoCat.levelwiseEquiv.{u}.HammockLocalization

def twoOpFunctor : SimplicialObject SSet.{u} ⥤ SimplicialObject SSet.{u} :=
  (whiskering SSet SSet).obj SSet.opFunctor

def oneTwoOpFunctor : SimplicialObject SSet.{u} ⥤ SimplicialObject SSet.{u} :=
  _root_.SimplicialObject.opFunctor ⋙ twoOpFunctor

noncomputable def homCategory (x y : (E _⦋0⦌) _⦋0⦌) : SSet.{u} :=
  SSet.comma (lift (E.δ 1) (E.δ 0)) (lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y))

end CategoryTheory.SimplicialObject
