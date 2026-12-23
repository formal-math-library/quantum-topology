import Canon.AlgebraicTopology.Quasicategory.Presentable.Categories
import Canon.AlgebraicTopology.Quasicategory.AlgebraicTheory
import Canon.AlgebraicTopology.Quasicategory.CommMon
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.GroupTheory.Finiteness
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Instances.AddCircle.Real

universe v u

open CategoryTheory Limits Simplicial TypeCat MonoidalCategory Opposite Manifold ContDiff

noncomputable section

/-- The Lawvere theory `T_Ab` of abelian groups: `T_Ab^op` is the full subcategory of `Ab` on the
finitely generated free abelian groups (`Lat`); as an ∞-category, `nerve T_Ab`.
See more: Gepner–Meier, On equivariant topological modular forms, p. 14, prose.
Catalogue: ht-con-lawvere-theory. -/
abbrev AddCommGrpCat.LawvereTheory : Type (u + 1) := AbLattice.{u}ᵒᵖ

/-- The skeleton of `T_Ab`: objects `ℕ`, and `q ⟶ p` the homomorphisms `ℤ^p → ℤ^q`, so that
`Map(q, p) ≅ (ℤ^q)^p`.
See more: Gepner–Meier, On equivariant topological modular forms, p. 14, prose.
Catalogue: ht-con-lawvere-theory. -/
abbrev AddCommGrpCat.LawvereTheory.Skeleton : Type :=
  (InducedCategory AddCommGrpCat.{0} fun n : ℕ => AddCommGrpCat.of (Fin n → ℤ))ᵒᵖ

/-- The inclusion of the skeleton `n ↦ ℤⁿ` into `T_Ab`.
See more: Gepner–Meier, On equivariant topological modular forms, p. 14, prose.
Catalogue: ht-con-lawvere-theory. -/
def AddCommGrpCat.LawvereTheory.skeletonIncl : Skeleton ⥤ LawvereTheory.{0} :=
  (ObjectProperty.lift _ (inducedFunctor _) fun _ => ⟨_, ⟨AddEquiv.refl _⟩⟩).op

namespace CategoryTheory.SimplicialCategory

variable (C : Type u) [Category.{v} C] [SimplicialCategory C]

/-- A functor `T_Ab → C` (on the skeleton) is *product preserving* when it takes finite products
to simplicially enriched products: `C(X, F -)` preserves finite products for every `X`.
See more: Gepner–Meier, On equivariant topological modular forms, Example 3.3.
Catalogue: ht-con-abelian-group-objects-in-a-simplicial-category-and-the-infin. -/
def IsProductPreserving :
    ObjectProperty (DiagramCategory C (AsSmall.{v} AddCommGrpCat.LawvereTheory.Skeleton)) :=
  fun F => ∀ X : C, PreservesFiniteProducts
    ((show AsSmall.{v} AddCommGrpCat.LawvereTheory.Skeleton ⥤ C from F) ⋙ eCoyoneda SSet.{v} X)

/-- `Ab(C)`: the simplicial category of product-preserving functors `T_Ab → C`.
See more: Gepner–Meier, On equivariant topological modular forms, Example 3.3.
Catalogue: ht-con-abelian-group-objects-in-a-simplicial-category-and-the-infin. -/
abbrev AbelianGroupObjects : Type (max u v) := (IsProductPreserving C).FullSubcategory

end CategoryTheory.SimplicialCategory

/-- A topological abelian group, an object of `TopAb`.
See more: Gepner–Meier, On equivariant topological modular forms, Example 3.3.
Catalogue: ht-con-abelian-group-objects-in-a-simplicial-category-and-the-infin. -/
structure TopAddCommGrpCat where
  /-- The underlying type. -/
  carrier : Type u
  [str : AddCommGroup carrier]
  [top : TopologicalSpace carrier]
  [isTopologicalAddGroup : IsTopologicalAddGroup carrier]

attribute [instance] TopAddCommGrpCat.str TopAddCommGrpCat.top
  TopAddCommGrpCat.isTopologicalAddGroup

namespace TopAddCommGrpCat

/-- A topological abelian group is a type.
See more: Gepner–Meier, On equivariant topological modular forms, Example 3.3.
Catalogue: ht-con-abelian-group-objects-in-a-simplicial-category-and-the-infin. -/
instance : CoeSort TopAddCommGrpCat.{u} (Type u) := ⟨carrier⟩

/-- `TopAb`: morphisms are continuous homomorphisms.
See more: Gepner–Meier, On equivariant topological modular forms, Example 3.3.
Catalogue: ht-con-abelian-group-objects-in-a-simplicial-category-and-the-infin. -/
instance : Category.{u} TopAddCommGrpCat.{u} where
  Hom A B := A →ₜ+ B
  id A := ContinuousAddMonoidHom.id A
  comp f g := g.comp f

/-- `Map(A, B)`: an `n`-simplex is a continuous `|Δⁿ| × A → B`, additive in `A`.
See more: Gepner–Meier, On equivariant topological modular forms, Example 3.3.
Catalogue: ht-con-abelian-group-objects-in-a-simplicial-category-and-the-infin. -/
def mapSpace (A B : TopAddCommGrpCat.{u}) : SSet.{u} where
  obj n := {f : C(SimplexCategory.toTop.{u}.obj n.unop × A, B) //
    ∀ t a a', f (t, a + a') = f (t, a) + f (t, a')}
  map θ := ↾fun f => ⟨f.1.comp ((SimplexCategory.toTop.map θ.unop).hom.prodMap (.id A)),
    fun t => f.2 _⟩
  map_id n := by
    ext f x
    change f.1 ((SimplexCategory.toTop.map (𝟙 n.unop)).hom x.1, x.2) = _
    rw [CategoryTheory.Functor.map_id]; rfl
  map_comp θ θ' := by
    ext f x
    change f.1 ((SimplexCategory.toTop.map (θ'.unop ≫ θ.unop)).hom x.1, x.2) = _
    rw [CategoryTheory.Functor.map_comp]; rfl

/-- `TopAb` as a simplicial category: identities `(t, a) ↦ a`, composites
`(t, a) ↦ τ(t, σ(t, a))`, and a homomorphism `f` is the vertex `(t, a) ↦ f a`.
See more: Gepner–Meier, On equivariant topological modular forms, Example 3.3.
Catalogue: ht-con-abelian-group-objects-in-a-simplicial-category-and-the-infin. -/
instance : SimplicialCategory TopAddCommGrpCat.{u} where
  Hom := mapSpace
  id _ := { app _ := ↾fun _ => ⟨.snd, fun _ _ _ => rfl⟩, naturality _ _ _ := rfl }
  comp _ _ _ := { app _ := ↾fun p => ⟨p.2.1.comp (.prodMk .fst p.1.1), fun t a a' => by
      change p.2.1 (t, p.1.1 (t, a + a')) = p.2.1 (t, p.1.1 (t, a)) + p.2.1 (t, p.1.1 (t, a'))
      rw [p.1.2, p.2.2]⟩, naturality _ _ _ := rfl }
  id_comp _ _ := by ext n x; rfl
  comp_id _ _ := by ext n x; rfl
  assoc _ _ _ _ := by ext n x; rfl
  homEquiv {A B} :=
    { toFun f :=
        { app _ := ↾fun _ => ⟨f.toContinuousMap.comp .snd, fun _ => map_add (show A →ₜ+ B from f)⟩
          naturality _ _ _ := rfl }
      invFun φ := ⟨AddMonoidHom.mk' (fun a => (φ.app (op ⦋0⦌) PUnit.unit).1 (default, a))
          ((φ.app (op ⦋0⦌) PUnit.unit).2 default),
        (φ.app (op ⦋0⦌) PUnit.unit).1.continuous.comp (continuous_const.prodMk continuous_id)⟩
      left_inv _ := rfl
      right_inv φ := by
        ext n ⟨⟩
        have h := ConcreteCategory.congr_hom
          (φ.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op) PUnit.unit
        refine Subtype.ext (ContinuousMap.ext fun ta => ?_)
        refine Eq.trans ?_ (congrArg (fun g : (mapSpace A B).obj n => g.1 ta) h).symm
        exact congrArg (fun t => (φ.app (op ⦋0⦌) PUnit.unit).1 (t, ta.2))
          (Subsingleton.elim _ _) }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := rfl

/-- `TopAb_∞`: the coherent nerve of the simplicial category `TopAb`.
See more: Gepner–Meier, On equivariant topological modular forms, Example 3.3.
Catalogue: ht-con-abelian-group-objects-in-a-simplicial-category-and-the-infin. -/
abbrev infinityCategory : SSet.{u + 1} := SimplicialNerve TopAddCommGrpCat.{u}

/-- `A` is a compact abelian Lie group: compact, and an additive `C^∞` Lie group for some
smooth structure of some dimension `n` compatible with its topology.
See more: Gepner–Meier, On equivariant topological modular forms, p. 15, prose.
Catalogue: ht-def-full-subcategories-of-compact-abelian-lie-groups-and-of-prod. -/
def IsCompactLie (A : TopAddCommGrpCat.{u}) : Prop :=
  CompactSpace A ∧
    ∃ (n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) A), LieAddGroup (𝓡 n) ∞ A

/-- `A` is a product of a torus `(ℝ/ℤ)ⁿ` and a finitely generated discrete abelian group.
See more: Gepner–Meier, On equivariant topological modular forms, p. 15, prose.
Catalogue: ht-def-full-subcategories-of-compact-abelian-lie-groups-and-of-prod. -/
def IsTorusProdFG (A : TopAddCommGrpCat.{u}) : Prop :=
  ∃ (n : ℕ) (B : Type) (_ : AddCommGroup B) (_ : TopologicalSpace B), AddGroup.FG B ∧
    DiscreteTopology B ∧ Nonempty (A ≃ₜ+ (Fin n → UnitAddCircle) × B)

/-- `CptLie^ab`: the full sub-∞-category of `TopAb_∞` on the compact abelian Lie groups.
See more: Gepner–Meier, On equivariant topological modular forms, p. 15, prose.
Catalogue: ht-def-full-subcategories-of-compact-abelian-lie-groups-and-of-prod. -/
def compactLie : infinityCategory.{u}.Subcomplex :=
  SSet.fullSubcomplex _ fun x => IsCompactLie (x.obj ⟨⟨0⟩⟩)

/-- `FGLie^ab`: the full sub-∞-category of `TopAb_∞` spanned by the objects satisfying
`IsTorusProdFG`, i.e. products of a torus with a finitely generated abelian group.
See more: Gepner–Meier, On equivariant topological modular forms, p. 15, prose.
Catalogue: ht-def-full-subcategories-of-compact-abelian-lie-groups-and-of-prod. -/
def torusProdFG : infinityCategory.{u}.Subcomplex :=
  SSet.fullSubcomplex _ fun x => IsTorusProdFG (x.obj ⟨⟨0⟩⟩)

end TopAddCommGrpCat
