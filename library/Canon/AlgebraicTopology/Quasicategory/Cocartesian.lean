import Canon.AlgebraicTopology.Quasicategory.DerivedFunctor
import Canon.AlgebraicTopology.Quasicategory.Slice
import Canon.AlgebraicTopology.SimplicialSet.Marked
import Mathlib.CategoryTheory.Category.Cat.Op
import Mathlib.CategoryTheory.Grothendieck
import Mathlib.CategoryTheory.Widesubcategory

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet

variable {X Y S : SSet.{u}}

def IsLeftFibration (p : X ⟶ S) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)), i < Fin.last (n + 1) → HasLiftingProperty Λ[n + 1, i].ι p

def IsRightFibration (p : X ⟶ S) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)), 0 < i → HasLiftingProperty Λ[n + 1, i].ι p

abbrev CocartOver (C : SSet.{u}) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun Y : Over C => IsCocartesianFibration Y.hom

def CocartOver.strict (C : SSet.{u}) : MorphismProperty (CocartOver C) := fun Y Z f =>
  ∀ e, IsCocartesianEdge Y.obj.hom e → IsCocartesianEdge Z.obj.hom (f.hom.left.app _ e)

instance (C : SSet.{u}) : (CocartOver.strict C).IsMultiplicative where
  id_mem _ _ he := he
  comp_mem _ _ hf hg e he := hg _ (hf e he)

abbrev CocartOverStrict (C : SSet.{u}) : Type (u + 1) := WideSubcategory (CocartOver.strict C)

def Marked.natural (p : X ⟶ S) : Marked.{u} where
  toSSet := X
  marked := {e | IsCocartesianEdge p e} ∪ X.degenerate 1
  degenerate_subset := Set.subset_union_right

abbrev Marked.mapSharpHom {A B : Marked.{u}} {n : SimplexCategoryᵒᵖ}
    (σ : (Marked.mapSharp A B).obj n) : A.toSSet ⊗ SSet.stdSimplex.obj n.unop ⟶ B.toSSet :=
  σ.1.hom

def Marked.mapSharpVertex {A B : Marked.{u}} (f : A ⟶ B) : 𝟙_ SSet.{u} ⟶ Marked.mapSharp A B :=
  Subcomplex.lift
    { app n := ↾fun _ => (⟨fst _ _ ≫ f.hom, fun _ he => f.map_marked _ he.1⟩ :
        Marked.prod A (Marked.flat (SSet.stdSimplex.obj n.unop)) ⟶ B)
      naturality _ _ _ := by
        ext
        exact Marked.Hom.ext (by ext; rfl) }
    (by
      rintro n _ ⟨x, rfl⟩ g e he
      exact f.map_marked _ he)

def Marked.mapSharpComp (A B D : Marked.{u}) :
    Marked.mapSharp A B ⊗ Marked.mapSharp B D ⟶ Marked.mapSharp A D :=
  Subcomplex.lift
    { app n := ↾fun (x : (Marked.mapSharp A B ⊗ Marked.mapSharp B D).obj n) =>
        (⟨lift x.1.1.hom (snd _ _) ≫ x.2.1.hom,
          fun e he => x.2.1.map_marked _ ⟨x.1.1.map_marked e he, he.2⟩⟩ :
          Marked.prod A (Marked.flat (SSet.stdSimplex.obj n.unop)) ⟶ D)
      naturality _ _ _ := by
        ext
        exact Marked.Hom.ext (by ext; rfl) }
    (by
      rintro n _ ⟨x, rfl⟩ g e he
      exact x.2.2 g (_, e.2) (x.1.2 g e he))

def CocartOver.sHomFibre {C : SSet.{u}} (Y Z : CocartOver C) :
    Subfunctor (Marked.mapSharp (Marked.natural Y.obj.hom) (Marked.natural Z.obj.hom)) where
  obj n := {σ | Marked.mapSharpHom σ ≫ Z.obj.hom = fst _ _ ≫ Y.obj.hom ∧
    ∀ e : (Y.obj.left ⊗ SSet.stdSimplex.obj n.unop) _⦋1⦌, IsCocartesianEdge Y.obj.hom e.1 →
      IsCocartesianEdge Z.obj.hom ((Marked.mapSharpHom σ).app _ e)}
  map {n m} g σ hσ := by
    refine ⟨?_, fun e he => hσ.2 (e.1, (SSet.stdSimplex.map g.unop).app _ e.2) he⟩
    exact (Category.assoc _ _ _).trans ((congrArg _ hσ.1).trans (whiskerLeft_fst_assoc _ _ _))

abbrev CocartOver.sHom {C : SSet.{u}} (Y Z : CocartOver C) : SSet.{u} :=
  (CocartOver.sHomFibre Y Z).toFunctor

def CocartOver.sHomId {C : SSet.{u}} (Y : CocartOver C) : 𝟙_ SSet.{u} ⟶ CocartOver.sHom Y Y :=
  Subfunctor.lift (Marked.mapSharpVertex (𝟙 _)) (by
    rintro n _ ⟨x, rfl⟩
    exact ⟨rfl, fun _ he => he⟩)

def CocartOver.sHomComp {C : SSet.{u}} (Y Z W : CocartOver C) :
    CocartOver.sHom Y Z ⊗ CocartOver.sHom Z W ⟶ CocartOver.sHom Y W :=
  Subfunctor.lift (((CocartOver.sHomFibre Y Z).ι ⊗ₘ (CocartOver.sHomFibre Z W).ι) ≫
      Marked.mapSharpComp _ _ _) (by
    rintro n _ ⟨⟨a, b⟩, rfl⟩
    refine ⟨?_, fun e he => b.2.2 _ (a.2.2 e he)⟩
    exact (Category.assoc _ _ _).trans ((congrArg _ b.2.1).trans
      ((lift_fst_assoc _ _ _).trans a.2.1)))

instance instEnrichedCategoryCocartOverStrict (C : SSet.{u}) :
    EnrichedCategory SSet.{u} (CocartOverStrict C) where
  Hom Y Z := CocartOver.sHom Y.obj Z.obj
  id Y := CocartOver.sHomId Y.obj
  comp Y Z W := CocartOver.sHomComp Y.obj Z.obj W.obj
  id_comp _ _ := by
    ext n x
    exact Subtype.ext (Subtype.ext (Marked.Hom.ext (by ext; rfl)))
  comp_id _ _ := by
    ext n x
    exact Subtype.ext (Subtype.ext (Marked.Hom.ext (by ext; rfl)))
  assoc _ _ _ _ := by
    ext n x
    exact Subtype.ext (Subtype.ext (Marked.Hom.ext (by ext; rfl)))

def CocartOverStrict.naturalHom {C : SSet.{u}} {Y Z : CocartOverStrict C} (f : Y ⟶ Z) :
    Marked.natural Y.obj.obj.hom ⟶ Marked.natural Z.obj.obj.hom :=
  ⟨f.hom.hom.left, fun e he => he.elim (fun h => Or.inl (f.property e h))
    (fun h => Or.inr (degenerate_app_apply h _))⟩

def CocartOverStrict.toVertex {C : SSet.{u}} {Y Z : CocartOverStrict C} (f : Y ⟶ Z) :
    𝟙_ SSet.{u} ⟶ CocartOver.sHom Y.obj Z.obj :=
  Subfunctor.lift (Marked.mapSharpVertex (CocartOverStrict.naturalHom f)) (by
    rintro n _ ⟨x, rfl⟩
    exact ⟨(Category.assoc _ _ _).trans (congrArg _ (Over.w f.hom.hom)),
      fun e he => f.property _ he⟩)

noncomputable def CocartOverStrict.ofVertex {C : SSet.{u}} {Y Z : CocartOverStrict C}
    (g : 𝟙_ SSet.{u} ⟶ CocartOver.sHom Y.obj Z.obj) : Y ⟶ Z :=
  ⟨ObjectProperty.homMk (Over.homMk (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      Marked.mapSharpHom (g.app (op ⦋0⦌) PUnit.unit).1)
      ((Category.assoc _ _ _).trans ((congrArg _ (g.app (op ⦋0⦌) PUnit.unit).2.1).trans
        ((lift_fst_assoc _ _ _).trans (Category.id_comp _))))),
    fun _ he => (g.app (op ⦋0⦌) PUnit.unit).2.2 _ he⟩

noncomputable instance instSimplicialCategoryCocartOverStrict (C : SSet.{u}) :
    SimplicialCategory (CocartOverStrict C) where
  homEquiv {Y _} :=
    { toFun := CocartOverStrict.toVertex
      invFun := CocartOverStrict.ofVertex
      left_inv _ := by
        apply WideSubcategory.hom_ext
        apply ObjectProperty.hom_ext
        apply Over.OverMorphism.ext
        exact (lift_fst_assoc _ _ _).trans (Category.id_comp _)
      right_inv g := by
        ext n x
        have hg : Marked.mapSharpHom (g.app n x).1 =
            (Y.obj.obj.left ◁ SSet.stdSimplex.map (SimplexCategory.const n.unop ⦋0⦌ 0)) ≫
              Marked.mapSharpHom (g.app (op ⦋0⦌) PUnit.unit).1 :=
          congrArg (fun y => Marked.mapSharpHom y.1)
            (ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op)
              PUnit.unit)
        have key : fst _ _ ≫ lift (𝟙 Y.obj.obj.left) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
            Y.obj.obj.left ◁ SSet.stdSimplex.map (SimplexCategory.const n.unop ⦋0⦌ 0) :=
          CartesianMonoidalCategory.hom_ext _ _ (by
              simp only [Nat.reduceAdd, Fin.isValue, stdSimplex.obj₀Equiv_symm_apply, comp_lift,
                Category.comp_id, comp_const, lift_fst, whiskerLeft_fst])
            (stdSimplex.isTerminalObj₀.hom_ext _ _)
        refine Subtype.ext (Subtype.ext (Marked.Hom.ext ?_))
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) key)).trans hg.symm }
  homEquiv_id _ := by
    ext n x
    exact Subtype.ext (Subtype.ext (Marked.Hom.ext (by ext; rfl)))
  homEquiv_comp _ _ := by
    ext n x
    exact Subtype.ext (Subtype.ext (Marked.Hom.ext (by ext; rfl)))

noncomputable abbrev CocartOver.nerve (C : SSet.{u}) : SSet.{u + 1} :=
  SimplicialNerve (CocartOverStrict C)

def CartOver.strict (C : SSet.{u}) : MorphismProperty (CartOver C) := fun _ _ f =>
  CartOver.IsStrict f

instance (C : SSet.{u}) : (CartOver.strict C).IsMultiplicative where
  id_mem _ _ he := he
  comp_mem _ _ hf hg e he := hg _ (hf e he)

abbrev CartOverStrict (C : SSet.{u}) : Type (u + 1) := WideSubcategory (CartOver.strict C)

def Marked.cartesianNatural (p : X ⟶ S) : Marked.{u} where
  toSSet := X
  marked := {e | IsCartesianEdge p e} ∪ X.degenerate 1
  degenerate_subset := Set.subset_union_right

def CartOver.sHomFibre {C : SSet.{u}} (Y Z : CartOver C) :
    Subfunctor (Marked.mapSharp (Marked.cartesianNatural Y.obj.hom)
      (Marked.cartesianNatural Z.obj.hom)) where
  obj n := {σ | Marked.mapSharpHom σ ≫ Z.obj.hom = fst _ _ ≫ Y.obj.hom ∧
    ∀ e : (Y.obj.left ⊗ SSet.stdSimplex.obj n.unop) _⦋1⦌, IsCartesianEdge Y.obj.hom e.1 →
      IsCartesianEdge Z.obj.hom ((Marked.mapSharpHom σ).app _ e)}
  map {n m} g σ hσ := by
    refine ⟨?_, fun e he => hσ.2 (e.1, (SSet.stdSimplex.map g.unop).app _ e.2) he⟩
    exact (Category.assoc _ _ _).trans ((congrArg _ hσ.1).trans (whiskerLeft_fst_assoc _ _ _))

abbrev CartOver.sHom {C : SSet.{u}} (Y Z : CartOver C) : SSet.{u} :=
  (CartOver.sHomFibre Y Z).toFunctor

def CartOver.sHomId {C : SSet.{u}} (Y : CartOver C) : 𝟙_ SSet.{u} ⟶ CartOver.sHom Y Y :=
  Subfunctor.lift (Marked.mapSharpVertex (𝟙 _)) (by
    rintro n _ ⟨x, rfl⟩
    exact ⟨rfl, fun _ he => he⟩)

def CartOver.sHomComp {C : SSet.{u}} (Y Z W : CartOver C) :
    CartOver.sHom Y Z ⊗ CartOver.sHom Z W ⟶ CartOver.sHom Y W :=
  Subfunctor.lift (((CartOver.sHomFibre Y Z).ι ⊗ₘ (CartOver.sHomFibre Z W).ι) ≫
      Marked.mapSharpComp _ _ _) (by
    rintro n _ ⟨⟨a, b⟩, rfl⟩
    refine ⟨?_, fun e he => b.2.2 _ (a.2.2 e he)⟩
    exact (Category.assoc _ _ _).trans ((congrArg _ b.2.1).trans
      ((lift_fst_assoc _ _ _).trans a.2.1)))

instance instEnrichedCategoryCartOverStrict (C : SSet.{u}) :
    EnrichedCategory SSet.{u} (CartOverStrict C) where
  Hom Y Z := CartOver.sHom Y.obj Z.obj
  id Y := CartOver.sHomId Y.obj
  comp Y Z W := CartOver.sHomComp Y.obj Z.obj W.obj
  id_comp _ _ := by
    ext n x
    exact Subtype.ext (Subtype.ext (Marked.Hom.ext (by ext; rfl)))
  comp_id _ _ := by
    ext n x
    exact Subtype.ext (Subtype.ext (Marked.Hom.ext (by ext; rfl)))
  assoc _ _ _ _ := by
    ext n x
    exact Subtype.ext (Subtype.ext (Marked.Hom.ext (by ext; rfl)))

def CartOverStrict.naturalHom {C : SSet.{u}} {Y Z : CartOverStrict C} (f : Y ⟶ Z) :
    Marked.cartesianNatural Y.obj.obj.hom ⟶ Marked.cartesianNatural Z.obj.obj.hom :=
  ⟨f.hom.hom.left, fun e he => he.elim (fun h => Or.inl (f.property e h))
    (fun h => Or.inr (degenerate_app_apply h _))⟩

def CartOverStrict.toVertex {C : SSet.{u}} {Y Z : CartOverStrict C} (f : Y ⟶ Z) :
    𝟙_ SSet.{u} ⟶ CartOver.sHom Y.obj Z.obj :=
  Subfunctor.lift (Marked.mapSharpVertex (CartOverStrict.naturalHom f)) (by
    rintro n _ ⟨x, rfl⟩
    exact ⟨(Category.assoc _ _ _).trans (congrArg _ (Over.w f.hom.hom)),
      fun e he => f.property _ he⟩)

noncomputable def CartOverStrict.ofVertex {C : SSet.{u}} {Y Z : CartOverStrict C}
    (g : 𝟙_ SSet.{u} ⟶ CartOver.sHom Y.obj Z.obj) : Y ⟶ Z :=
  ⟨ObjectProperty.homMk (Over.homMk (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      Marked.mapSharpHom (g.app (op ⦋0⦌) PUnit.unit).1)
      ((Category.assoc _ _ _).trans ((congrArg _ (g.app (op ⦋0⦌) PUnit.unit).2.1).trans
        ((lift_fst_assoc _ _ _).trans (Category.id_comp _))))),
    fun _ he => (g.app (op ⦋0⦌) PUnit.unit).2.2 _ he⟩

noncomputable instance instSimplicialCategoryCartOverStrict (C : SSet.{u}) :
    SimplicialCategory (CartOverStrict C) where
  homEquiv {Y _} :=
    { toFun := CartOverStrict.toVertex
      invFun := CartOverStrict.ofVertex
      left_inv _ := by
        apply WideSubcategory.hom_ext
        apply ObjectProperty.hom_ext
        apply Over.OverMorphism.ext
        exact (lift_fst_assoc _ _ _).trans (Category.id_comp _)
      right_inv g := by
        ext n x
        have hg : Marked.mapSharpHom (g.app n x).1 =
            (Y.obj.obj.left ◁ SSet.stdSimplex.map (SimplexCategory.const n.unop ⦋0⦌ 0)) ≫
              Marked.mapSharpHom (g.app (op ⦋0⦌) PUnit.unit).1 :=
          congrArg (fun y => Marked.mapSharpHom y.1)
            (ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op)
              PUnit.unit)
        have key : fst _ _ ≫ lift (𝟙 Y.obj.obj.left) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
            Y.obj.obj.left ◁ SSet.stdSimplex.map (SimplexCategory.const n.unop ⦋0⦌ 0) :=
          CartesianMonoidalCategory.hom_ext _ _ (by
              simp only [Nat.reduceAdd, Fin.isValue, stdSimplex.obj₀Equiv_symm_apply, comp_lift,
                Category.comp_id, comp_const, lift_fst, whiskerLeft_fst])
            (stdSimplex.isTerminalObj₀.hom_ext _ _)
        refine Subtype.ext (Subtype.ext (Marked.Hom.ext ?_))
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) key)).trans hg.symm }
  homEquiv_id _ := by
    ext n x
    exact Subtype.ext (Subtype.ext (Marked.Hom.ext (by ext; rfl)))
  homEquiv_comp _ _ := by
    ext n x
    exact Subtype.ext (Subtype.ext (Marked.Hom.ext (by ext; rfl)))

noncomputable abbrev CartOver.nerve (C : SSet.{u}) : SSet.{u + 1} :=
  SimplicialNerve (CartOverStrict C)

def cocartesianCore (p : X ⟶ S) : X.Subcomplex where
  obj n := {x | ∀ f : ⦋1⦌ ⟶ n.unop, IsCocartesianEdge p (X.map f.op x)}
  map g x hx := by
    intro f
    simpa only [op_unop, op_comp, Quiver.Hom.op_unop, Functor.map_comp, comp_apply]
      using hx (f ≫ g.unop)

def cocartesianCoreProj (p : X ⟶ S) : (cocartesianCore p : SSet.{u}) ⟶ S :=
  (cocartesianCore p).ι ≫ p

structure FunctorCategoryFibration (p : X ⟶ S) (q : Y ⟶ S) where
  total : SSet.{u}
  proj : total ⟶ S
  representableBy :
    ((Over.pullback p ⋙ Over.map p).op ⋙ yoneda.obj (Over.mk q)).RepresentableBy (Over.mk proj)

local instance homCategoryQCatLeftDerivable (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

def IsPointwiseCartesianCylinder {E B : SSet.{u}} (p : E ⟶ B) (e : X ⊗ Δ[1] ⟶ E) : Prop :=
  ∀ x : X _⦋0⦌, IsCartesianEdge p (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ e))

end SSet

namespace SimplexCategory

abbrev PointedOp : Type := (Grothendieck (toCat ⋙ Cat.opFunctor))ᵒᵖ

def PointedOp.mk (n : ℕ) (i : Fin (n + 1)) : PointedOp := op ⟨⦋n⦌, op i⟩

def PointedOp.proj : PointedOp ⥤ SimplexCategoryᵒᵖ := (Grothendieck.forget _).op

def PointedOp.nerveProj : nerve PointedOp ⟶ nerve SimplexCategoryᵒᵖ := nerveMap PointedOp.proj

def PointedOp.pair : SSet.Marked.{0} where
  toSSet := nerve PointedOp
  marked := {e | e ∈ (nerve PointedOp).degenerate 1 ∨ IsIso (PointedOp.proj.map (e.map' 0 1))}
  degenerate_subset _ h := Or.inl h

end SimplexCategory
