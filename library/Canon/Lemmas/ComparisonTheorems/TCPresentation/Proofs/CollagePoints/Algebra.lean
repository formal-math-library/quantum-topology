/-
Diagrams of finite families of finitely cocomplete categories that are written by a collage.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Transformation
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Chains
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Spine
import Canon.TensorCat.TC.Presentation.Rex

/-!
# Diagrams that are written by a collage

A diagram of the chains of elements of `[N]` in the finite families of finitely cocomplete linear
categories is written by a collage on `[N]` when the family at a chain consists of the categories of
cells over the steps of the chain and the restriction along a map of chains is that of points of the
collage.

## Main definitions

* `ComparisonTheorems.TCPresentation.totalDiagram X`: the products of the families of a diagram.
* `ComparisonTheorems.TCPresentation.PointReading B X`: the diagram `X` is written by the collage `B`.
-/

universe w

open CategoryTheory Simplicial SSet Canon Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k] {N : ℕ}

/-- A *reading of the members* of a diagram `X` of finite families of finitely cocomplete
categories, indexed by the chains of elements of `[N]`, for a collage `B` on `[N]`: the family at a
chain has a member for every step of the chain, which is equivalent to the category of cells of `B`
over that step. -/
structure CellReading (B : Collage k (Fin (N + 1)))
    (X : Diagram (chainShape.{w + 2} N) (RexOp.{w} k)) where
  /-- The family at a chain has a member for every step of the chain. -/
  size_eq (s : (chainShape.{w + 2} N) _⦋0⦌) : (X.obj s).size = chainLength s
  /-- The functor from the cells over a step of a chain to the corresponding member. -/
  cell (s : (chainShape.{w + 2} N) _⦋0⦌) (i : Fin (X.obj s).size) :
    (B.restrict (chain s)).Cell (Fin.cast (size_eq s) i).castSucc (Fin.cast (size_eq s) i).succ
      Fin.castSucc_lt_succ.le ⥤ (X.obj s).cat i
  /-- The functor is right exact and linear. -/
  isRightExactLinear_cell (s : (chainShape.{w + 2} N) _⦋0⦌) (i : Fin (X.obj s).size) :
    IsRightExactLinear k (cell s i)
  /-- The functor is an equivalence. -/
  isEquivalence_cell (s : (chainShape.{w + 2} N) _⦋0⦌) (i : Fin (X.obj s).size) :
    (cell s i).IsEquivalence

/-- The invertible 2-cells of families are natural isomorphisms. -/
@[simps]
def natIso {F G : RexOp.{w} k} {f g : F ⟶ G} (α : f ≅ g) : f.functor ≅ g.functor where
  hom := α.hom.natTrans
  inv := α.inv.natTrans
  hom_inv_id := congrArg RexOp.Hom₂.natTrans α.hom_inv_id
  inv_hom_id := congrArg RexOp.Hom₂.natTrans α.inv_hom_id

/-- The diagram of the products of the families of a diagram in the finite families of finitely
cocomplete categories. -/
def totalDiagram {K : SSet.{w + 2}} (X : Diagram K (RexOp.{w} k)) :
    CatDiagram.{w + 2, w, w + 1} K where
  obj s := (X.obj s).total
  map e := (X.map e).functor
  comp t := natIso (X.comp t)

/-- The functor from the points of a collage to the products of categories equivalent to the
categories of cells over the steps is an equivalence. -/
theorem isEquivalence_pi' {r n : ℕ} (B : Collage k (Fin (r + 1))) (h : n = r)
    {T : Fin n → Type (w + 1)} [∀ i, Category.{w} (T i)]
    (c : ∀ i : Fin n, B.Cell (Fin.cast h i).castSucc (Fin.cast h i).succ
      Fin.castSucc_lt_succ.le ⥤ T i) (hc : ∀ i, (c i).IsEquivalence) :
    (Functor.pi' fun i => cellFunctor B _ _ _ ⋙ c i).IsEquivalence := by
  subst h
  exact inferInstanceAs (spine B ⋙ Functor.pi c).IsEquivalence

namespace CellReading

variable {B : Collage k (Fin (N + 1))} {X : Diagram (chainShape.{w + 2} N) (RexOp.{w} k)}
  (ρ : CellReading B X)

/-- The functor from the points of the collage over a chain to the product of the family at the
chain, which takes the cells of a point over the steps. -/
def spine (s : (chainShape.{w + 2} N) _⦋0⦌) :
    (pointDiagram B).obj s ⥤ (totalDiagram X).obj s :=
  Functor.pi' fun i => cellFunctor (B.restrict (chain s)) _ _ _ ⋙ ρ.cell s i

/-- The functor from points to spines is an equivalence. -/
theorem isEquivalence_spine (s : (chainShape.{w + 2} N) _⦋0⦌) : (ρ.spine s).IsEquivalence :=
  isEquivalence_pi' (B.restrict (chain s)) (ρ.size_eq s) (ρ.cell s) (ρ.isEquivalence_cell s)

end CellReading

/-- A diagram `X` of finite families of finitely cocomplete categories, indexed by the chains of
elements of `[N]`, is *written* by a collage `B` on `[N]` when its members are read as categories of
cells of `B` and its 1-cells as the restrictions of points of `B`: applied to the spine of a point,
the 1-cell of a map of chains gives the spine of the restriction of the point, compatibly with
composition. -/
structure PointReading (B : Collage k (Fin (N + 1)))
    (X : Diagram (chainShape.{w + 2} N) (RexOp.{w} k)) extends CellReading B X where
  /-- The 1-cell of a map of chains restricts points. -/
  restrictIso {s s' : (chainShape.{w + 2} N) _⦋0⦌} (e : Edge s s') :
    toCellReading.spine s ⋙ (totalDiagram X).map e ≅
      (pointDiagram B).map e ⋙ toCellReading.spine s'
  /-- The reading of the 1-cells is compatible with composition. -/
  restrictIso_comp {s s' s'' : (chainShape.{w + 2} N) _⦋0⦌} {e : Edge s s'} {f : Edge s' s''}
    {g : Edge s s''} (t : Edge.CompStruct e f g) (p : (pointDiagram B).obj s) :
    ((totalDiagram X).comp t).hom.app ((toCellReading.spine s).obj p) ≫ (restrictIso g).hom.app p =
      ((totalDiagram X).map f).map ((restrictIso e).hom.app p) ≫
        (restrictIso f).hom.app (((pointDiagram B).map e).obj p) ≫
          (toCellReading.spine s'').map (((pointDiagram B).comp t).hom.app p)

/-- The spines of points, as a transformation of diagrams of categories. -/
@[simps]
def PointReading.trans {B : Collage k (Fin (N + 1))}
    {X : Diagram (chainShape.{w + 2} N) (RexOp.{w} k)} (ρ : PointReading B X) :
    CatTrans (pointDiagram B) (totalDiagram X) where
  app := ρ.spine
  naturality := ρ.restrictIso
  naturality_comp := ρ.restrictIso_comp

section Transformations

variable {K : SSet.{w + 2}} {X Y : Diagrams K (RexOp.{w} k)}

/-- Isomorphisms are moved to the other side of an equation. -/
theorem eq_inv_comp_inv_comp {C : Type*} [Category C] {x₀ x₁ x₂ y₀ y₁ : C} {a : x₂ ⟶ y₀}
    {c : x₀ ⟶ y₁} (i : x₁ ≅ x₀) (j : x₂ ≅ x₁) (l : y₀ ≅ y₁)
    (h : a ≫ l.hom = 𝟙 _ ≫ j.hom ≫ 𝟙 _ ≫ i.hom ≫ 𝟙 _ ≫ c) : c ≫ l.inv = i.inv ≫ j.inv ≫ a := by
  rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, h]
  simp

/-- Isomorphisms are moved to the other side of an equation. -/
theorem comp_inv_eq_inv_comp {C : Type*} [Category C] {x y z t : C} (i : x ≅ y) (j : z ≅ t)
    {a : x ⟶ z} {b : y ⟶ t} (h : a ≫ j.hom = i.hom ≫ b) : b ≫ j.inv = i.inv ≫ a := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The transformation of the products of families that a transformation of diagrams is. -/
def totalTrans (σ : X ⟶ Y) : CatTrans (totalDiagram X.as) (totalDiagram Y.as) where
  app s := (σ.app s).functor
  naturality e := (natIso (σ.naturality e)).symm
  naturality_comp {x y z e f g} t p := by
    have h : (σ.app z).functor.map ((X.as.comp t).hom.natTrans.app p) ≫
          (σ.naturality g).hom.natTrans.app p =
        𝟙 _ ≫ (σ.naturality f).hom.natTrans.app ((X.as.map e).functor.obj p) ≫ 𝟙 _ ≫
          (Y.as.map f).functor.map ((σ.naturality e).hom.natTrans.app p) ≫ 𝟙 _ ≫
            (Y.as.comp t).hom.natTrans.app ((σ.app x).functor.obj p) :=
      congrArg (fun α => NatTrans.app (RexOp.Hom₂.natTrans α) p) (σ.naturality_comp t)
    exact eq_inv_comp_inv_comp ((Y.as.map f).functor.mapIso ((natIso (σ.naturality e)).app p))
      ((natIso (σ.naturality f)).app _) ((natIso (σ.naturality g)).app p) h

/-- The products of families, on transformations of diagrams and their modifications. -/
def totalFunctor : (X ⟶ Y) ⥤ CatTrans (totalDiagram X.as) (totalDiagram Y.as) where
  obj := totalTrans
  map {σ τ} α :=
    { app := fun s => (α.app s).natTrans
      naturality := fun {x y} e p => by
        have h : (α.app y).natTrans.app ((X.as.map e).functor.obj p) ≫
              (τ.naturality e).hom.natTrans.app p =
            (σ.naturality e).hom.natTrans.app p ≫
              (Y.as.map e).functor.map ((α.app x).natTrans.app p) :=
          congrArg (fun β => NatTrans.app (RexOp.Hom₂.natTrans β) p) (α.naturality e)
        exact comp_inv_eq_inv_comp ((natIso (σ.naturality e)).app p)
          ((natIso (τ.naturality e)).app p) h }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (totalFunctor : (X ⟶ Y) ⥤ _).Faithful where
  map_injective {_ _} _ _ h := Diagrams.modification_ext fun s =>
    RexOp.hom₂_ext (congrArg (fun m => CatTrans.Hom.app m s) h)

/-- A modification of the transformations of the products of families is one of transformations of
the diagrams if the latter have the same maps of indices. -/
theorem exists_totalFunctor_map_eq {σ τ : X ⟶ Y} (h : ∀ s, (σ.app s).index = (τ.app s).index)
    (m : totalFunctor.obj σ ⟶ totalFunctor.obj τ) : ∃ α : σ ⟶ τ, totalFunctor.map α = m := by
  refine ⟨⟨fun s => ⟨m.app s, h s⟩, fun {x y} e =>
    RexOp.hom₂_ext (NatTrans.ext (funext fun p => ?_))⟩, rfl⟩
  exact comp_inv_eq_inv_comp ((natIso (σ.naturality e)).symm.app p)
    ((natIso (τ.naturality e)).symm.app p) (m.naturality e p)

end Transformations

end ComparisonTheorems.TCPresentation
