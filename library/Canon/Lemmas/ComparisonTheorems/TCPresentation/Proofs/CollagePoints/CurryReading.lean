import Canon.Lemmas.ComparisonTheorems.TCPresentation.DiagramTransport
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ChainDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Algebra

/-!
# Readings of diagrams on products

A diagram of families on a product `K ⊗ L` that is read as a diagram of categories gives, for every
edge of `L`, a transformation of diagrams on `K`, which is read as the transformation that the
diagram of categories gives.

## Main definitions

* `ComparisonTheorems.TCPresentation.ChainReading.trans`: the diagram of 1-cells that are read as the
  functors of a diagram of categories is read as this diagram.
* `ComparisonTheorems.TCPresentation.sliceAt`, `ComparisonTheorems.TCPresentation.sliceTrans`: the restrictions
  to a vertex of `L`.
* `ComparisonTheorems.TCPresentation.curryReading`: the reading of the transformation of an edge of `L`.
-/

universe v₁ u₁ w

open CategoryTheory Simplicial SSet Published2.DuskinNerve
open MonoidalCategoryStruct (tensorObj)

namespace ComparisonTheorems.TCPresentation

/-- The diagram of 1-cells that are read as the functors of a diagram of categories is read as this
diagram, at every place of the chains. -/
def ChainReading.trans {k : Type w} [Field k] {K : SSet.{w + 2}} {l : SimplexCategory}
    {A : ChainDiagram.{w + 2, v₁, u₁} K l} {X : K _⦋0⦌ → RexOp.{w} k}
    {f : ∀ {x y : K _⦋0⦌}, Edge x y → (Fin (l.len + 1) ⥤ (X x ⟶ X y))} (E : ChainReading A X f)
    (hA : ∀ i, (A.eval i).IsCoherent) (hf : ∀ x, f (.id x) = (Functor.const _).obj (𝟙 (X x)))
    (hE : ∀ x i p, (E.iso (.id x) i).hom.app p = eqToHom (E.obj_id_eq hA hf x i p))
    (hi : ∀ {x y z : K _⦋0⦌} {e : Edge x y} {e' : Edge y z} {g : Edge x z}
      (_ : Edge.CompStruct e e' g) (i : Fin (l.len + 1)),
      ((f e).obj i).index ≫ ((f e').obj i).index = ((f g).obj i).index) (i : Fin (l.len + 1)) :
    CatTrans (A.eval i) (totalDiagram (Chains.eval i (E.diagram hA hf hE hi))) where
  app := E.app
  naturality e := E.iso e i
  naturality_comp t p := (E.eval i).comp_hom_app t p

variable {k : Type w} [Field k] {K L : SSet.{w + 2}} {Z : Diagram (tensorObj K L) (RexOp.{w} k)}
  {A : CatDiagram.{w + 2, v₁, u₁} (tensorObj K L)}

/-- The vertex of a product of simplicial sets with given components. -/
def prodVertex (x : K _⦋0⦌) (l : L _⦋0⦌) : (tensorObj K L) _⦋0⦌ :=
  ⟨x, l⟩

variable (A) in
/-- The restriction of a diagram of categories on a product at a vertex of the second factor. -/
abbrev sliceAt (l : L _⦋0⦌) : CatDiagram.{w + 2, v₁, u₁} K where
  obj x := A.obj (prodVertex x l)
  map {x y} e := A.map (x := prodVertex x l) (y := prodVertex y l) (prodEdge e (.id l))
  comp {x y z _ _ _} t := A.comp (x := prodVertex x l) (y := prodVertex y l) (z := prodVertex z l)
    (prodTriangle t (.idComp (.id l)))

variable (E : CatTrans A (totalDiagram Z))

/-- The restriction of a transformation at a vertex of the second factor. -/
abbrev sliceTrans (l : L _⦋0⦌) : CatTrans (sliceAt A l) (totalDiagram (Curry.obj Z l).as) where
  app x := E.app (prodVertex x l)
  naturality e := E.naturality (prodEdge e (.id l))
  naturality_comp t := E.naturality_comp (prodTriangle t (.idComp (.id l)))

variable {l m : L _⦋0⦌} (a : Edge l m) (τ : CatTrans (sliceAt A l) (sliceAt A m))
  (κ : ∀ x, A.map (x := prodVertex x l) (y := prodVertex x m) (prodEdge (.id x) a) ≅ τ.app x)
  (hκ : ∀ {x y : K _⦋0⦌} (e : Edge x y) (p : A.obj (prodVertex x l)),
    ((sliceAt A m).map e).map ((κ x).hom.app p) ≫ (τ.naturality e).hom.app p =
      (A.comp (x := prodVertex x l) (y := prodVertex x m) (z := prodVertex y m)
        (prodTriangle (.idComp e) (.compId a))).hom.app p ≫
        (A.comp (x := prodVertex x l) (y := prodVertex y l) (z := prodVertex y m)
          (prodTriangle (.compId e) (.idComp a))).inv.app p ≫
          (κ y).hom.app (((sliceAt A l).map e).obj p))

/-- The equation between the 2-cells of a square. -/
theorem square_eq {C : Type*} [Category C] {x₀ x₁ x₂ x₃ x₄ y₀ y₁ y₂ y₃ y₄ y₅ : C} {z₂ : x₀ ⟶ x₁}
    (z₁ : x₂ ≅ x₁) {N : x₁ ⟶ x₃} {w : x₂ ⟶ y₀} {v : y₀ ⟶ y₁} (c₁ : y₁ ≅ x₃) {n₁ : x₀ ⟶ y₂}
    {n₂' : y₂ ⟶ y₃} {c₂ : y₃ ⟶ x₃} {k₁ : y₂ ⟶ y₄} {n₂ : y₄ ⟶ y₅} {kk' : y₃ ⟶ y₅} {t : y₅ ⟶ x₄}
    {kk : y₁ ⟶ x₄} (e₁ : z₁.hom ≫ N = w ≫ v ≫ c₁.hom) (e₂ : z₂ ≫ N = n₁ ≫ n₂' ≫ c₂)
    (e₃ : kk' ≫ t = c₂ ≫ c₁.inv ≫ kk) (e₄ : k₁ ≫ n₂ = n₂' ≫ kk') :
    (n₁ ≫ k₁) ≫ n₂ ≫ t = ((z₂ ≫ z₁.inv) ≫ w) ≫ v ≫ kk := by
  have e₅ : N ≫ c₁.inv = z₁.inv ≫ w ≫ v := by
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, ← e₁, Iso.inv_hom_id_assoc]
  simp only [Category.assoc]
  rw [reassoc_of% e₄, e₃, ← reassoc_of% e₂, reassoc_of% e₅]

/-- The transformation of an edge of the second factor is read as that of the diagram of
categories. -/
def curryReading : (sliceTrans E l).comp (totalFunctor.obj (Curry.map Z a)) ≅
    τ.comp (sliceTrans E m) :=
  CatTrans.isoMk (fun x => E.naturality (prodEdge (.id x) a) ≪≫
    Functor.isoWhiskerRight (κ x) (E.app (prodVertex x m))) fun {x y} e p => by
      exact (congrArg (· ≫ _) (((totalDiagram Z).map (x := prodVertex x m) (y := prodVertex y m)
        (prodEdge e (.id m))).map_comp _ _)).trans ((congrArg (_ ≫ ·)
          (CatTrans.compNaturality_hom_app τ (sliceTrans E m) e p)).trans ((square_eq
          (((totalDiagram Z).comp (x := prodVertex x l) (y := prodVertex y l)
            (z := prodVertex y m) (prodTriangle (.compId e) (.idComp a))).app _)
          ((E.app (prodVertex y m)).mapIso ((A.comp (x := prodVertex x l) (y := prodVertex y l)
            (z := prodVertex y m) (prodTriangle (.compId e) (.idComp a))).app p))
          (E.naturality_comp (x := prodVertex x l) (y := prodVertex y l)
            (z := prodVertex y m) (prodTriangle (.compId e) (.idComp a)) p)
          (E.naturality_comp (x := prodVertex x l) (y := prodVertex x m)
            (z := prodVertex y m) (prodTriangle (.idComp e) (.compId a)) p)
          (((E.app (prodVertex y m)).map_comp _ _).symm.trans
            ((congrArg (E.app _).map (hκ e p)).trans (((E.app (prodVertex y m)).map_comp _ _).trans
              (congrArg (_ ≫ ·) ((E.app (prodVertex y m)).map_comp _ _)))))
          ((E.naturality (x := prodVertex x m) (y := prodVertex y m)
            (prodEdge e (.id m))).hom.naturality ((κ x).hom.app p))).trans (congrArg (· ≫ _)
              (CatTrans.compNaturality_hom_app (sliceTrans E l)
                (totalFunctor.obj (Curry.map Z a)) e p).symm)))

end ComparisonTheorems.TCPresentation
