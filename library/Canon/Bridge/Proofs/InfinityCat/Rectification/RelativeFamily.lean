/-
Families of components as maps into a relative nerve.
-/
import Canon.Other.Proofs.HigherCategory.Quasicategory.RelativeNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Families of components

For a chain `b` of objects, compatible maps `V j : Δ[j] ⊗ X ⟶ F (b j)` give a map from
`Δ[k] ⊗ X` to the relative nerve of `F` over `b`: its component at a vertex restricts the map at
the image of that vertex.

## Main results

* `InfinityCat.Rectification.IsFamily`, `familyMap`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Rectification

open Canon.RelativeNerve

noncomputable section

variable {I : Type u} [Category.{0} I] {F : I ⥤ SSet.{u}} {X : SSet.{u}} {k : ℕ}

/-- Maps on the initial segments of a simplex, compatible with pushing forward along the chain. -/
def IsFamily (b : ComposableArrows I k)
    (V : ∀ j : Fin (k + 1), (Δ[(j : ℕ)] : SSet.{u}) ⊗ X ⟶ F.obj (b.obj j)) : Prop :=
  ∀ (i j : Fin (k + 1)) (h : i ≤ j),
    SSet.stdSimplex.map (initialIncl h) ▷ X ≫ V j = V i ≫ F.map (b.map (homOfLE h))

variable {b : ComposableArrows I k}
  {V : ∀ j : Fin (k + 1), (Δ[(j : ℕ)] : SSet.{u}) ⊗ X ⟶ F.obj (b.obj j)}

/-- The component at a vertex of a simplex. -/
def familyFibre (b : ComposableArrows I k)
    (V : ∀ j : Fin (k + 1), (Δ[(j : ℕ)] : SSet.{u}) ⊗ X ⟶ F.obj (b.obj j))
    {Δ : SimplexCategory} (f : Δ ⟶ ⦋k⦌) (x : X.obj (op Δ)) (j : Fin (Δ.len + 1)) :
    (F.obj (b.obj (f.toOrderHom j))).obj (op ⦋(j : ℕ)⦌) :=
  (V (f.toOrderHom j)).app (op ⦋(j : ℕ)⦌)
    (stdSimplex.objEquiv.symm (initialRestrict f j), X.map (initialSegment j).op x)

/-- The components of a family are compatible. -/
theorem familyFibre_compat (hV : IsFamily b V) {Δ : SimplexCategory} (f : Δ ⟶ ⦋k⦌)
    (x : X.obj (op Δ)) (i j : Fin (Δ.len + 1)) (h : i ≤ j) :
    (F.map (b.map (homOfLE (f.toOrderHom.monotone h)))).app _ (familyFibre b V f x i) =
      (F.obj (b.obj (f.toOrderHom j))).map (initialIncl h).op (familyFibre b V f x j) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (hV _ _ (f.toOrderHom.monotone h)) (op ⦋(i : ℕ)⦌)) _).symm.trans ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply (V (f.toOrderHom j)) (initialIncl h).op _)
  refine congrArg ((V (f.toOrderHom j)).app (op ⦋(i : ℕ)⦌)) (Prod.ext ?_ ?_)
  · exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
  · exact X.map_comp_apply (initialSegment j).op (initialIncl h).op x

/-- The map into the relative nerve of a family. -/
def familyMap (b : ComposableArrows I k)
    (V : ∀ j : Fin (k + 1), (Δ[(j : ℕ)] : SSet.{u}) ⊗ X ⟶ F.obj (b.obj j)) (hV : IsFamily b V) :
    (Δ[k] : SSet.{u}) ⊗ X ⟶ Canon.relativeNerve F where
  app Δ := ↾fun z ↦
    { base := b.whiskerLeft (stdSimplex.objEquiv z.1).toOrderHom.monotone.functor
      fibre := familyFibre b V (stdSimplex.objEquiv z.1) z.2
      compat := familyFibre_compat hV _ _ }
  naturality Δ Δ' g := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Simplex.ext rfl (heq_of_eq (funext fun j ↦ ?_))
    refine Eq.trans ?_ (NatTrans.naturality_apply
      (V ((stdSimplex.objEquiv z.1).toOrderHom (g.unop.toOrderHom j)))
      (initialRestrict g.unop j).op _)
    refine congrArg ((V ((stdSimplex.objEquiv z.1).toOrderHom (g.unop.toOrderHom j))).app
      (op ⦋(j : ℕ)⦌)) (Prod.ext ?_ ?_)
    · exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
    · exact (X.map_comp_apply g (initialSegment j).op z.2).symm.trans
        (X.map_comp_apply (initialSegment (g.unop.toOrderHom j)).op
          (initialRestrict g.unop j).op z.2)

/-- The constant family of the components of a simplex. -/
abbrev constFamily (X : SSet.{u}) (y : Simplex F k) (j : Fin (k + 1)) :
    (Δ[(j : ℕ)] : SSet.{u}) ⊗ X ⟶ F.obj (y.base.obj j) :=
  fst _ _ ≫ SSet.yonedaEquiv.symm (y.fibre j)

/-- The components of a simplex form a family. -/
theorem isFamily_constFamily (X : SSet.{u}) (y : Simplex F k) :
    IsFamily y.base (constFamily X y) := fun i j h ↦ by
  refine NatTrans.ext (funext fun Δ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  show (F.obj (y.base.obj j)).map (stdSimplex.objEquiv z.1 ≫ initialIncl h).op (y.fibre j) =
    (F.map (y.base.map (homOfLE h))).app Δ
      ((F.obj (y.base.obj i)).map (stdSimplex.objEquiv z.1).op (y.fibre i))
  rw [NatTrans.naturality_apply, y.compat i j h]
  exact (F.obj (y.base.obj j)).map_comp_apply (initialIncl h).op
    (stdSimplex.objEquiv z.1).op (y.fibre j)

/-- The family of the components of a simplex gives the simplex. -/
theorem familyMap_constFamily (X : SSet.{u}) (y : Simplex F k) :
    familyMap y.base (constFamily X y) (isFamily_constFamily X y) =
      fst _ _ ≫ SSet.yonedaEquiv.symm (y : (Canon.relativeNerve F).obj (op ⦋k⦌)) :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    Simplex.ext rfl (heq_of_eq (funext fun _ ↦ rfl)))

end

end InfinityCat.Rectification
