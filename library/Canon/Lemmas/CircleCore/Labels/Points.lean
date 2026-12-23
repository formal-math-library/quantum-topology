/-
Constant cells of grids.
-/
import Canon.Lemmas.CircleCore.Systems
import Canon.Lemmas.HigherCat.EndomorphismFold
import Canon.Lemmas.HigherCat.GammaMonoid

/-!
# Constant cells

An object `x` of a symmetric monoidal higher category gives a cell in every grid over every finite
pointed set in which the object has a place: its degeneracy. In a system of columns all lines are of
this kind.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (x : (R.obj (1 : ℕ)).Obj)

/-- The constant map to the degeneracies of `x`, put into the place `r`. -/
def constAt {m : SegalGamma} (r : @Quiver.Hom SegalGamma _ (1 : ℕ) m) (a b : SimplexCategoryᵒᵖ)
    (W : NUpleSimplicialSpace.{u} n) : W ⟶ (grids R).obj (m, a, b) :=
  toPoint W ≫ ColumnSystem.gridPoint x ≫ (grids R).map
    (r ×ₘ (SimplexCategory.const a.unop _ 0).op ×ₘ (SimplexCategory.const b.unop _ 0).op)

/-- Constant cells pull back to constant cells. -/
theorem comp_constAt {m : SegalGamma} (r : @Quiver.Hom SegalGamma _ (1 : ℕ) m)
    (a b : SimplexCategoryᵒᵖ) {V W : NUpleSimplicialSpace.{u} n} (f : V ⟶ W) :
    f ≫ constAt x r a b W = constAt x r a b V :=
  rfl

/-- Structure maps send constant cells to constant cells. -/
theorem constAt_comp {m : SegalGamma} {r : @Quiver.Hom SegalGamma _ (1 : ℕ) m}
    {a b : SimplexCategoryᵒᵖ} {W : NUpleSimplicialSpace.{u} n}
    {j : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} (φ : (m, a, b) ⟶ j)
    {r' : @Quiver.Hom SegalGamma _ (1 : ℕ) j.1} (hr : r ≫ φ.1 = r') :
    constAt x r a b W ≫ (grids R).map φ = constAt x r' j.2.1 j.2.2 W := by
  have h {a b : SimplexCategoryᵒᵖ} (g : a ⟶ b) : (SimplexCategory.const a.unop ⦋0⦌ 0).op ≫ g =
      (SimplexCategory.const b.unop _ 0).op :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  rw [constAt, Category.assoc, Category.assoc, ← Functor.map_comp]
  exact congrArg (fun g => toPoint W ≫ ColumnSystem.gridPoint x ≫ (grids R).map g)
    (Prod.ext hr (Prod.ext (h _) (h _)))

/-- Two ways to take a face of a face. -/
theorem map_comp_map_eq {J D : Type*} [Category* J] [Category* D] {Z : J ⥤ D} {X : D} {c e e' d : J}
    {y : X ⟶ Z.obj c} {s : c ⟶ e} {s' : c ⟶ e'} {t : e ⟶ d} {t' : e' ⟶ d} (h : s ≫ t = s' ≫ t') :
    (y ≫ Z.map s) ≫ Z.map t = (y ≫ Z.map s') ≫ Z.map t' := by
  rw [Category.assoc, Category.assoc, ← Z.map_comp, ← Z.map_comp, h]

variable {x} in
/-- A face of a face is constant if it is a face of a constant face. -/
theorem map_comp_map_eq_constAt {W : NUpleSimplicialSpace.{u} n}
    {c e e' d : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} {y : W ⟶ (grids R).obj c}
    {s : c ⟶ e} {s' : c ⟶ e'} {t : e ⟶ d} {t' : e' ⟶ d}
    (h : s ≫ t = s' ≫ t') {r : @Quiver.Hom SegalGamma _ (1 : ℕ) e'.1}
    (hy : y ≫ (grids R).map s' = constAt x r _ _ W) {r' : @Quiver.Hom SegalGamma _ (1 : ℕ) d.1}
    (hr : r ≫ t'.1 = r') : (y ≫ (grids R).map s) ≫ (grids R).map t = constAt x r' _ _ W :=
  (map_comp_map_eq h).trans ((congrArg (· ≫ (grids R).map t') hy).trans (constAt_comp x t' hr))

/-- Steps of other labels. -/
theorem label_comp_step {m m' : SegalGamma} (u : m ⟶ m') {a b b' : SimplexCategoryᵒᵖ} (v : b ⟶ b') :
    (u ×ₘ 𝟙 a ×ₘ 𝟙 b) ≫ (𝟙 m' ×ₘ 𝟙 a ×ₘ v) = (𝟙 m ×ₘ 𝟙 a ×ₘ v) ≫ (u ×ₘ 𝟙 a ×ₘ 𝟙 b') :=
  Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Prod.ext rfl ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- Lines in a face. -/
theorem face_comp_line {m m' : SegalGamma} (u : m ⟶ m') {a a' b b' : SimplexCategoryᵒᵖ} (v : b ⟶ b')
    (w : a ⟶ a') : (u ×ₘ 𝟙 a ×ₘ v) ≫ (𝟙 m' ×ₘ w ×ₘ 𝟙 b') = (𝟙 m ×ₘ w ×ₘ 𝟙 b) ≫ (u ×ₘ 𝟙 a' ×ₘ v) :=
  Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The first of two places is not the second. -/
theorem insertion_comp_segalMorphism_one :
    SegalGamma.insertion 0 ≫ SegalGamma.segalMorphism 2 1 = SegalGamma.collapse := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j => ?_))
  fin_cases j <;> rfl

/-- Folding forgets the place. -/
theorem insertion_comp_fold (i : Fin 2) : SegalGamma.insertion i ≫ SegalGamma.fold = 𝟙 _ := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j => ?_))
  fin_cases i <;> fin_cases j <;> rfl

namespace ColumnSystem

variable {x} {S : ColumnSystem} {a : SimplexCategory}

variable (S x a) in
/-- One of the cells of a system of columns. -/
abbrev proj (i : S.ι) : S.space x a ⟶ (grids R).obj ((S.c i).1, op a, (S.c i).2) :=
  (S.toCellSystem a).proj (grids R) (gridPoint x) i

/-- The equations between the cells. -/
theorem proj_comp (k : S.κ) : S.proj x a (S.s k) ≫ (grids R).map ((S.f k).1 ×ₘ 𝟙 _ ×ₘ (S.f k).2) =
    S.proj x a (S.t k) ≫ (grids R).map ((S.g k).1 ×ₘ 𝟙 _ ×ₘ (S.g k).2) :=
  CellSystem.condition (S := S.toCellSystem a) k

/-- The degenerate faces of the cells. -/
theorem proj_face (k : S.μ) : S.proj x a (S.r k) ≫ (grids R).map ((S.p k).1 ×ₘ 𝟙 _ ×ₘ (S.p k).2) =
    constAt x (S.ξ (S.r k) ≫ (S.p k).1) _ _ _ :=
  CellSystem.condition_const (S := S.toCellSystem a) (.inl k)

theorem constAt_zero {m : SegalGamma} (r : @Quiver.Hom SegalGamma _ (1 : ℕ) m)
    (b : SimplexCategoryᵒᵖ) (W : NUpleSimplicialSpace.{u} n) : constAt x r (op ⦋0⦌) b W =
      toPoint W ≫ gridPoint x ≫ (grids R).map (r ×ₘ 𝟙 _ ×ₘ (SimplexCategory.const _ _ 0).op) :=
  congrArg (fun g => toPoint W ≫ gridPoint x ≫ (grids R).map (r ×ₘ g ×ₘ _))
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The lines of the cells. -/
theorem proj_line (i : S.ι) (v : ⦋0⦌ ⟶ a) :
    S.proj x a i ≫ (grids R).map (𝟙 _ ×ₘ v.op ×ₘ 𝟙 _) = constAt x (S.ξ i) _ _ _ :=
  (CellSystem.condition_const (S := S.toCellSystem a) (.inr (i, v))).trans
    (constAt_zero _ _ _).symm

theorem hom_ext {W : NUpleSimplicialSpace.{u} n} {f g : W ⟶ S.space x a}
    (h : ∀ i, f ≫ S.proj x a i = g ≫ S.proj x a i) : f = g :=
  CellSystem.hom_ext h

/-- Families of cells with the given equations, degenerate faces and lines. -/
def lift {W : NUpleSimplicialSpace.{u} n} (y : ∀ i, W ⟶ (grids R).obj ((S.c i).1, op a, (S.c i).2))
    (h : ∀ k, y (S.s k) ≫ (grids R).map ((S.f k).1 ×ₘ 𝟙 _ ×ₘ (S.f k).2) =
      y (S.t k) ≫ (grids R).map ((S.g k).1 ×ₘ 𝟙 _ ×ₘ (S.g k).2))
    (h' : ∀ k, y (S.r k) ≫ (grids R).map ((S.p k).1 ×ₘ 𝟙 _ ×ₘ (S.p k).2) =
      constAt x (S.ξ (S.r k) ≫ (S.p k).1) _ _ _)
    (hl : ∀ i (v : ⦋0⦌ ⟶ a), y i ≫ (grids R).map (𝟙 _ ×ₘ v.op ×ₘ 𝟙 _) = constAt x (S.ξ i) _ _ _) :
    W ⟶ S.space x a :=
  CellSystem.lift (S := S.toCellSystem a) y h
    (Sum.rec h' fun i => (hl i.1 i.2).trans (constAt_zero _ _ _))

/-- Change the columns. -/
def restrict {a' : SimplexCategory} (φ : a' ⟶ a) : S.space x a ⟶ S.space x a' :=
  lift (fun i => S.proj x a i ≫ (grids R).map (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 _))
    (fun k => (map_comp_map_eq (face_comp_line _ _ _).symm).trans
      ((congrArg (· ≫ (grids R).map (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 _)) (proj_comp k)).trans
        (map_comp_map_eq (face_comp_line _ _ _))))
    (fun k => map_comp_map_eq_constAt (face_comp_line _ _ _).symm (proj_face k)
      (Category.comp_id _))
    fun i v => by
      rw [Category.assoc, ← Functor.map_comp]
      exact (congrArg (fun g => S.proj x a i ≫ (grids R).map g) (Prod.ext (Category.comp_id _)
        (Prod.ext rfl (Category.comp_id _)))).trans (proj_line i (v ≫ φ))

theorem restrict_proj {a' : SimplexCategory} (φ : a' ⟶ a) (i : S.ι) :
    restrict φ ≫ S.proj x a' i = S.proj x a i ≫ (grids R).map (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 _) :=
  rfl

/-- Changes of columns compose. -/
theorem restrict_comp_restrict {a' a'' : SimplexCategory} (φ : a' ⟶ a) (ψ : a'' ⟶ a') :
    restrict φ ≫ restrict ψ = restrict (S := S) (x := x) (ψ ≫ φ) :=
  hom_ext fun i => by
    rw [Category.assoc, restrict_proj, ← Category.assoc, restrict_proj, Category.assoc,
      ← Functor.map_comp, restrict_proj]
    exact congrArg (fun g => S.proj x a i ≫ (grids R).map g)
      (Prod.ext (Category.comp_id _) (Prod.ext rfl (Category.comp_id _)))

end ColumnSystem

end AdditionalLemmas.CircleCore

end
