/-
The zigzag cell as the cell of a composite of two lax triangles.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.SnakeTensor
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.Triangles

/-!
# The zigzag cell from a zigzag under the unit

A square `β` of a coevaluation and a square `ε` of an evaluation give two lax triangles under the
unit `e`: from `(x, u)` to the triple product through `β`, and from there to `(x, w)` through `ε`.
If the composite of the two is the identity, then some comparison of the identity of `x` with the
snake turns the zigzag cell of `β` and `ε` into the identity.

## Main definitions and results

* `FusionFieldTheory.Boundary.besideCell`, `closedCell`: the cells of the two triangles.
* `FusionFieldTheory.Boundary.snake_snakeFrame`: the zigzag cell in terms of the two cells.
* `FusionFieldTheory.Boundary.exists_snake_eq_id`: a zigzag under the unit gives a zigzag cell
  which is the identity.
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {e x y q m t : LabelBicat hC oneLabel} {ue : TensorObj hC e e e} {uz : TensorObj hC e x x}
  {ux : TensorObj hC x e x} {wq : TensorObj hC y x q} {wm : TensorObj hC x y m}
  {wt : TensorObj hC m x t} {wt' : TensorObj hC x q t} {zu : TripleObj hC e e e}
  {zt : TripleObj hC x y x} {c : e ⟶ q} {ev : m ⟶ e} {u w : e ⟶ x} {v : e ⟶ y}

variable (wt') in
/-- The cell of a boundary beside a square of the coevaluation. -/
def besideCell (hr : TensorObj.tensorAt ue ux (𝟭 (e ⟶ x)) ((Functor.const _).obj (𝟙 e)) ≅ 𝟭 _)
    (β : c ⟶ (TensorObj.tensor ue wq).obj (v, w)) (u : e ⟶ x) :
    u ≫ (TensorObj.tensor ux wt').obj (𝟙 x, c) ⟶
      (TensorObj.tensor ue wt').obj (u, (TensorObj.tensor ue wq).obj (v, w)) :=
  hr.inv.app u ▷ _ ≫ (TensorObj.interchangeApp ue ux wt' u (𝟙 e) (𝟙 x) c).hom ≫
    (TensorObj.tensor ue wt').map (Prod.mkHom (ρ_ u).hom ((λ_ c).hom ≫ β))

variable (wt) in
/-- The cell of a square of the evaluation beside a boundary. -/
def closedCell (hl : TensorObj.tensorAt ue uz ((Functor.const (e ⟶ x)).obj (𝟙 e)) (𝟭 _) ≅ 𝟭 _)
    (ε : (TensorObj.tensor ue wm).obj (u, v) ≫ ev ⟶ 𝟙 e) (w : e ⟶ x) :
    (TensorObj.tensor ue wt).obj ((TensorObj.tensor ue wm).obj (u, v), w) ≫
        evBesideSelf wt uz ev ⟶ w :=
  (TensorObj.interchangeApp ue wt uz _ _ ev (𝟙 x)).hom ≫
    (TensorObj.tensor ue uz).map (Prod.mkHom ε (ρ_ w).hom) ≫ hl.hom.app w

/-- The regrouping of the pieces of a zigzag cell. -/
private theorem zigzag_assemble {B : Type*} [Bicategory B] {o p r : B} {u₀ p₁ p₂ p₃ w₀ : o ⟶ p}
    {b₀ b₁ b₂ b₃ b₄ b₅ : o ⟶ r} {q₀ q₁ : o ⟶ p} {E : r ⟶ p} (s₁ : u₀ ⟶ q₀) (s₂ : q₀ ⟶ q₁)
    (a : q₁ ⟶ b₀ ≫ E) (P₁ : b₀ ⟶ b₁) (P₂ : b₁ ⟶ b₂) (P₃ : b₂ ⟶ b₃) (Q : b₃ ⟶ b₄)
    (R : b₄ ⟶ b₅) (I : b₅ ≫ E ⟶ p₁) (M : p₁ ⟶ p₂) (M' : p₂ ⟶ p₃) (L : p₃ ⟶ w₀) :
    (s₁ ≫ s₂ ≫ a ≫ (P₁ ≫ P₂ ≫ P₃) ▷ E) ≫ Q ▷ E ≫ (R ▷ E ≫ I ≫ M) ≫ M' ≫ L =
      s₁ ≫ s₂ ≫ a ≫ ((P₁ ≫ P₂ ≫ P₃ ≫ Q) ≫ R) ▷ E ≫ I ≫ (M ≫ M') ≫ L := by
  simp

variable (hu : TripleObj.Bracketing zu ue ue ue ue) (ht : TripleObj.Bracketing zt wm wt wq wt')
  (hl : TensorObj.tensorAt ue uz ((Functor.const (e ⟶ x)).obj (𝟙 e)) (𝟭 _) ≅ 𝟭 _)
  (hr : TensorObj.tensorAt ue ux (𝟭 (e ⟶ x)) ((Functor.const _).obj (𝟙 e)) ≅ 𝟭 _)
  (β : c ⟶ (TensorObj.tensor ue wq).obj (v, w))
  (ε : (TensorObj.tensor ue wm).obj (u, v) ≫ ev ⟶ 𝟙 e)

/-- The cell of a boundary beside a square of the coevaluation, bracketed the other way. -/
def bracketedCell (u : e ⟶ x) :
    u ≫ (TensorObj.tensor ux wt').obj (𝟙 x, c) ⟶
      (TensorObj.tensor ue wt).obj ((TensorObj.tensor ue wm).obj (u, v), w) :=
  besideCell wt' hr β u ≫ (TripleObj.assocIso hu ht).inv.app (u, (v, w))

/-- The zigzag cell is that of the two triangles, after the comparison with the snake. -/
theorem snake_snakeFrame (θ : 𝟙 x ≅ snakeArrow ux wt wt' uz c ev) :
    (snakeFrame hu ht c ev θ hl hr).snake β ε =
      (ρ_ u).inv ≫ u ◁ θ.hom ≫ (α_ _ _ _).inv ≫
        bracketedCell hu ht hr β u ▷ evBesideSelf wt uz ev ≫ closedCell wt hl ε w := by
  have h₁ : (besideCoevaluationIso c ev θ hr).hom.app u =
      (ρ_ u).inv ≫ u ◁ θ.hom ≫ (α_ _ _ _).inv ≫
        (hr.inv.app u ▷ _ ≫ (TensorObj.interchangeApp ue ux wt' u (𝟙 e) (𝟙 x) c).hom ≫
          (TensorObj.tensor ue wt').map (Prod.mkHom (ρ_ u).hom (λ_ c).hom)) ▷
            evBesideSelf wt uz ev := by
    change (ρ_ u).inv ≫ (𝟙 u ▷ 𝟙 x ≫ u ◁ θ.hom) ≫ (𝟙 u ▷ _ ≫ u ◁ 𝟙 _) ≫ (α_ _ _ _).inv ≫
      ((hr.inv.app u ▷ _ ≫ _ ◁ 𝟙 _) ≫
        (TensorObj.interchangeApp ue ux wt' u (𝟙 e) (𝟙 x) c).hom ≫
          (TensorObj.tensor ue wt').map (Prod.mkHom (ρ_ u).hom (λ_ c).hom)) ▷
            evBesideSelf wt uz ev ≫ _ ◁ 𝟙 _ = _
    simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id]
  have h₂ : (bracketingIso (uz := uz) hu ht ev).hom.app (u, (v, w)) =
      (TripleObj.assocIso hu ht).inv.app (u, (v, w)) ▷ _ ≫
        (TensorObj.interchangeApp ue wt uz ((TensorObj.tensor ue wm).obj (u, v)) w ev
            (𝟙 x)).hom ≫
          (TensorObj.tensor ue uz).map
            (Prod.mkHom (𝟙 ((TensorObj.tensor ue wm).obj (u, v) ≫ ev)) (ρ_ w).hom) := by
    change ((TripleObj.assocIso hu ht).inv.app (u, (v, w)) ▷ _ ≫ _ ◁ 𝟙 _) ≫
      (TensorObj.interchangeApp ue wt uz _ _ ev (𝟙 x)).hom ≫
        (TensorObj.tensor ue uz).map (Prod.mkHom (𝟙 _) (ρ_ w).hom) = _
    simp only [Bicategory.whiskerLeft_id, Category.comp_id]
    rfl
  change (besideCoevaluationIso c ev θ hr).hom.app u ≫
      (beforeTensor ue uz wt wt' ev).map (Prod.mkHom (𝟙 u) β) ≫
        (bracketingIso (uz := uz) hu ht ev).hom.app (u, (v, w)) ≫
          (TensorObj.tensor ue uz).map (Prod.mkHom ε (𝟙 w)) ≫ hl.hom.app w = _
  rw [h₁, h₂]
  have h₃ : (TensorObj.tensor ue wt').map (Prod.mkHom (ρ_ u).hom ((λ_ c).hom ≫ β)) =
      (TensorObj.tensor ue wt').map (Prod.mkHom (ρ_ u).hom (λ_ c).hom) ≫
        (TensorObj.tensor ue wt').map (Prod.mkHom (𝟙 u) β) := by
    rw [← Functor.map_comp]; congr 1; simp
  have h₄ : (TensorObj.tensor ue uz).map (Prod.mkHom ε (ρ_ w).hom) =
      (TensorObj.tensor ue uz).map (Prod.mkHom (𝟙 _) (ρ_ w).hom) ≫
        (TensorObj.tensor ue uz).map (Prod.mkHom ε (𝟙 w)) := by
    rw [← Functor.map_comp]; congr 1; simp
  have h₅ : (beforeTensor ue uz wt wt' ev).map (Prod.mkHom (𝟙 u) β) =
      (TensorObj.tensor ue wt').map (Prod.mkHom (𝟙 u) β) ▷ evBesideSelf wt uz ev := by
    change _ ▷ _ ≫ _ ◁ 𝟙 _ = _
    rw [Bicategory.whiskerLeft_id, Category.comp_id]
    rfl
  rw [h₅, bracketedCell, besideCell, closedCell, h₃, h₄]
  exact zigzag_assemble _ _ _ _ _ _ _ _ _ _ _ _

/-- **A zigzag under the unit gives a zigzag cell which is the identity.** -/
theorem exists_snake_eq_id {u : e ⟶ x} (β : c ⟶ (TensorObj.tensor ue wq).obj (v, u))
    (ε : (TensorObj.tensor ue wm).obj (u, v) ≫ ev ⟶ 𝟙 e)
    (h : BicatCoslice.homMk (X := ⟨x, u⟩)
          (Y := ⟨t, (TensorObj.tensor ue wt).obj ((TensorObj.tensor ue wm).obj (u, v), u)⟩)
          ((TensorObj.tensor ux wt').obj (𝟙 x, c)) (bracketedCell hu ht hr β u) ≫
        BicatCoslice.homMk (Y := ⟨x, u⟩) (evBesideSelf wt uz ev) (closedCell wt hl ε u) =
      𝟙 (⟨x, u⟩ : BicatCoslice e)) :
    ∃ θ : 𝟙 x ≅ snakeArrow ux wt wt' uz c ev,
      (snakeFrame hu ht c ev θ hl hr).snake β ε = 𝟙 u := by
  rw [BicatCoslice.homMk_comp, BicatCoslice.id_eq_homMk] at h
  obtain ⟨θ, hθ⟩ := BicatCoslice.homMk_eq_iff.1 h
  refine ⟨θ.symm, ?_⟩
  rw [snake_snakeFrame, ← hθ]
  simp [← Bicategory.whiskerLeft_comp_assoc]

end FusionFieldTheory.Boundary
