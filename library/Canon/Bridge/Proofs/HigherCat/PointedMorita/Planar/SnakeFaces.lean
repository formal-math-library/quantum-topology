import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.CurveHomotopy
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.SnakeComposite

/-!
# The faces of the cell of the snake

The faces of the 2-chain of the snake of a cell are, exactly, the straight curve along the
degeneracy and the pushes of a straight strand beside a cup and of a cap beside a straight strand
whose two tags agree after the push.

## Main results

* `Canon.Planar.map_curveCell_eq_curveVertex`: faces and projections of cells of curves.
* `Canon.Planar.map_snakeCell_long`, `Canon.Planar.map_snakeCell_first`,
  `Canon.Planar.map_snakeCell_second`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon.Planar

variable {S : SymmetricMonoidalQuasicategory.{u}} {m : ℕ}
  {v₀ v v' v'' : MultiSimplex (m + 1)}
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn m))

/-- A restricted and pushed cell of a curve on a restricted and pushed cell is the cell of the
restricted curve. -/
theorem map_curveCell_eq_curveVertex {q p p' p'' : SegalGamma} {A B : SimplexCategory}
    {C : Curve p p' A} (hC : C.IsValid) {D : Curve q p'' B} (hD : D.IsValid) {g : B ⟶ A}
    {φ : q ⟶ p} {ψ : p' ⟶ p''} (R : Curve.Restricts D C g φ ψ) (g₀ : v ⟶ v₀) (r : v' ⟶ v)
    (y : Fin m) (a : v' y.castSucc ⟶ A) (h : v'' ⟶ v') (a' : v'' y.castSucc ⟶ B)
    (sq : a' ≫ g = h y.castSucc ≫ a) (hg₀ : (g₀ y.castSucc).toOrderHom 0 = 0)
    (x : ((S.moritaGamma m).obj (q, op v₀)) _⦋0⦌)
    (hx : (curveFamily C hC r y a (((S.moritaGamma m).map
      (Prod.mkHom φ g₀.op : (q, op v₀) ⟶ (p, op v))).app _ x)).IsRelativeTensorComposite)
    (hv : ∀ i : Fin m, (v'' i.castSucc).len ≤ 1) :
    ((S.moritaGamma m).map (Prod.mkHom ψ h.op : (p', op v') ⟶ (p'', op v''))).app _
        (curveCell C hC r y a hgood _ hx) =
      curveVertex D hD (h ≫ r ≫ g₀) y a' hgood hv x :=
  Subtype.ext (curveSection_transport hC hD R g₀ r y a h a' sq hg₀ x.1)

/-- A push of the cell of a curve is the cell of the pushed curve. -/
theorem map_curveVertex_push {p p' p'' : SegalGamma} {A : SimplexCategory} {C : Curve p p' A}
    (hC : C.IsValid) {D : Curve p p'' A} (hD : D.IsValid) {ψ : p' ⟶ p''}
    (R : Curve.Restricts D C (𝟙 A) (𝟙 p) ψ) (r : v' ⟶ v) (y : Fin m)
    (a : v' y.castSucc ⟶ A) (hv : ∀ i : Fin m, (v' i.castSucc).len ≤ 1)
    (x : ((S.moritaGamma m).obj (p, op v)) _⦋0⦌) :
    ((S.moritaGamma m).map (Prod.mkHom ψ (𝟙 v').op : (p', op v') ⟶ (p'', op v'))).app _
        (curveVertex C hC r y a hgood hv x) = curveVertex D hD r y a hgood hv x := by
  have e := curveMap_natural hC hD R r y a (𝟙 v') a (𝟙 v)
    ((Category.comp_id a).trans (Category.id_comp a).symm) rfl hgood hv hv
  rw [show (Prod.mkHom (𝟙 p) (𝟙 v).op : (p, op v) ⟶ (p, op v)) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id] at e
  simp only [Category.id_comp, Category.comp_id] at e
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) x

variable {p p' p'' : SegalGamma} (φ : p ⟶ p') (r : v' ⟶ v) (y : Fin m)
  (a : v' y.castSucc ⟶ ⦋2⦌) (ha : ∀ z, (a.toOrderHom z : ℕ) = z)
  (hv' : ∀ i : Fin m, i ≠ y → (v' i.castSucc).len ≤ 1)

/-- The cell of the snake of a cell. -/
def snakeCell (x : ((S.moritaGamma m).obj (p, op v)) _⦋0⦌) :
    ((S.moritaGamma m).obj (p', op v')) _⦋0⦌ :=
  curveCell (Curve.snake φ) (Curve.isValid_snake φ) r y a hgood x
    (isRelativeTensorComposite_curveFamily_of_two _ _ r y a ha hv' x)

variable (h : v'' ⟶ v') (a' : v'' y.castSucc ⟶ ⦋1⦌) (hv : ∀ i : Fin m, (v'' i.castSucc).len ≤ 1)
  (x : ((S.moritaGamma m).obj (p, op v)) _⦋0⦌)

/-- A restricted cell of the snake is the cell of its restricted curve. -/
theorem map_snakeCell_eq_curveVertex {D : Curve p p' ⦋1⦌} (hD : D.IsValid) {g : ⦋1⦌ ⟶ ⦋2⦌}
    (R : Curve.Restricts D (Curve.snake φ) g (𝟙 p) (𝟙 p')) (sq : a' ≫ g = h y.castSucc ≫ a) :
    ((S.moritaGamma m).map (Prod.mkHom (𝟙 p') h.op : (p', op v') ⟶ (p', op v''))).app _
        (snakeCell hgood φ r y a ha hv' x) = curveVertex D hD (h ≫ r) y a' hgood hv x := by
  have e : ((S.moritaGamma m).map (Prod.mkHom (𝟙 p) (𝟙 v).op : (p, op v) ⟶ (p, op v))).app _ x =
      x := by
    rw [show (Prod.mkHom (𝟙 p) (𝟙 v).op : (p, op v) ⟶ (p, op v)) = 𝟙 _ from rfl,
      CategoryTheory.Functor.map_id]
    rfl
  have hx : ∀ z, z = x → (curveFamily (Curve.snake φ) (Curve.isValid_snake φ) r y a z
      ).IsRelativeTensorComposite := fun z _ ↦
    isRelativeTensorComposite_curveFamily_of_two _ _ r y a ha hv' z
  have := map_curveCell_eq_curveVertex hgood (Curve.isValid_snake φ) hD R (𝟙 v) r y a h a' sq rfl
    x (hx _ e) hv
  simp only [e, Category.comp_id] at this
  exact this

/-- The long face of the snake is the straight curve along the degeneracy. -/
theorem map_snakeCell_long (sq : a' ≫ SimplexCategory.δ 1 = h y.castSucc ≫ a) :
    ((S.moritaGamma m).map (Prod.mkHom (𝟙 p') h.op : (p', op v') ⟶ (p', op v''))).app _
        (snakeCell hgood φ r y a ha hv' x) =
      curveVertex (Curve.straight φ) (Curve.isValid_straight φ) (h ≫ r) y
        (a' ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) hgood hv x :=
  (map_snakeCell_eq_curveVertex hgood φ r y a ha hv' h a' hv x (Curve.isValid_straightArrow φ)
    (Curve.Restricts.snakeLong φ) sq).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (curveMap_straightArrow φ (h ≫ r) y hgood hv a') (op ⦋0⦌)) x)

variable {φ₁ φ₂ : p ⟶ p''} (ψ : p'' ⟶ p') (h₁ : φ₁ ≫ ψ = φ) (h₂ : φ₂ ≫ ψ = φ)

include h₁ h₂

/-- The first face of the snake is the push of a straight strand beside a cup. -/
theorem map_snakeCell_first (sq : a' ≫ SimplexCategory.δ 2 = h y.castSucc ≫ a) :
    ((S.moritaGamma m).map (Prod.mkHom (𝟙 p') h.op : (p', op v') ⟶ (p', op v''))).app _
        (snakeCell hgood φ r y a ha hv' x) =
      ((S.moritaGamma m).map (Prod.mkHom ψ (𝟙 v'').op : (p'', op v'') ⟶ (p', op v''))).app _
        (curveVertex (Curve.straightCup φ₁ φ₂) (Curve.isValid_straightCup φ₁ φ₂) (h ≫ r) y a'
          hgood hv x) := by
  subst h₁
  have R := Curve.Restricts.straightCupPush ψ φ₁ φ₂
  rw [h₂] at R
  refine (map_snakeCell_eq_curveVertex hgood _ r y a ha hv' h a' hv x
    (Curve.isValid_straightCup _ _) (Curve.Restricts.snakeFirst _) sq).trans ?_
  exact (map_curveVertex_push hgood (Curve.isValid_straightCup φ₁ φ₂)
    (Curve.isValid_straightCup _ _) R
    (h ≫ r) y a' hv x).symm

/-- The second face of the snake is the push of a cap beside a straight strand. -/
theorem map_snakeCell_second (sq : a' ≫ SimplexCategory.δ 0 = h y.castSucc ≫ a) :
    ((S.moritaGamma m).map (Prod.mkHom (𝟙 p') h.op : (p', op v') ⟶ (p', op v''))).app _
        (snakeCell hgood φ r y a ha hv' x) =
      ((S.moritaGamma m).map (Prod.mkHom ψ (𝟙 v'').op : (p'', op v'') ⟶ (p', op v''))).app _
        (curveVertex (Curve.capStraight φ₁ φ₂) (Curve.isValid_capStraight φ₁ φ₂) (h ≫ r) y a'
          hgood hv x) := by
  subst h₁
  have R := Curve.Restricts.capStraightPush ψ φ₁ φ₂
  rw [h₂] at R
  refine (map_snakeCell_eq_curveVertex hgood _ r y a ha hv' h a' hv x
    (Curve.isValid_capStraight _ _) (Curve.Restricts.snakeSecond _) sq).trans ?_
  exact (map_curveVertex_push hgood (Curve.isValid_capStraight φ₁ φ₂)
    (Curve.isValid_capStraight _ _) R
    (h ≫ r) y a' hv x).symm

end Canon.Planar
