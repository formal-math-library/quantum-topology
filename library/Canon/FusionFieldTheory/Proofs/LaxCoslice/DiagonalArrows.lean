import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HoPoint
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Vertical and horizontal arrows in the diagonal of a bisimplicial space

The diagonal of a bisimplicial space `Y` contains the columns at `0` and the rows at `0` through
the degeneracies.  A point of `Y_{1,1}` spans two triangles of the diagonal with one long side,
so in a Segal space under the diagonal the horizontal arrows are natural in the vertical ones.

## Main definitions and results

* `FusionFieldTheory.diagonalSpace Y`, `verticalMap Y`, `horizontalMap Y`.
* `FusionFieldTheory.verticalFunctor φ`, `horizontalArrow φ`: vertical and horizontal arrows.
* `FusionFieldTheory.vertical_comp_horizontal`: the exchange law.
* `FusionFieldTheory.horizontalArrowOf_comp`, `horizontalArrowOf_degenerate`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

open HigherCat

noncomputable section

namespace FusionFieldTheory

variable (Y : SimplicialObject (SimplicialObject SSet.{u}))

/-- The diagonal simplicial space of a bisimplicial space. -/
def diagonalSpace : SimplicialObject SSet.{u} :=
  Functor.diag SimplexCategoryᵒᵖ ⋙ Functor.uncurry.obj Y

/-- The map collapsing a simplex. -/
abbrev collapse (a : SimplexCategory) : a ⟶ ⦋0⦌ :=
  SimplexCategory.isTerminalZero.from a

/-- The column at `0` in the diagonal. -/
def verticalMap : Y.obj (op ⦋0⦌) ⟶ diagonalSpace Y where
  app a := (Y.map (collapse a.unop).op).app a
  naturality a b θ := by
    have h : collapse b.unop = θ.unop ≫ collapse a.unop :=
      SimplexCategory.isTerminalZero.hom_ext _ _
    change (Y.obj (op ⦋0⦌)).map θ ≫ (Y.map (collapse b.unop).op).app b =
      (Y.map (collapse a.unop).op).app a ≫ (Y.map θ).app a ≫ (Y.obj b).map θ
    rw [h, op_comp, Quiver.Hom.op_unop, Y.map_comp, NatTrans.comp_app, ← Category.assoc,
      ← Category.assoc]
    simp only [NatTrans.naturality, Category.assoc]

/-- The row at `0` in the diagonal. -/
def horizontalMap : Y ⋙ (evaluation _ _).obj (op ⦋0⦌) ⟶ diagonalSpace Y where
  app a := (Y.obj a).map (collapse a.unop).op
  naturality a b θ := by
    have h : collapse b.unop = θ.unop ≫ collapse a.unop :=
      SimplexCategory.isTerminalZero.hom_ext _ _
    change (Y.map θ).app (op ⦋0⦌) ≫ (Y.obj b).map (collapse b.unop).op =
      (Y.obj a).map (collapse a.unop).op ≫ (Y.map θ).app a ≫ (Y.obj b).map θ
    rw [h, op_comp, Quiver.Hom.op_unop, (Y.obj b).map_comp, ← NatTrans.naturality_assoc]

variable {Y}

/-- The vertices of the horizontal arrow of a point. -/
theorem horizontalMap_vertex (t : (((Y _⦋1⦌)) _⦋0⦌) _⦋0⦌) (i : Fin 2) :
    ((diagonalSpace Y).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
        (((horizontalMap Y).app (op ⦋1⦌)).app (op ⦋0⦌) t) =
      ((verticalMap Y).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)).app (op ⦋0⦌) t) := by
  have h := congrArg (fun f => f.app (op ⦋0⦌) t)
    ((horizontalMap Y).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
  refine h.symm.trans ?_
  have e : (horizontalMap Y).app (op ⦋0⦌) = (verticalMap Y).app (op ⦋0⦌) := by
    change (Y.obj (op ⦋0⦌)).map (collapse ⦋0⦌).op = (Y.map (collapse ⦋0⦌).op).app (op ⦋0⦌)
    rw [SimplexCategory.isTerminalZero.hom_ext (collapse ⦋0⦌) (𝟙 _), op_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
  exact congrArg (fun f => f.app (op ⦋0⦌)
    (((Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)).app (op ⦋0⦌) t)) e

section Arrows

variable {L : SimplicialObject SSet.{u}} (φ : diagonalSpace Y ⟶ L)
  {hY₀ : IsSegalSpace (Y.obj (op ⦋0⦌))} {hY₁ : IsSegalSpace (Y.obj (op ⦋1⦌))}
  {hY₂ : IsSegalSpace (Y.obj (op ⦋2⦌))} {hL : IsSegalSpace L}

variable (hY₀ hL) in
/-- The functor of vertical arrows. -/
def verticalFunctor : HoPoint hY₀ ⥤ HoPoint hL :=
  HoPoint.map (verticalMap Y ≫ φ)

variable (hY₀ hY₁) in
/-- The functor of an end of the horizontal arrows. -/
def endFunctor (i : Fin 2) : HoPoint hY₁ ⥤ HoPoint hY₀ :=
  HoPoint.map (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)

/-- The ends of a horizontal arrow. -/
theorem horizontal_vertex (τ : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) (i : Fin 2) :
    (L.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
        ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) (((horizontalMap Y).app (op ⦋1⦌)).app (op ⦋0⦌) τ)) =
      ((verticalMap Y ≫ φ).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)).app (op ⦋0⦌) τ) := by
  have h := congrArg (fun f => f.app (op ⦋0⦌)
      (((horizontalMap Y).app (op ⦋1⦌)).app (op ⦋0⦌) τ))
    (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
  exact h.symm.trans (congrArg ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) (horizontalMap_vertex τ i))

variable (hL) in
/-- The horizontal arrow of a point. -/
def horizontalArrow (p : HoPoint hY₁) :
    (verticalFunctor φ hY₀ hL).obj ((endFunctor hY₀ hY₁ 0).obj p) ⟶
      (verticalFunctor φ hY₀ hL).obj ((endFunctor hY₀ hY₁ 1).obj p) :=
  SSet.π₀.mk (mapSpace.point L
    ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) (((horizontalMap Y).app (op ⦋1⦌)).app (op ⦋0⦌) p.point))
    (horizontal_vertex φ p.point 0) (horizontal_vertex φ p.point 1))

/-- The vertices of the horizontal arrows of one end. -/
abbrev corner (i : Fin 2) : (Y.obj (op ⦋1⦌)).obj (op ⦋0⦌) ⟶ L.obj (op ⦋0⦌) :=
  (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) ≫ (verticalMap Y ≫ φ).app (op ⦋0⦌)

/-- The components of a map out of the diagonal. -/
def diagonalApp (n : ℕ) : (Y.obj (op ⦋n⦌)).obj (op ⦋n⦌) ⟶ L.obj (op ⦋n⦌) :=
  φ.app (op ⦋n⦌)

/-- The components commute with the maps of simplices. -/
theorem diagonalApp_naturality {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    diagonalApp φ n ≫ L.map θ.op =
      (Y.map θ.op).app (op ⦋n⦌) ≫ (Y.obj (op ⦋m⦌)).map θ.op ≫ diagonalApp φ m :=
  (φ.naturality θ.op).symm.trans (Category.assoc _ _ _)

/-- The simplices of `L` in a square. -/
def squareMap {n : ℕ} (a b : ⦋n⦌ ⟶ ⦋1⦌) :
    (Y.obj (op ⦋1⦌)).obj (op ⦋1⦌) ⟶ L.obj (op ⦋n⦌) :=
  (Y.map a.op).app (op ⦋1⦌) ≫ (Y.obj (op ⦋n⦌)).map b.op ≫ diagonalApp φ n

/-- The faces of the simplices of a square. -/
theorem squareMap_map {n m : ℕ} (a b : ⦋n⦌ ⟶ ⦋1⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    squareMap φ a b ≫ L.map θ.op = squareMap φ (θ ≫ a) (θ ≫ b) := by
  simp only [squareMap, Category.assoc, diagonalApp_naturality, op_comp, Functor.map_comp,
    NatTrans.comp_app, NatTrans.naturality_assoc]

/-- A vertex of a square is a corner. -/
theorem squareMap_const (i j : Fin 2) :
    squareMap φ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) =
      (Y.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op ≫ corner φ i := by
  have e : (verticalMap Y).app (op ⦋0⦌) = 𝟙 _ := by
    change (Y.map (collapse ⦋0⦌).op).app (op ⦋0⦌) = 𝟙 _
    rw [SimplexCategory.isTerminalZero.hom_ext (collapse ⦋0⦌) (𝟙 _), op_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app]
  have e' : (verticalMap Y ≫ φ).app (op ⦋0⦌) = diagonalApp φ 0 :=
    (congrArg (· ≫ diagonalApp φ 0) e).trans (Category.id_comp _)
  rw [squareMap, corner, e', NatTrans.naturality_assoc]

/-- The two projections of a pair. -/
abbrev endProj (X : SSet.{u}) : Fin 2 → (X ⊗ X ⟶ X)
  | 0 => fst _ _
  | 1 => snd _ _

/-- The end of a morphism of vertical arrows in a corner. -/
abbrev cornerPoint (x y : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) (i j : Fin 2) : (L _⦋0⦌) _⦋0⦌ :=
  (corner φ i).app (op ⦋0⦌) ((endProj ((Y _⦋1⦌) _⦋0⦌) j).app (op ⦋0⦌) (x, y))

/-- A pair of points followed by a corner. -/
theorem const_endProj_corner (x y : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) (i j : Fin 2) :
    (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ _) ≫
        endProj ((Y _⦋1⦌) _⦋0⦌) j ≫ corner φ i = SSet.const (cornerPoint φ x y i j) := by
  fin_cases j <;> simp only [endProj, lift_fst_assoc, lift_snd_assoc] <;>
    exact SSet.const_comp _ _

/-- A vertex of a square, on a pair of vertices. -/
theorem lift_endProj_corner (i j : Fin 2) :
    lift ((Y.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((Y.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
        endProj ((Y _⦋1⦌) _⦋0⦌) j ≫ corner φ i =
      squareMap φ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) := by
  rw [squareMap_const]
  fin_cases j <;> simp only [endProj, lift_fst_assoc, lift_snd_assoc] <;> rfl

variable {φ}

/-- An arrow of a square, from a morphism of vertical arrows. -/
def squareArrow (x y : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) (a b : ⦋1⦌ ⟶ ⦋1⦌) (i j : Fin 2 → Fin 2)
    (ha : ∀ v, SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ a = SimplexCategory.const ⦋0⦌ ⦋1⦌ (i v))
    (hb : ∀ v, SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ b = SimplexCategory.const ⦋0⦌ ⦋1⦌ (j v))
    (φ : diagonalSpace Y ⟶ L) :
    mapSpace (Y.obj (op ⦋1⦌)) x y ⟶
      mapSpace L (cornerPoint φ x y (i 0) (j 0)) (cornerPoint φ x y (i 1) (j 1)) :=
  hoPullback.map (squareMap φ a b) (𝟙 _)
    (lift (endProj _ (j 0) ≫ corner φ (i 0)) (endProj _ (j 1) ≫ corner φ (i 1)))
    (by
      ext : 1 <;> simp only [Category.assoc, lift_fst, lift_snd, lift_endProj_corner,
        squareMap_map, ha, hb])
    (by
      ext : 1 <;> simp only [Category.assoc, lift_fst, lift_snd, const_endProj_corner,
        Category.id_comp])

/-- A triangle of a square, from a morphism of vertical arrows. -/
def squareTriangle (x y : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) (a b : ⦋2⦌ ⟶ ⦋1⦌) (i j : Fin 3 → Fin 2)
    (ha : ∀ v, SimplexCategory.const ⦋0⦌ ⦋2⦌ v ≫ a = SimplexCategory.const ⦋0⦌ ⦋1⦌ (i v))
    (hb : ∀ v, SimplexCategory.const ⦋0⦌ ⦋2⦌ v ≫ b = SimplexCategory.const ⦋0⦌ ⦋1⦌ (j v))
    (φ : diagonalSpace Y ⟶ L) :
    mapSpace (Y.obj (op ⦋1⦌)) x y ⟶
      compSpace L (cornerPoint φ x y (i 0) (j 0)) (cornerPoint φ x y (i 1) (j 1))
        (cornerPoint φ x y (i 2) (j 2)) :=
  hoPullback.map (squareMap φ a b) (𝟙 _)
    (lift (endProj _ (j 0) ≫ corner φ (i 0))
      (lift (endProj _ (j 1) ≫ corner φ (i 1)) (endProj _ (j 2) ≫ corner φ (i 2))))
    (by
      ext : 1
      · simp only [Category.assoc, lift_fst, lift_endProj_corner, squareMap_map, ha, hb]
      · simp only [Category.assoc, lift_snd]
        ext : 1 <;> simp only [Category.assoc, lift_fst, lift_snd, lift_endProj_corner,
          squareMap_map, ha, hb])
    (by
      ext : 1
      · simp only [Category.assoc, Category.id_comp, lift_fst, const_endProj_corner]
      · simp only [Category.assoc, Category.id_comp, lift_snd]
        ext : 1 <;> simp only [Category.assoc, lift_fst, lift_snd, const_endProj_corner])

/-- The vertices of a face. -/
theorem vertex_face {a : ⦋2⦌ ⟶ ⦋1⦌} {i : Fin 3 → Fin 2}
    (ha : ∀ v, SimplexCategory.const ⦋0⦌ ⦋2⦌ v ≫ a = SimplexCategory.const ⦋0⦌ ⦋1⦌ (i v))
    (k : Fin 3) (v : Fin 2) :
    SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.δ k ≫ a =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ (i (k.succAbove v)) := by
  rw [← Category.assoc, SimplexCategory.const_comp]
  exact ha _

/-- The faces of a triangle of a square are arrows of it. -/
theorem squareTriangle_faces (x y : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) (a b : ⦋2⦌ ⟶ ⦋1⦌)
    (i j : Fin 3 → Fin 2)
    (ha : ∀ v, SimplexCategory.const ⦋0⦌ ⦋2⦌ v ≫ a = SimplexCategory.const ⦋0⦌ ⦋1⦌ (i v))
    (hb : ∀ v, SimplexCategory.const ⦋0⦌ ⦋2⦌ v ≫ b = SimplexCategory.const ⦋0⦌ ⦋1⦌ (j v)) :
    squareTriangle x y a b i j ha hb φ ≫ compSpace.first L _ _ _ =
        squareArrow x y (SimplexCategory.δ 2 ≫ a) (SimplexCategory.δ 2 ≫ b) ![i 0, i 1]
          ![j 0, j 1] (fun v => by fin_cases v <;> exact vertex_face ha _ _)
          (fun v => by fin_cases v <;> exact vertex_face hb _ _)
          φ ∧
      squareTriangle x y a b i j ha hb φ ≫ compSpace.second L _ _ _ =
        squareArrow x y (SimplexCategory.δ 0 ≫ a) (SimplexCategory.δ 0 ≫ b) ![i 1, i 2]
          ![j 1, j 2] (fun v => by fin_cases v <;> exact vertex_face ha _ _)
          (fun v => by fin_cases v <;> exact vertex_face hb _ _)
          φ ∧
      squareTriangle x y a b i j ha hb φ ≫ compSpace.composite L _ _ _ =
        squareArrow x y (SimplexCategory.δ 1 ≫ a) (SimplexCategory.δ 1 ≫ b) ![i 0, i 2]
          ![j 0, j 2] (fun v => by fin_cases v <;> exact vertex_face ha _ _)
          (fun v => by fin_cases v <;> exact vertex_face hb _ _)
          φ := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (hoPullback.map_congr _ _ ?_ ?_ ?_)
    · exact squareMap_map φ a b _
    · exact Category.comp_id _
    · ext : 1 <;> simp only [Category.assoc, lift_fst, lift_snd, lift_snd_assoc,
        Matrix.cons_val_zero, Matrix.cons_val_one]

/-- An arrow of a square along a column is the vertical arrow of the face. -/
theorem squareArrow_const_left (x y : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) (e : Fin 2)
    (ha : ∀ v, SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.const ⦋1⦌ ⦋1⦌ e =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ ((fun _ => e) v))
    (hb : ∀ v, SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ 𝟙 ⦋1⦌ =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ (id v)) :
    squareArrow x y (SimplexCategory.const ⦋1⦌ ⦋1⦌ e) (𝟙 _) (fun _ => e) id ha hb φ =
      (mapSpace.map (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op) x y ≫
        mapSpace.map (verticalMap Y ≫ φ) _ _) := by
  refine ((hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (hoPullback.map_congr _ _ ?_ ?_ ?_)).symm
  · have h : SimplexCategory.const ⦋1⦌ ⦋1⦌ e =
        collapse ⦋1⦌ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ e := rfl
    rw [squareMap, op_id, CategoryTheory.Functor.map_id, Category.id_comp, h, op_comp,
      Functor.map_comp]
    rfl
  · exact Category.comp_id _
  · ext : 1 <;> simp [endProj, corner]

/-- All arrows of a square along a row are the horizontal arrow of its end. -/
theorem mapπ₀_squareArrow_const_right (p q : HoPoint hY₁) (f : p ⟶ q) (e : Fin 2)
    (ha : ∀ v, SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ 𝟙 ⦋1⦌ =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ (id v))
    (hb : ∀ v, SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ SimplexCategory.const ⦋1⦌ ⦋1⦌ e =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ ((fun _ => e) v)) :
    SSet.mapπ₀ (squareArrow p.point q.point (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋1⦌ e) id
        (fun _ => e) ha hb φ) f =
      horizontalArrow (hY₀ := hY₀) (hY₁ := hY₁) φ hL
        ⟨(endProj ((Y _⦋1⦌) _⦋0⦌) e).app (op ⦋0⦌) (p.point, q.point)⟩ := by
  have := hY₁.1 0
  let z := (endProj ((Y _⦋1⦌) _⦋0⦌) e).app (op ⦋0⦌) (p.point, q.point)
  let ev : mapSpace (Y.obj (op ⦋1⦌)) p.point q.point ⟶
      hoPullback (𝟙 ((Y _⦋1⦌) _⦋0⦌)) (SSet.const z : Δ[0] ⟶ _) :=
    hoPullback.map ((Y.obj (op ⦋1⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op) (𝟙 _) (endProj _ e)
      (by fin_cases e <;> simp [endProj])
      (by fin_cases e <;> simp [endProj, z] <;> rfl)
  let hor : (Y.obj (op ⦋1⦌)).obj (op ⦋0⦌) ⟶ L.obj (op ⦋1⦌) :=
    (horizontalMap Y).app (op ⦋1⦌) ≫ diagonalApp φ 1
  have hc : ∀ v, hor ≫ L.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op = corner φ v := fun v => by
    have h₁ : hor ≫ L.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op =
        (Y.obj (op ⦋1⦌)).map (collapse ⦋1⦌).op ≫
          squareMap φ (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := by
      change ((Y.obj (op ⦋1⦌)).map (collapse ⦋1⦌).op ≫ diagonalApp φ 1) ≫ _ = _
      simp only [Category.assoc, diagonalApp_naturality, squareMap]
      rw [← NatTrans.naturality_assoc, ← Functor.map_comp_assoc]
      rw [← NatTrans.naturality_assoc]
      simp only [← Functor.map_comp_assoc, ← op_comp]
      congr 3
    rw [h₁, squareMap_const, ← Category.assoc, ← Functor.map_comp, ← op_comp,
      SimplexCategory.isTerminalZero.hom_ext
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ collapse ⦋1⦌) (𝟙 _),
      op_id, CategoryTheory.Functor.map_id, Category.id_comp]
  let R : hoPullback (𝟙 ((Y _⦋1⦌) _⦋0⦌)) (SSet.const z : Δ[0] ⟶ _) ⟶
      mapSpace L (cornerPoint φ p.point q.point 0 e) (cornerPoint φ p.point q.point 1 e) :=
    hoPullback.map hor (𝟙 _) (lift (corner φ 0) (corner φ 1))
      (by ext : 1 <;> simp [hc])
      (by ext : 1 <;> simp [SSet.const_comp, z, cornerPoint])
  have hS : squareArrow p.point q.point (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋1⦌ e) id (fun _ => e)
      ha hb φ = ev ≫ R := by
    refine ((hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
      (hoPullback.map_congr _ _ ?_ ?_ ?_)).symm
    · have h : SimplexCategory.const ⦋1⦌ ⦋1⦌ e =
          collapse ⦋1⦌ ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ e := rfl
      rw [squareMap, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, h,
        op_comp, Functor.map_comp, Category.assoc]
      rfl
    · exact Category.comp_id _
    · ext : 1 <;> simp
  have hsub : Subsingleton (SSet.π₀ (hoPullback (𝟙 ((Y _⦋1⦌) _⦋0⦌))
      (SSet.const z : Δ[0] ⟶ _))) := by
    have := subsingleton_π₀_stdSimplex_zero.{u}
    have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
    exact (isWeakEquivalence_hoPullback_snd_id _).bijective_mapπ₀.1.subsingleton
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective f
  rw [hS, SSet.mapπ₀_mk]
  let w₀ : (hoPullback (𝟙 ((Y _⦋1⦌) _⦋0⦌)) (SSet.const z : Δ[0] ⟶ _)) _⦋0⦌ :=
    SSet.yonedaEquiv (hoPullback.lift (a := SSet.const z) (b := 𝟙 Δ[0]) (by simp))
  refine (congrArg (SSet.mapπ₀ R) (hsub.elim (SSet.π₀.mk (ev.app (op ⦋0⦌) w))
    (SSet.π₀.mk w₀))).trans ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_))
  exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
    ((hoPullback.lift_map _ _ _ _ _ _).trans
      (hoPullback.lift_congr _ (SSet.const_comp _ _) (Category.comp_id _))))

/-- Arrows of one square with equal maps of simplices. -/
theorem squareArrow_congr (x y : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) {a a' b b' : ⦋1⦌ ⟶ ⦋1⦌}
    {i j : Fin 2 → Fin 2}
    {ha : ∀ v, SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ a = SimplexCategory.const ⦋0⦌ ⦋1⦌ (i v)}
    {hb : ∀ v, SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ b = SimplexCategory.const ⦋0⦌ ⦋1⦌ (j v)}
    (ea : a = a') (eb : b = b') :
    squareArrow x y a b i j ha hb φ =
      squareArrow x y a' b' i j (fun v => ea ▸ ha v) (fun v => eb ▸ hb v) φ := by
  subst ea eb
  rfl

variable (φ) in
/-- **The exchange law.** A morphism of vertical arrows between two points of `Y_{1,0}` commutes
with their horizontal arrows. -/
theorem vertical_comp_horizontal {p q : HoPoint hY₁} (f : p ⟶ q) :
    (verticalFunctor φ hY₀ hL).map ((endFunctor hY₀ hY₁ 0).map f) ≫ horizontalArrow φ hL q =
      horizontalArrow φ hL p ≫ (verticalFunctor φ hY₀ hL).map ((endFunctor hY₀ hY₁ 1).map f) := by
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective f
  have hid : ∀ v, SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫ 𝟙 ⦋1⦌ =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ (id v) := fun v => Category.comp_id _
  let D := SSet.mapπ₀ (squareArrow p.point q.point (𝟙 _) (𝟙 _) id id hid hid φ) (SSet.π₀.mk w)
  refine (HoPoint.composite_eq hL (w := D) ?_).trans (HoPoint.composite_eq hL (w := D) ?_).symm
  · have h := squareTriangle_faces (φ := φ) p.point q.point (SimplexCategory.σ 0)
      (SimplexCategory.σ 1) ![0, 0, 1] ![0, 1, 1] (by decide) (by decide)
    refine ⟨(squareTriangle p.point q.point (SimplexCategory.σ 0) (SimplexCategory.σ 1) ![0, 0, 1]
      ![0, 1, 1] (by decide) (by decide) φ).app (op ⦋0⦌) w, ?_, ?_, ?_⟩
    · refine (congrArg SSet.π₀.mk (congrArg (fun g => g.app (op ⦋0⦌) w) (h.1.trans
        (squareArrow_congr _ _ (a' := SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) (b' := 𝟙 _)
          (by decide) (by decide))))).trans ?_
      exact congrArg (fun g : mapSpace (Y.obj (op ⦋1⦌)) p.point q.point ⟶ _ =>
          SSet.π₀.mk (g.app (op ⦋0⦌) w))
        (squareArrow_const_left (φ := φ) p.point q.point 0 (by decide) (by decide))
    · refine (congrArg SSet.π₀.mk (congrArg (fun g => g.app (op ⦋0⦌) w) (h.2.1.trans
        (squareArrow_congr _ _ (a' := 𝟙 _) (b' := SimplexCategory.const ⦋1⦌ ⦋1⦌ 1)
          (by decide) (by decide))))).trans ?_
      exact mapπ₀_squareArrow_const_right (φ := φ) p q (SSet.π₀.mk w) 1 (by decide) (by decide)
    · exact congrArg SSet.π₀.mk (congrArg (fun g => g.app (op ⦋0⦌) w) (h.2.2.trans
        (squareArrow_congr _ _ (a' := 𝟙 _) (b' := 𝟙 _) (by decide) (by decide))))
  · have h := squareTriangle_faces (φ := φ) p.point q.point (SimplexCategory.σ 1)
      (SimplexCategory.σ 0) ![0, 1, 1] ![0, 0, 1] (by decide) (by decide)
    refine ⟨(squareTriangle p.point q.point (SimplexCategory.σ 1) (SimplexCategory.σ 0) ![0, 1, 1]
      ![0, 0, 1] (by decide) (by decide) φ).app (op ⦋0⦌) w, ?_, ?_, ?_⟩
    · refine (congrArg SSet.π₀.mk (congrArg (fun g => g.app (op ⦋0⦌) w) (h.1.trans
        (squareArrow_congr _ _ (a' := 𝟙 _) (b' := SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
          (by decide) (by decide))))).trans ?_
      exact mapπ₀_squareArrow_const_right (φ := φ) p q (SSet.π₀.mk w) 0 (by decide) (by decide)
    · refine (congrArg SSet.π₀.mk (congrArg (fun g => g.app (op ⦋0⦌) w) (h.2.1.trans
        (squareArrow_congr _ _ (a' := SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) (b' := 𝟙 _)
          (by decide) (by decide))))).trans ?_
      exact congrArg (fun g : mapSpace (Y.obj (op ⦋1⦌)) p.point q.point ⟶ _ =>
          SSet.π₀.mk (g.app (op ⦋0⦌) w))
        (squareArrow_const_left (φ := φ) p.point q.point 1 (by decide) (by decide))
    · exact congrArg SSet.π₀.mk (congrArg (fun g => g.app (op ⦋0⦌) w) (h.2.2.trans
        (squareArrow_congr _ _ (a' := 𝟙 _) (b' := 𝟙 _) (by decide) (by decide))))

variable (hL) in
/-- The horizontal arrow of a point between named ends. -/
def horizontalArrowOf (p : HoPoint hY₁) {a b : HoPoint hY₀}
    (ha : (endFunctor hY₀ hY₁ 0).obj p = a) (hb : (endFunctor hY₀ hY₁ 1).obj p = b) :
    (verticalFunctor φ hY₀ hL).obj a ⟶ (verticalFunctor φ hY₀ hL).obj b :=
  eqToHom (congrArg (verticalFunctor φ hY₀ hL).obj ha.symm) ≫ horizontalArrow φ hL p ≫
    eqToHom (congrArg (verticalFunctor φ hY₀ hL).obj hb)

/-- The horizontal arrow between named ends is the class of its point. -/
theorem horizontalArrowOf_eq (p : HoPoint hY₁) {a b : HoPoint hY₀}
    (ha : (endFunctor hY₀ hY₁ 0).obj p = a) (hb : (endFunctor hY₀ hY₁ 1).obj p = b) :
    horizontalArrowOf (φ := φ) hL p ha hb = SSet.π₀.mk (mapSpace.point L
      ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) (((horizontalMap Y).app (op ⦋1⦌)).app (op ⦋0⦌) p.point))
      ((horizontal_vertex φ p.point 0).trans (congrArg
        (fun z : HoPoint hY₀ => ((verticalMap Y ≫ φ).app (op ⦋0⦌)).app (op ⦋0⦌) z.point) ha))
      ((horizontal_vertex φ p.point 1).trans (congrArg
        (fun z : HoPoint hY₀ => ((verticalMap Y ≫ φ).app (op ⦋0⦌)).app (op ⦋0⦌) z.point) hb))) := by
  subst ha hb
  simp only [horizontalArrowOf, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Horizontal arrows compose along the triangles of `Y_{2,0}`. -/
theorem horizontalArrowOf_comp (t : ((Y _⦋2⦌) _⦋0⦌) _⦋0⦌) {a b c : HoPoint hY₀}
    {p₂ p₀ p₁ : HoPoint hY₁}
    (h₂ : ((Y.map (SimplexCategory.δ 2).op).app (op ⦋0⦌)).app (op ⦋0⦌) t = p₂.point)
    (h₀ : ((Y.map (SimplexCategory.δ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌) t = p₀.point)
    (h₁ : ((Y.map (SimplexCategory.δ 1).op).app (op ⦋0⦌)).app (op ⦋0⦌) t = p₁.point)
    (ha₂ : (endFunctor hY₀ hY₁ 0).obj p₂ = a) (hb₂ : (endFunctor hY₀ hY₁ 1).obj p₂ = b)
    (hb₀ : (endFunctor hY₀ hY₁ 0).obj p₀ = b) (hc₀ : (endFunctor hY₀ hY₁ 1).obj p₀ = c)
    (ha₁ : (endFunctor hY₀ hY₁ 0).obj p₁ = a) (hc₁ : (endFunctor hY₀ hY₁ 1).obj p₁ = c) :
    horizontalArrowOf (φ := φ) hL p₂ ha₂ hb₂ ≫ horizontalArrowOf (φ := φ) hL p₀ hb₀ hc₀ =
      horizontalArrowOf (φ := φ) hL p₁ ha₁ hc₁ := by
  let T := (φ.app (op ⦋2⦌)).app (op ⦋0⦌) (((horizontalMap Y).app (op ⦋2⦌)).app (op ⦋0⦌) t)
  have nat : ∀ k : Fin 3, (L.δ k).app (op ⦋0⦌) T = (φ.app (op ⦋1⦌)).app (op ⦋0⦌)
      (((horizontalMap Y).app (op ⦋1⦌)).app (op ⦋0⦌)
        (((Y.map (SimplexCategory.δ k).op).app (op ⦋0⦌)).app (op ⦋0⦌) t)) := fun k =>
    (congrArg (fun g => g.app (op ⦋0⦌) t)
      ((horizontalMap Y ≫ φ).naturality (SimplexCategory.δ k).op)).symm
  rw [horizontalArrowOf_eq, horizontalArrowOf_eq, horizontalArrowOf_eq]
  have vtx : ∀ (k : Fin 3) (v : Fin 2) (p : HoPoint hY₁) {z : HoPoint hY₀},
      ((Y.map (SimplexCategory.δ k).op).app (op ⦋0⦌)).app (op ⦋0⦌) t = p.point →
      (endFunctor hY₀ hY₁ v).obj p = z →
      triangleVertex L T (k.succAbove v) =
        ((verticalMap Y ≫ φ).app (op ⦋0⦌)).app (op ⦋0⦌) z.point := by
    intro k v p z hp hz
    subst hz
    have e := horizontal_vertex φ p.point v
    rw [← hp, ← nat] at e
    refine Eq.trans ?_ (e.trans (congrArg
      (fun q => ((verticalMap Y ≫ φ).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌)).app (op ⦋0⦌) q)) hp))
    simp only [triangleVertex, SimplicialObject.δ, ← NatTrans.comp_app_apply, ← Functor.map_comp,
      ← op_comp, SimplexCategory.const_comp]
    rfl
  refine HoPoint.composite_eq hL ⟨compSpace.point L T (vtx 2 0 p₂ h₂ ha₂) (vtx 2 1 p₂ h₂ hb₂)
    (vtx 0 1 p₀ h₀ hc₀), ?_, ?_, ?_⟩
  · exact congrArg SSet.π₀.mk ((compSpace.first_point L T _ _ _).trans
      (by congr 1; rw [nat, h₂]))
  · exact congrArg SSet.π₀.mk ((compSpace.second_point L T _ _ _).trans
      (by congr 1; rw [nat, h₀]))
  · exact congrArg SSet.π₀.mk ((compSpace.composite_point L T _ _ _).trans
      (by congr 1; rw [nat, h₁]))

/-- The horizontal arrow of a degenerate point is an identity. -/
theorem horizontalArrowOf_degenerate (a : HoPoint hY₀) {p : HoPoint hY₁}
    (hp : ((Y.map (SimplexCategory.σ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌) a.point = p.point)
    (h₀ : (endFunctor hY₀ hY₁ 0).obj p = a) (h₁ : (endFunctor hY₀ hY₁ 1).obj p = a) :
    horizontalArrowOf (φ := φ) hL p h₀ h₁ = 𝟙 _ := by
  rw [horizontalArrowOf_eq]
  change _ = SSet.π₀.mk (mapSpace.idPoint L _)
  rw [mapSpace.idPoint_eq_point]
  congr 2
  rw [← hp]
  refine (congrArg (fun g => g.app (op ⦋0⦌) a.point)
    ((horizontalMap Y ≫ φ).naturality (SimplexCategory.σ 0).op)).trans ?_
  have e : (horizontalMap Y).app (op ⦋0⦌) = (verticalMap Y).app (op ⦋0⦌) := by
    change (Y.obj (op ⦋0⦌)).map (collapse ⦋0⦌).op = (Y.map (collapse ⦋0⦌).op).app (op ⦋0⦌)
    rw [SimplexCategory.isTerminalZero.hom_ext (collapse ⦋0⦌) (𝟙 _), op_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
  exact congrArg (fun g => (L.σ 0).app (op ⦋0⦌) ((g ≫ φ.app (op ⦋0⦌)).app (op ⦋0⦌) a.point)) e

end Arrows

end FusionFieldTheory

end
