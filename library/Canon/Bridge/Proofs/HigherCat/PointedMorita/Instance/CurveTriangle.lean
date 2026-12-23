import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.CurveFunctors
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.EdgeHom
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.SnakeFaces
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.SnakeShapesReversed

/-!
# Transformations of curves over two arrows

A valid curve over two composable arrows makes the transformation of its long face the composite
of those of its short faces, and a curve along the degeneracy gives an invertible transformation.
Hence the two short faces of either snake compose to an isomorphism.

## Main results

* `HigherCat.Bridge.curveArrow_comp_curveArrow`
* `HigherCat.Bridge.isIso_curveArrow_of_degenerate`
* `HigherCat.Bridge.isIso_curveArrow_snake`, `HigherCat.Bridge.isIso_curveArrow_snakeReversed`
* `Canon.Planar.Curve.Restricts.straightCupSource` and the other outer ends of the short faces
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace Canon.Planar.Curve

variable {p p' : SegalGamma} (φ φ' : p ⟶ p')

/-- At the source a straight strand and a cup are the straight strand. -/
def Restricts.straightCupSource :
    Restricts (straight φ) (straightCup φ φ') (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 p) (𝟙 p') where
  under := (![0] : Fin 1 → Fin 4)
  vertex_eq t := by fin_cases t; rfl
  up_eq t := by fin_cases t; rfl
  tag_eq t := by fin_cases t; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  order _ _ h := Or.inl ((by decide : StrictMono (![0] : Fin 1 → Fin 4)) h)
  cover s _ h := by
    fin_cases s <;> first
      | exact ⟨(0 : Fin 1), rfl, Subsingleton.elim (α := Fin 1) _ _⟩
      | exact absurd (congrArg Fin.val h) (show (0 : ℕ) ≠ 1 by omega)

/-- At the target a cap and a straight strand are the straight strand. -/
def Restricts.capStraightTarget :
    Restricts (straight φ') (capStraight φ φ') (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 p) (𝟙 p') where
  under := (![3] : Fin 1 → Fin 4)
  vertex_eq t := by fin_cases t; rfl
  up_eq t := by fin_cases t; rfl
  tag_eq t := by fin_cases t; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  order _ _ h := Or.inl ((by decide : StrictMono (![3] : Fin 1 → Fin 4)) h)
  cover s _ h := by
    fin_cases s <;> first
      | exact ⟨(0 : Fin 1), rfl, Subsingleton.elim (α := Fin 1) _ _⟩
      | exact absurd (congrArg Fin.val h) (show (1 : ℕ) ≠ 0 by omega)

/-- The source of the straight curve over an arrow is the straight curve. -/
def Restricts.straightArrowSource :
    Restricts (straight φ) (Curve.straightArrow φ) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 p)
      (𝟙 p') where
  under := (![0] : Fin 1 → Fin 2)
  vertex_eq t := by fin_cases t; rfl
  up_eq t := by fin_cases t; rfl
  tag_eq t := by fin_cases t; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  order _ _ h := Or.inl ((by decide : StrictMono (![0] : Fin 1 → Fin 2)) h)
  cover s _ h := by
    fin_cases s <;> first
      | exact ⟨(0 : Fin 1), rfl, Subsingleton.elim (α := Fin 1) _ _⟩
      | exact absurd (congrArg Fin.val h) (show (0 : ℕ) ≠ 1 by omega)

/-- The target of the straight curve over an arrow is the straight curve. -/
def Restricts.straightArrowTarget :
    Restricts (straight φ) (Curve.straightArrow φ) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 p)
      (𝟙 p') where
  under := (![1] : Fin 1 → Fin 2)
  vertex_eq t := by fin_cases t; rfl
  up_eq t := by fin_cases t; rfl
  tag_eq t := by fin_cases t; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  order _ _ h := Or.inl ((by decide : StrictMono (![1] : Fin 1 → Fin 2)) h)
  cover s _ h := by
    fin_cases s <;> first
      | exact ⟨(0 : Fin 1), rfl, Subsingleton.elim (α := Fin 1) _ _⟩
      | exact absurd (congrArg Fin.val h) (show (1 : ℕ) ≠ 0 by omega)

/-- At the source a cup and a reversed strand are the reversed strand. -/
def Restricts.cupReversedSource :
    Restricts (reversed φ') (cupReversed φ φ') (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 p) (𝟙 p') where
  under := (![3] : Fin 1 → Fin 4)
  vertex_eq t := by fin_cases t; rfl
  up_eq t := by fin_cases t; rfl
  tag_eq t := by fin_cases t; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  order _ _ h := Or.inl ((by decide : StrictMono (![3] : Fin 1 → Fin 4)) h)
  cover s _ h := by
    fin_cases s <;> first
      | exact ⟨(0 : Fin 1), rfl, Subsingleton.elim (α := Fin 1) _ _⟩
      | exact absurd (congrArg Fin.val h) (show (0 : ℕ) ≠ 1 by omega)

/-- At the target a reversed strand and a cap are the reversed strand. -/
def Restricts.reversedCapTarget :
    Restricts (reversed φ) (reversedCap φ φ') (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 p) (𝟙 p') where
  under := (![0] : Fin 1 → Fin 4)
  vertex_eq t := by fin_cases t; rfl
  up_eq t := by fin_cases t; rfl
  tag_eq t := by fin_cases t; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  order _ _ h := Or.inl ((by decide : StrictMono (![0] : Fin 1 → Fin 4)) h)
  cover s _ h := by
    fin_cases s <;> first
      | exact ⟨(0 : Fin 1), rfl, Subsingleton.elim (α := Fin 1) _ _⟩
      | exact absurd (congrArg Fin.val h) (show (1 : ℕ) ≠ 0 by omega)

/-- The source of the reversed curve over an arrow is the reversed curve. -/
def Restricts.reversedArrowSource :
    Restricts (reversed φ) (Curve.reversedArrow φ) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 p)
      (𝟙 p') where
  under := (![1] : Fin 1 → Fin 2)
  vertex_eq t := by fin_cases t; rfl
  up_eq t := by fin_cases t; rfl
  tag_eq t := by fin_cases t; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  order _ _ h := Or.inl ((by decide : StrictMono (![1] : Fin 1 → Fin 2)) h)
  cover s _ h := by
    fin_cases s <;> first
      | exact ⟨(0 : Fin 1), rfl, Subsingleton.elim (α := Fin 1) _ _⟩
      | exact absurd (congrArg Fin.val h) (show (0 : ℕ) ≠ 1 by omega)

/-- The target of the reversed curve over an arrow is the reversed curve. -/
def Restricts.reversedArrowTarget :
    Restricts (reversed φ) (Curve.reversedArrow φ) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 p)
      (𝟙 p') where
  under := (![0] : Fin 1 → Fin 2)
  vertex_eq t := by fin_cases t; rfl
  up_eq t := by fin_cases t; rfl
  tag_eq t := by fin_cases t; exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  order _ _ h := Or.inl ((by decide : StrictMono (![0] : Fin 1 → Fin 2)) h)
  cover s _ h := by
    fin_cases s <;> first
      | exact ⟨(0 : Fin 1), rfl, Subsingleton.elim (α := Fin 1) _ _⟩
      | exact absurd (congrArg Fin.val h) (show (1 : ℕ) ≠ 0 by omega)

end Canon.Planar.Curve

namespace HigherCat.Bridge

open GammaFibred (isSegalDiagram_ground)
open Canon.Planar (Curve curveMap curveMap_natural)

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
  (hj : j < n) {q : SegalGamma} {a : ℕ} (ha : a ≤ 1)

include ha hj in
/-- Away from the place of the second direction the indices of short chains are short. -/
theorem cellIndexShape_len_le_one_of_ne (b : ℕ) {i : Fin n} (hi : i ≠ cellPlace hj) :
    (cellIndexShape j n a b i.castSucc).len ≤ 1 := by
  have hi' : (i : ℕ) ≠ j := fun e => hi (Fin.ext e)
  simp only [cellIndexShape, cellIndexFunctor, Functor.pi'_obj, Fin.val_castSucc]
  split_ifs <;> simp [ha]

/-- The identification at the place of the second direction keeps the vertices. -/
theorem placeHom_val (b : ℕ) (z) : ((placeHom hj a b).toOrderHom z : ℕ) = z := by
  have key : ∀ {x y : SimplexCategory} (e : x = y) (z : Fin (x.len + 1)),
      ((eqToHom e).toOrderHom z : ℕ) = z := by
    rintro x y rfl z
    rfl
  exact key _ z

variable {C D G : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋0⦌}
  {E E' E'' : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋1⦌}
  {T : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋2⦌}
  (hC : C.IsValid) (hD : D.IsValid) (hG : G.IsValid) (hE : E.IsValid) (hE' : E'.IsValid)
  (hE'' : E''.IsValid) (hT : T.IsValid)

/-- The cell of a curve over two arrows on a point. -/
noncomputable def triangleCell (x : (cellPoints S n j a) _⦋0⦌) :
    ((((moritaCells S n j).obj q).obj (op ⦋a⦌)) _⦋2⦌) _⦋0⦌ :=
  Canon.Planar.curveCell T hT (cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0))
    (cellPlace hj) (placeHom hj a 2) hgood x
    (Canon.Planar.isRelativeTensorComposite_curveFamily_of_two T hT _ _ _ (placeHom_val hj 2)
      (fun _ hi => cellIndexShape_len_le_one_of_ne hj ha 2 hi) x)

/-- A face of the cell of a curve over two arrows is the cell of the restricted curve. -/
theorem map_triangleCell (i : Fin 3) (hA : E.IsValid)
    (R : Curve.Restricts E T (SimplexCategory.δ i) (𝟙 _) (𝟙 _))
    (x : (cellPoints S n j a) _⦋0⦌) :
    ((((moritaCells S n j).obj q).obj (op ⦋a⦌)).δ i).app (op ⦋0⦌)
        (triangleCell S hgood hj ha hT x) =
      (edgeMap S hgood hj hA ha).app (op ⦋0⦌) x := by
  have e : ((S.moritaGamma n).map (Prod.mkHom (𝟙 (Canon.SegalGamma.mk 1))
      (𝟙 (cellIndexShape j n a 0)).op :
      (Canon.SegalGamma.mk 1, op (cellIndexShape j n a 0)) ⟶ _)).app _ x = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app ((S.moritaGamma n).map_id _) (op ⦋0⦌)) x
  have hx : ∀ z, z = x → (Canon.Planar.curveFamily T hT
      (cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)) (cellPlace hj) (placeHom hj a 2) z
        ).IsRelativeTensorComposite := fun z _ =>
    Canon.Planar.isRelativeTensorComposite_curveFamily_of_two T hT _ _ _ (placeHom_val hj 2)
      (fun _ hi => cellIndexShape_len_le_one_of_ne hj ha 2 hi) z
  have key := Canon.Planar.map_curveCell_eq_curveVertex hgood hT hA R
    (𝟙 (cellIndexShape j n a 0)) (cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0))
    (cellPlace hj) (placeHom hj a 2) (cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.δ i))
    (placeHom hj a 1) (placeHom_naturality hj _ _) rfl x (hx _ e)
    (cellIndexShape_len_le_one hj ha le_rfl)
  have hr : cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.δ i) ≫
      cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) ≫ 𝟙 _ =
        cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) := by
    rw [Category.comp_id, ← Functor.map_comp]
    exact congrArg (cellIndexFunctor j (n + 1)).map
      (Prod.ext (Category.comp_id _) (Subsingleton.elim _ _))
  simp only [e] at key
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  · exact (congrArg (fun r => Canon.Planar.curveVertex E hA r (cellPlace hj) (placeHom hj a 1)
      hgood (cellIndexShape_len_le_one hj ha le_rfl) x) hr).trans
      (Canon.Planar.curveMap_app_zero _ _ _ _ _ _ x).symm

/-- The composite of the short faces of a curve over two arrows is its long face. -/
theorem curveArrow_comp_curveArrow
    (R₂ : Curve.Restricts E T (SimplexCategory.δ 2) (𝟙 _) (𝟙 _))
    (R₀ : Curve.Restricts E' T (SimplexCategory.δ 0) (𝟙 _) (𝟙 _))
    (R₁ : Curve.Restricts E'' T (SimplexCategory.δ 1) (𝟙 _) (𝟙 _))
    (hT : T.IsValid)
    (rC : Curve.Restricts C E (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _))
    (rD : Curve.Restricts D E (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _))
    (rD' : Curve.Restricts D E' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _))
    (rG : Curve.Restricts G E' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _))
    (rC'' : Curve.Restricts C E'' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _))
    (rG'' : Curve.Restricts G E'' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _)) :
    curveArrow S hn hgood hj₀ hj hE hC hD ha rC rD ≫
        curveArrow S hn hgood hj₀ hj hE' hD hG ha rD' rG =
      curveArrow S hn hgood hj₀ hj hE'' hC hG ha rC'' rG'' :=
  NatTrans.ext (funext fun x =>
    HoPoint.edgeHom_comp (triangleCell S hgood hj ha hT x.point)
      (map_triangleCell S hgood hj ha hT 2 hE R₂ x.point)
      (map_triangleCell S hgood hj ha hT 0 hE' R₀ x.point)
      (map_triangleCell S hgood hj ha hT 1 hE'' R₁ x.point) _ _ _ _ _ _)

/-- A curve along the degeneracy gives an invertible transformation. -/
theorem isIso_curveArrow_of_degenerate
    (R : Curve.Restricts E C (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 _) (𝟙 _))
    (rC : Curve.Restricts C E (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _))
    (rG : Curve.Restricts G E (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _)) :
    IsIso (curveArrow S hn hgood hj₀ hj hE hC hG ha rC rG) := by
  have := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0
  have e := curveMap_natural (S := S) (g₀ := 𝟙 (cellIndexShape j n a 0)) hC hE R (𝟙 _)
    (cellPlace hj) (placeHom hj a 0) (cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
    (placeHom hj a 1) (placeHom_naturality hj _ _) rfl hgood
    (cellIndexShape_len_le_one hj ha zero_le_one) (cellIndexShape_len_le_one hj ha le_rfl)
  rw [show (Prod.mkHom (𝟙 _) (𝟙 (cellIndexShape j n a 0)).op :
      (Canon.SegalGamma.mk 1, op (cellIndexShape j n a 0)) ⟶ _) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, Category.id_comp] at e
  have h : edgeMap S hgood hj hE ha =
      curveMap hC (𝟙 _) (cellPlace hj) (placeHom hj a 0) hgood
          (cellIndexShape_len_le_one hj ha zero_le_one) ≫
        (((moritaCells S n j).obj q).obj (op ⦋a⦌)).σ 0 := by
    refine Eq.trans ?_ (e.symm.trans ?_)
    · rw [edgeMap]
      congr 1
      simp only [Category.comp_id]
    · rw [show (((moritaCells S n j).obj q).obj (op ⦋a⦌)).σ 0 =
        (((moritaCells S n j).obj q).obj (op ⦋a⦌)).map
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op from
        congrArg (fun f => (((moritaCells S n j).obj q).obj (op ⦋a⦌)).map f)
          (congrArg Quiver.Hom.op (Subsingleton.elim _ _))]
      rfl
  have : ∀ x, IsIso ((curveArrow S hn hgood hj₀ hj hE hC hG ha rC rG).app x) := fun x =>
    HoPoint.isIso_edgeNat_of_degenerate h x
  exact NatIso.isIso_of_isIso_app _

variable (φ : Canon.SegalGamma.mk 1 ⟶ toCanonGamma.obj q)

/-- The straight curve over an arrow gives an invertible transformation. -/
theorem isIso_curveArrow_straightArrow
    {rC : Curve.Restricts (Curve.straight φ) (Curve.straightArrow φ)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _)}
    {rG : Curve.Restricts (Curve.straight φ) (Curve.straightArrow φ)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _)} :
    IsIso (curveArrow S hn hgood hj₀ hj (Curve.isValid_straightArrow φ) (Curve.isValid_straight φ)
      (Curve.isValid_straight φ) ha rC rG) :=
  isIso_curveArrow_of_degenerate S hn hgood hj₀ hj ha (Curve.isValid_straight φ) _ _
    (Curve.Restricts.straightArrow φ) rC rG

/-- The reversed curve over an arrow gives an invertible transformation. -/
theorem isIso_curveArrow_reversedArrow
    {rC : Curve.Restricts (Curve.reversed φ) (Curve.reversedArrow φ)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _)}
    {rG : Curve.Restricts (Curve.reversed φ) (Curve.reversedArrow φ)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _)} :
    IsIso (curveArrow S hn hgood hj₀ hj (Curve.isValid_reversedArrow φ) (Curve.isValid_reversed φ)
      (Curve.isValid_reversed φ) ha rC rG) :=
  isIso_curveArrow_of_degenerate S hn hgood hj₀ hj ha (Curve.isValid_reversed φ) _ _
    (Curve.Restricts.reversedArrow φ) rC rG

/-- **The short faces of the snake compose to an isomorphism.** -/
theorem isIso_curveArrow_snake
    {rC : Curve.Restricts (Curve.straight φ) (Curve.straightCup φ φ)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _)}
    {rD : Curve.Restricts D (Curve.straightCup φ φ) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _)}
    {rD' : Curve.Restricts D (Curve.capStraight φ φ) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _)}
    {rG : Curve.Restricts (Curve.straight φ) (Curve.capStraight φ φ)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _)} :
    IsIso (curveArrow S hn hgood hj₀ hj (Curve.isValid_straightCup φ φ)
        (Curve.isValid_straight φ) hD ha rC rD ≫
      curveArrow S hn hgood hj₀ hj (Curve.isValid_capStraight φ φ) hD
        (Curve.isValid_straight φ) ha rD' rG) := by
  rw [curveArrow_comp_curveArrow S hn hgood hj₀ hj ha (Curve.isValid_straight φ) hD
    (Curve.isValid_straight φ) _ _ (Curve.isValid_straightArrow φ) (Curve.Restricts.snakeFirst φ)
    (Curve.Restricts.snakeSecond φ) (Curve.Restricts.snakeLong φ) (Curve.isValid_snake φ)
    rC rD rD' rG (Curve.Restricts.straightArrowSource φ) (Curve.Restricts.straightArrowTarget φ)]
  exact isIso_curveArrow_straightArrow S hn hgood hj₀ hj ha φ

/-- **The short faces of the reversed snake compose to an isomorphism.** -/
theorem isIso_curveArrow_snakeReversed
    {rC : Curve.Restricts (Curve.reversed φ) (Curve.cupReversed φ φ)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _)}
    {rD : Curve.Restricts D (Curve.cupReversed φ φ) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _)}
    {rD' : Curve.Restricts D (Curve.reversedCap φ φ) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _)}
    {rG : Curve.Restricts (Curve.reversed φ) (Curve.reversedCap φ φ)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _)} :
    IsIso (curveArrow S hn hgood hj₀ hj (Curve.isValid_cupReversed φ φ)
        (Curve.isValid_reversed φ) hD ha rC rD ≫
      curveArrow S hn hgood hj₀ hj (Curve.isValid_reversedCap φ φ) hD
        (Curve.isValid_reversed φ) ha rD' rG) := by
  rw [curveArrow_comp_curveArrow S hn hgood hj₀ hj ha (Curve.isValid_reversed φ) hD
    (Curve.isValid_reversed φ) _ _ (Curve.isValid_reversedArrow φ)
    (Curve.Restricts.snakeReversedFirst φ) (Curve.Restricts.snakeReversedSecond φ)
    (Curve.Restricts.snakeReversedLong φ) (Curve.isValid_snakeReversed φ) rC rD rD' rG
    (Curve.Restricts.reversedArrowSource φ) (Curve.Restricts.reversedArrowTarget φ)]
  exact isIso_curveArrow_reversedArrow S hn hgood hj₀ hj ha φ

end HigherCat.Bridge
