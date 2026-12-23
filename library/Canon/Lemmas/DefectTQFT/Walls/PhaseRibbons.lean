/-
The ribbons of the phases between two walls contract.
-/
import Canon.Lemmas.DefectTQFT.Walls.SphereStates

/-!
# The ribbons of the phases between two walls

On both sides of a line between two walls there is a phase: that of `A` in front of the line and
that of `B` behind it.  Drawn as ribbons from one wall to the other they contract if the line is a
bimodule over `(A, B)`: what acts on it through one wall acts in the same way through the other.

* `DefectTQFT.WallLabel.phases Y`: the ribbons of the two phases around a line between its walls.
* `DefectTQFT.WallLabel.eval_phases_act`: **they contract.**
* `DefectTQFT.WallLabel.withPhases X Y f`: a morphism between two lines with the two walls and the
  two phases around it.
* `DefectTQFT.WallLabel.eval_withPhases`: it has the value of the morphism with the walls alone.
-/

universe v u

open CategoryTheory ComonObj FreeMonoidalCategory MonObj MonoidalCategory TensorCat

namespace TensorCat.FrobeniusAlgebraOver

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [MonObj A] [MonObj B] (F : FrobeniusAlgebraOver A B)

/-- The map of algebras through which `A` acts on an algebra over `(A, B)`. -/
def ofLeft : A ⟶ F.obj :=
  (ρ_ A).inv ≫ A ◁ η[F.obj] ≫ F.bimodule.actLeft

/-- The map of algebras through which `B` acts on an algebra over `(A, B)`. -/
def ofRight : B ⟶ F.obj :=
  (λ_ B).inv ≫ η[F.obj] ▷ B ≫ F.bimodule.actRight

theorem ofLeft_mul : F.ofLeft ▷ F.obj ≫ μ[F.obj] = F.bimodule.actLeft := by
  have h := F.actLeft_mul
  rw [Iso.eq_inv_comp] at h
  simp only [ofLeft, comp_whiskerRight, Category.assoc]
  rw [← h, associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, one_mul]
  simp

theorem mul_ofRight : F.obj ◁ F.ofRight ≫ μ[F.obj] = F.bimodule.actRight := by
  simp only [ofRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← (Iso.inv_comp_eq _).2 F.actRight_mul, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, mul_one]
  simp

theorem mul_ofLeft : F.obj ◁ F.ofLeft ≫ μ[F.obj] = (β_ A F.obj).inv ≫ F.bimodule.actLeft := by
  have h : (ρ_ (A ⊗ F.obj)).inv ≫ (A ⊗ F.obj) ◁ η[F.obj] ≫ F.bimodule.actLeft ▷ F.obj ≫
      μ[F.obj] = F.bimodule.actLeft := by
    rw [whisker_exchange_assoc, mul_one, ← rightUnitor_inv_naturality_assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [← h, F.actLeft_mul_braiding, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc,
    Iso.inv_hom_id_assoc, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ofLeft, MonoidalCategory.whiskerLeft_comp]
  simp

theorem ofRight_mul : F.ofRight ▷ F.obj ≫ μ[F.obj] = (β_ F.obj B).inv ≫ F.bimodule.actRight := by
  simp only [ofRight, comp_whiskerRight, Category.assoc]
  rw [F.actRight_mul_braiding, associator_naturality_left_assoc, ← whisker_exchange_assoc, one_mul]
  simp

instance : IsMonHom F.ofLeft where
  one_hom := by
    rw [ofLeft, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, F.bimodule.one_actLeft]
    simp [unitors_equal]
  mul_hom := by
    rw [tensorHom_def', Category.assoc, ofLeft_mul, ofLeft, rightUnitor_inv_naturality_assoc,
      ← whisker_exchange_assoc, F.bimodule.mul_actLeft]
    simp

instance : IsMonHom F.ofRight where
  one_hom := by
    rw [ofRight, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, F.bimodule.actRight_one]
    simp [← unitors_equal]
  mul_hom := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, mul_ofRight, ofRight, leftUnitor_inv_naturality_assoc,
      whisker_exchange_assoc, F.bimodule.actRight_mul]
    simp

end TensorCat.FrobeniusAlgebraOver

namespace DefectTQFT

section Module

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A F G Y : C} {l : F ⊗ Y ⟶ Y}
  {r : Y ⊗ G ⟶ Y}

/-- What acts through the left algebra respects the right action. -/
theorem whiskerRight_act_act (mid : l ▷ G ≫ r = (α_ F Y G).hom ≫ F ◁ r ≫ l) (i : A ⟶ F) :
    (i ▷ Y ≫ l) ▷ G ≫ r = (α_ A Y G).hom ≫ A ◁ r ≫ i ▷ Y ≫ l := by
  rw [comp_whiskerRight, Category.assoc, mid, associator_naturality_left_assoc,
    ← whisker_exchange_assoc]

variable [MonObj F] [MonObj G] [FrobeniusObj A] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (i : A ⟶ F) (j : A ⟶ G)

include hA

/-- A Δ-separable algebra that acts on another one from the right through a map of algebras. -/
theorem coRight_mul [IsMonHom i] : coRight (F ◁ i ≫ μ[F]) ≫ F ◁ i ≫ μ[F] = 𝟙 F :=
  coRight_act hA (by rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.one_hom, mul_one]) (by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.mul_hom, tensorHom_def',
      ← whisker_exchange_assoc]
    simp)

/-- A Δ-separable algebra that acts on another one from the left through a map of algebras. -/
theorem coLeft_mul [IsMonHom j] : coLeft (j ▷ G ≫ μ[G]) ≫ j ▷ G ≫ μ[G] = 𝟙 G :=
  coLeft_act hA (by rw [← comp_whiskerRight_assoc, IsMonHom.one_hom, one_mul]) (by
    rw [← comp_whiskerRight_assoc, IsMonHom.mul_hom, MonoidalCategory.tensorHom_def,
      whisker_exchange_assoc]
    simp)

variable [BraidedCategory C] {i j} (mul_l : μ[F] ▷ Y ≫ l = (α_ F F Y).hom ≫ F ◁ l ≫ l)
  (mul_r : Y ◁ μ[G] ≫ r = (α_ Y G G).inv ≫ r ▷ G ≫ r)
  (mid : l ▷ G ≫ r = (α_ F Y G).hom ≫ F ◁ r ≫ l)

include mul_l mul_r mid

/-- A ribbon from the left algebra to the right one that crosses over the module contracts. -/
theorem coRight_over_act [IsMonHom i] (h : i ▷ Y ≫ l = (β_ A Y).hom ≫ Y ◁ j ≫ r) :
    coRight (F ◁ i ≫ μ[F]) ▷ (Y ⊗ G) ≫ (α_ F A (Y ⊗ G)).hom ≫ F ◁ ((α_ A Y G).inv ≫
      (β_ A Y).hom ▷ G ≫ (α_ Y A G).hom ≫ Y ◁ (j ▷ G ≫ μ[G])) ≫ F ◁ r ≫ l = F ◁ r ≫ l := by
  have h1 : (β_ A Y).hom ▷ G ≫ (α_ Y A G).hom ≫ Y ◁ (j ▷ G ≫ μ[G]) ≫ r =
      (i ▷ Y ≫ l) ▷ G ≫ r := by
    rw [h, MonoidalCategory.whiskerLeft_comp, Category.assoc, mul_r]
    simp
  have h2 : F ◁ (i ▷ Y ≫ l) ≫ l = (α_ F A Y).inv ≫ (F ◁ i ≫ μ[F]) ▷ Y ≫ l := by
    rw [comp_whiskerRight, Category.assoc, mul_l]
    simp
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, Category.assoc, Category.assoc,
    h1, whiskerRight_act_act mid, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, h2, associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc,
    ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, coRight_mul hA i, id_whiskerRight,
    Category.id_comp]

/-- A ribbon from the right algebra to the left one that crosses under the module contracts. -/
theorem coLeft_under_act [IsMonHom j] (h : Y ◁ j ≫ r = (β_ Y A).hom ≫ i ▷ Y ≫ l) :
    F ◁ (Y ◁ coLeft (j ▷ G ≫ μ[G]) ≫ (α_ Y A G).inv ≫ (β_ Y A).hom ▷ G ≫ (α_ A Y G).hom) ≫
      (α_ F A (Y ⊗ G)).inv ≫ (F ◁ i ≫ μ[F]) ▷ (Y ⊗ G) ≫ F ◁ r ≫ l = F ◁ r ≫ l := by
  have h1 : (α_ Y A G).inv ≫ (β_ Y A).hom ▷ G ≫ (i ▷ Y ≫ l) ▷ G ≫ r =
      Y ◁ (j ▷ G ≫ μ[G]) ≫ r := by
    rw [← comp_whiskerRight_assoc, ← h, MonoidalCategory.whiskerLeft_comp, Category.assoc, mul_r]
    simp
  have h2 : (F ◁ i ≫ μ[F]) ▷ Y ≫ l = (α_ F A Y).hom ≫ F ◁ (i ▷ Y ≫ l) ≫ l := by
    rw [comp_whiskerRight, Category.assoc, mul_l]
    simp
  rw [← whisker_exchange_assoc, h2, associator_naturality_right_assoc, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc]
  rw [← whiskerRight_act_act mid, h1, ← MonoidalCategory.whiskerLeft_comp_assoc,
    coLeft_mul hA j, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end Module

namespace WallLabel

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] [PivotalCategoryB E] {A B : E} [FrobeniusObj A] [FrobeniusObj B]
  {F G : WallLabel A B} (Y : Bimod F.mon G.mon)

/-- The ribbons of the two phases around a line, between its walls `F` and `G`.  That of `A` leaves
`F`, crosses over the line and ends on `G`; that of `B` leaves `G`, crosses under the line and ends
on `F`. -/
def phases :
    RibbonDiagramB E (.tensor (of (F.algebra.obj, true))
      (.tensor (of (Y.X, true)) (of (G.algebra.obj, true)))) (.tensor (of (F.algebra.obj, true))
      (.tensor (of (Y.X, true)) (of (G.algebra.obj, true)))) :=
  let f := of (F.algebra.obj, true)
  let g := of (G.algebra.obj, true)
  let a := of (A, true)
  let b := of (B, true)
  let y := of (Y.X, true)
  let leaveF := RibbonDiagramB.coupon f (f.tensor a)
    (coRight (A := A) ((β_ A F.algebra.obj).inv ≫ F.algebra.bimodule.actLeft))
  let leaveG := RibbonDiagramB.coupon g (b.tensor g)
    (coLeft (A := B) ((β_ G.algebra.obj B).inv ≫ G.algebra.bimodule.actRight))
  let crossOver := (RibbonDiagramB.struct (α_ a y g).inv).comp
    (((RibbonDiagramB.crossing a y).tensor (.id g)).comp (.struct (α_ y a g).hom))
  let crossUnder := (RibbonDiagramB.struct (α_ y b g).inv).comp
    (((RibbonDiagramB.crossing y b).tensor (.id g)).comp (.struct (α_ b y g).hom))
  ((leaveF.tensor (.id (y.tensor g))).comp ((RibbonDiagramB.struct (α_ f a (y.tensor g)).hom).comp
    ((RibbonDiagramB.id f).tensor (crossOver.comp ((RibbonDiagramB.id y).tensor
      (.coupon (a.tensor g) g G.algebra.bimodule.actLeft)))))).comp
  (((RibbonDiagramB.id f).tensor (((RibbonDiagramB.id y).tensor leaveG).comp crossUnder)).comp
    ((RibbonDiagramB.struct (α_ f b (y.tensor g)).inv).comp
      ((RibbonDiagramB.coupon (f.tensor b) f F.algebra.bimodule.actRight).tensor
        (.id (y.tensor g)))))

variable {Y} in
/-- **The ribbons of the phases around a line contract** if the line is a bimodule over `(A, B)`. -/
theorem eval_phases_act (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)
    (hY : isBimoduleOver F G Y) (θ : 𝟭 E ≅ 𝟭 E) :
    (phases Y).eval θ ≫ F.algebra.obj ◁ Y.actRight ≫ Y.actLeft =
      F.algebra.obj ◁ Y.actRight ≫ Y.actLeft := by
  have h1 := coRight_over_act (A := A) (F := F.algebra.obj) (G := G.algebra.obj) hA
    (i := F.algebra.ofLeft) (j := G.algebra.ofLeft) Y.left_assoc Y.right_assoc Y.middle_assoc hY.1
  have h2 := coLeft_under_act (A := B) (F := F.algebra.obj) (G := G.algebra.obj) hB
    (i := F.algebra.ofRight) (j := G.algebra.ofRight) Y.left_assoc Y.right_assoc Y.middle_assoc hY.2
  rw [F.algebra.mul_ofLeft, G.algebra.ofLeft_mul] at h1
  rw [F.algebra.mul_ofRight, G.algebra.ofRight_mul] at h2
  have h : (((coRight ((β_ A F.algebra.obj).inv ≫ F.algebra.bimodule.actLeft) ⊗ₘ
          𝟙 (Y.X ⊗ G.algebra.obj)) ≫ (α_ F.algebra.obj A (Y.X ⊗ G.algebra.obj)).hom ≫
        (𝟙 F.algebra.obj ⊗ₘ ((α_ A Y.X G.algebra.obj).inv ≫ ((β_ A Y.X).hom ⊗ₘ 𝟙 G.algebra.obj) ≫
          (α_ Y.X A G.algebra.obj).hom) ≫ (𝟙 Y.X ⊗ₘ G.algebra.bimodule.actLeft))) ≫
      (𝟙 F.algebra.obj ⊗ₘ (𝟙 Y.X ⊗ₘ coLeft ((β_ G.algebra.obj B).inv ≫
          G.algebra.bimodule.actRight)) ≫ (α_ Y.X B G.algebra.obj).inv ≫
            ((β_ Y.X B).hom ⊗ₘ 𝟙 G.algebra.obj) ≫ (α_ B Y.X G.algebra.obj).hom) ≫
        (α_ F.algebra.obj B (Y.X ⊗ G.algebra.obj)).inv ≫
          (F.algebra.bimodule.actRight ⊗ₘ 𝟙 (Y.X ⊗ G.algebra.obj))) ≫
      F.algebra.obj ◁ Y.actRight ≫ Y.actLeft = F.algebra.obj ◁ Y.actRight ≫ Y.actLeft := by
    simp only [id_tensorHom, tensorHom_id, Category.assoc] at h1 h2 ⊢
    rw [h2, h1]
  exact h

/-- The morphism `f` from the line `X` to the line `Y`, with the two walls and the two phases around
it drawn as ribbons. -/
def withPhases (X Y : Bimod F.mon G.mon) (f : X.X ⟶ Y.X) :
    RibbonDiagramB E (of (X.X, true)) (of (Y.X, true)) :=
  let a := of (F.algebra.obj, true)
  let b := of (G.algebra.obj, true)
  let x := of (X.X, true)
  let y := of (Y.X, true)
  (RibbonDiagramB.coupon x (a.tensor x) (coLeft (A := F.algebra.obj) X.actLeft)).comp
    (((RibbonDiagramB.id a).tensor ((RibbonDiagramB.coupon x (x.tensor b)
        (coRight (A := G.algebra.obj) X.actRight)).comp
      ((RibbonDiagramB.coupon x y f).tensor (.id b)))).comp ((phases Y).comp
        (((RibbonDiagramB.id a).tensor (.coupon (y.tensor b) y Y.actRight)).comp
          (.coupon (a.tensor y) y Y.actLeft))))

/-- **The phases around a morphism between two lines do not change its value.** -/
theorem eval_withPhases {X Y : Bimod F.mon G.mon} (hA : Δ[A] ≫ μ[A] = 𝟙 A)
    (hB : Δ[B] ≫ μ[B] = 𝟙 B) (hY : isBimoduleOver F G Y) (θ : 𝟭 E ≅ 𝟭 E) (f : X.X ⟶ Y.X) :
    (withPhases X Y f).eval θ = (withWalls X Y f).eval θ := by
  refine Eq.trans (b := coLeft (A := F.algebra.obj) X.actLeft ≫ (𝟙 _ ⊗ₘ
    (coRight (A := G.algebra.obj) X.actRight ≫ (f ⊗ₘ 𝟙 _))) ≫ (phases Y).eval θ ≫
      (𝟙 _ ⊗ₘ Y.actRight) ≫ Y.actLeft) rfl ?_
  rw [eval_withWalls]
  have h : (phases Y).eval θ ≫ (𝟙 F.algebra.obj ⊗ₘ Y.actRight) ≫ Y.actLeft =
      F.algebra.obj ◁ Y.actRight ≫ Y.actLeft :=
    (congrArg (fun g => (phases Y).eval θ ≫ g ≫ Y.actLeft) (id_tensorHom _ _)).trans
      (eval_phases_act hA hB hY θ)
  refine (congrArg (fun g => coLeft (A := F.algebra.obj) X.actLeft ≫ (𝟙 _ ⊗ₘ
    (coRight (A := G.algebra.obj) X.actRight ≫ (f ⊗ₘ 𝟙 _))) ≫ g) h).trans ?_
  simp

end WallLabel

end DefectTQFT
