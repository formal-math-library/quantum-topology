/-
The values of the ribbon graphs of skeleta near the points of a foam.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.GraphParts
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Labels
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.SkeletonGraph

/-!
# The values of the ribbon graphs of skeleta near the points of a foam

The ribbon graph near a point of the foam has the value `SkeletonCorners.draw`, a morphism between
products of the colours of the lines with their strands.

## Main definitions

* `DefectTQFT.RibbonLine.Shows`: a row of ribbons has the colour and the actions of a line.
* `DefectTQFT.rowIso`: the object of the row of a line with strands is the colour of this line.

## Main results

* `DefectTQFT.SkeletonCorners.eval_comp_rowMap`: the value of the ribbon graph near a point.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory TensorCat ComonObj MonObj RibbonDiagramB
open Published2.GraphRibbon

noncomputable section

theorem TensorCat.RibbonStructure.preservesTwist_tangleCalculus {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (r : RibbonStructure C) :
    PreservesTwist r.tangleCalculus ribbonStructure.twist r.twist :=
  fun _ => rfl

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M N : C}

section Add

variable [FrobeniusObj A] {S : C} (w : N ≅ M ⊗ S)

theorem one_actFirstLeft_conj {l : A ⊗ M ⟶ M} (one_l : η[A] ▷ M ≫ l = (λ_ M).hom) :
    η[A] ▷ N ≫ A ◁ w.hom ≫ actFirstLeft l S ≫ w.inv = (λ_ N).hom := by
  rw [← whisker_exchange_assoc, actFirstLeft]
  calc
    _ = 𝟙_ C ◁ w.hom ⊗≫ (η[A] ▷ M ≫ l) ▷ S ⊗≫ w.inv := by monoidal
    _ = 𝟙 _ ⊗≫ w.hom ≫ w.inv := by rw [one_l]; monoidal
    _ = _ := by rw [w.hom_inv_id]; monoidal

theorem mul_actFirstLeft_conj {l : A ⊗ M ⟶ M}
    (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) :
    μ[A] ▷ N ≫ A ◁ w.hom ≫ actFirstLeft l S ≫ w.inv = (α_ A A N).hom ≫
      A ◁ (A ◁ w.hom ≫ actFirstLeft l S ≫ w.inv) ≫ A ◁ w.hom ≫ actFirstLeft l S ≫ w.inv := by
  rw [← whisker_exchange_assoc, actFirstLeft]
  calc
    _ = (A ⊗ A) ◁ w.hom ⊗≫ (μ[A] ▷ M ≫ l) ▷ S ⊗≫ w.inv := by monoidal
    _ = (A ⊗ A) ◁ w.hom ⊗≫ A ◁ l ▷ S ⊗≫ A ◁ (𝟙 (M ⊗ S)) ⊗≫ l ▷ S ⊗≫ w.inv := by
      rw [mul_l]; monoidal
    _ = _ := by rw [← w.inv_hom_id]; monoidal

theorem coRight_conj [BraidedCategory C] (ov : Bool) (r : M ⊗ A ⟶ M) :
    coRight (w.hom ▷ A ≫ actFirstRight ov r S ≫ w.inv) = w.hom ≫ coRight r ▷ S ≫ (α_ _ _ _).hom ≫
      M ◁ (crossLeftwards ov A S).inv ≫ (α_ _ _ _).inv ≫ w.inv ▷ A := by
  have h := coRight_natural (r := w.hom ▷ A ≫ actFirstRight ov r S ≫ w.inv)
    (r' := actFirstRight ov r S) (f := w.hom) (by simp)
  rw [← cancel_mono (w.hom ▷ A), ← h, coRight_actFirstRight]
  simp [← comp_whiskerRight]

variable [RightRigidCategory C] (l : A ⊗ M ⟶ M)

theorem startLeft_conj : startLeft (A ◁ w.hom ≫ actFirstLeft l S ≫ w.inv) =
    (Aᘁ : C) ◁ w.hom ≫ (α_ _ _ _).inv ≫ startLeft l ▷ S ≫ w.inv := by
  have h := coLeft_natural (l := A ◁ w.hom ≫ actFirstLeft l S ≫ w.inv) (l' := actFirstLeft l S)
    (f := w.hom) (by simp)
  rw [coLeft_actFirstLeft] at h
  rw [← cancel_mono w.hom]
  simp only [startLeft]
  calc
    _ = (Aᘁ : C) ◁ coLeft (A ◁ w.hom ≫ actFirstLeft l S ≫ w.inv) ⊗≫
        (ε_ A (Aᘁ : C) ▷ N ≫ 𝟙_ C ◁ w.hom) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ (coLeft (A ◁ w.hom ≫ actFirstLeft l S ≫ w.inv) ≫ A ◁ w.hom) ⊗≫
        ε_ A (Aᘁ : C) ▷ (M ⊗ S) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = (Aᘁ : C) ◁ w.hom ⊗≫ (Aᘁ : C) ◁ coLeft l ▷ S ⊗≫ ε_ A (Aᘁ : C) ▷ (M ⊗ S) ⊗≫ 𝟙 (M ⊗ S) := by
      rw [← h]; monoidal
    _ = _ := by rw [← w.inv_hom_id]; monoidal

omit [FrobeniusObj A] in
theorem stopLeft_conj [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) :
    stopLeft θ (A ◁ w.hom ≫ actFirstLeft l S ≫ w.inv) =
      w.hom ≫ stopLeft θ l ▷ S ≫ (α_ _ _ _).hom ≫ (Aᘁ : C) ◁ w.inv := by
  simp only [stopLeft, actFirstLeft]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ w.hom ≫ coevaluationTwisted θ A ▷ (M ⊗ S)) ⊗≫
        (Aᘁ : C) ◁ (l ▷ S ≫ w.inv) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end Add

variable [BraidedCategory C] [RightRigidCategory C] {r : RibbonStructure C} [FrobeniusObj A]

/-- The row `L` of ribbons shows the line `M`, whose object is that of the row by `u`: strands begin
and end on them alike. -/
structure RibbonLine.Shows (L : RibbonLine A) (M : ActedLine A)
    (u : r.tangleCalculus.obj L.row ≅ M.X) : Prop where
  one_left : η[A] ▷ M.X ≫ M.left = (λ_ M.X).hom
  mul_left : μ[A] ▷ M.X ≫ M.left = (α_ A A M.X).hom ≫ A ◁ M.left ≫ M.left
  startLeft : IsImage r.tangleCalculus (imageTensor (imageDual (ribbonValue r A)) u) u L.startLeft
    (DefectTQFT.startLeft M.left)
  stopLeft : IsImage r.tangleCalculus u (imageTensor (imageDual (ribbonValue r A)) u) L.stopLeft
    (DefectTQFT.stopLeft r.twist M.left)
  startRight (front : Bool) : IsImage r.tangleCalculus u (imageTensor u (ribbonValue r A))
    (L.startRight front) (coRight (M.right front))
  stopRight (front : Bool) : IsImage r.tangleCalculus (imageTensor u (ribbonValue r A)) u
    (L.stopRight front) (M.right front)

variable (r) in
/-- A line with coupons for the actions of `A` shows itself. -/
theorem ActedLine.IsMultimodule.shows_ribbonLine {M : ActedLine A} (h : M.IsMultimodule) :
    M.ribbonLine.Shows M (ribbonValue r M.X) where
  one_left := h.one_left
  mul_left := h.mul_left
  startLeft := (isImage_coupon_above _).whiskerLeft.comp (isImage_associator.symm.comp
    (isImage_evaluation.whiskerRight.comp isImage_leftUnitor))
  stopLeft := isImage_leftUnitor.symm.comp
    ((isImage_coevaluationTwisted r.preservesTwist_tangleCalculus).whiskerRight.comp
      (isImage_associator.comp (isImage_coupon_below _).whiskerLeft))
  startRight _ := isImage_coupon_above _
  stopRight _ := isImage_coupon_below _

variable (γ : A ⟶ A) {m n : ℕ}

namespace RibbonLine.Shows

variable {L : RibbonLine A} {M : ActedLine A} {u : r.tangleCalculus.obj L.row ≅ M.X}
  (h : L.Shows M u)
include h

/-- Lines with further strands. -/
theorem add (n : ℕ) : (L.add n).Shows (M.add n) (imageWithRight (ribbonValue r A) u n) := by
  have hw := isImage_withRightIso (F := r.tangleCalculus) (ribbonValue r A) u n
  let w := withRightIso A M.X n
  refine ⟨one_actFirstLeft_conj w h.one_left, mul_actFirstLeft_conj w h.mul_left, ?_, ?_,
    fun front => ?_, fun front => hw.whiskerRight.comp
      ((isImage_actFirstRight _ u (h.stopRight front) front).comp hw.symm)⟩
  · refine Eq.trans ?_ (congrArg (_ ≫ ·) (startLeft_conj w M.left).symm)
    exact hw.whiskerLeft.comp (isImage_associator.symm.comp
      (h.startLeft.whiskerRight.comp hw.symm))
  · refine Eq.trans ?_ (congrArg (_ ≫ ·) (stopLeft_conj w M.left r.twist).symm)
    exact hw.comp (h.stopLeft.whiskerRight.comp (isImage_associator.comp hw.symm.whiskerLeft))
  · refine Eq.trans ?_ (congrArg (_ ≫ ·) (coRight_conj w front (M.right front)).symm)
    exact hw.comp ((h.startRight front).whiskerRight.comp (isImage_associator.comp
      ((isImage_crossLeftwards front).symm.whiskerLeft.comp
        (isImage_associator.symm.comp hw.symm.whiskerRight))))

theorem inRight (front : Bool) (P : SkeletonPart m n) :
    IsImage r.tangleCalculus (imageWithRight (ribbonValue r A) u m)
      (imageTensor u (imageStrands (ribbonValue r A) n)) (L.inRight γ front P)
      (P.inRight γ (M.right front)) :=
  (isImage_withRightIso _ u m).comp
    (P.isImage_graphRight γ (h.startRight front) (h.stopRight front))

theorem outRight (front : Bool) (P : SkeletonPart m n) :
    IsImage r.tangleCalculus (imageTensor u (imageStrands (ribbonValue r A) m))
      (imageWithRight (ribbonValue r A) u n) (L.outRight γ front P)
      (P.outRight γ (M.right front)) :=
  (P.isImage_graphRight γ (h.startRight front) (h.stopRight front)).comp
    (isImage_withRightIso _ u n).symm

variable (hs : IsSymmetricAlgebra A r.twist ε[A])
include hs

theorem inLeft (P : SkeletonPart m n) :
    IsImage r.tangleCalculus (imageTensor (imageDual (imageStrands (ribbonValue r A) n)) u)
      (imageWithLeft (ribbonValue r A) u m) (L.inLeft γ P) (P.inLeft r.twist γ M.left) :=
  (P.isImage_graphLeft γ hs h.one_left h.mul_left h.startLeft h.stopLeft).comp
    (isImage_withLeftIso _ u m).symm

theorem outLeft (P : SkeletonPart m n) :
    IsImage r.tangleCalculus (imageWithLeft (ribbonValue r A) u n)
      (imageTensor (imageDual (imageStrands (ribbonValue r A) m)) u) (L.outLeft γ P)
      (P.outLeft r.twist γ M.left) :=
  (isImage_withLeftIso _ u n).comp
    (P.isImage_graphLeft γ hs h.one_left h.mul_left h.startLeft h.stopLeft)

end RibbonLine.Shows

/-- The image of a line with strands on both sides. -/
def imageColour {L : RibbonLine A} {M : ActedLine A} (u : r.tangleCalculus.obj L.row ≅ M.X)
    (x : Fin 3 → ℕ) : r.tangleCalculus.obj (L.rowWith x) ≅ M.colour x :=
  imageWithLeft (ribbonValue r A) (imageWithRight (ribbonValue r A)
    (imageWithRight (ribbonValue r A) u (x 2)) (x 0)) (x 1)

section Corners

variable {x : Fin 4 → Fin 3 → ℕ} (β : Fin 4 → Fin 4 → (A ⟶ A)) {L : Fin 4 → RibbonLine A}
  {M : Fin 4 → ActedLine A} {u : ∀ i, r.tangleCalculus.obj (L i).row ≅ (M i).X}
  (h : ∀ i, (L i).Shows (M i) (u i)) (hs : IsSymmetricAlgebra A r.twist ε[A])
include h hs

/-- The image of the ribbon graph near a positive point. -/
theorem SkeletonCorners.isImage_graphPositive (c : SkeletonCorners true x)
    {f : (L 2).row ⊗ (L 0).row ⟶ (L 1).row ⊗ (L 3).row}
    {g : (M 2).X ⊗ (M 0).X ⟶ (M 1).X ⊗ (M 3).X}
    (hf : IsImage r.tangleCalculus (imageTensor (u 2) (u 0)) (imageTensor (u 1) (u 3)) f g) :
    IsImage r.tangleCalculus (imageTensor (imageColour (u 2) (x 2)) (imageColour (u 0) (x 0)))
      (imageTensor (imageColour (u 1) (x 1)) (imageColour (u 3) (x 3))) (c.graphPositive β L f)
      (c.drawPositive r.twist β M g) := by
  have h' i := (h i).add (x i 2)
  have h'' i := (h' i).add (x i 0)
  have f01 := ((h 2).inRight (β 0 1) false c.at01.first).whiskerRight.comp
    ((isImage_passUp (w := imageStrands (ribbonValue r A) c.at01.passing) hf false).comp
      ((h 3).outRight (β 0 1) false c.at01.second).whiskerLeft)
  have f12 := ((h 0).inRight (β 1 2) false c.at12.first).whiskerLeft.comp
    ((isImage_passRight (w := imageStrands (ribbonValue r A) c.at12.passing) f01).comp
      ((h' 3).outRight (β 1 2) true c.at12.second).whiskerLeft)
  have f02 := (isImage_passAbove (isImage_coevaluation
    (u := imageStrands (ribbonValue r A) c.at02.passing)) f12).comp
      (((h 1).outRight (β 0 2) false c.at02.second).tensor ((h'' 3).inLeft (β 0 2) hs c.at02.first))
  have f23 := ((h' 0).inRight (β 2 3) true c.at23.first).whiskerLeft.comp
    ((isImage_passDown (w := imageStrands (ribbonValue r A) c.at23.passing) f02 true).comp
      ((h' 1).outRight (β 2 3) true c.at23.second).whiskerRight)
  have f13 := (((h' 2).inRight (β 1 3) true c.at13.first).tensor
    ((h'' 0).outLeft (β 1 3) hs c.at13.second)).comp (isImage_passBelow (isImage_evaluationTwisted
      (u := imageStrands (ribbonValue r A) c.at13.passing) r.preservesTwist_tangleCalculus) f23)
  exact ((h'' 2).outLeft (β 0 3) hs c.at03.second).whiskerRight.comp
    ((isImage_passLeft (w := imageDual (imageStrands (ribbonValue r A) c.at03.passing)) f13).comp
      ((h'' 1).inLeft (β 0 3) hs c.at03.first).whiskerRight)

/-- The image of the ribbon graph near a negative point. -/
theorem SkeletonCorners.isImage_graphNegative (c : SkeletonCorners false x)
    {f : (L 1).row ⊗ (L 3).row ⟶ (L 2).row ⊗ (L 0).row}
    {g : (M 1).X ⊗ (M 3).X ⟶ (M 2).X ⊗ (M 0).X}
    (hf : IsImage r.tangleCalculus (imageTensor (u 1) (u 3)) (imageTensor (u 2) (u 0)) f g) :
    IsImage r.tangleCalculus (imageTensor (imageColour (u 1) (x 1)) (imageColour (u 3) (x 3)))
      (imageTensor (imageColour (u 2) (x 2)) (imageColour (u 0) (x 0))) (c.graphNegative β L f)
      (c.drawNegative r.twist β M g) := by
  have h' i := (h i).add (x i 2)
  have h'' i := (h' i).add (x i 0)
  have f01 := ((h 3).inRight (β 0 1) false c.at01.first).whiskerLeft.comp
    ((isImage_passDown (w := imageStrands (ribbonValue r A) c.at01.passing) hf false).comp
      ((h 2).outRight (β 0 1) false c.at01.second).whiskerRight)
  have f12 := ((h' 3).inRight (β 1 2) true c.at12.first).whiskerLeft.comp
    ((isImage_passRight (w := imageStrands (ribbonValue r A) c.at12.passing) f01).comp
      ((h 0).outRight (β 1 2) false c.at12.second).whiskerLeft)
  have f02 := (((h 1).inRight (β 0 2) false c.at02.first).tensor
    ((h'' 3).outLeft (β 0 2) hs c.at02.second)).comp (isImage_passBelow (isImage_evaluationTwisted
      (u := imageStrands (ribbonValue r A) c.at02.passing) r.preservesTwist_tangleCalculus) f12)
  have f23 := ((h' 1).inRight (β 2 3) true c.at23.first).whiskerRight.comp
    ((isImage_passUp (w := imageStrands (ribbonValue r A) c.at23.passing) f02 true).comp
      ((h' 0).outRight (β 2 3) true c.at23.second).whiskerLeft)
  have f13 := (isImage_passAbove (isImage_coevaluation
    (u := imageStrands (ribbonValue r A) c.at13.passing)) f23).comp
      (((h' 2).outRight (β 1 3) true c.at13.second).tensor ((h'' 0).inLeft (β 1 3) hs c.at13.first))
  exact ((h'' 1).outLeft (β 0 3) hs c.at03.second).whiskerRight.comp
    ((isImage_passLeft (w := imageDual (imageStrands (ribbonValue r A) c.at03.passing)) f13).comp
      ((h'' 2).inLeft (β 0 3) hs c.at03.first).whiskerRight)

end Corners

variable (r) in
/-- The object of the row of a line with strands is the colour of this line. -/
def rowIso (L : ActedLine A) (x : Fin 3 → ℕ) :
    RibbonDiagramB.obj (L.ribbonLine.rowWith x) ≅ L.colour x :=
  imageColour (ribbonValue r L.X) x

variable (r) in
/-- It is the colour itself for a line without strands. -/
theorem rowIso_zero (L : ActedLine A) : rowIso r L (fun _ => 0) = Iso.refl _ :=
  rfl

variable (r) in
/-- **The value of the ribbon graph near a point** is the coupon drawn for this point. -/
theorem SkeletonCorners.eval_comp_rowMap {positive : Bool} {x : Fin 4 → Fin 3 → ℕ}
    (β : Fin 4 → Fin 4 → (A ⟶ A)) {L : Fin 4 → ActedLine A} (hL : ∀ i, (L i).IsMultimodule)
    (hs : IsSymmetricAlgebra A r.twist ε[A])
    (c : SkeletonCorners positive x)
    (f : lineProduct (fun i => (L i).X) (!positive) ⟶ lineProduct (fun i => (L i).X) positive)
    (E : RibbonDiagramB C (rowProduct (fun i => (L i).ribbonLine.rowWith (x i)) (!positive))
      (rowProduct (fun i => (L i).ribbonLine.rowWith (x i)) positive))
    (hE : GraphCat.homMk E = c.graph β (fun i => (L i).ribbonLine) (pointGraph _ f)) :
    E.eval r.twist ≫ rowMap (R' := fun i => .of ((L i).colour (x i), true))
        (fun i => (rowIso r (L i) (x i)).hom) positive =
      rowMap (R' := fun i => .of ((L i).colour (x i), true))
        (fun i => (rowIso r (L i) (x i)).hom) (!positive) ≫
          (pointCoupon _ (c.draw r.twist β L f)).eval r.twist := by
  have h i := (hL i).shows_ribbonLine r
  cases positive
  · have h1 := c.isImage_graphNegative β h hs (isImage_coupon_between f)
    unfold IsImage at h1
    rw [imageTensor_hom_eq, imageTensor_hom_eq] at h1
    exact (congrArg (fun e => r.tangleCalculus.map e ≫ _) hE).trans h1
  · have h1 := c.isImage_graphPositive β h hs (isImage_coupon_between f)
    unfold IsImage at h1
    rw [imageTensor_hom_eq, imageTensor_hom_eq] at h1
    exact (congrArg (fun e => r.tangleCalculus.map e ≫ _) hE).trans h1

end DefectTQFT

end
