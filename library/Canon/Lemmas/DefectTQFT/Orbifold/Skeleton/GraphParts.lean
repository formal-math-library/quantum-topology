/-
The values of parts of skeleta as ribbon graphs.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Graph
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.LeftParts
import Canon.Lemmas.TensorCat.BraidedImages
import Canon.Published2.TangleCalculus

/-!
# The values of parts of skeleta as ribbon graphs

A part of a skeleton on the right or on the left of a line is drawn as a ribbon graph by
`SkeletonPart.graphRight` and `SkeletonPart.graphLeft`.  In a ribbon category these graphs have the
values `SkeletonPart.draw` and `SkeletonPart.onLeft`.

## Main definitions

* `DefectTQFT.imageStrands`, `DefectTQFT.imageWithRight`, `DefectTQFT.imageWithLeft`: the images of
  rows of strands under a monoidal functor.

## Main results

* `DefectTQFT.SkeletonPart.isImage_graphRight`, `DefectTQFT.SkeletonPart.isImage_graphLeft`.
-/

universe v₁ v₂ u₁ u₂ v u

open CategoryTheory MonoidalCategory BraidedCategory TensorCat ComonObj MonObj RibbonDiagramB
open Published2.GraphRibbon

noncomputable section

namespace DefectTQFT

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

section Rows

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] [MonoidalCategory 𝒟] [BraidedCategory 𝒟]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [BraidedCategory C]
  {F : 𝒟 ⥤ C} [F.Braided] {a X X₁ X₂ Y₁ Y₂ Z : 𝒟} {A M M₁ M₂ N₁ N₂ P : C}
  (p : F.obj a ≅ A) (u : F.obj X ≅ M) {u₁ : F.obj X₁ ≅ M₁} {u₂ : F.obj X₂ ≅ M₂}
  {v₁ : F.obj Y₁ ≅ N₁} {v₂ : F.obj Y₂ ≅ N₂} {w : F.obj Z ≅ P}

/-- The image of a row of strands. -/
def imageStrands : ∀ n, F.obj (strandRow a n) ≅ strandRow A n
  | 0 => (εIso F).symm
  | n + 1 => imageTensor p (imageStrands n)

/-- The image of a line with strands on its right. -/
def imageWithRight : ∀ n, F.obj (withRight a X n) ≅ withRight A M n
  | 0 => u
  | n + 1 => imageTensor u (imageStrands p (n + 1))

theorem isImage_withRightIso (n : ℕ) : IsImage F (imageWithRight p u n)
    (imageTensor u (imageStrands p n)) (withRightIso a X n).hom (withRightIso A M n).hom := by
  cases n
  · exact isImage_rightUnitor.symm
  · exact isImage_id

section Pass

variable {f : X₁ ⊗ X₂ ⟶ Y₁ ⊗ Y₂} {g : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂}
  (h : IsImage F (imageTensor u₁ u₂) (imageTensor v₁ v₂) f g)

include h

theorem isImage_passLeft : IsImage F (imageTensor (imageTensor w u₁) u₂)
    (imageTensor (imageTensor w v₁) v₂) (passLeft Z f) (passLeft P g) :=
  isImage_associator.comp (h.whiskerLeft.comp isImage_associator.symm)

theorem isImage_passRight : IsImage F (imageTensor u₁ (imageTensor u₂ w))
    (imageTensor v₁ (imageTensor v₂ w)) (passRight Z f) (passRight P g) :=
  isImage_associator.symm.comp (h.whiskerRight.comp isImage_associator)

theorem isImage_passUp (ov : Bool) : IsImage F (imageTensor (imageTensor u₁ w) u₂)
    (imageTensor v₁ (imageTensor v₂ w)) (passUp ov Z f) (passUp ov P g) :=
  isImage_associator.comp ((isImage_crossLeftwards ov).symm.whiskerLeft.comp (isImage_passRight h))

theorem isImage_passDown (ov : Bool) : IsImage F (imageTensor u₁ (imageTensor u₂ w))
    (imageTensor (imageTensor v₁ w) v₂) (passDown ov Z f) (passDown ov P g) :=
  (isImage_passRight h).comp ((isImage_crossLeftwards ov).whiskerLeft.comp isImage_associator.symm)

end Pass

omit [BraidedCategory C] in
theorem passBelow_eq {w v : C} (e : w ⊗ v ⟶ 𝟙_ C) (g : M₁ ⊗ M₂ ⟶ P) : passBelow e g =
    (α_ M₁ w (v ⊗ M₂)).hom ≫ M₁ ◁ ((α_ w v M₂).inv ≫ e ▷ M₂ ≫ (λ_ M₂).hom) ≫ g := by
  simp only [passBelow]
  monoidal

omit [BraidedCategory C] in
theorem passAbove_eq {w v : C} (c : 𝟙_ C ⟶ w ⊗ v) (g : P ⟶ N₁ ⊗ N₂) : passAbove c g =
    g ≫ N₁ ◁ ((λ_ N₂).inv ≫ c ▷ N₂ ≫ (α_ w v N₂).hom) ≫ (α_ N₁ w (v ⊗ N₂)).inv := by
  simp only [passAbove]
  monoidal

section Between

variable {W V : 𝒟} {w v : C} {s : F.obj W ≅ w} {t : F.obj V ≅ v} {Q : 𝒟} {q : F.obj Q ≅ P}

theorem isImage_passBelow {e : W ⊗ V ⟶ 𝟙_ 𝒟} {e' : w ⊗ v ⟶ 𝟙_ C}
    (he : IsImage F (imageTensor s t) (εIso F).symm e e') {f : X₁ ⊗ X₂ ⟶ Q} {g : M₁ ⊗ M₂ ⟶ P}
    (h : IsImage F (imageTensor u₁ u₂) q f g) :
    IsImage F (imageTensor (imageTensor u₁ s) (imageTensor t u₂)) q (passBelow e f)
      (passBelow e' g) := by
  rw [passBelow_eq, passBelow_eq]
  exact isImage_associator.comp ((isImage_associator.symm.comp
    (he.whiskerRight.comp isImage_leftUnitor)).whiskerLeft.comp h)

theorem isImage_passAbove {c : 𝟙_ 𝒟 ⟶ W ⊗ V} {c' : 𝟙_ C ⟶ w ⊗ v}
    (hc : IsImage F (εIso F).symm (imageTensor s t) c c') {f : Q ⟶ Y₁ ⊗ Y₂} {g : P ⟶ N₁ ⊗ N₂}
    (h : IsImage F q (imageTensor v₁ v₂) f g) :
    IsImage F q (imageTensor (imageTensor v₁ s) (imageTensor t v₂)) (passAbove c f)
      (passAbove c' g) := by
  rw [passAbove_eq, passAbove_eq]
  exact h.comp ((isImage_leftUnitor.symm.comp
    (hc.whiskerRight.comp isImage_associator)).whiskerLeft.comp isImage_associator.symm)

end Between

theorem isImage_actFirstRight {f : X ⊗ a ⟶ X} {r : M ⊗ A ⟶ M}
    (h : IsImage F (imageTensor u p) u f r) (ov : Bool) :
    IsImage F (imageTensor (imageTensor u w) p) (imageTensor u w) (actFirstRight ov f Z)
      (actFirstRight ov r P) :=
  isImage_associator.comp ((isImage_crossLeftwards ov).whiskerLeft.comp
    (isImage_associator.symm.comp h.whiskerRight))

section Rigid

variable [RightRigidCategory 𝒟] [RightRigidCategory C]

/-- The image of a line with strands on its left. -/
def imageWithLeft : ∀ n, F.obj (withLeft a X n) ≅ withLeft A M n
  | 0 => u
  | n + 1 => imageTensor (imageDual (imageStrands p (n + 1))) u

theorem isImage_withLeftIso (n : ℕ) : IsImage F (imageWithLeft p u n)
    (imageTensor (imageDual (imageStrands p n)) u) (withLeftIso a X n).hom
      (withLeftIso A M n).hom := by
  cases n
  · refine IsImage.symm (f := (withLeftIso a X 0).symm) (g := (withLeftIso A M 0).symm) ?_
    change IsImage F _ _ (withLeftIso a X 0).inv (withLeftIso A M 0).inv
    rw [withLeftIso_zero_inv, withLeftIso_zero_inv]
    exact (isImage_rightUnitor.symm.comp isImage_evaluation).whiskerRight.comp isImage_leftUnitor
  · exact isImage_id

end Rigid

end Rows

section Graphs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {r : RibbonStructure C} {A M N : C} {X Y : GraphCat C}

variable (r) in
/-- The value of a single ribbon is its colour. -/
def ribbonValue (V : C) : r.tangleCalculus.obj (ribbon V) ≅ V := Iso.refl V

theorem isImage_coupon {V W : C} (f : V ⟶ W) :
    IsImage r.tangleCalculus (ribbonValue r V) (ribbonValue r W)
      (couponGraph (ribbon V) (ribbon W) f) f :=
  (Category.comp_id _).trans (Category.id_comp _).symm

theorem imageTensor_hom_eq (u : r.tangleCalculus.obj X ≅ M) (v : r.tangleCalculus.obj Y ≅ N) :
    (imageTensor u v).hom = u.hom ⊗ₘ v.hom :=
  Category.id_comp _

theorem imageTensor_ribbonValue (V W : C) :
    (imageTensor (ribbonValue r V) (ribbonValue r W)).hom = 𝟙 (V ⊗ W) :=
  (imageTensor_hom_eq _ _).trans (id_tensorHom_id V W)

theorem isImage_coupon_below {V V' W : C} (f : V ⊗ V' ⟶ W) :
    IsImage r.tangleCalculus (imageTensor (ribbonValue r V) (ribbonValue r V')) (ribbonValue r W)
      (couponGraph (ribbon V ⊗ ribbon V') (ribbon W) f) f := by
  unfold IsImage
  rw [imageTensor_ribbonValue]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem isImage_coupon_above {V W W' : C} (f : V ⟶ W ⊗ W') :
    IsImage r.tangleCalculus (ribbonValue r V) (imageTensor (ribbonValue r W) (ribbonValue r W'))
      (couponGraph (ribbon V) (ribbon W ⊗ ribbon W') f) f := by
  unfold IsImage
  rw [imageTensor_ribbonValue]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem isImage_coupon_form {V V' : C} (f : V ⊗ V' ⟶ 𝟙_ C) :
    IsImage r.tangleCalculus (imageTensor (ribbonValue r V) (ribbonValue r V'))
      (εIso r.tangleCalculus).symm (couponGraph (ribbon V ⊗ ribbon V') (𝟙_ _) f) f := by
  unfold IsImage
  rw [imageTensor_ribbonValue]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem isImage_coupon_between {V V' W W' : C} (f : V ⊗ V' ⟶ W ⊗ W') :
    IsImage r.tangleCalculus (imageTensor (ribbonValue r V) (ribbonValue r V'))
      (imageTensor (ribbonValue r W) (ribbonValue r W'))
      (couponGraph (ribbon V ⊗ ribbon V') (ribbon W ⊗ ribbon W') f) f := by
  unfold IsImage
  rw [imageTensor_ribbonValue, imageTensor_ribbonValue]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

omit [BraidedCategory C] in
/-- The caps of two rows side by side are nested. -/
theorem evaluation_graph_tensor (X Y : GraphCat C) :
    ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ : GraphCat C) = (α_ (Yᘁ : GraphCat C) (Xᘁ : GraphCat C) (X ⊗ Y)).hom ≫
      (Yᘁ : GraphCat C) ◁ ((α_ (Xᘁ : GraphCat C) X Y).inv ≫ ε_ X (Xᘁ : GraphCat C) ▷ Y ≫
        (λ_ Y).hom) ≫ ε_ Y (Yᘁ : GraphCat C) :=
  Category.assoc (α_ (Yᘁ : GraphCat C) (Xᘁ : GraphCat C) (X ⊗ Y)).hom
    ((Yᘁ : GraphCat C) ◁ ((α_ (Xᘁ : GraphCat C) X Y).inv ≫ ε_ X (Xᘁ : GraphCat C) ▷ Y ≫
      (λ_ Y).hom)) (ε_ Y (Yᘁ : GraphCat C))

/-- In the category of ribbon graphs the dual of a product is the product of the duals. -/
theorem isImage_rightDualTensor {u : r.tangleCalculus.obj X ≅ M} {v : r.tangleCalculus.obj Y ≅ N} :
    IsImage r.tangleCalculus (imageTensor (imageDual v) (imageDual u))
      (imageDual (imageTensor u v)) (𝟙 ((Yᘁ : GraphCat C) ⊗ (Xᘁ : GraphCat C)))
        (rightDualTensorIso M N).inv := by
  let F := r.tangleCalculus
  let f : (Yᘁ : GraphCat C) ⊗ (Xᘁ : GraphCat C) ⟶ ((X ⊗ Y)ᘁ : GraphCat C) := 𝟙 _
  let k := (imageTensor (imageDual v) (imageDual u)).inv ≫ F.map f ≫
    (imageDual (imageTensor u v)).hom
  have hk : IsImage F (imageTensor (imageDual v) (imageDual u)) (imageDual (imageTensor u v)) f
      k := by simp [IsImage, k]
  have h1 := (hk.whiskerRight (w := imageTensor u v)).comp isImage_evaluation
  have hf : f ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ : GraphCat C) =
      (α_ (Yᘁ : GraphCat C) (Xᘁ : GraphCat C) (X ⊗ Y)).hom ≫
      (Yᘁ : GraphCat C) ◁ ((α_ (Xᘁ : GraphCat C) X Y).inv ≫ ε_ X (Xᘁ : GraphCat C) ▷ Y ≫
        (λ_ Y).hom) ≫ ε_ Y (Yᘁ : GraphCat C) := by
    refine Eq.trans ?_ (evaluation_graph_tensor X Y)
    exact (congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)
  rw [hf] at h1
  have h2 : IsImage F (imageTensor (imageTensor (imageDual v) (imageDual u)) (imageTensor u v))
      (εIso F).symm ((α_ (Yᘁ : GraphCat C) (Xᘁ : GraphCat C) (X ⊗ Y)).hom ≫
      (Yᘁ : GraphCat C) ◁ ((α_ (Xᘁ : GraphCat C) X Y).inv ≫ ε_ X (Xᘁ : GraphCat C) ▷ Y ≫
        (λ_ Y).hom) ≫ ε_ Y (Yᘁ : GraphCat C)) ((α_ (Nᘁ : C) (Mᘁ : C) (M ⊗ N)).hom ≫
      (Nᘁ : C) ◁ ((α_ (Mᘁ : C) M N).inv ≫ ε_ M (Mᘁ : C) ▷ N ≫ (λ_ N).hom) ≫ ε_ N (Nᘁ : C)) :=
    isImage_associator.comp ((isImage_associator.symm.comp
      (isImage_evaluation.whiskerRight.comp isImage_leftUnitor)).whiskerLeft.comp
      isImage_evaluation)
  have h3 := h1.unique h2
  have h4 : (rightDualTensorIso M N).inv ▷ (M ⊗ N) ≫ ε_ (M ⊗ N) ((M ⊗ N)ᘁ : C) =
      (α_ (Nᘁ : C) (Mᘁ : C) (M ⊗ N)).hom ≫
      (Nᘁ : C) ◁ ((α_ (Mᘁ : C) M N).inv ≫ ε_ M (Mᘁ : C) ▷ N ≫ (λ_ N).hom) ≫ ε_ N (Nᘁ : C) := by
    rw [FurtherTheory.Orbifold.rightDualTensorIso_inv_evaluation, ExactPairing.tensor_evaluation]
    monoidal
  rw [← h4] at h3
  rwa [whiskerRight_comp_evaluation_injective h3] at hk

theorem isImage_rightDualTensor_symm {u : r.tangleCalculus.obj X ≅ M}
    {v : r.tangleCalculus.obj Y ≅ N} :
    IsImage r.tangleCalculus (imageDual (imageTensor u v)) (imageTensor (imageDual v) (imageDual u))
      (𝟙 ((X ⊗ Y)ᘁ : GraphCat C)) (rightDualTensorIso M N).hom :=
  IsImage.symm (f := Iso.refl ((Yᘁ : GraphCat C) ⊗ (Xᘁ : GraphCat C)))
    (g := (rightDualTensorIso M N).symm) isImage_rightDualTensor

variable [FrobeniusObj A] (γ : A ⟶ A)

/-- The image of a part of a skeleton on the right of a line. -/
theorem SkeletonPart.isImage_graphRight {m n : ℕ} (P : SkeletonPart m n)
    {u : r.tangleCalculus.obj X ≅ M} {b : X ⟶ X ⊗ ribbon A} {e : X ⊗ ribbon A ⟶ X} {l : M ⊗ A ⟶ M}
    (hb : IsImage r.tangleCalculus u (imageTensor u (ribbonValue r A)) b (coRight l))
    (he : IsImage r.tangleCalculus (imageTensor u (ribbonValue r A)) u e l) :
    IsImage r.tangleCalculus (imageTensor u (imageStrands (ribbonValue r A) m))
      (imageTensor u (imageStrands (ribbonValue r A) n)) (P.graphRight γ b e) (P.draw γ l) := by
  induction P generalizing X M with
  | strands n => exact isImage_id
  | start n => exact hb.whiskerRight.comp isImage_associator
  | stop n => exact isImage_associator.symm.comp he.whiskerRight
  | turn n =>
    exact (isImage_associator.symm.comp
      ((isImage_coupon_form _).whiskerRight.comp isImage_leftUnitor)).whiskerLeft
  | point n => exact (isImage_coupon γ).whiskerRight.whiskerLeft
  | beside P ih =>
    refine (ih ?_ (isImage_coupon_below _)).whiskerLeft
    rw [coRight_mul_eq_comul]
    exact isImage_coupon_above _
  | comp P Q ihP ihQ => exact (ihP hb he).comp (ihQ hb he)

/-- The image of a part of a skeleton on the left of a line. -/
theorem SkeletonPart.isImage_graphLeft {l : A ⊗ M ⟶ M} (hs : IsSymmetricAlgebra A r.twist ε[A])
    (one_l : η[A] ▷ M ≫ l = (λ_ M).hom) (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l)
    {m n : ℕ} (P : SkeletonPart m n) {u : r.tangleCalculus.obj X ≅ M}
    {b : ((ribbon A)ᘁ : GraphCat C) ⊗ X ⟶ X} {e : X ⟶ ((ribbon A)ᘁ : GraphCat C) ⊗ X}
    (hb : IsImage r.tangleCalculus (imageTensor (imageDual (ribbonValue r A)) u) u b (startLeft l))
    (he : IsImage r.tangleCalculus u (imageTensor (imageDual (ribbonValue r A)) u) e
      (stopLeft r.twist l)) :
    IsImage r.tangleCalculus (imageTensor (imageDual (imageStrands (ribbonValue r A) n)) u)
      (imageTensor (imageDual (imageStrands (ribbonValue r A) m)) u) (P.graphLeft γ b e)
      (P.onLeft γ r.twist l) := by
  have hθ := r.isRibbon
  induction P with
  | strands n =>
    rw [SkeletonPart.onLeft_strands γ hθ one_l mul_l]
    exact isImage_id
  | start n =>
    rw [SkeletonPart.onLeft_start γ hθ hs one_l mul_l]
    have h := (isImage_rightDualTensor_symm (r := r) (u := ribbonValue r A)
      (v := imageStrands (ribbonValue r A) n)).whiskerRight (w := u) |>.comp
        (isImage_associator.comp hb.whiskerLeft)
    refine Eq.trans (congrArg (fun f => r.tangleCalculus.map f ≫ _) ?_) h
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_whiskerRight _ _).symm)
  | stop n =>
    rw [SkeletonPart.onLeft_stop γ hθ one_l mul_l]
    have h := he.whiskerLeft.comp (isImage_associator.symm.comp
      ((isImage_rightDualTensor (r := r) (u := ribbonValue r A)
        (v := imageStrands (ribbonValue r A) n)).whiskerRight (w := u)))
    refine Eq.trans (congrArg (fun f => r.tangleCalculus.map f ≫ _) ?_) h
    exact congrArg (_ ≫ ·) ((Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (id_whiskerRight _ _).symm))
  | turn n =>
    rw [SkeletonPart.onLeft_of_draw_eq γ hθ one_l mul_l rfl]
    exact (isImage_associator.symm.comp
      ((isImage_coupon_form _).whiskerRight.comp isImage_leftUnitor)).mate.whiskerRight
  | point n =>
    rw [SkeletonPart.onLeft_of_draw_eq γ hθ one_l mul_l rfl]
    exact (isImage_coupon γ).whiskerRight.mate.whiskerRight
  | beside P ih =>
    rw [SkeletonPart.onLeft_of_draw_eq γ hθ one_l mul_l rfl]
    refine (P.isImage_graphRight γ ?_ (isImage_coupon_below _)).mate.whiskerRight
    rw [coRight_mul_eq_comul]
    exact isImage_coupon_above _
  | comp P Q ihP ihQ =>
    rw [SkeletonPart.onLeft_comp γ hθ one_l mul_l]
    exact ihQ.comp ihP

end Graphs

end DefectTQFT

end
