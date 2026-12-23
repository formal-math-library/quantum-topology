/-
Skeleta near a point of a foam whose strands are parts of one strand.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Combs

/-!
# Skeleta near a point whose strands are parts of one strand

The strands that come to a point of a foam on one disc may all be parts of one strand that begins on
the line before.  Then they are parts of one strand that begins on the line after, and of the
skeleton only its points stay.

## Main definitions

* `DefectTQFT.growStrands`, `DefectTQFT.shrinkStrands`: strands that are parts of one strand, which
  begins on a line on its right, or ends on a line on its left.
* `DefectTQFT.SkeletonCorner.empty`: the skeleton without strands.

## Main results

* `DefectTQFT.SkeletonCorner.growStrands_up` and the same for the other five places: such strands
  pass a coupon.
* `DefectTQFT.SkeletonCorner.up_empty` and the same for the other five places: the skeleton without
  strands does not change the coupon.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M M₁ M₂ N₁ N₂ Z : C} [FrobeniusObj A]
  {γ : A ⟶ A} {m n : ℕ}

/-- Strands that are parts of one strand, which begins on a line on its right. -/
def growStrands (r : M ⊗ A ⟶ M) (n : ℕ) : M ⟶ withRight A M n :=
  growRight r (comb A n) ≫ (withRightIso A M n).inv

/-- Without strands nothing begins on a line. -/
theorem growStrands_zero {r : M ⊗ A ⟶ M} (one_r : M ◁ η[A] ≫ r = (ρ_ M).hom) :
    growStrands r 0 = 𝟙 M :=
  (congrArg (· ≫ (ρ_ M).hom) (growRight_comb_zero one_r)).trans (ρ_ M).inv_hom_id

section Left

variable [BraidedCategory C] [RightRigidCategory C]

/-- Strands that are parts of one strand, which ends on a line on its left. -/
def shrinkStrands (θ : 𝟭 C ≅ 𝟭 C) (l : A ⊗ M ⟶ M) (n : ℕ) : withLeft A M n ⟶ M :=
  (withLeftIso A M n).hom ≫ shrinkLeft θ l (comb A n)

/-- Without strands nothing ends on a line. -/
theorem shrinkStrands_zero {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {l : A ⊗ M ⟶ M}
    (one_l : η[A] ▷ M ≫ l = (λ_ M).hom) : shrinkStrands θ l 0 = 𝟙 M :=
  (congrArg ((withLeftIso A M 0).hom ≫ ·) (shrinkLeft_comb_zero hθ one_l)).trans
    (withLeftIso A M 0).hom_inv_id

end Left

namespace SkeletonCorner

/-- The skeleton without strands near a corner. -/
def empty : SkeletonCorner 0 0 :=
  ⟨0, .strands 0, .strands 0⟩

variable (K : SkeletonCorner m n) (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hγ : IsCentralEnd γ)
include hA hγ

/-- On the right of a line strands that are parts of one strand stay so, up to the points. -/
theorem growRight_draw {r : M ⊗ A ⟶ M} (one_r : M ◁ η[A] ≫ r = (ρ_ M).hom)
    (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r) :
    growRight r (comb A m) ≫ K.first.draw γ r ≫ K.second.draw γ r =
      actRightBy r (End.of γ ^ K.points : End A) ≫ growRight r (comb A n) :=
  (K.first.comp K.second).growRight_draw hA hγ one_r mul_r

section Right

variable {r : M₂ ⊗ A ⟶ M₂} {s : N₂ ⊗ A ⟶ N₂} (one_r : M₂ ◁ η[A] ≫ r = (ρ_ M₂).hom)
  (mul_r : M₂ ◁ μ[A] ≫ r = (α_ M₂ A A).inv ≫ r ▷ A ≫ r) (one_s : N₂ ◁ η[A] ≫ s = (ρ_ N₂).hom)
  (mul_s : N₂ ◁ μ[A] ≫ s = (α_ N₂ A A).inv ≫ s ▷ A ≫ s) {f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂}
  (hf : actSecondRight r M₁ ≫ f = f ▷ A ≫ actSecondRight s N₁)
include one_r mul_r one_s mul_s hf

/-- Strands that are parts of one strand pass a coupon on its right. -/
theorem growStrands_right : M₁ ◁ growStrands r m ≫ K.right γ r s f =
    M₁ ◁ actRightBy r (End.of γ ^ K.points : End A) ≫ f ≫ N₁ ◁ growStrands s n := by
  have h1 : passRight (strandRow A K.passing) f ≫ N₁ ◁ K.second.draw γ s =
      M₁ ◁ K.second.draw γ r ≫ passRight (strandRow A n) f := by
    rw [← K.second.stripRight_strip one_r mul_r, ← K.second.stripRight_strip one_s mul_s,
      strip_passRight hf]
  have h2 := growRight_passRight hf (comb A n)
  have h3 := congrArg (fun g => M₁ ◁ g) (K.growRight_draw hA hγ one_r mul_r)
  simp only [MonoidalCategory.whiskerLeft_comp] at h3
  simp only [growStrands, right, SkeletonPart.inRight, SkeletonPart.outRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc _ (withRightIso A M₂ m).inv, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, reassoc_of% h1, reassoc_of% h3,
    reassoc_of% h2]

/-- Without strands the coupon stays, on the right. -/
theorem right_empty : empty.right γ r s f = f := by
  have h := empty.growStrands_right hA hγ one_r mul_r one_s mul_s hf
  have h' : actRightBy r (End.of γ ^ empty.points : End A) = 𝟙 M₂ := actRightBy_id one_r
  rw [growStrands_zero one_r, growStrands_zero one_s, h'] at h
  simpa using h

end Right

variable [BraidedCategory C]

section Up

variable (ov : Bool) {r : M₁ ⊗ A ⟶ M₁} {s : N₂ ⊗ A ⟶ N₂} (one_r : M₁ ◁ η[A] ≫ r = (ρ_ M₁).hom)
  (mul_r : M₁ ◁ μ[A] ≫ r = (α_ M₁ A A).inv ≫ r ▷ A ≫ r) (one_s : N₂ ◁ η[A] ≫ s = (ρ_ N₂).hom)
  (mul_s : N₂ ◁ μ[A] ≫ s = (α_ N₂ A A).inv ≫ s ▷ A ≫ s) {f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂}
  (hf : actFirstRight ov r M₂ ≫ f = f ▷ A ≫ actSecondRight s N₁)
include one_r mul_r one_s mul_s hf

/-- Strands that are parts of one strand pass a coupon from the first line below to the second line
above. -/
theorem growStrands_up : growStrands r m ▷ M₂ ≫ K.up γ ov r s f =
    actRightBy r (End.of γ ^ K.points : End A) ▷ M₂ ≫ f ≫ N₁ ◁ growStrands s n := by
  have h1 : passUp ov (strandRow A K.passing) f ≫ N₁ ◁ K.second.draw γ s =
      K.second.draw γ r ▷ M₂ ≫ passUp ov (strandRow A n) f := by
    rw [← K.second.stripRight_strip one_r mul_r, ← K.second.stripRight_strip one_s mul_s,
      strip_passUp ov hf]
  have h2 := growRight_passUp ov hf (comb A n)
  have h3 := congrArg (fun g => g ▷ M₂) (K.growRight_draw hA hγ one_r mul_r)
  simp only [comp_whiskerRight] at h3
  simp only [growStrands, up, SkeletonPart.inRight, SkeletonPart.outRight, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← comp_whiskerRight_assoc (withRightIso A M₁ m).inv, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp, reassoc_of% h1, reassoc_of% h3, reassoc_of% h2]

/-- Without strands the coupon stays, from the first line below to the second line above. -/
theorem up_empty : empty.up γ ov r s f = f := by
  have h := empty.growStrands_up hA hγ ov one_r mul_r one_s mul_s hf
  have h' : actRightBy r (End.of γ ^ empty.points : End A) = 𝟙 M₁ := actRightBy_id one_r
  rw [growStrands_zero one_r, growStrands_zero one_s, h'] at h
  simpa using h

end Up

section Down

variable (ov : Bool) {r : M₂ ⊗ A ⟶ M₂} {s : N₁ ⊗ A ⟶ N₁} (one_r : M₂ ◁ η[A] ≫ r = (ρ_ M₂).hom)
  (mul_r : M₂ ◁ μ[A] ≫ r = (α_ M₂ A A).inv ≫ r ▷ A ≫ r) (one_s : N₁ ◁ η[A] ≫ s = (ρ_ N₁).hom)
  (mul_s : N₁ ◁ μ[A] ≫ s = (α_ N₁ A A).inv ≫ s ▷ A ≫ s) {f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂}
  (hf : actSecondRight r M₁ ≫ f = f ▷ A ≫ actFirstRight ov s N₂)
include one_r mul_r one_s mul_s hf

/-- Strands that are parts of one strand pass a coupon from the second line below to the first line
above. -/
theorem growStrands_down : M₁ ◁ growStrands r m ≫ K.down γ ov r s f =
    M₁ ◁ actRightBy r (End.of γ ^ K.points : End A) ≫ f ≫ growStrands s n ▷ N₂ := by
  have h1 : passDown ov (strandRow A K.passing) f ≫ K.second.draw γ s ▷ N₂ =
      M₁ ◁ K.second.draw γ r ≫ passDown ov (strandRow A n) f := by
    rw [← K.second.stripRight_strip one_r mul_r, ← K.second.stripRight_strip one_s mul_s,
      strip_passDown ov hf]
  have h2 := growRight_passDown ov hf (comb A n)
  have h3 := congrArg (fun g => M₁ ◁ g) (K.growRight_draw hA hγ one_r mul_r)
  simp only [MonoidalCategory.whiskerLeft_comp] at h3
  simp only [growStrands, down, SkeletonPart.inRight, SkeletonPart.outRight, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc _ (withRightIso A M₂ m).inv, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, reassoc_of% h1, reassoc_of% h3,
    reassoc_of% h2]

/-- Without strands the coupon stays, from the second line below to the first line above. -/
theorem down_empty : empty.down γ ov r s f = f := by
  have h := empty.growStrands_down hA hγ ov one_r mul_r one_s mul_s hf
  have h' : actRightBy r (End.of γ ^ empty.points : End A) = 𝟙 M₂ := actRightBy_id one_r
  rw [growStrands_zero one_r, growStrands_zero one_s, h'] at h
  simpa using h

end Down

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
include hθ

/-- On the left of a line strands that are parts of one strand stay so, up to the points. -/
theorem strips_shrinkLeft {l : A ⊗ M ⟶ M} (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) :
    stripLeft l (turnedStrip θ (K.second.strip γ)) ≫
        stripLeft l (turnedStrip θ (K.first.strip γ)) ≫ shrinkLeft θ l (comb A m) =
      shrinkLeft θ l (comb A n) ≫ actLeftBy l (End.of γ ^ K.points : End A) := by
  rw [K.first.stripLeft_strip hθ hA hγ mul_l, reassoc_of% K.second.stripLeft_strip hθ hA hγ mul_l,
    actLeftBy_comp mul_l _ (hγ.pow _).mul_right, points, pow_add]
  rfl

section Below

variable {r : M₁ ⊗ A ⟶ M₁} {l : A ⊗ M₂ ⟶ M₂} (one_r : M₁ ◁ η[A] ≫ r = (ρ_ M₁).hom)
  (mul_r : M₁ ◁ μ[A] ≫ r = (α_ M₁ A A).inv ≫ r ▷ A ≫ r) {f : M₁ ⊗ M₂ ⟶ Z}
  (hf : IsBalancedPairing r l f)
include one_r mul_r hf

/-- Strands that are parts of one strand pass below a coupon. -/
theorem growStrands_below : growStrands r m ▷ withLeft A M₂ n ≫ K.below θ γ r l f =
    M₁ ◁ shrinkStrands θ l n ≫ actRightBy r (End.of γ ^ K.points : End A) ▷ M₂ ≫ f := by
  have h1 := turnedStrip_passBelow hθ hf (K.second.strip γ)
  rw [K.second.stripRight_strip one_r mul_r] at h1
  have h2 := growRight_passBelow (θ := θ) hf (comb A n)
  simp only [growStrands, shrinkStrands, below, SkeletonPart.inRight, SkeletonPart.outLeft,
    tensorHom_def]
  calc
    _ = (growRight r (comb A m) ≫ ((withRightIso A M₁ m).inv ≫ (withRightIso A M₁ m).hom) ≫
          K.first.draw γ r) ▷ withLeft A M₂ n ≫
        (M₁ ⊗ strandRow A K.passing) ◁ (withLeftIso A M₂ n).hom ≫
          ((M₁ ⊗ strandRow A K.passing) ◁ stripLeft l (turnedStrip θ (K.second.strip γ)) ≫
            passBelow (evaluationTwisted θ (strandRow A K.passing)) f) := by simp
    _ = M₁ ◁ (withLeftIso A M₂ n).hom ≫
        (growRight r (comb A m) ≫ K.first.draw γ r ≫ K.second.draw γ r) ▷ _ ≫
          passBelow (evaluationTwisted θ (strandRow A n)) f := by
      rw [← h1, Iso.inv_hom_id, Category.id_comp, ← whisker_exchange_assoc]
      simp
    _ = _ := by
      rw [K.growRight_draw hA hγ one_r mul_r, comp_whiskerRight_assoc, h2,
        ← whisker_exchange_assoc]
      simp

/-- Without strands the coupon stays, between the lines below. -/
theorem below_empty (one_l : η[A] ▷ M₂ ≫ l = (λ_ M₂).hom) : empty.below θ γ r l f = f := by
  have h := empty.growStrands_below hA hγ hθ one_r mul_r hf
  have h' : actRightBy r (End.of γ ^ empty.points : End A) = 𝟙 M₁ := actRightBy_id one_r
  rw [growStrands_zero one_r, shrinkStrands_zero hθ one_l, h'] at h
  simpa using h

end Below

section Left

variable {l : A ⊗ N₁ ⟶ N₁} {s : A ⊗ M₁ ⟶ M₁}
  (mul_l : μ[A] ▷ N₁ ≫ l = (α_ A A N₁).hom ≫ A ◁ l ≫ l) {f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂}
  (hf : actFirstLeft s M₂ ≫ f = A ◁ f ≫ actFirstLeft l N₂)
include mul_l hf

/-- Strands that are parts of one strand pass a coupon on its left. -/
theorem left_shrinkStrands : K.left θ γ l s f ≫ shrinkStrands θ l m ▷ N₂ =
    shrinkStrands θ s n ▷ M₂ ≫ f ≫ actLeftBy l (End.of γ ^ K.points : End A) ▷ N₂ := by
  have h1 := strip_passLeft hf (turnedStrip θ (K.second.strip γ))
  have h2 := passLeft_shrinkLeft (θ := θ) hf (comb A n)
  have h3 := congrArg (fun g => g ▷ N₂) (K.strips_shrinkLeft hA hγ hθ mul_l)
  simp only [comp_whiskerRight] at h3
  simp only [shrinkStrands, left, SkeletonPart.inLeft, SkeletonPart.outLeft, comp_whiskerRight,
    Category.assoc]
  rw [← comp_whiskerRight_assoc (withLeftIso A N₁ m).inv, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp, reassoc_of% h1, h3, reassoc_of% h2]

/-- Without strands the coupon stays, on the left. -/
theorem left_empty (one_l : η[A] ▷ N₁ ≫ l = (λ_ N₁).hom) (one_s : η[A] ▷ M₁ ≫ s = (λ_ M₁).hom) :
    empty.left θ γ l s f = f := by
  have h := empty.left_shrinkStrands hA hγ hθ mul_l hf
  have h' : actLeftBy l (End.of γ ^ empty.points : End A) = 𝟙 N₁ := actLeftBy_id one_l
  rw [shrinkStrands_zero hθ one_l, shrinkStrands_zero hθ one_s, h'] at h
  simpa using h

end Left

section Above

variable (hs : IsSymmetricAlgebra A θ ε[A]) {l : A ⊗ N₂ ⟶ N₂} {r : N₁ ⊗ A ⟶ N₁}
  (one_r : N₁ ◁ η[A] ≫ r = (ρ_ N₁).hom)
  (mul_r : N₁ ◁ μ[A] ≫ r = (α_ N₁ A A).inv ≫ r ▷ A ≫ r)
  (mul_l : μ[A] ▷ N₂ ≫ l = (α_ A A N₂).hom ≫ A ◁ l ≫ l) {f : Z ⟶ N₁ ⊗ N₂}
  (hf : f ≫ coRight r ▷ N₂ ≫ (α_ N₁ A N₂).hom = f ≫ N₁ ◁ coLeft l)
include hs one_r mul_r mul_l hf

/-- Strands that are parts of one strand pass above a coupon. -/
theorem above_shrinkStrands : K.above θ γ l r f ≫ withRight A N₁ n ◁ shrinkStrands θ l m =
    f ≫ N₁ ◁ actLeftBy l (End.of γ ^ K.points : End A) ≫ growStrands r n ▷ N₂ := by
  have h1 := turnedStrip_passAbove hθ hs hf (K.second.strip γ)
  rw [K.second.stripRight_strip one_r mul_r] at h1
  have h2 := passAbove_shrinkLeft hθ hs hf (comb A n)
  simp only [growStrands, shrinkStrands, above, SkeletonPart.inLeft, SkeletonPart.outRight,
    tensorHom_def]
  calc
    _ = (passAbove (η_ (strandRow A K.passing) ((strandRow A K.passing)ᘁ : C)) f ≫
          K.second.draw γ r ▷ _) ≫ (withRightIso A N₁ n).inv ▷ _ ≫ withRight A N₁ n ◁
          (stripLeft l (turnedStrip θ (K.first.strip γ)) ≫ ((withLeftIso A N₂ m).inv ≫
            (withLeftIso A N₂ m).hom) ≫ shrinkLeft θ l (comb A m)) := by simp
    _ = passAbove (η_ (strandRow A n) ((strandRow A n)ᘁ : C)) f ≫ (N₁ ⊗ strandRow A n) ◁
          (shrinkLeft θ l (comb A n) ≫ actLeftBy l (End.of γ ^ K.points : End A)) ≫
            (withRightIso A N₁ n).inv ▷ N₂ := by
      rw [h1, ← K.strips_shrinkLeft hA hγ hθ mul_l, Iso.inv_hom_id, Category.id_comp,
        ← whisker_exchange]
      simp
    _ = _ := by
      rw [MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h2, comp_whiskerRight,
        whisker_exchange_assoc]

/-- Without strands the coupon stays, between the lines above. -/
theorem above_empty (one_l : η[A] ▷ N₂ ≫ l = (λ_ N₂).hom) : empty.above θ γ l r f = f := by
  have h := empty.above_shrinkStrands hA hγ hθ hs one_r mul_r mul_l hf
  have h' : actLeftBy l (End.of γ ^ empty.points : End A) = 𝟙 N₂ := actLeftBy_id one_l
  rw [growStrands_zero one_r, shrinkStrands_zero hθ one_l, h'] at h
  simpa using h

end Above

end SkeletonCorner

end DefectTQFT

end
