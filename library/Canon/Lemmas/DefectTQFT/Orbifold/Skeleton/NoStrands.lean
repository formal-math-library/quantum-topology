/-
Points of a foam where the discs have no strands.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Change

/-!
# Points without strands

A skeleton without strands does not change the coupon at a point of a foam.  So the coupon is the
label of the point if none of the six discs has strands there.

## Main definitions

* `DefectTQFT.SkeletonCorners.corner`: the skeleton of one of the six discs at a point.

## Main results

* `DefectTQFT.SkeletonCorners.draw_empty`: the coupon at a point without strands.
* `DefectTQFT.IsPointLabel.actAt`: the points of a disc act on a line, and the label of the point of
  the foam stays a label.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory TensorCat

noncomputable section

universe v u

namespace DefectTQFT

/-- The skeleton near a point of the foam on the disc dual to the edge `ij` of its tetrahedron,
with the numbers of strands where the way round the disc comes to the point and leaves it. -/
def SkeletonCorners.corner {positive : Bool} {x : Fin 4 → Fin 3 → ℕ}
    (c : SkeletonCorners positive x) : Fin 4 → Fin 4 → Σ m n, SkeletonCorner m n
  | 0, 1 => ⟨_, _, c.at01⟩
  | 0, 2 => ⟨_, _, c.at02⟩
  | 0, 3 => ⟨_, _, c.at03⟩
  | 1, 2 => ⟨_, _, c.at12⟩
  | 1, 3 => ⟨_, _, c.at13⟩
  | 2, 3 => ⟨_, _, c.at23⟩
  | _, _ => ⟨0, 0, .empty⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C}
  [FrobeniusObj A] {L : Fin 4 → ActedLine A} (hL : ∀ i, (L i).IsMultimodule)
include hL

/-- The label of a point of the foam stays a label if a point of a disc acts on one of the lines. -/
theorem IsPointLabel.actAt {positive : Bool}
    {f : lineProduct (fun i => (L i).X) (!positive) ⟶ lineProduct (fun i => (L i).X) positive}
    (hf : IsPointLabel L f) {γ : A ⟶ A} (hγ : IsCentralEnd γ) (l v : Fin 4) :
    IsPointLabel L
      (lineMap (faceAct L l v γ) (!positive) ≫ f ≫ lineMap (faceAct L l v γ) positive) := by
  have h (i) : (L i).IsLinear (L i) (DefectTQFT.faceAct L l v γ i) := by
    unfold DefectTQFT.faceAct
    split_ifs
    · exact (hL i).isLinear_act hγ _
    · exact ⟨by simp, by simp⟩
  exact hf.comp h h

variable (hA : Δ[A] ≫ μ[A] = 𝟙 A) {γ : A ⟶ A} (hγ : IsCentralEnd γ)
include hA hγ

namespace IsPositiveLabel

variable {f : (L 2).X ⊗ (L 0).X ⟶ (L 1).X ⊗ (L 3).X} (hf : IsPositiveLabel L f)
include hf

/-- Without strands on the disc dual to `01` the coupon stays. -/
theorem empty01 : SkeletonCorner.empty.up γ false ((L 2).right false) ((L 3).right false) f = f :=
  SkeletonCorner.up_empty hA hγ false ((hL 2).right_one false) ((hL 2).right_mul false)
    ((hL 3).right_one false) ((hL 3).right_mul false) hf.at01

/-- Without strands on the disc dual to `12` the coupon stays. -/
theorem empty12 : SkeletonCorner.empty.right γ ((L 0).right false) ((L 3).right true) f = f :=
  SkeletonCorner.right_empty hA hγ ((hL 0).right_one false) ((hL 0).right_mul false)
    ((hL 3).right_one true) ((hL 3).right_mul true) hf.at12

/-- Without strands on the disc dual to `23` the coupon stays. -/
theorem empty23 : SkeletonCorner.empty.down γ true ((L 0).right true) ((L 1).right true) f = f :=
  SkeletonCorner.down_empty hA hγ true ((hL 0).right_one true) ((hL 0).right_mul true)
    ((hL 1).right_one true) ((hL 1).right_mul true) hf.at23

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
include hθ

/-- Without strands on the disc dual to `13` the coupon stays. -/
theorem empty13 : SkeletonCorner.empty.below θ γ ((L 2).right true) (L 0).left f = f :=
  SkeletonCorner.below_empty hA hγ hθ ((hL 2).right_one true) ((hL 2).right_mul true) hf.at13
    (hL 0).one_left

/-- Without strands on the disc dual to `03` the coupon stays. -/
theorem empty03 : SkeletonCorner.empty.left θ γ (L 1).left (L 2).left f = f :=
  SkeletonCorner.left_empty hA hγ hθ (hL 1).mul_left hf.at03 (hL 1).one_left (hL 2).one_left

/-- Without strands on the disc dual to `02` the coupon stays. -/
theorem empty02 (hs : IsSymmetricAlgebra A θ ε[A]) :
    SkeletonCorner.empty.above θ γ (L 3).left ((L 1).right false) f = f :=
  SkeletonCorner.above_empty hA hγ hθ hs ((hL 1).right_one false) ((hL 1).right_mul false)
    (hL 3).mul_left hf.at02 (hL 3).one_left

end IsPositiveLabel

namespace IsNegativeLabel

variable {f : (L 1).X ⊗ (L 3).X ⟶ (L 2).X ⊗ (L 0).X} (hf : IsNegativeLabel L f)
include hf

/-- Without strands on the disc dual to `01` the coupon stays. -/
theorem empty01 : SkeletonCorner.empty.down γ false ((L 3).right false) ((L 2).right false) f = f :=
  SkeletonCorner.down_empty hA hγ false ((hL 3).right_one false) ((hL 3).right_mul false)
    ((hL 2).right_one false) ((hL 2).right_mul false) hf.at01

/-- Without strands on the disc dual to `12` the coupon stays. -/
theorem empty12 : SkeletonCorner.empty.right γ ((L 3).right true) ((L 0).right false) f = f :=
  SkeletonCorner.right_empty hA hγ ((hL 3).right_one true) ((hL 3).right_mul true)
    ((hL 0).right_one false) ((hL 0).right_mul false) hf.at12

/-- Without strands on the disc dual to `23` the coupon stays. -/
theorem empty23 : SkeletonCorner.empty.up γ true ((L 1).right true) ((L 0).right true) f = f :=
  SkeletonCorner.up_empty hA hγ true ((hL 1).right_one true) ((hL 1).right_mul true)
    ((hL 0).right_one true) ((hL 0).right_mul true) hf.at23

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
include hθ

/-- Without strands on the disc dual to `02` the coupon stays. -/
theorem empty02 : SkeletonCorner.empty.below θ γ ((L 1).right false) (L 3).left f = f :=
  SkeletonCorner.below_empty hA hγ hθ ((hL 1).right_one false) ((hL 1).right_mul false) hf.at02
    (hL 3).one_left

/-- Without strands on the disc dual to `03` the coupon stays. -/
theorem empty03 : SkeletonCorner.empty.left θ γ (L 2).left (L 1).left f = f :=
  SkeletonCorner.left_empty hA hγ hθ (hL 2).mul_left hf.at03 (hL 2).one_left (hL 1).one_left

/-- Without strands on the disc dual to `13` the coupon stays. -/
theorem empty13 (hs : IsSymmetricAlgebra A θ ε[A]) :
    SkeletonCorner.empty.above θ γ (L 0).left ((L 2).right true) f = f :=
  SkeletonCorner.above_empty hA hγ hθ hs ((hL 2).right_one true) ((hL 2).right_mul true)
    (hL 0).mul_left hf.at13 (hL 0).one_left

end IsNegativeLabel

omit hγ

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
  (hs : IsSymmetricAlgebra A θ ε[A]) {β : Fin 4 → Fin 4 → (A ⟶ A)}
  (hβ : ∀ i j, IsCentralEnd (β i j))
include hθ hs hβ

/-- The coupon at a positive tetrahedron without strands is the label of the point. -/
theorem SkeletonCorners.drawPositive_empty (c : SkeletonCorners true fun _ _ => 0)
    (hc : ∀ i j, i < j → c.corner i j = ⟨0, 0, .empty⟩)
    {f : (L 2).X ⊗ (L 0).X ⟶ (L 1).X ⊗ (L 3).X} (hf : IsPositiveLabel L f) :
    c.drawPositive θ β L f = f := by
  have h01 := hc 0 1 (by decide)
  have h02 := hc 0 2 (by decide)
  have h03 := hc 0 3 (by decide)
  have h12 := hc 1 2 (by decide)
  have h13 := hc 1 3 (by decide)
  have h23 := hc 2 3 (by decide)
  obtain ⟨k01, k02, k03, k12, k13, k23⟩ := c
  dsimp only [corner, SkeletonCorner.Between, cond_true] at *
  cases h01
  cases h02
  cases h03
  cases h12
  cases h13
  cases h23
  simp only [drawPositive, ActedLine.add_zero_left, ActedLine.add_zero_right]
  dsimp only [ActedLine.add_X, ActedLine.colour, withRight, withLeft]
  rw [hf.empty01 hL hA (hβ 0 1), hf.empty12 hL hA (hβ 1 2), hf.empty02 hL hA (hβ 0 2) hθ hs,
    hf.empty23 hL hA (hβ 2 3), hf.empty13 hL hA (hβ 1 3) hθ]
  exact hf.empty03 hL hA (hβ 0 3) hθ

/-- The coupon at a negative tetrahedron without strands is the label of the point. -/
theorem SkeletonCorners.drawNegative_empty (c : SkeletonCorners false fun _ _ => 0)
    (hc : ∀ i j, i < j → c.corner i j = ⟨0, 0, .empty⟩)
    {f : (L 1).X ⊗ (L 3).X ⟶ (L 2).X ⊗ (L 0).X} (hf : IsNegativeLabel L f) :
    c.drawNegative θ β L f = f := by
  have h01 := hc 0 1 (by decide)
  have h02 := hc 0 2 (by decide)
  have h03 := hc 0 3 (by decide)
  have h12 := hc 1 2 (by decide)
  have h13 := hc 1 3 (by decide)
  have h23 := hc 2 3 (by decide)
  obtain ⟨k01, k02, k03, k12, k13, k23⟩ := c
  dsimp only [corner, SkeletonCorner.Between, cond_false] at *
  cases h01
  cases h02
  cases h03
  cases h12
  cases h13
  cases h23
  simp only [drawNegative, ActedLine.add_zero_left, ActedLine.add_zero_right]
  dsimp only [ActedLine.add_X, ActedLine.colour, withRight, withLeft]
  rw [hf.empty01 hL hA (hβ 0 1), hf.empty12 hL hA (hβ 1 2), hf.empty02 hL hA (hβ 0 2) hθ,
    hf.empty23 hL hA (hβ 2 3), hf.empty13 hL hA (hβ 1 3) hθ hs]
  exact hf.empty03 hL hA (hβ 0 3) hθ

/-- **The coupon at a point without strands** is the label of the point. -/
theorem SkeletonCorners.draw_empty {positive : Bool} (c : SkeletonCorners positive fun _ _ => 0)
    (hc : ∀ i j, i < j → c.corner i j = ⟨0, 0, .empty⟩)
    {f : lineProduct (fun i => (L i).X) (!positive) ⟶ lineProduct (fun i => (L i).X) positive}
    (hf : IsPointLabel L f) : c.draw θ β L f = f := by
  cases positive
  exacts [drawNegative_empty hL hA hθ hs hβ c hc hf, drawPositive_empty hL hA hθ hs hβ c hc hf]

end DefectTQFT

end
