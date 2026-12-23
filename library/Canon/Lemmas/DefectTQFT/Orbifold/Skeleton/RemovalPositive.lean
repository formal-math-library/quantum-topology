/-
The skeleton of one disc is removed at a positive tetrahedron.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.NoStrands

/-!
# Removing the skeleton of one disc at a positive tetrahedron

The strands of the disc end before the point dual to the tetrahedron and begin after it.  What is
drawn later is natural in the maps by which they do so.

## Main results

* `DefectTQFT.SkeletonCorners.drawPositive_erase`: the skeleton of one disc is removed.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory TensorCat

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {L : Fin 4 → ActedLine A}
  (hL : ∀ i, (L i).IsMultimodule) {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
  (hs : IsSymmetricAlgebra A θ ε[A]) (hA : Δ[A] ≫ μ[A] = 𝟙 A) {β : Fin 4 → Fin 4 → (A ⟶ A)}
  (hβ : ∀ i j, IsCentralEnd (β i j)) {x x' : Fin 4 → Fin 3 → ℕ} {p q : Fin 4}
include hL hθ hs hA hβ

/-- The skeleton of one disc is removed at a positive tetrahedron. -/
theorem SkeletonCorners.drawPositive_erase (c : SkeletonCorners true x)
    (c' : SkeletonCorners true x') (hpq : p < q) (hc' : c'.corner p q = ⟨0, 0, .empty⟩)
    (hc : ∀ i j, i < j → (i, j) ≠ (p, q) → c'.corner i j = c.corner i j)
    (h : ∀ i j, i < j → j < q ∨ j = q ∧ p < i → c.corner i j = ⟨0, 0, .empty⟩)
    {f : (L 2).X ⊗ (L 0).X ⟶ (L 1).X ⊗ (L 3).X} (hf : IsPositiveLabel L f) :
    let φ i := (L i).change θ (x i) (x' i)
    let ψ i := (L i).change θ (x' i) (x i)
    let e i := if i = faceBefore p q then φ i ≫ ψ i else 𝟙 _
    let g := faceAct L (faceBefore p q) (faceBefore q p)
      (End.of (β p q) ^ (c.corner p q).2.2.points : End A)
    (e 2 ⊗ₘ e 0) ≫ c.drawPositive θ β L f ≫ (e 1 ⊗ₘ e 3) =
      (φ 2 ⊗ₘ φ 0) ≫ c'.drawPositive θ β L ((g 2 ⊗ₘ g 0) ≫ f ≫ (g 1 ⊗ₘ g 3)) ≫ (ψ 1 ⊗ₘ ψ 3) := by
  have linl {X : C} (l : A ⊗ X ⟶ X) : l ≫ 𝟙 X = A ◁ 𝟙 X ≫ l := by simp
  have linr {X : C} (r : X ⊗ A ⟶ X) : r ≫ 𝟙 X = 𝟙 X ▷ A ≫ r := by simp
  have key : ∀ i j : Fin 4, i < j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) ∨
      (i = 2 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨ (i = 0 ∧ j = 3) := by decide
  dsimp only
  generalize hn : (c.corner p q).2.2.points = n
  have hf' : IsPositiveLabel L ((_ ⊗ₘ _) ≫ f ≫ (_ ⊗ₘ _)) :=
    IsPointLabel.actAt hL (positive := true) hf ((hβ p q).pow n) (faceBefore p q) (faceBefore q p)
  generalize hff : (_ ⊗ₘ _) ≫ f ≫ (_ ⊗ₘ _) = f' at *
  have i01 {f} (hf : IsPositiveLabel L f) := hf.empty01 hL hA (hβ 0 1)
  have i12 {f} (hf : IsPositiveLabel L f) := hf.empty12 hL hA (hβ 1 2)
  have i02 {f} (hf : IsPositiveLabel L f) := hf.empty02 hL hA (hβ 0 2) hθ hs
  have i23 {f} (hf : IsPositiveLabel L f) := hf.empty23 hL hA (hβ 2 3)
  have i13 {f} (hf : IsPositiveLabel L f) := hf.empty13 hL hA (hβ 1 3) hθ
  obtain ⟨k01, k02, k03, k12, k13, k23⟩ := c
  obtain ⟨k01', k02', k03', k12', k13', k23'⟩ := c'
  simp only [drawPositive, ActedLine.change, ActedLine.colour]
  simp only [corner, cond_true] at *
  generalize x 0 0 = n00, x 0 1 = n01, x 0 2 = n02, x 1 0 = n10, x 1 1 = n11, x 1 2 = n12,
    x 2 0 = n20, x 2 1 = n21, x 2 2 = n22, x 3 0 = n30, x 3 1 = n31, x 3 2 = n32 at *
  generalize x' 0 0 = m00, x' 0 1 = m01, x' 0 2 = m02, x' 1 0 = m10, x' 1 1 = m11, x' 1 2 = m12,
    x' 2 0 = m20, x' 2 1 = m21, x' 2 2 = m22, x' 3 0 = m30, x' 3 1 = m31, x' 3 2 = m32 at *
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := key p q hpq
  -- the disc dual to the edge `01`, from the first line below to the second line above
  · cases hc'; cases hc 1 2 (by decide) (by decide); cases hc 0 2 (by decide) (by decide)
    cases hc 2 3 (by decide) (by decide); cases hc 1 3 (by decide) (by decide)
    cases hc 0 3 (by decide) (by decide)
    change k01.points = n at hn
    change (actRightBy _ _ ⊗ₘ 𝟙 _) ≫ f ≫ (𝟙 _ ⊗ₘ 𝟙 _) = f' at hff
    have E01 : (growStrands ((L 2).right false) n22 ⊗ₘ 𝟙 _) ≫
          k01.up (β 0 1) false ((L 2).right false) ((L 3).right false) f ≫ (𝟙 _ ⊗ₘ 𝟙 _) =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ f' ≫ (𝟙 _ ⊗ₘ growStrands ((L 3).right false) n32) := by
      simpa [← hff, ← hn] using k01.growStrands_up hA (hβ 0 1) false ((hL 2).right_one false)
        ((hL 2).right_mul false) ((hL 3).right_one false) ((hL 3).right_mul false) hf.at01
    have E12 := k12.right_congr (γ := β 1 2) E01 (linr ((L 0).right false))
      (linr (((L 3).add n32).right true)) (linr ((L 0).right false))
      ((hL 3).right_growStrands n32)
    simp only [withRightMap_id, cond_true] at E12
    have E02 := k02.above_congr (θ := θ) (γ := β 0 2) E12 (linr ((L 1).right false))
      (linl (((L 3).add n32).add n30).left) (linr ((L 1).right false))
      ((hL 3).add_left_growStrands n32 n30)
    simp only [withRightMap_id, withLeftMap_id, cond_true] at E02
    have E23 := k23.down_congr (γ := β 2 3) E02 true (linr (((L 0).add n02).right true))
      (linr (((L 1).add n12).right true)) (linr (((L 0).add n02).right true))
      (linr (((L 1).add n12).right true))
    simp only [withRightMap_id, cond_true] at E23
    have E13 := k13.below_congr (θ := θ) (γ := β 1 3) E23 ((hL 2).right_growStrands n22)
      (linl (((L 0).add n02).add n00).left) (linr ((L 2).right true))
      (linl (((L 0).add n02).add n00).left)
    simp only [withRightMap_id, withLeftMap_id, cond_true] at E13
    have E03 := k03.left_congr (θ := θ) (γ := β 0 3) E13 ((hL 2).add_left_growStrands n22 n20)
      (linl (((L 1).add n12).add n10).left) (linl ((L 2).add n20).left)
      (linl (((L 1).add n12).add n10).left)
    simp only [withLeftMap_id, cond_true] at E03
    change (_ ≫ _ ⊗ₘ 𝟙 _) ≫ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
    simp only [ActedLine.changeStrands_self, ActedLine.changeStrands_fst, i01 hf',
      ActedLine.add_zero_add_left, ActedLine.add_zero_right]
    rw [changeRight_zero ((hL 2).right_one false), changeRight_zero ((hL 3).right_one false)]
    exact comp_tensorHom_fst E03 _
  -- the disc dual to the edge `12`, from the second line below to the second line above
  · cases h 0 1 (by decide) (by decide); cases hc 0 1 (by decide) (by decide); cases hc'
    cases hc 0 2 (by decide) (by decide); cases hc 2 3 (by decide) (by decide)
    cases hc 1 3 (by decide) (by decide); cases hc 0 3 (by decide) (by decide)
    change k12.points = n at hn
    change (𝟙 _ ⊗ₘ actRightBy _ _) ≫ f ≫ (𝟙 _ ⊗ₘ 𝟙 _) = f' at hff
    have E12 : (𝟙 _ ⊗ₘ growStrands ((L 0).right false) n02) ≫
          k12.right (β 1 2) ((L 0).right false) ((L 3).right true) f ≫ (𝟙 _ ⊗ₘ 𝟙 _) =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ f' ≫ (𝟙 _ ⊗ₘ growStrands ((L 3).right true) n30) := by
      simpa [← hff, ← hn] using k12.growStrands_right hA (hβ 1 2) ((hL 0).right_one false)
        ((hL 0).right_mul false) ((hL 3).right_one true) ((hL 3).right_mul true) hf.at12
    have E02 := k02.above_congr (θ := θ) (γ := β 0 2) E12 (linr ((L 1).right false))
      (linl ((L 3).add n30).left) (linr ((L 1).right false)) ((hL 3).left_growStrands n30 true)
    simp only [withRightMap_id, withLeftMap_id, cond_true] at E02
    have E23 := k23.down_congr (γ := β 2 3) E02 true ((hL 0).right_growStrands n02)
      (linr (((L 1).add n12).right true)) (linr ((L 0).right true))
      (linr (((L 1).add n12).right true))
    simp only [withRightMap_id, cond_true] at E23
    have E13 := k13.below_congr (θ := θ) (γ := β 1 3) E23 (linr ((L 2).right true))
      ((hL 0).add_left_growStrands n02 n00) (linr ((L 2).right true))
      (linl ((L 0).add n00).left)
    simp only [withRightMap_id, withLeftMap_id, cond_true] at E13
    have E03 := k03.left_congr (θ := θ) (γ := β 0 3) E13 (linl ((L 2).add n20).left)
      (linl (((L 1).add n12).add n10).left) (linl ((L 2).add n20).left)
      (linl (((L 1).add n12).add n10).left)
    simp only [withLeftMap_id, cond_true] at E03
    change (𝟙 _ ⊗ₘ _ ≫ _) ≫ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
    simp only [ActedLine.changeStrands_self, ActedLine.changeStrands_fst,
      ActedLine.changeStrands_snd, i01 hf, i01 hf', ActedLine.add_zero_add_left,
      ActedLine.add_zero_left, ActedLine.add_zero_right]
    dsimp only [ActedLine.add_X]
    rw [i12 hf', changeRight_zero ((hL 0).right_one false),
      changeRight_zero ((hL 3).right_one true)]
    exact comp_tensorHom_snd E03 _
  -- the disc dual to the edge `02`, from the second line above to the first line above
  · cases h 0 1 (by decide) (by decide); cases hc 0 1 (by decide) (by decide)
    cases h 1 2 (by decide) (by decide); cases hc 1 2 (by decide) (by decide); cases hc'
    cases hc 2 3 (by decide) (by decide); cases hc 1 3 (by decide) (by decide)
    cases hc 0 3 (by decide) (by decide)
    change k02.points = n at hn
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ f ≫ (𝟙 _ ⊗ₘ actLeftBy _ _) = f' at hff
    have E02 : (𝟙 _ ⊗ₘ 𝟙 _) ≫ k02.above θ (β 0 2) (L 3).left ((L 1).right false) f ≫
          (𝟙 _ ⊗ₘ shrinkStrands θ (L 3).left n31) =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ f' ≫ (growStrands ((L 1).right false) n12 ⊗ₘ 𝟙 _) := by
      simpa [← hff, ← hn] using k02.above_shrinkStrands hA (hβ 0 2) hθ hs
        ((hL 1).right_one false) ((hL 1).right_mul false) (hL 3).mul_left hf.at02
    have E23 := k23.down_congr (γ := β 2 3) E02 true (linr ((L 0).right true))
      (linr (((L 1).add n12).right true)) (linr ((L 0).right true))
      ((hL 1).right_growStrands n12)
    simp only [withRightMap_id, cond_true] at E23
    have E13 := k13.below_congr (θ := θ) (γ := β 1 3) E23 (linr ((L 2).right true))
      (linl ((L 0).add n00).left) (linr ((L 2).right true)) (linl ((L 0).add n00).left)
    simp only [withRightMap_id, withLeftMap_id, cond_true] at E13
    have E03 := k03.left_congr (θ := θ) (γ := β 0 3) E13 (linl ((L 2).add n20).left)
      (linl (((L 1).add n12).add n10).left) (linl ((L 2).add n20).left)
      ((hL 1).add_left_growStrands n12 n10)
    simp only [withLeftMap_id, cond_true] at E03
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ (𝟙 _ ⊗ₘ _ ≫ _) = _
    simp only [ActedLine.changeStrands_self, ActedLine.changeStrands_fst,
      ActedLine.changeStrands_trd, i01 hf, i01 hf', ActedLine.add_zero_add_left,
      ActedLine.add_zero_left, ActedLine.add_zero_right]
    dsimp only [ActedLine.add_X]
    rw [i12 hf, i12 hf', i02 hf', changeRight_zero ((hL 1).right_one false),
      changeLeft_zero hθ hA (hL 3).one_left (hL 3).mul_left]
    exact tensorHom_snd_comp E03 _
  -- the disc dual to the edge `23`, from the second line below to the first line above
  · cases h 0 1 (by decide) (by decide); cases hc 0 1 (by decide) (by decide)
    cases h 1 2 (by decide) (by decide); cases hc 1 2 (by decide) (by decide)
    cases h 0 2 (by decide) (by decide); cases hc 0 2 (by decide) (by decide); cases hc'
    cases hc 1 3 (by decide) (by decide); cases hc 0 3 (by decide) (by decide)
    change k23.points = n at hn
    change (𝟙 _ ⊗ₘ actRightBy _ _) ≫ f ≫ (𝟙 _ ⊗ₘ 𝟙 _) = f' at hff
    have E23 : (𝟙 _ ⊗ₘ growStrands ((L 0).right true) n00) ≫
          k23.down (β 2 3) true ((L 0).right true) ((L 1).right true) f ≫ (𝟙 _ ⊗ₘ 𝟙 _) =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ f' ≫ (growStrands ((L 1).right true) n10 ⊗ₘ 𝟙 _) := by
      simpa [← hff, ← hn] using k23.growStrands_down hA (hβ 2 3) true ((hL 0).right_one true)
        ((hL 0).right_mul true) ((hL 1).right_one true) ((hL 1).right_mul true) hf.at23
    have E13 := k13.below_congr (θ := θ) (γ := β 1 3) E23 (linr ((L 2).right true))
      ((hL 0).left_growStrands n00 true) (linr ((L 2).right true)) (linl (L 0).left)
    simp only [withRightMap_id, withLeftMap_id, cond_true] at E13
    have E03 := k03.left_congr (θ := θ) (γ := β 0 3) E13 (linl ((L 2).add n20).left)
      (linl ((L 1).add n10).left) (linl ((L 2).add n20).left)
      ((hL 1).left_growStrands n10 true)
    simp only [withLeftMap_id, cond_true] at E03
    change (𝟙 _ ⊗ₘ _ ≫ _) ≫ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
    simp only [ActedLine.changeStrands_self, ActedLine.changeStrands_snd, i01 hf, i01 hf',
      ActedLine.add_zero_add_left, ActedLine.add_zero_left, ActedLine.add_zero_right]
    dsimp only [ActedLine.add_X]
    rw [i12 hf, i12 hf', i02 hf, i02 hf', i23 hf', changeRight_zero ((hL 0).right_one true),
      changeRight_zero ((hL 1).right_one true)]
    exact comp_tensorHom_snd E03 _
  -- the disc dual to the edge `13`, from the first line below to the second line below
  · cases h 0 1 (by decide) (by decide); cases hc 0 1 (by decide) (by decide)
    cases h 1 2 (by decide) (by decide); cases hc 1 2 (by decide) (by decide)
    cases h 0 2 (by decide) (by decide); cases hc 0 2 (by decide) (by decide)
    cases h 2 3 (by decide) (by decide); cases hc 2 3 (by decide) (by decide); cases hc'
    cases hc 0 3 (by decide) (by decide)
    change k13.points = n at hn
    change (actRightBy _ _ ⊗ₘ 𝟙 _) ≫ f ≫ (𝟙 _ ⊗ₘ 𝟙 _) = f' at hff
    have E13 : (growStrands ((L 2).right true) n20 ⊗ₘ 𝟙 _) ≫
          k13.below θ (β 1 3) ((L 2).right true) (L 0).left f ≫ (𝟙 _ ⊗ₘ 𝟙 _) =
        (𝟙 _ ⊗ₘ shrinkStrands θ (L 0).left n01) ≫ f' ≫ (𝟙 _ ⊗ₘ 𝟙 _) := by
      simpa [← hff, ← hn] using k13.growStrands_below hA (hβ 1 3) hθ ((hL 2).right_one true)
        ((hL 2).right_mul true) hf.at13
    have E03 := k03.left_congr (θ := θ) (γ := β 0 3) E13 ((hL 2).left_growStrands n20 true)
      (linl (L 1).left) (linl (L 2).left) (linl (L 1).left)
    simp only [withLeftMap_id, cond_true] at E03
    change (_ ≫ _ ⊗ₘ 𝟙 _) ≫ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
    simp only [ActedLine.changeStrands_self, ActedLine.changeStrands_snd,
      ActedLine.changeStrands_trd, i01 hf, i01 hf', ActedLine.add_zero_add_left,
      ActedLine.add_zero_left, ActedLine.add_zero_right]
    dsimp only [ActedLine.add_X]
    rw [i12 hf, i12 hf', i02 hf, i02 hf', i23 hf, i23 hf', i13 hf',
      changeRight_zero ((hL 2).right_one true),
      changeLeft_zero hθ hA (hL 0).one_left (hL 0).mul_left]
    exact comp_tensorHom_fst E03 _
  -- the disc dual to the edge `03`, from the first line above to the first line below
  · cases h 0 1 (by decide) (by decide); cases hc 0 1 (by decide) (by decide)
    cases h 1 2 (by decide) (by decide); cases hc 1 2 (by decide) (by decide)
    cases h 0 2 (by decide) (by decide); cases hc 0 2 (by decide) (by decide)
    cases h 2 3 (by decide) (by decide); cases hc 2 3 (by decide) (by decide)
    cases h 1 3 (by decide) (by decide); cases hc 1 3 (by decide) (by decide); cases hc'
    change k03.points = n at hn
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ f ≫ (actLeftBy _ _ ⊗ₘ 𝟙 _) = f' at hff
    have E03 : (𝟙 _ ⊗ₘ 𝟙 _) ≫ k03.left θ (β 0 3) (L 1).left (L 2).left f ≫
          (shrinkStrands θ (L 1).left n11 ⊗ₘ 𝟙 _) =
        (shrinkStrands θ (L 2).left n21 ⊗ₘ 𝟙 _) ≫ f' ≫ (𝟙 _ ⊗ₘ 𝟙 _) := by
      simpa [← hff, ← hn] using k03.left_shrinkStrands hA (hβ 0 3) hθ (hL 1).mul_left hf.at03
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ (_ ≫ _ ⊗ₘ 𝟙 _) = _
    simp only [ActedLine.changeStrands_self, ActedLine.changeStrands_trd, i01 hf, i01 hf',
      ActedLine.add_zero_left, ActedLine.add_zero_right]
    dsimp only [ActedLine.add_X]
    rw [i12 hf, i12 hf', i02 hf, i02 hf', i23 hf, i23 hf', i13 hf, i13 hf',
      hf'.empty03 hL hA (hβ 0 3) hθ, changeLeft_zero hθ hA (hL 1).one_left (hL 1).mul_left,
      changeLeft_zero hθ hA (hL 2).one_left (hL 2).mul_left]
    exact tensorHom_fst_comp E03 _

end DefectTQFT

end
