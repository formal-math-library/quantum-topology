/-
Strands on a line of a foam that end while others begin.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.CombCorners
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Labels
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Naturality

/-!
# Changing the strands on a line

A line of a foam meets three discs.  The strands on one of them may come together and end on the
line, while others begin there as parts of one strand.  So the line without strands on this disc is
a retract of the line with them.

## Main definitions

* `DefectTQFT.ActedLine.change L x x'`: the strands on the line `L` change their numbers.

## Main results

* `DefectTQFT.ActedLine.change_self`: nothing changes if the numbers are equal.
* `DefectTQFT.ActedLine.IsMultimodule.change_comp_change`: strands that begin and end again.
* `DefectTQFT.ActedLine.IsMultimodule.right_growStrands`,
  `DefectTQFT.ActedLine.IsMultimodule.left_growStrands`: strands begin on a line by maps that are
  linear for the actions for the discs drawn later.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory TensorCat

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M N : C}

/-- An action from the left on a line with no strands on its right. -/
theorem actFirstLeft_unit (l : A ⊗ M ⟶ M) :
    A ◁ (ρ_ M).inv ≫ actFirstLeft l (𝟙_ C) = l ≫ (ρ_ M).inv := by
  rw [actFirstLeft]
  monoidal

variable [BraidedCategory C]

/-- An action from the right on a line with no strands on its right. -/
theorem actFirstRight_unit (ov : Bool) (r : M ⊗ A ⟶ M) :
    (ρ_ M).inv ▷ A ≫ actFirstRight ov r (𝟙_ C) = r ≫ (ρ_ M).inv := by
  have h : (crossLeftwards ov A (𝟙_ C)).hom = (λ_ A).hom ≫ (ρ_ A).inv := by
    cases ov <;> simp [crossLeftwards, braiding_tensorUnit_left]
  rw [actFirstRight, h]
  monoidal

namespace ActedLine

/-- The colour of a line with strands. -/
theorem add_X (L : ActedLine A) (n : ℕ) : (L.add n).X = withRight A L.X n :=
  rfl

/-- The left action on a line without strands. -/
theorem add_zero_left (L : ActedLine A) : (L.add 0).left = L.left := by
  change A ◁ (ρ_ L.X).inv ≫ actFirstLeft L.left (𝟙_ C) ≫ (ρ_ L.X).hom = L.left
  rw [reassoc_of% actFirstLeft_unit, Iso.inv_hom_id, Category.comp_id]

/-- The right actions on a line without strands. -/
theorem add_zero_right (L : ActedLine A) (front : Bool) :
    (L.add 0).right front = L.right front := by
  change (ρ_ L.X).inv ▷ A ≫ actFirstRight front (L.right front) (𝟙_ C) ≫ (ρ_ L.X).hom = _
  rw [reassoc_of% actFirstRight_unit, Iso.inv_hom_id, Category.comp_id]

/-- The left action on a line with strands of one disc only. -/
theorem add_zero_add_left (L : ActedLine A) (n : ℕ) : ((L.add 0).add n).left = (L.add n).left := by
  change A ◁ (withRightIso A L.X n).hom ≫ actFirstLeft (L.add 0).left (strandRow A n) ≫ _ = _
  rw [add_zero_left]
  rfl

/-- Maps that are linear from the left stay so with strands on the right of the line. -/
theorem add_left_natural {L L' : ActedLine A} (n : ℕ) {φ : L.X ⟶ L'.X}
    (h : L.left ≫ φ = A ◁ φ ≫ L'.left) :
    (L.add n).left ≫ withRightMap A φ n = A ◁ withRightMap A φ n ≫ (L'.add n).left := by
  have key : actFirstLeft L.left (strandRow A n) ≫ φ ▷ strandRow A n =
      A ◁ (φ ▷ strandRow A n) ≫ actFirstLeft L'.left (strandRow A n) := by
    simp only [actFirstLeft, Category.assoc]
    rw [← comp_whiskerRight, h]
    simp
  simp only [add, withRightMap, Category.assoc, Iso.inv_hom_id_assoc,
    MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% key, ← MonoidalCategory.whiskerLeft_comp_assoc _ (withRightIso A L'.X n).inv,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end ActedLine

variable [FrobeniusObj A]

namespace ActedLine.IsMultimodule

variable {L : ActedLine A} (hL : L.IsMultimodule) (n : ℕ)
include hL

/-- A line without strands is a multimodule. -/
theorem add_zero : (L.add 0).IsMultimodule := by
  have h : L.add 0 = L := by
    obtain ⟨X, l, r⟩ := L
    exact congrArg₂ (ActedLine.mk X) (add_zero_left ⟨X, l, r⟩) (funext (add_zero_right ⟨X, l, r⟩))
  exact h.symm ▸ hL

/-- Strands begin on a line by a map that is linear from the left. -/
theorem left_growStrands (front : Bool) : L.left ≫ growStrands (L.right front) n =
    A ◁ growStrands (L.right front) n ≫ (L.add n).left := by
  have h := stripRight_linear_left (hL.left_right front) (comb A n)
  simp only [growStrands, growRight, add, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc _ (withRightIso A L.X n).inv, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, reassoc_of% h, reassoc_of% actFirstLeft_unit]

/-- Strands begin on a line by a map that is linear from the left, also behind other strands. -/
theorem add_left_growStrands (m : ℕ) :
    (L.add m).left ≫ withRightMap A (growStrands (L.right false) n) m =
      A ◁ withRightMap A (growStrands (L.right false) n) m ≫ ((L.add n).add m).left :=
  add_left_natural (L' := L.add n) m (hL.left_growStrands n false)

/-- Strands begin on a line by a map that is linear for the action for the disc in front. -/
theorem right_growStrands : L.right true ≫ growStrands (L.right false) n =
    growStrands (L.right false) n ▷ A ≫ (L.add n).right true := by
  have h := stripRight_linear true (r := L.right false) (hL.right_right true) (comb A n)
  simp only [growStrands, growRight, add, Category.assoc, comp_whiskerRight]
  rw [← comp_whiskerRight_assoc (withRightIso A L.X n).inv, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp, reassoc_of% h, reassoc_of% actFirstRight_unit]

end ActedLine.IsMultimodule

section Change

/-- The strands on the right of a line come together and end there, while others begin, if their
numbers differ. -/
def changeRight (r : M ⊗ A ⟶ M) (m n : ℕ) : withRight A M m ⟶ withRight A M n :=
  if h : m = n then eqToHom (congrArg (withRight A M) h)
  else (withRightIso A M m).hom ≫ (SkeletonPart.gather m).draw (𝟙 A) r ≫ (ρ_ M).hom ≫
    growStrands r n

omit [BraidedCategory C] in
/-- Nothing changes on the right. -/
theorem changeRight_self (r : M ⊗ A ⟶ M) (n : ℕ) : changeRight r n n = 𝟙 _ := by
  simp [changeRight]

omit [BraidedCategory C] in
/-- Strands begin on the right. -/
theorem changeRight_zero {r : M ⊗ A ⟶ M} (one_r : M ◁ η[A] ≫ r = (ρ_ M).hom) (n : ℕ) :
    changeRight r 0 n = growStrands r n := by
  by_cases h : 0 = n
  · subst h
    rw [changeRight_self, growStrands_zero one_r]
  · rw [changeRight, dif_neg h]
    simp only [SkeletonPart.gather, SkeletonPart.draw, Category.id_comp]
    exact Iso.inv_hom_id_assoc _ _

omit [BraidedCategory C] in
/-- Strands that begin on the right and end there again. -/
theorem changeRight_zero_comp (hA : Δ[A] ≫ μ[A] = 𝟙 A) {r : M ⊗ A ⟶ M}
    (one_r : M ◁ η[A] ≫ r = (ρ_ M).hom)
    (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r) (n : ℕ) :
    changeRight r 0 n ≫ changeRight r n 0 = 𝟙 _ := by
  by_cases h : n = 0
  · subst h
    rw [changeRight_self, Category.comp_id]
  · rw [changeRight_zero one_r, changeRight, dif_neg h, growStrands_zero one_r]
    exact (congrArg (growStrands r n ≫ (withRightIso A M n).hom ≫
      (SkeletonPart.gather n).draw (𝟙 A) r ≫ ·) (Category.comp_id _)).trans
        (retractRight hA one_r mul_r n).retract

variable [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The strands on the left of a line end there as one strand, while others begin, if their numbers
differ. -/
def changeLeft (l : A ⊗ M ⟶ M) (m n : ℕ) : withLeft A M m ⟶ withLeft A M n :=
  if h : m = n then eqToHom (congrArg (withLeft A M) h)
  else shrinkStrands θ l m ≫ (withLeftIso A M 0).hom ≫
    stripLeft l (turnedStrip θ ((SkeletonPart.gather n).strip (𝟙 A))) ≫ (withLeftIso A M n).inv

/-- Nothing changes on the left. -/
theorem changeLeft_self (l : A ⊗ M ⟶ M) (n : ℕ) : changeLeft θ l n n = 𝟙 _ := by
  simp [changeLeft]

/-- The strands on the line `L` change their numbers: `a` and `b` on its right, the latter in front,
and `c` on its left. -/
def ActedLine.changeStrands (L : ActedLine A) (a b c a' b' c' : ℕ) :
    withLeft A (withRight A (withRight A L.X a) b) c ⟶
      withLeft A (withRight A (withRight A L.X a') b') c' :=
  withLeftMap A (withRightMap A (changeRight (L.right false) a a') b ≫
    changeRight ((L.add a').right true) b b') c ≫ changeLeft θ ((L.add a').add b').left c c'

/-- The strands on the line `L` change their numbers on each of the three discs there. -/
def ActedLine.change (L : ActedLine A) (x x' : Fin 3 → ℕ) : L.colour x ⟶ L.colour x' :=
  L.changeStrands θ (x 2) (x 0) (x 1) (x' 2) (x' 0) (x' 1)

namespace ActedLine

variable (L : ActedLine A) (a b c a' b' c' : ℕ)

/-- The strands behind on the right change their number. -/
theorem changeStrands_fst : L.changeStrands θ a b c a' b c =
    withLeftMap A (withRightMap A (changeRight (L.right false) a a') b) c := by
  rw [changeStrands, changeRight_self, changeLeft_self]
  exact (Category.comp_id _).trans (congrArg (withLeftMap A · c) (Category.comp_id _))

/-- The strands in front on the right change their number. -/
theorem changeStrands_snd : L.changeStrands θ a b c a b' c =
    withLeftMap A (changeRight ((L.add a).right true) b b') c := by
  rw [changeStrands, changeRight_self, changeLeft_self]
  exact (Category.comp_id _).trans (congrArg (withLeftMap A · c) ((congrArg
    (· ≫ changeRight ((L.add a).right true) b b') (withRightMap_id b)).trans (Category.id_comp _)))

/-- The strands on the left change their number. -/
theorem changeStrands_trd : L.changeStrands θ a b c a b c' =
    changeLeft θ ((L.add a).add b).left c c' := by
  rw [changeStrands, changeRight_self, changeRight_self]
  refine (congrArg (· ≫ changeLeft θ ((L.add a).add b).left c c') ?_).trans (Category.id_comp _)
  exact (congrArg (withLeftMap A · c) ((Category.comp_id _).trans (withRightMap_id b))).trans
    (withLeftMap_id _)

/-- Nothing changes if the numbers are equal. -/
theorem changeStrands_self : L.changeStrands θ a b c a b c = 𝟙 _ := by
  rw [changeStrands_trd, changeLeft_self]
  rfl

/-- **Nothing changes** if the numbers are equal. -/
theorem change_self (x : Fin 3 → ℕ) : L.change θ x x = 𝟙 _ :=
  L.changeStrands_self θ _ _ _

end ActedLine

variable {θ} (hθ : IsRibbon θ) (hA : Δ[A] ≫ μ[A] = 𝟙 A)
include hθ hA

/-- Strands end on the left. -/
theorem changeLeft_zero {l : A ⊗ M ⟶ M} (one_l : η[A] ▷ M ≫ l = (λ_ M).hom)
    (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) (n : ℕ) :
    changeLeft θ l n 0 = shrinkStrands θ l n := by
  by_cases h : n = 0
  · subst h
    rw [changeLeft_self, shrinkStrands_zero hθ one_l]
  · rw [changeLeft, dif_neg h]
    exact (congrArg (shrinkStrands θ l n ≫ ·)
      (congrArg Retract.i (retractLeft_zero hθ hA one_l mul_l))).trans (Category.comp_id _)

/-- Strands that begin on the left and end there again. -/
theorem changeLeft_zero_comp {l : A ⊗ M ⟶ M} (one_l : η[A] ▷ M ≫ l = (λ_ M).hom)
    (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) (n : ℕ) :
    changeLeft θ l 0 n ≫ changeLeft θ l n 0 = 𝟙 _ := by
  by_cases h : 0 = n
  · subst h
    rw [changeLeft_self, Category.comp_id]
  · rw [changeLeft_zero hθ hA one_l mul_l, changeLeft, dif_neg h, shrinkStrands_zero hθ one_l]
    exact (congrArg (· ≫ shrinkStrands θ l n) (Category.id_comp _)).trans
      (retractLeft hθ hA one_l mul_l n).retract

/-- **Strands that begin and end again** on the disc whose edge is left of the triangle of the line
without the vertex `j`, if there are no strands on the discs drawn before. -/
theorem ActedLine.IsMultimodule.change_comp_change {L : ActedLine A} (hL : L.IsMultimodule)
    {x x' : Fin 3 → ℕ} (j : Fin 3) (hj : x' j = 0) (hx' : ∀ i, i ≠ j → x' i = x i)
    (h2 : j ≠ 2 → x 2 = 0) (h0 : j = 1 → x 0 = 0) : L.change θ x' x ≫ L.change θ x x' = 𝟙 _ := by
  have key (a b c a' b' c' : ℕ) (h : (a' = 0 ∧ b' = b ∧ c' = c) ∨
      (a' = 0 ∧ a = 0 ∧ b' = 0 ∧ c' = c) ∨ (a' = 0 ∧ a = 0 ∧ b' = 0 ∧ b = 0 ∧ c' = 0)) :
      L.changeStrands θ a' b' c' a b c ≫ L.changeStrands θ a b c a' b' c' = 𝟙 _ := by
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [changeStrands_fst, changeStrands_fst, withLeftMap_comp, withRightMap_comp,
        changeRight_zero_comp hA (hL.right_one false) (hL.right_mul false), withRightMap_id,
        withLeftMap_id]
    · rw [changeStrands_snd, changeStrands_snd]
      exact (withLeftMap_comp _ _ _).trans ((congrArg (withLeftMap A · c') (changeRight_zero_comp hA
        (hL.add_zero.right_one true) (hL.add_zero.right_mul true) b)).trans (withLeftMap_id _))
    · rw [changeStrands_trd, changeStrands_trd]
      exact changeLeft_zero_comp hθ hA hL.add_zero.add_zero.one_left
        hL.add_zero.add_zero.mul_left c
  refine key _ _ _ _ _ _ ?_
  fin_cases j
  · exact Or.inr (Or.inl ⟨(hx' 2 (by decide)).trans (h2 (by decide)), h2 (by decide), hj,
      hx' 1 (by decide)⟩)
  · exact Or.inr (Or.inr ⟨(hx' 2 (by decide)).trans (h2 (by decide)), h2 (by decide),
      (hx' 0 (by decide)).trans (h0 rfl), h0 rfl, hj⟩)
  · exact Or.inl ⟨hj, hx' 0 (by decide), hx' 1 (by decide)⟩

end Change

end DefectTQFT

end
