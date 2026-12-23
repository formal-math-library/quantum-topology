/-
The copairing and a bubble of two vertices in one column.
-/
import Canon.DefectTQFT.FRS.Fragments
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.Values
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Network

/-!
# The copairing as a bubble

A rectangle coloured by the copairing, from which two lines rise, and a bubble of two vertices,
whose inner legs are joined by two nested edges, have one value in a column when the algebra is
separable.

## Main definitions

* `FieldTheoryResults.RTDefect.cupSquare`, `FieldTheoryResults.RTDefect.bubbleFragment`: the two sketches.

## Main results

* `FieldTheoryResults.RTDefect.isSubstitute_cup`: the substitution.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj RibbonGraphB Set DefectTQFT.FRS
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

/-- The lines of the square of a copairing. -/
inductive CupLine
  | left
  | right
  deriving DecidableEq

/-- The ribbons of a bubble, from left to right. -/
inductive BubbleRibbon
  | left
  | outerLeft
  | innerLeft
  | innerRight
  | outerRight
  | right
  deriving DecidableEq

/-- The rectangles of a bubble. -/
inductive BubbleCoupon
  | fanLeft
  | fanRight
  | inner
  | outer
  deriving DecidableEq

instance : Fintype CupLine :=
  ⟨{.left, .right}, fun r => by cases r <;> simp⟩

instance : Fintype BubbleRibbon :=
  ⟨{.left, .outerLeft, .innerLeft, .innerRight, .outerRight, .right},
    fun r => by cases r <;> simp⟩

instance : Fintype BubbleCoupon :=
  ⟨{.fanLeft, .fanRight, .inner, .outer}, fun r => by cases r <;> simp⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]

/-- The square of the copairing: two lines rise from it at the places `a` and `b`. -/
abbrev cupSquare (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) : StraightData A where
  Ribbon := CupLine
  Coupon := Unit
  place
    | .left => a
    | .right => b
  levels _ := (2 / 3, 3)
  rect _ := ((a / 2, (1 + b) / 2), (1 / 3, 2 / 3))
  below _ := []
  above _ := [.left, .right]
  morph _ := copairing A
  place_mem r := by cases r <;> constructor <;> linarith
  place_injective r r' h := by cases r <;> cases r' <;> first | rfl | (exfalso; simp at h; linarith)
  levels_lt _ := by norm_num
  rect_mem _ := ⟨by linarith, by linarith, by linarith, by norm_num⟩
  rect_disjoint c c' h := absurd (Subsingleton.elim c c') h
  below_end c r hr := by simp at hr
  above_end c r hr := by
    cases r <;> refine ⟨rfl, ?_, ?_⟩ <;> simp only <;> linarith
  apart r _ := by cases r <;> simp
  below_sorted _ := by simp
  above_sorted _ := by simpa using hab

/-- The bubble: two vertices, whose inner legs are joined by an edge and by another above it, and
whose outer legs rise at the places `a` and `b`. -/
abbrev bubbleFragment (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) : StraightData A where
  Ribbon := BubbleRibbon
  Coupon := BubbleCoupon
  place
    | .left => a
    | .outerLeft => (4 * a + b) / 5
    | .innerLeft => (3 * a + 2 * b) / 5
    | .innerRight => (2 * a + 3 * b) / 5
    | .outerRight => (a + 4 * b) / 5
    | .right => b
  levels
    | .left => (3 / 20, 3)
    | .outerLeft => (3 / 20, 17 / 20)
    | .innerLeft => (3 / 20, 3 / 5)
    | .innerRight => (2 / 5, 3 / 5)
    | .outerRight => (2 / 5, 17 / 20)
    | .right => (2 / 5, 3)
  rect
    | .fanLeft => ((a / 2, (11 * a + 9 * b) / 20), (1 / 10, 3 / 20))
    | .fanRight => (((9 * a + 11 * b) / 20, (1 + b) / 2), (7 / 20, 2 / 5))
    | .inner => (((7 * a + 3 * b) / 10, (3 * a + 7 * b) / 10), (3 / 5, 13 / 20))
    | .outer => (((9 * a + b) / 10, (a + 9 * b) / 10), (17 / 20, 9 / 10))
  below
    | .inner => [.innerLeft, .innerRight]
    | .outer => [.outerLeft, .outerRight]
    | _ => []
  above
    | .fanLeft => [.left, .outerLeft, .innerLeft]
    | .fanRight => [.innerRight, .outerRight, .right]
    | _ => []
  morph
    | .fanLeft => vertexMorphism A
    | .fanRight => vertexMorphism A
    | .inner => edgeMorphism A
    | .outer => edgeMorphism A
  place_mem r := by cases r <;> constructor <;> linarith
  place_injective r r' h := by cases r <;> cases r' <;> first | rfl | (exfalso; simp at h; linarith)
  levels_lt r := by cases r <;> norm_num
  rect_mem c := by cases c <;> exact ⟨by linarith, by linarith, by linarith, by norm_num⟩
  rect_disjoint c c' h := by
    cases c <;> cases c' <;> first | exact absurd rfl h | norm_num
  below_end c r hr := by
    cases c <;> cases r <;> simp at hr <;> refine ⟨rfl, ?_, ?_⟩ <;> simp only <;> linarith
  above_end c r hr := by
    cases c <;> cases r <;> simp at hr <;> refine ⟨rfl, ?_, ?_⟩ <;> simp only <;> linarith
  apart r c := by
    cases r <;> cases c <;> simp <;> norm_num <;>
      first
        | (left; linarith)
        | (right; linarith)
  below_sorted c := by cases c <;> simp <;> linarith
  above_sorted c := by
    cases c <;> simp <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith

variable (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1)

/-- The windows of the square. -/
theorem isWindow_cupSquare : (cupSquare A a b ha hab hb).sketch.IsWindow 0 1 := by
  refine StraightData.isWindow _ zero_lt_one (StraightData.isCut _ ?_ ?_)
    (StraightData.isCut _ ?_ ?_) fun r => ?_
  all_goals first
    | (intro r; cases r <;> simp <;> norm_num)
    | (cases r <;> simp)

/-- The levels between which the bubble has one rectangle. -/
def bubbleLevels : Set ℝ :=
  {0, 1 / 4, 1 / 2, 3 / 4, 1}

/-- The windows of the bubble. -/
theorem isWindow_bubbleFragment {s t : ℝ} (hs : s ∈ bubbleLevels) (ht : t ∈ bubbleLevels)
    (hst : s < t) : (bubbleFragment A a b ha hab hb).sketch.IsWindow s t := by
  have hcut : ∀ x ∈ bubbleLevels, (bubbleFragment A a b ha hab hb).sketch.IsCut x := fun x hx => by
    simp only [bubbleLevels, mem_insert_iff, mem_singleton_iff] at hx
    refine StraightData.isCut _ (fun r => ?_) fun c => ?_
    · rcases hx with rfl | rfl | rfl | rfl | rfl <;> cases r <;> simp <;> norm_num
    · rcases hx with rfl | rfl | rfl | rfl | rfl <;> cases c <;> simp <;> norm_num
  have h01 : ∀ x ∈ bubbleLevels, 0 ≤ x ∧ x ≤ 1 := fun x hx => by
    simp only [bubbleLevels, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine StraightData.isWindow _ hst (hcut s hs) (hcut t ht) fun r => ?_
  have := h01 s hs
  have := h01 t ht
  cases r <;> refine ⟨?_, ?_⟩ <;>
    first
      | (refine Or.inr ⟨.fanLeft, ?_⟩; simp; done)
      | (refine Or.inr ⟨.fanRight, ?_⟩; simp; done)
      | (refine Or.inr ⟨.inner, ?_⟩; simp; done)
      | (refine Or.inr ⟨.outer, ?_⟩; simp; done)
      | (refine Or.inl (Or.inr ?_); linarith)

/-- The square is one rectangle. -/
theorem isCouponSlab_cupSquare :
    (cupSquare A a b ha hab hb).sketch.IsCouponSlab 0 1 () [] [] := by
  refine StraightData.isCouponSlab _ (by simp; norm_num) (fun _ => Or.inl rfl)
    (Or.inr (by simp)) (fun r => Or.inl ?_) (by simp) (by simp) (by simp)
  cases r <;> simp

/-- The rectangle of the left vertex. -/
theorem isCouponSlab_fanLeft :
    (bubbleFragment A a b ha hab hb).sketch.IsCouponSlab 0 (1 / 4) .fanLeft [] [] := by
  refine StraightData.isCouponSlab _ (by simp; norm_num) (fun c => ?_)
    (Or.inr (by simp)) (fun r => ?_) (by simp) (by simp) (by simp)
  · cases c <;> simp <;> norm_num
  · cases r <;> simp <;> norm_num

/-- The rectangle of the right vertex. -/
theorem isCouponSlab_fanRight :
    (bubbleFragment A a b ha hab hb).sketch.IsCouponSlab (1 / 4) (1 / 2) .fanRight
      [.left, .outerLeft, .innerLeft] [] := by
  refine StraightData.isCouponSlab _ (by simp; norm_num) (fun c => ?_)
    (Or.inr (by simp)) (fun r => ?_) ?_ ⟨?_, ?_⟩ ⟨by simp, by simp⟩
  · cases c <;> simp <;> norm_num
  · cases r <;> simp
  · simp
    norm_num
  · simp
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  · simp
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The rectangle of the inner edge. -/
theorem isCouponSlab_inner :
    (bubbleFragment A a b ha hab hb).sketch.IsCouponSlab (1 / 2) (3 / 4) .inner
      [.left, .outerLeft] [.outerRight, .right] := by
  refine StraightData.isCouponSlab _ (by simp; norm_num) (fun c => ?_)
    (Or.inl (by simp)) (fun r => ?_) ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · cases c <;> simp <;> norm_num
  · cases r <;> simp
  · simp
    norm_num
  · simp
    linarith
  · simp
    refine ⟨?_, ?_⟩ <;> linarith
  · simp
    linarith
  · simp
    refine ⟨?_, ?_⟩ <;> linarith

/-- The rectangle of the outer edge. -/
theorem isCouponSlab_outer :
    (bubbleFragment A a b ha hab hb).sketch.IsCouponSlab (3 / 4) 1 .outer [.left] [.right] := by
  refine StraightData.isCouponSlab _ (by simp; norm_num) (fun c => ?_)
    (Or.inl (by simp)) (fun r => ?_) ?_ ⟨by simp, ?_⟩ ⟨by simp, ?_⟩
  · cases c <;> simp <;> norm_num
  · cases r <;> simp <;> norm_num
  · simp
    norm_num
  · simp
    linarith
  · simp
    linarith

/-- The first leg of a copairing split and joined again. -/
theorem bubble_eq (hA : Δ[A] ≫ μ[A] = 𝟙 A) :
    tripod A ⊗≫ A ◁ A ◁ (A ◁ tripod A ⊗≫ pairing A ▷ (A ⊗ A) ⊗≫ 𝟙 (A ⊗ A)) ⊗≫
      A ◁ pairing A ▷ A ⊗≫ 𝟙 (A ⊗ A) = copairing A ⊗≫ 𝟙 (A ⊗ A) := by
  rw [comulFragment_eq, tripod]
  calc _ = copairing A ⊗≫ A ◁ Δ[A] ⊗≫
        A ◁ (A ◁ Δ[A] ≫ (α_ A A A).inv ≫ pairing A ▷ A) ⊗≫ 𝟙 (A ⊗ A) := by monoidal
    _ = copairing A ⊗≫ A ◁ (Δ[A] ≫ μ[A]) ⊗≫ 𝟙 (A ⊗ A) := by
        rw [whiskerLeft_comul_pairing]
        monoidal
    _ = _ := by
        rw [hA]
        monoidal

variable [RightRigidCategory C]

/-- The value of the square. -/
theorem slabHom_cupSquare :
    (cupSquare A a b ha hab hb).sketch.slabHom () [] [] =
      (copairing A ≫ A ◁ (ρ_ A).inv : 𝟙_ C ⟶ A ⊗ (A ⊗ 𝟙_ C)) := by
  show (λ_ (𝟙_ C)).inv ≫ (𝟙 _ ≫ 𝟙 _ ≫ copairing A ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(A, true), (A, true)]).hom) ▷ 𝟙_ C ≫
    ((α_ A (A ⊗ 𝟙_ C) (𝟙_ C)).hom ≫ A ◁ ((α_ A (𝟙_ C) (𝟙_ C)).hom ≫ A ◁ (λ_ (𝟙_ C)).hom)) = _
  rw [(tensorListIso_small A A).2.2.1]
  monoidal

/-- The value of the window of the left vertex. -/
theorem slabHom_fanLeft :
    (bubbleFragment A a b ha hab hb).sketch.slabHom .fanLeft [] [] =
      (tripod A ≫ A ◁ A ◁ (ρ_ A).inv : 𝟙_ C ⟶ A ⊗ (A ⊗ (A ⊗ 𝟙_ C))) := by
  show (λ_ (𝟙_ C)).inv ≫ (𝟙 _ ≫ 𝟙 _ ≫ tripod A ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(A, true), (A, true), (A, true)]).hom) ▷ 𝟙_ C ≫
    ((α_ A (A ⊗ (A ⊗ 𝟙_ C)) (𝟙_ C)).hom ≫ A ◁ ((α_ A (A ⊗ 𝟙_ C) (𝟙_ C)).hom ≫
      A ◁ ((α_ A (𝟙_ C) (𝟙_ C)).hom ≫ A ◁ (λ_ (𝟙_ C)).hom))) = _
  rw [tensorListIso_three]
  monoidal

/-- The value of the window of the right vertex. -/
theorem slabHom_fanRight :
    (bubbleFragment A a b ha hab hb).sketch.slabHom .fanRight
        [.left, .outerLeft, .innerLeft] [] =
      (A ◁ A ◁ A ◁ (tripod A ≫ A ◁ A ◁ (ρ_ A).inv) :
        A ⊗ (A ⊗ (A ⊗ 𝟙_ C)) ⟶ A ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))))) := by
  show A ◁ A ◁ A ◁ ((λ_ (𝟙_ C)).inv ≫ (𝟙 _ ≫ 𝟙 _ ≫ tripod A ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(A, true), (A, true), (A, true)]).hom) ▷ 𝟙_ C ≫
    ((α_ A (A ⊗ (A ⊗ 𝟙_ C)) (𝟙_ C)).hom ≫ A ◁ ((α_ A (A ⊗ 𝟙_ C) (𝟙_ C)).hom ≫
      A ◁ ((α_ A (𝟙_ C) (𝟙_ C)).hom ≫ A ◁ (λ_ (𝟙_ C)).hom)))) = _
  rw [tensorListIso_three]
  monoidal

/-- The value of the window of the inner edge. -/
theorem slabHom_inner :
    (bubbleFragment A a b ha hab hb).sketch.slabHom .inner [.left, .outerLeft]
        [.outerRight, .right] =
      (A ◁ A ◁ ((α_ A A _).inv ≫ pairing A ▷ (A ⊗ (A ⊗ 𝟙_ C)) ≫ (λ_ _).hom) :
        A ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))))) ⟶ A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))) := by
  show A ◁ A ◁ ((A ◁ (A ◁ (λ_ (A ⊗ (A ⊗ 𝟙_ C))).inv ≫
      (α_ A (𝟙_ C) (A ⊗ (A ⊗ 𝟙_ C))).inv) ≫ (α_ A (A ⊗ 𝟙_ C) _).inv) ≫
    ((tensorListIso signedObj [(A, true), (A, true)]).inv ≫ 𝟙 _ ≫ pairing A ≫ 𝟙 _ ≫ 𝟙 _) ▷
      (A ⊗ (A ⊗ 𝟙_ C)) ≫ (λ_ _).hom) = _
  rw [(tensorListIso_small A A).2.2.2]
  monoidal

/-- The value of the window of the outer edge. -/
theorem slabHom_outer :
    (bubbleFragment A a b ha hab hb).sketch.slabHom .outer [.left] [.right] =
      (A ◁ ((α_ A A _).inv ≫ pairing A ▷ (A ⊗ 𝟙_ C) ≫ (λ_ _).hom) :
        A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))) ⟶ A ⊗ (A ⊗ 𝟙_ C)) := by
  show A ◁ ((A ◁ (A ◁ (λ_ (A ⊗ 𝟙_ C)).inv ≫ (α_ A (𝟙_ C) (A ⊗ 𝟙_ C)).inv) ≫
      (α_ A (A ⊗ 𝟙_ C) _).inv) ≫
    ((tensorListIso signedObj [(A, true), (A, true)]).inv ≫ 𝟙 _ ≫ pairing A ≫ 𝟙 _ ≫ 𝟙 _) ▷
      (A ⊗ 𝟙_ C) ≫ (λ_ _).hom) = _
  rw [(tensorListIso_small A A).2.2.2]
  monoidal

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- **The square reads as the copairing.** -/
theorem readsAs_cupSquare :
    (cupSquare A a b ha hab hb).sketch.ReadsAs hθ 0 1 (w := [])
      (w' := [(A, true), (A, true)])
      (copairing A ≫ A ◁ (ρ_ A).inv : 𝟙_ C ⟶ A ⊗ (A ⊗ 𝟙_ C)) := by
  rw [← slabHom_cupSquare A a b ha hab hb]
  exact GraphSketch.IsCouponSlab.readsAs hθ (isCouponSlab_cupSquare A a b ha hab hb)
    (isWindow_cupSquare A a b ha hab hb)

/-- **The bubble reads as the copairing**, the algebra being separable. -/
theorem readsAs_bubbleFragment (hA : Δ[A] ≫ μ[A] = 𝟙 A) :
    (bubbleFragment A a b ha hab hb).sketch.ReadsAs hθ 0 1 (w := [])
      (w' := [(A, true), (A, true)])
      (copairing A ≫ A ◁ (ρ_ A).inv : 𝟙_ C ⟶ A ⊗ (A ⊗ 𝟙_ C)) := by
  set S := (bubbleFragment A a b ha hab hb).sketch
  have win := fun {s t} => isWindow_bubbleFragment A a b ha hab hb (s := s) (t := t)
  have h1 : S.ReadsAs hθ 0 (1 / 4) _ :=
    GraphSketch.IsCouponSlab.readsAs hθ (isCouponSlab_fanLeft A a b ha hab hb)
      (win (by simp [bubbleLevels]) (by simp [bubbleLevels]) (by norm_num))
  have h2 := h1.comp hθ (GraphSketch.IsCouponSlab.readsAs hθ
      (isCouponSlab_fanRight A a b ha hab hb)
      (win (by simp [bubbleLevels]) (by simp [bubbleLevels]) (by norm_num)))
    (win (s := 0) (t := 1 / 2) (by simp [bubbleLevels]) (by simp [bubbleLevels]) (by norm_num))
  have h3 := h2.comp hθ (GraphSketch.IsCouponSlab.readsAs hθ
      (isCouponSlab_inner A a b ha hab hb)
      (win (by simp [bubbleLevels]) (by simp [bubbleLevels]) (by norm_num)))
    (win (s := 0) (t := 3 / 4) (by simp [bubbleLevels]) (by simp [bubbleLevels]) (by norm_num))
  have h4 : S.ReadsAs hθ 0 1 _ := h3.comp hθ (GraphSketch.IsCouponSlab.readsAs hθ
      (isCouponSlab_outer A a b ha hab hb)
      (win (by simp [bubbleLevels]) (by simp [bubbleLevels]) (by norm_num)))
    (win (s := 0) (t := 1) (by simp [bubbleLevels]) (by simp [bubbleLevels]) (by norm_num))
  refine cast (congrArg (fun φ => S.ReadsAs hθ 0 1 φ) ?_) h4
  show (((bubbleFragment A a b ha hab hb).sketch.slabHom .fanLeft [] [] ≫
    (bubbleFragment A a b ha hab hb).sketch.slabHom .fanRight
      [.left, .outerLeft, .innerLeft] []) ≫
    (bubbleFragment A a b ha hab hb).sketch.slabHom .inner [.left, .outerLeft]
      [.outerRight, .right]) ≫
    (bubbleFragment A a b ha hab hb).sketch.slabHom .outer [.left] [.right] = _
  rw [slabHom_fanLeft, slabHom_fanRight, slabHom_inner, slabHom_outer]
  calc _ = (tripod A ⊗≫ A ◁ A ◁ (A ◁ tripod A ⊗≫ pairing A ▷ (A ⊗ A) ⊗≫ 𝟙 (A ⊗ A)) ⊗≫
        A ◁ pairing A ▷ A ⊗≫ 𝟙 (A ⊗ A)) ≫ A ◁ (ρ_ A).inv := by monoidal
    _ = _ := by
        rw [bubble_eq A hA]
        monoidal

/-- **A square of the copairing may become a bubble.** -/
theorem isSubstitute_cup (hA : Δ[A] ≫ μ[A] = 𝟙 A) :
    IsSubstitute hθ (cupSquare A a b ha hab hb).sketch
      (bubbleFragment A a b ha hab hb).sketch where
  window := isWindow_cupSquare A a b ha hab hb
  window' := isWindow_bubbleFragment A a b ha hab hb (by simp [bubbleLevels])
    (by simp [bubbleLevels]) zero_lt_one
  still := by
    constructor <;> refine StraightData.isStill _ fun r => ?_ <;> cases r <;> norm_num
  still' := by
    constructor <;> refine StraightData.isStill _ fun r => ?_ <;> cases r <;> norm_num
  low := by
    rw [StraightData.row_pts, StraightData.row_pts]
    refine le_antisymm ?_ ?_ <;> rintro _ ⟨r, ⟨h1, -⟩, rfl⟩ <;> cases r <;> norm_num at h1
  high := by
    rw [StraightData.row_pts, StraightData.row_pts]
    refine le_antisymm ?_ ?_ <;> rintro _ ⟨r, ⟨h1, h2⟩, rfl⟩ <;> cases r <;>
      (try norm_num at h1) <;> (try norm_num at h2)
    exacts [⟨.left, by constructor <;> norm_num, rfl⟩, ⟨.right, by constructor <;> norm_num, rfl⟩,
      ⟨.left, by constructor <;> norm_num, rfl⟩, ⟨.right, by constructor <;> norm_num, rfl⟩]
  value := ⟨_, _, _, readsAs_cupSquare A a b ha hab hb hθ,
    readsAs_bubbleFragment A a b ha hab hb hθ hA⟩

end FieldTheoryResults.RTDefect

end
