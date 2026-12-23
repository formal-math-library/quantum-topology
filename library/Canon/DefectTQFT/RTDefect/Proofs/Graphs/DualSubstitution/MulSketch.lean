/-
The multiplication and a vertex with two edges in one column.
-/
import Canon.DefectTQFT.FRS.Fragments
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.StraightSketch
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.ModelCrossing
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.ModelValue

/-!
# The multiplication as a fragment of a network

A square coloured by the multiplication and the fragment of a vertex and two edges, in which the
outer legs of the vertex are joined to the two lines from below, have one value in a column.

## Main definitions

* `FieldTheoryResults.RTDefect.mulSquare`, `FieldTheoryResults.RTDefect.mulFragment`: the two sketches.

## Main results

* `FieldTheoryResults.RTDefect.readsAs_mulSquare`, `FieldTheoryResults.RTDefect.readsAs_mulFragment`: both read as
  the multiplication.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj RibbonGraphB Set DefectTQFT.FRS
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

/-- The ribbons of the square of a multiplication. -/
inductive MulLine
  | left
  | right
  | out
  deriving DecidableEq

/-- The ribbons of the fragment of a multiplication. -/
inductive MulRibbon
  | left
  | right
  | fanLeft
  | out
  | fanRight
  deriving DecidableEq

/-- The rectangles of the fragment of a multiplication. -/
inductive MulCoupon
  | fan
  | edgeLeft
  | edgeRight
  deriving DecidableEq

instance : Fintype MulLine :=
  ⟨{.left, .right, .out}, fun r => by cases r <;> simp⟩

instance : Fintype MulRibbon :=
  ⟨{.left, .right, .fanLeft, .out, .fanRight}, fun r => by cases r <;> simp⟩

instance : Fintype MulCoupon :=
  ⟨{.fan, .edgeLeft, .edgeRight}, fun r => by cases r <;> simp⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]

/-- The square of the multiplication: the lines at `a` and `b` enter it from below and the one in
the middle between them leaves it. -/
abbrev mulSquare (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) : StraightData A where
  Ribbon := MulLine
  Coupon := Unit
  place
    | .left => a
    | .right => b
    | .out => (a + b) / 2
  levels
    | .out => (2 / 3, 3)
    | _ => (-2, 1 / 3)
  rect _ := ((a / 2, (1 + b) / 2), (1 / 3, 2 / 3))
  below _ := [.left, .right]
  above _ := [.out]
  morph _ := μ[A]
  place_mem r := by cases r <;> constructor <;> linarith
  place_injective r r' h := by cases r <;> cases r' <;> first | rfl | (exfalso; simp at h; linarith)
  levels_lt r := by cases r <;> norm_num
  rect_mem _ := ⟨by linarith, by linarith, by linarith, by norm_num⟩
  rect_disjoint c c' h := absurd (Subsingleton.elim c c') h
  below_end c r hr := by
    cases r <;> simp at hr <;> refine ⟨rfl, ?_, ?_⟩ <;> simp only <;> linarith
  above_end c r hr := by
    cases r <;> simp at hr
    refine ⟨rfl, ?_, ?_⟩ <;> simp only <;> linarith
  apart r _ := by cases r <;> simp
  below_sorted _ := by simpa using hab
  above_sorted _ := by simp

/-- The fragment of the multiplication: a vertex between the two lines, with its outer legs
joined to them by two edges, one above the other. -/
abbrev mulFragment (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) : StraightData A where
  Ribbon := MulRibbon
  Coupon := MulCoupon
  place
    | .left => a
    | .right => b
    | .fanLeft => (3 * a + b) / 4
    | .out => (a + b) / 2
    | .fanRight => (a + 3 * b) / 4
  levels
    | .left => (-2, 3 / 5)
    | .right => (-2, 3 / 4)
    | .fanLeft => (3 / 10, 3 / 5)
    | .out => (3 / 10, 3)
    | .fanRight => (3 / 10, 3 / 4)
  rect
    | .fan => (((7 * a + b) / 8, (a + 7 * b) / 8), (1 / 5, 3 / 10))
    | .edgeLeft => ((a / 2, (5 * a + 3 * b) / 8), (3 / 5, 13 / 20))
    | .edgeRight => (((3 * a + 5 * b) / 8, (1 + b) / 2), (3 / 4, 4 / 5))
  below
    | .fan => []
    | .edgeLeft => [.left, .fanLeft]
    | .edgeRight => [.fanRight, .right]
  above
    | .fan => [.fanLeft, .out, .fanRight]
    | _ => []
  morph
    | .fan => vertexMorphism A
    | .edgeLeft => edgeMorphism A
    | .edgeRight => edgeMorphism A
  place_mem r := by cases r <;> constructor <;> linarith
  place_injective r r' h := by cases r <;> cases r' <;> first | rfl | (exfalso; simp at h; linarith)
  levels_lt r := by cases r <;> norm_num
  rect_mem c := by
    cases c <;> exact ⟨by linarith, by linarith, by linarith, by norm_num⟩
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
    cases c <;> simp
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith

variable (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1)

/-- The windows of the square. -/
theorem isWindow_mulSquare : (mulSquare A a b ha hab hb).sketch.IsWindow 0 1 := by
  refine StraightData.isWindow _ zero_lt_one (StraightData.isCut _ ?_ ?_)
    (StraightData.isCut _ ?_ ?_) fun r => ?_
  all_goals first
    | (intro r; cases r <;> simp <;> norm_num)
    | (cases r <;> simp)

/-- The levels between which the fragment has one rectangle. -/
def mulLevels : Set ℝ :=
  {0, 1 / 2, 7 / 10, 1}

/-- The windows of the fragment. -/
theorem isWindow_mulFragment {s t : ℝ} (hs : s ∈ mulLevels) (ht : t ∈ mulLevels) (hst : s < t) :
    (mulFragment A a b ha hab hb).sketch.IsWindow s t := by
  have hcut : ∀ x ∈ mulLevels, (mulFragment A a b ha hab hb).sketch.IsCut x := fun x hx => by
    simp only [mulLevels, mem_insert_iff, mem_singleton_iff] at hx
    refine StraightData.isCut _ (fun r => ?_) fun c => ?_
    · rcases hx with rfl | rfl | rfl | rfl <;> cases r <;> simp <;> norm_num
    · rcases hx with rfl | rfl | rfl | rfl <;> cases c <;> simp <;> norm_num
  have h01 : ∀ x ∈ mulLevels, 0 ≤ x ∧ x ≤ 1 := fun x hx => by
    simp only [mulLevels, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  refine StraightData.isWindow _ hst (hcut s hs) (hcut t ht) fun r => ?_
  have := h01 s hs
  have := h01 t ht
  cases r <;> refine ⟨?_, ?_⟩ <;> simp only [mulFragment] <;>
    first
      | (refine Or.inr ⟨.fan, ?_⟩; simp; done)
      | (refine Or.inr ⟨.edgeLeft, ?_⟩; simp; done)
      | (refine Or.inr ⟨.edgeRight, ?_⟩; simp; done)
      | (refine Or.inl (Or.inl ?_); linarith)
      | (refine Or.inl (Or.inr ?_); linarith)

/-- The square is one rectangle. -/
theorem isCouponSlab_mulSquare :
    (mulSquare A a b ha hab hb).sketch.IsCouponSlab 0 1 () [] [] := by
  refine StraightData.isCouponSlab _ (by simp; norm_num) (fun _ => Or.inl rfl)
    (Or.inl (by simp)) (fun r => Or.inl ?_) (by simp) (by simp) (by simp)
  cases r <;> simp

/-- The rectangle of the vertex. -/
theorem isCouponSlab_mulFan :
    (mulFragment A a b ha hab hb).sketch.IsCouponSlab 0 (1 / 2) .fan [.left] [.right] := by
  refine StraightData.isCouponSlab _ (by simp; norm_num) (fun c => ?_)
    (Or.inr (by simp)) (fun r => ?_) ?_ ⟨by simp, ?_⟩ ⟨by simp, ?_⟩
  · cases c <;> simp <;> norm_num
  · cases r <;> simp
  · simp
    norm_num
  · simp
    linarith
  · simp
    linarith

/-- The rectangle of the left edge. -/
theorem isCouponSlab_mulEdgeLeft :
    (mulFragment A a b ha hab hb).sketch.IsCouponSlab (1 / 2) (7 / 10) .edgeLeft []
      [.out, .fanRight, .right] := by
  refine StraightData.isCouponSlab _ (by simp; norm_num) (fun c => ?_)
    (Or.inl (by simp)) (fun r => ?_) ?_ ⟨by simp, by simp⟩ ⟨?_, ?_⟩
  · cases c <;> simp <;> norm_num
  · cases r <;> simp
  · simp
    norm_num
  · simp
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
  · simp
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The rectangle of the right edge. -/
theorem isCouponSlab_mulEdgeRight :
    (mulFragment A a b ha hab hb).sketch.IsCouponSlab (7 / 10) 1 .edgeRight [.out] [] := by
  refine StraightData.isCouponSlab _ (by simp; norm_num) (fun c => ?_)
    (Or.inl (by simp)) (fun r => ?_) ?_ ⟨by simp, ?_⟩ ⟨by simp, by simp⟩
  · cases c <;> simp <;> norm_num
  · cases r <;> simp <;> norm_num
  · simp
    norm_num
  · simp
    linarith

/-- The outer legs of a vertex joined to two lines give the multiplication. -/
theorem mulFragment_eq :
    A ◁ tripod A ▷ A ⊗≫ pairing A ▷ (A ⊗ A ⊗ A) ⊗≫ A ◁ pairing A ⊗≫
      𝟙 A = 𝟙 (A ⊗ 𝟙_ C ⊗ A) ⊗≫ μ[A] ⊗≫ 𝟙 A := by
  rw [tripod]
  calc _ = A ◁ copairing A ▷ A ⊗≫
        (((A ⊗ A) ◁ (Δ[A] ▷ A)) ≫ pairing A ▷ ((A ⊗ A) ⊗ A)) ⊗≫ A ◁ pairing A ⊗≫ 𝟙 A := by
        monoidal
    _ = A ◁ copairing A ▷ A ⊗≫
        (pairing A ▷ (A ⊗ A) ≫ 𝟙_ C ◁ (Δ[A] ▷ A)) ⊗≫ A ◁ pairing A ⊗≫ 𝟙 A := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (A ◁ copairing A ≫ (α_ A A A).inv ≫ pairing A ▷ A) ▷ A ⊗≫
        (Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ pairing A) ⊗≫ 𝟙 A := by monoidal
    _ = _ := by
        rw [DefectTQFT.FrobeniusNetwork.whiskerLeft_copairing_pairing,
          DefectTQFT.FrobeniusNetwork.comul_whiskerRight_pairing]
        monoidal

variable [RightRigidCategory C]

/-- The value of the square. -/
theorem slabHom_mulSquare :
    (mulSquare A a b ha hab hb).sketch.slabHom () [] [] =
      (A ◁ (ρ_ A).hom ≫ μ[A] ≫ (ρ_ A).inv : A ⊗ (A ⊗ 𝟙_ C) ⟶ A ⊗ 𝟙_ C) := by
  show (A ◁ (A ◁ (λ_ (𝟙_ C)).inv ≫ (α_ A (𝟙_ C) (𝟙_ C)).inv) ≫ (α_ A (A ⊗ 𝟙_ C) _).inv) ≫
    ((tensorListIso signedObj [(A, true), (A, true)]).inv ≫ 𝟙 _ ≫ μ[A] ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(A, true)]).hom) ▷ 𝟙_ C ≫
    ((α_ A (𝟙_ C) (𝟙_ C)).hom ≫ A ◁ (λ_ (𝟙_ C)).hom) = _
  rw [(tensorListIso_small A A).1, (tensorListIso_small A A).2.2.2]
  monoidal

/-- The value of the window of the vertex. -/
theorem slabHom_mulFan :
    (mulFragment A a b ha hab hb).sketch.slabHom .fan [.left] [.right] =
      (A ◁ ((λ_ _).inv ≫ tripod A ▷ (A ⊗ 𝟙_ C) ≫ (α_ A (A ⊗ A) _).hom ≫ A ◁ (α_ A A _).hom) :
        A ⊗ (A ⊗ 𝟙_ C) ⟶ A ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))))) := by
  show A ◁ ((λ_ _).inv ≫
    (𝟙 _ ≫ 𝟙 _ ≫ tripod A ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(A, true), (A, true), (A, true)]).hom) ▷ (A ⊗ 𝟙_ C) ≫
    ((α_ A (A ⊗ (A ⊗ 𝟙_ C)) (A ⊗ 𝟙_ C)).hom ≫ A ◁ ((α_ A (A ⊗ 𝟙_ C) (A ⊗ 𝟙_ C)).hom ≫
      A ◁ ((α_ A (𝟙_ C) (A ⊗ 𝟙_ C)).hom ≫ A ◁ (λ_ (A ⊗ 𝟙_ C)).hom)))) = _
  rw [tensorListIso_three]
  monoidal

/-- The value of the window of the left edge. -/
theorem slabHom_mulEdgeLeft :
    (mulFragment A a b ha hab hb).sketch.slabHom .edgeLeft [] [.out, .fanRight, .right] =
      ((α_ A A _).inv ≫ pairing A ▷ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))) ≫ (λ_ _).hom :
        A ⊗ (A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))) ⟶ A ⊗ (A ⊗ (A ⊗ 𝟙_ C))) := by
  show (A ◁ (A ◁ (λ_ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))).inv ≫
      (α_ A (𝟙_ C) (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))).inv) ≫ (α_ A (A ⊗ 𝟙_ C) _).inv) ≫
    ((tensorListIso signedObj [(A, true), (A, true)]).inv ≫ 𝟙 _ ≫ pairing A ≫ 𝟙 _ ≫ 𝟙 _) ▷
      (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))) ≫ (λ_ _).hom = _
  rw [(tensorListIso_small A A).2.2.2]
  monoidal

/-- The value of the window of the right edge. -/
theorem slabHom_mulEdgeRight :
    (mulFragment A a b ha hab hb).sketch.slabHom .edgeRight [.out] [] =
      (A ◁ ((α_ A A _).inv ≫ pairing A ▷ 𝟙_ C ≫ (λ_ _).hom) :
        A ⊗ (A ⊗ (A ⊗ 𝟙_ C)) ⟶ A ⊗ 𝟙_ C) := by
  show A ◁ ((A ◁ (A ◁ (λ_ (𝟙_ C)).inv ≫ (α_ A (𝟙_ C) (𝟙_ C)).inv) ≫
      (α_ A (A ⊗ 𝟙_ C) _).inv) ≫
    ((tensorListIso signedObj [(A, true), (A, true)]).inv ≫ 𝟙 _ ≫ pairing A ≫ 𝟙 _ ≫ 𝟙 _) ▷
      𝟙_ C ≫ (λ_ _).hom) = _
  rw [(tensorListIso_small A A).2.2.2]
  monoidal

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- **The square reads as the multiplication.** -/
theorem readsAs_mulSquare :
    (mulSquare A a b ha hab hb).sketch.ReadsAs hθ 0 1 (w := [(A, true), (A, true)])
      (w' := [(A, true)]) (A ◁ (ρ_ A).hom ≫ μ[A] ≫ (ρ_ A).inv : A ⊗ (A ⊗ 𝟙_ C) ⟶ A ⊗ 𝟙_ C) := by
  rw [← slabHom_mulSquare A a b ha hab hb]
  exact GraphSketch.IsCouponSlab.readsAs hθ (isCouponSlab_mulSquare A a b ha hab hb)
    (isWindow_mulSquare A a b ha hab hb)

/-- **The fragment reads as the multiplication.** -/
theorem readsAs_mulFragment :
    (mulFragment A a b ha hab hb).sketch.ReadsAs hθ 0 1 (w := [(A, true), (A, true)])
      (w' := [(A, true)]) (A ◁ (ρ_ A).hom ≫ μ[A] ≫ (ρ_ A).inv : A ⊗ (A ⊗ 𝟙_ C) ⟶ A ⊗ 𝟙_ C) := by
  set S := (mulFragment A a b ha hab hb).sketch
  have win := fun {s t} => isWindow_mulFragment A a b ha hab hb (s := s) (t := t)
  have h1 : S.ReadsAs hθ 0 (1 / 2) _ :=
    GraphSketch.IsCouponSlab.readsAs hθ (isCouponSlab_mulFan A a b ha hab hb)
      (win (by simp [mulLevels]) (by simp [mulLevels]) (by norm_num))
  have h2 := h1.comp hθ (GraphSketch.IsCouponSlab.readsAs hθ
      (isCouponSlab_mulEdgeLeft A a b ha hab hb)
      (win (by simp [mulLevels]) (by simp [mulLevels]) (by norm_num)))
    (win (s := 0) (t := 7 / 10) (by simp [mulLevels]) (by simp [mulLevels]) (by norm_num))
  have h3 : S.ReadsAs hθ 0 1 _ := h2.comp hθ (GraphSketch.IsCouponSlab.readsAs hθ
      (isCouponSlab_mulEdgeRight A a b ha hab hb)
      (win (by simp [mulLevels]) (by simp [mulLevels]) (by norm_num)))
    (win (s := 0) (t := 1) (by simp [mulLevels]) (by simp [mulLevels]) (by norm_num))
  refine cast (congrArg (fun φ => S.ReadsAs hθ 0 1 φ) ?_) h3
  show (((mulFragment A a b ha hab hb).sketch.slabHom .fan [.left] [.right] ≫
    (mulFragment A a b ha hab hb).sketch.slabHom .edgeLeft [] [.out, .fanRight, .right]) ≫
    (mulFragment A a b ha hab hb).sketch.slabHom .edgeRight [.out] []) = _
  rw [slabHom_mulFan, slabHom_mulEdgeLeft, slabHom_mulEdgeRight]
  calc _ = 𝟙 (A ⊗ (A ⊗ 𝟙_ C)) ⊗≫
        (A ◁ tripod A ▷ A ⊗≫ pairing A ▷ (A ⊗ A ⊗ A) ⊗≫ A ◁ pairing A ⊗≫ 𝟙 A) ⊗≫
          𝟙 (A ⊗ 𝟙_ C) := by monoidal
    _ = _ := by
        rw [mulFragment_eq]
        monoidal

end FieldTheoryResults.RTDefect

end
