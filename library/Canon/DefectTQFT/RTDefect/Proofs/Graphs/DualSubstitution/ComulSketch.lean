/-
The comultiplication and a vertex with one edge in one column.
-/
import Canon.DefectTQFT.FRS.Fragments
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.StraightSketch
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.ModelCrossing
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.ModelValue

/-!
# The comultiplication as a fragment of a network

A square coloured by the comultiplication and the fragment of a vertex and one edge, in which the
left leg of the vertex is joined to the line from below, have one value in a column.

## Main definitions

* `FieldTheoryResults.RTDefect.comulSquare`, `FieldTheoryResults.RTDefect.comulFragment`: the two sketches.

## Main results

* `FieldTheoryResults.RTDefect.readsAs_comulSquare`, `FieldTheoryResults.RTDefect.readsAs_comulFragment`: both read as
  the comultiplication.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj RibbonGraphB Set DefectTQFT.FRS
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

/-- The ribbons of the square of a comultiplication. -/
inductive ComulLine
  | inp
  | left
  | right
  deriving DecidableEq

instance : Fintype ComulLine :=
  ⟨{.inp, .left, .right}, fun r => by cases r <;> simp⟩

/-- The ribbons of the fragment of a comultiplication. -/
inductive ComulRibbon
  | inp
  | fanLeft
  | left
  | right
  deriving DecidableEq

instance : Fintype ComulRibbon :=
  ⟨{.inp, .fanLeft, .left, .right}, fun r => by cases r <;> simp⟩

/-- The rectangles of the fragment of a comultiplication. -/
inductive ComulCoupon
  | fan
  | edge
  deriving DecidableEq

instance : Fintype ComulCoupon :=
  ⟨{.fan, .edge}, fun r => by cases r <;> simp⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]

/-- The square of the comultiplication: the line left of both places `y` and `z` enters it from
below and the lines at these places leave it. -/
abbrev comulSquare (y z : ℝ) (hy : 0 < y) (hyz : y < z) (hz : z < 1) : StraightData A where
  Ribbon := ComulLine
  Coupon := Unit
  place
    | .inp => y / 3
    | .left => y
    | .right => z
  levels
    | .inp => (-2, 1 / 3)
    | _ => (2 / 3, 3)
  rect _ := ((y / 6, (1 + z) / 2), (1 / 3, 2 / 3))
  below _ := [.inp]
  above _ := [.left, .right]
  morph _ := Δ[A]
  place_mem r := by cases r <;> constructor <;> linarith
  place_injective r r' h := by cases r <;> cases r' <;> first | rfl | (exfalso; simp at h; linarith)
  levels_lt r := by cases r <;> norm_num
  rect_mem _ := ⟨by linarith, by linarith, by linarith, by norm_num⟩
  rect_disjoint c c' h := absurd (Subsingleton.elim c c') h
  below_end c r hr := by
    cases r <;> simp at hr
    refine ⟨rfl, ?_, ?_⟩ <;> simp only <;> linarith
  above_end c r hr := by
    cases r <;> simp at hr <;> refine ⟨rfl, ?_, ?_⟩ <;> simp only <;> linarith
  apart r _ := by cases r <;> simp
  below_sorted _ := by simp
  above_sorted _ := by simpa using hyz

/-- The fragment of the comultiplication: a vertex right of the line, with its left leg joined to
it by an edge. -/
abbrev comulFragment (y z : ℝ) (hy : 0 < y) (hyz : y < z) (hz : z < 1) : StraightData A where
  Ribbon := ComulRibbon
  Coupon := ComulCoupon
  place
    | .inp => y / 3
    | .fanLeft => 2 * y / 3
    | .left => y
    | .right => z
  levels
    | .inp => (-2, 7 / 10)
    | .fanLeft => (3 / 10, 7 / 10)
    | _ => (3 / 10, 3)
  rect
    | .fan => ((y / 2, (1 + z) / 2), (1 / 5, 3 / 10))
    | .edge => ((y / 6, 5 * y / 6), (7 / 10, 4 / 5))
  below
    | .fan => []
    | .edge => [.inp, .fanLeft]
  above
    | .fan => [.fanLeft, .left, .right]
    | .edge => []
  morph
    | .fan => vertexMorphism A
    | .edge => edgeMorphism A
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
  below_sorted c := by
    cases c <;> simp
    linarith
  above_sorted c := by
    cases c <;> simp
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith

variable (y z : ℝ) (hy : 0 < y) (hyz : y < z) (hz : z < 1)

/-- The windows of the square. -/
theorem isWindow_comulSquare : (comulSquare A y z hy hyz hz).sketch.IsWindow 0 1 := by
  refine StraightData.isWindow _ zero_lt_one (StraightData.isCut _ ?_ ?_)
    (StraightData.isCut _ ?_ ?_) fun r => ?_
  all_goals first
    | (intro r; cases r <;> simp <;> norm_num)
    | (cases r <;> simp)

/-- The levels between which the fragment has one rectangle. -/
def comulLevels : Set ℝ :=
  {0, 1 / 2, 1}

/-- The windows of the fragment. -/
theorem isWindow_comulFragment {s t : ℝ} (hs : s ∈ comulLevels) (ht : t ∈ comulLevels)
    (hst : s < t) : (comulFragment A y z hy hyz hz).sketch.IsWindow s t := by
  have hcut : ∀ x ∈ comulLevels, (comulFragment A y z hy hyz hz).sketch.IsCut x := fun x hx => by
    simp only [comulLevels, mem_insert_iff, mem_singleton_iff] at hx
    refine StraightData.isCut _ (fun r => ?_) fun c => ?_
    · rcases hx with rfl | rfl | rfl <;> cases r <;> simp <;> norm_num
    · rcases hx with rfl | rfl | rfl <;> cases c <;> simp <;> norm_num
  have h01 : ∀ x ∈ comulLevels, 0 ≤ x ∧ x ≤ 1 := fun x hx => by
    simp only [comulLevels, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  refine StraightData.isWindow _ hst (hcut s hs) (hcut t ht) fun r => ?_
  have := h01 s hs
  have := h01 t ht
  cases r <;> refine ⟨?_, ?_⟩ <;>
    first
      | (refine Or.inr ⟨.fan, ?_⟩; simp; done)
      | (refine Or.inr ⟨.edge, ?_⟩; simp; done)
      | (refine Or.inl (Or.inl ?_); linarith)
      | (refine Or.inl (Or.inr ?_); linarith)

/-- The square is one rectangle. -/
theorem isCouponSlab_comulSquare :
    (comulSquare A y z hy hyz hz).sketch.IsCouponSlab 0 1 () [] [] := by
  refine StraightData.isCouponSlab _ (by simp; norm_num) (fun _ => Or.inl rfl)
    (Or.inl (by simp)) (fun r => Or.inl ?_) (by simp) (by simp) (by simp)
  cases r <;> simp

/-- The rectangle of the vertex. -/
theorem isCouponSlab_comulFan :
    (comulFragment A y z hy hyz hz).sketch.IsCouponSlab 0 (1 / 2) .fan [.inp] [] := by
  refine StraightData.isCouponSlab _ (by simp; norm_num) (fun c => ?_)
    (Or.inr (by simp)) (fun r => ?_) ?_ ⟨by simp, ?_⟩ ⟨by simp, by simp⟩
  · cases c <;> simp <;> norm_num
  · cases r <;> simp
  · simp
    norm_num
  · simp
    linarith

/-- The rectangle of the edge. -/
theorem isCouponSlab_comulEdge :
    (comulFragment A y z hy hyz hz).sketch.IsCouponSlab (1 / 2) 1 .edge [] [.left, .right] := by
  refine StraightData.isCouponSlab _ (by simp; norm_num) (fun c => ?_)
    (Or.inl (by simp)) (fun r => ?_) ?_ ⟨by simp, by simp⟩ ⟨?_, ?_⟩
  · cases c <;> simp <;> norm_num
  · cases r <;> simp
  · simp
    norm_num
  · simp
    linarith
  · simp
    refine ⟨?_, ?_⟩ <;> linarith

/-- The left leg of a vertex joined to a line gives the comultiplication. -/
theorem comulFragment_eq :
    A ◁ tripod A ⊗≫ pairing A ▷ (A ⊗ A) ⊗≫ 𝟙 (A ⊗ A) =
      𝟙 (A ⊗ 𝟙_ C) ⊗≫ Δ[A] ⊗≫ 𝟙 (A ⊗ A) := by
  rw [tripod]
  calc _ = A ◁ copairing A ⊗≫ (((A ⊗ A) ◁ Δ[A]) ≫ pairing A ▷ (A ⊗ A)) ⊗≫ 𝟙 (A ⊗ A) := by
        monoidal
    _ = A ◁ copairing A ⊗≫ (pairing A ▷ A ≫ 𝟙_ C ◁ Δ[A]) ⊗≫ 𝟙 (A ⊗ A) := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (A ◁ copairing A ≫ (α_ A A A).inv ≫ pairing A ▷ A) ⊗≫ Δ[A] ⊗≫ 𝟙 (A ⊗ A) := by
        monoidal
    _ = _ := by
        rw [whiskerLeft_copairing_pairing]
        monoidal

variable [RightRigidCategory C]

/-- The value of the square. -/
theorem slabHom_comulSquare :
    (comulSquare A y z hy hyz hz).sketch.slabHom () [] [] =
      ((ρ_ A).hom ≫ Δ[A] ≫ A ◁ (ρ_ A).inv : A ⊗ 𝟙_ C ⟶ A ⊗ (A ⊗ 𝟙_ C)) := by
  show (A ◁ (λ_ (𝟙_ C)).inv ≫ (α_ A (𝟙_ C) (𝟙_ C)).inv) ≫
    ((tensorListIso signedObj [(A, true)]).inv ≫ 𝟙 _ ≫ Δ[A] ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(A, true), (A, true)]).hom) ▷ 𝟙_ C ≫
    ((α_ A (A ⊗ 𝟙_ C) (𝟙_ C)).hom ≫ A ◁ ((α_ A (𝟙_ C) (𝟙_ C)).hom ≫ A ◁ (λ_ (𝟙_ C)).hom)) = _
  rw [(tensorListIso_small A A).2.1, (tensorListIso_small A A).2.2.1]
  monoidal

/-- The value of the window of the vertex. -/
theorem slabHom_comulFan :
    (comulFragment A y z hy hyz hz).sketch.slabHom .fan [.inp] [] =
      (A ◁ ((λ_ _).inv ≫ tripod A ▷ 𝟙_ C ≫ (α_ A (A ⊗ A) _).hom ≫ A ◁ (α_ A A _).hom) :
        A ⊗ 𝟙_ C ⟶ A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C)))) := by
  show A ◁ ((λ_ _).inv ≫
    (𝟙 _ ≫ 𝟙 _ ≫ tripod A ≫ 𝟙 _ ≫
      (tensorListIso signedObj [(A, true), (A, true), (A, true)]).hom) ▷ 𝟙_ C ≫
    ((α_ A (A ⊗ (A ⊗ 𝟙_ C)) (𝟙_ C)).hom ≫ A ◁ ((α_ A (A ⊗ 𝟙_ C) (𝟙_ C)).hom ≫
      A ◁ ((α_ A (𝟙_ C) (𝟙_ C)).hom ≫ A ◁ (λ_ (𝟙_ C)).hom)))) = _
  rw [tensorListIso_three]
  monoidal

/-- The value of the window of the edge. -/
theorem slabHom_comulEdge :
    (comulFragment A y z hy hyz hz).sketch.slabHom .edge [] [.left, .right] =
      ((α_ A A _).inv ≫ pairing A ▷ (A ⊗ (A ⊗ 𝟙_ C)) ≫ (λ_ _).hom :
        A ⊗ (A ⊗ (A ⊗ (A ⊗ 𝟙_ C))) ⟶ A ⊗ (A ⊗ 𝟙_ C)) := by
  show (A ◁ (A ◁ (λ_ (A ⊗ (A ⊗ 𝟙_ C))).inv ≫
      (α_ A (𝟙_ C) (A ⊗ (A ⊗ 𝟙_ C))).inv) ≫ (α_ A (A ⊗ 𝟙_ C) _).inv) ≫
    ((tensorListIso signedObj [(A, true), (A, true)]).inv ≫ 𝟙 _ ≫ pairing A ≫ 𝟙 _ ≫ 𝟙 _) ▷
      (A ⊗ (A ⊗ 𝟙_ C)) ≫ (λ_ _).hom = _
  rw [(tensorListIso_small A A).2.2.2]
  monoidal

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- **The square reads as the comultiplication.** -/
theorem readsAs_comulSquare :
    (comulSquare A y z hy hyz hz).sketch.ReadsAs hθ 0 1 (w := [(A, true)])
      (w' := [(A, true), (A, true)])
      ((ρ_ A).hom ≫ Δ[A] ≫ A ◁ (ρ_ A).inv : A ⊗ 𝟙_ C ⟶ A ⊗ (A ⊗ 𝟙_ C)) := by
  rw [← slabHom_comulSquare A y z hy hyz hz]
  exact GraphSketch.IsCouponSlab.readsAs hθ (isCouponSlab_comulSquare A y z hy hyz hz)
    (isWindow_comulSquare A y z hy hyz hz)

/-- **The fragment reads as the comultiplication.** -/
theorem readsAs_comulFragment :
    (comulFragment A y z hy hyz hz).sketch.ReadsAs hθ 0 1 (w := [(A, true)])
      (w' := [(A, true), (A, true)])
      ((ρ_ A).hom ≫ Δ[A] ≫ A ◁ (ρ_ A).inv : A ⊗ 𝟙_ C ⟶ A ⊗ (A ⊗ 𝟙_ C)) := by
  set S := (comulFragment A y z hy hyz hz).sketch
  have win := fun {s t} => isWindow_comulFragment A y z hy hyz hz (s := s) (t := t)
  have h1 : S.ReadsAs hθ 0 (1 / 2) _ :=
    GraphSketch.IsCouponSlab.readsAs hθ (isCouponSlab_comulFan A y z hy hyz hz)
      (win (by simp [comulLevels]) (by simp [comulLevels]) (by norm_num))
  have h2 : S.ReadsAs hθ 0 1 _ := h1.comp hθ (GraphSketch.IsCouponSlab.readsAs hθ
      (isCouponSlab_comulEdge A y z hy hyz hz)
      (win (by simp [comulLevels]) (by simp [comulLevels]) (by norm_num)))
    (win (s := 0) (t := 1) (by simp [comulLevels]) (by simp [comulLevels]) (by norm_num))
  refine cast (congrArg (fun φ => S.ReadsAs hθ 0 1 φ) ?_) h2
  show (comulFragment A y z hy hyz hz).sketch.slabHom .fan [.inp] [] ≫
    (comulFragment A y z hy hyz hz).sketch.slabHom .edge [] [.left, .right] = _
  rw [slabHom_comulFan, slabHom_comulEdge]
  calc _ = 𝟙 (A ⊗ 𝟙_ C) ⊗≫ (A ◁ tripod A ⊗≫ pairing A ▷ (A ⊗ A) ⊗≫ 𝟙 (A ⊗ A)) ⊗≫
        𝟙 (A ⊗ (A ⊗ 𝟙_ C)) := by monoidal
    _ = _ := by
        rw [comulFragment_eq]
        monoidal

end FieldTheoryResults.RTDefect

end
