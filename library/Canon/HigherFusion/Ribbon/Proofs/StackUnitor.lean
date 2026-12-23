import Canon.HigherFusion.Ribbon.Proofs.StackClasses
import Canon.HigherFusion.Ribbon.Proofs.StackSlides
import Canon.HigherFusion.Ribbon.Proofs.TensorUnitor

/-!
# The unit laws of stacking at vertices

Repeat an outer interval of a vertex in the second direction and cut at its middle.  One half is
empty and the other is a frame of the vertex of half the height of the whole one, so the slide
between them has the class of straight strands and the comparison of the words is that of the unit
law.

## Main results

* `HigherFusion.Ribbon.columnStack_leftUnitorAt`, `HigherFusion.Ribbon.columnStack_rightUnitorAt`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function HigherBord

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

/-- The right unit law from a comparison read through a slide of the long word. -/
theorem rightUnitor_of_slides {A X W Y Z : TangleB.FT} (u : 𝟙_ TangleB.FT = A)
    (ψ : X ⊗ A ⟶ X) (f : X ≅ Y) (v : A = W) (e : Y = Z) (w : Z = Y ⊗ W)
    (h : f.hom ⊗ₘ eqToHom v = ψ ≫ (f.hom ≫ eqToHom e) ≫ eqToHom w) :
    (ρ_ X).hom = (𝟙 X ⊗ₘ eqToHom u) ≫ ψ := by
  subst u v e
  simp only [eqToHom_refl, tensorHom_id, Category.comp_id, MonoidalCategory.whiskerRight_id] at h
  refine (cancel_mono f.hom).1 ?_
  simp only [eqToHom_refl, id_tensorHom_id, Category.id_comp]
  have hw : eqToHom w = (ρ_ Y).inv := rfl
  rw [hw, ← Category.assoc, ← Category.assoc, cancel_mono] at h
  exact h

/-- **The left unit law of stacking at vertices.** -/
theorem columnStack_leftUnitorAt (x : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌) 0) :
    columnStack.LeftUnitorAt columnStackUnit x := by
  let z : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋2⦌ ⦋0⦌) 0 :=
    x.reindex (secondSelect (SimplexCategory.σ (0 : Fin 2)) ⦋1⦌ ⦋0⦌)
  set J := x.I 1
  set c : ExtSimplex 0 → ℝ := middle J 0
  set V : ExtSimplex 0 → ℝ := fun p => J.b (Fin.last 1) p - J.a 0 p
  have hV : ∀ p, 0 < V p := fun p => sub_pos.2 (J.a_zero_lt_b_last p)
  have hc : ∀ p, c p ∈ Icc (J.a 0 p) (J.b 0 p) := fun p => (middle_mem J 0 p).1
  have hg : ∀ p, J.a (Fin.last 1) p ≤ c p + V p := fun p => by
    have := (hc p).1
    have := J.lt (Fin.last 1) p
    show J.a (Fin.last 1) p ≤ c p + (J.b (Fin.last 1) p - J.a 0 p)
    linarith
  have h : IsSplitAt (z.I 1) c V :=
    ⟨(isSmooth_frame J).2.2 0, (J.smooth_b _).sub (J.smooth_a 0), hV, hc,
      fun p => by show c p - V p ≤ J.b 0 p; linarith [hV p, (hc p).2], hg⟩
  have hsC : IsSpan (x.I 1) (c - V) (c + V) :=
    ⟨h.smooth.sub h.smooth_width, h.smooth.add h.smooth_width, h.spanRow.lt, h.le, h.ge⟩
  have hsB : IsSpan (x.I 1) c (c + V) :=
    ⟨h.smooth, h.smooth.add h.smooth_width, h.spanUpper.lt, fun p => (hc p).2, h.ge⟩
  let x₁ := x.reindex (secondSelect (SimplexCategory.δ (1 : Fin 2)) ⦋1⦌ ⦋0⦌)
  have hsA : IsSpan ((stackDegen x₁).I 1) (c - V) c :=
    ⟨h.smooth.sub h.smooth_width, h.smooth, h.spanLower.lt, h.le, fun p => (hc p).1⟩
  obtain ⟨a, P, S, hP⟩ := exists_straightened (stackDegen x₁) (rowFrame hsA)
  obtain ⟨b, Q, T, hQ⟩ := exists_straightened x (rowFrame hsB)
  have hempty := M_stackDegen x₁
  have ha : a = 0 := hP.eq_zero_of_empty hempty
  have v : endWord (stackDegen x₁) = wordObj S :=
    (endWord_eq_unit hempty).symm.trans (S.word_eq_nil ha).symm
  have e : wordObj T = wordObj (S.stack T) :=
    ((wordObj_stack S T).trans (congrArg (· ⊗ wordObj T) (S.word_eq_nil ha))).symm
  obtain ⟨d, hd, hd'⟩ := Straightening.exists_slidesFrame_stack_right (F := rowFrame hsB)
    (G := rowFrame hsC) ha S T hQ (by simp [rowFrame]) (by simp [rowFrame]) ⟨rfl, rfl⟩
  obtain rfl := eq_eqToHom_of_heq_strands (X := wordObj T) e hd'
  obtain ⟨f₂, hf₂⟩ := exists_standardSlide _ hP S
  obtain ⟨φ, hφ⟩ := exists_standardSlide _ hQ T
  obtain ⟨eA, eA', eB, eB', eC, eC'⟩ :
      (rowFrame hsA).left = h.lowerHalf.left ∧ (rowFrame hsA).width = h.lowerHalf.width ∧
      (rowFrame hsB).left = h.upperHalf.left ∧ (rowFrame hsB).width = h.upperHalf.width ∧
      (rowFrame hsC).left = h.longRow.left ∧ (rowFrame hsC).width = h.longRow.width := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext j p <;> fin_cases j <;> rfl
  have key := columnStack_at z (xa := stackDegen x₁) (xb := x) (xc := x)
    (vertexMap_vertexMap (P := stackLevels ⦋1⦌) (f := SimplexCategory.σ (0 : Fin 2))
      (g := SimplexCategory.δ (2 : Fin 3)) (f' := SimplexCategory.δ (1 : Fin 2))
      (g' := SimplexCategory.σ (0 : Fin 1)) (by decide) x)
    (vertexMap_id (P := stackLevels ⦋1⦌) (f := SimplexCategory.σ (0 : Fin 2))
      (g := SimplexCategory.δ (0 : Fin 3)) (by decide) x)
    (vertexMap_id (P := stackLevels ⦋1⦌) (f := SimplexCategory.σ (0 : Fin 2))
      (g := SimplexCategory.δ (1 : Fin 3)) (by decide) x)
    h (A := rowFrame hsA) (B := rowFrame hsB) (C := rowFrame hsC)
    ⟨eA, eA'⟩ ⟨eB, eB'⟩ ⟨eC, eC'⟩ hf₂ hφ (SlidesFrame.comp hφ hd)
  rw [hf₂.eq_eqToHom_of_empty hempty v] at key
  have := leftUnitor_of_slides (endWord_eq_unit hempty) _ φ v e (wordObj_stack S T) key
  refine this.trans (congrArg₂ (· ≫ ·) (congrArg (· ⊗ₘ 𝟙 (endWord x)) ?_) rfl)
  exact (Category.comp_id _).symm

/-- **The right unit law of stacking at vertices.** -/
theorem columnStack_rightUnitorAt (x : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌) 0) :
    columnStack.RightUnitorAt columnStackUnit x := by
  let z : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋2⦌ ⦋0⦌) 0 :=
    x.reindex (secondSelect (SimplexCategory.σ (1 : Fin 2)) ⦋1⦌ ⦋0⦌)
  set J := x.I 1
  set c : ExtSimplex 0 → ℝ := middle J (Fin.last 1)
  set V : ExtSimplex 0 → ℝ := fun p => J.b (Fin.last 1) p - J.a 0 p
  have hV : ∀ p, 0 < V p := fun p => sub_pos.2 (J.a_zero_lt_b_last p)
  have hc : ∀ p, c p ∈ Icc (J.a (Fin.last 1) p) (J.b (Fin.last 1) p) := fun p =>
    (middle_mem J (Fin.last 1) p).1
  have hl : ∀ p, c p - V p ≤ J.b 0 p := fun p => by
    have := (hc p).2
    have := J.lt 0 p
    show c p - (J.b (Fin.last 1) p - J.a 0 p) ≤ J.b 0 p
    linarith
  have h : IsSplitAt (z.I 1) c V :=
    ⟨(isSmooth_frame J).2.2 _, (J.smooth_b _).sub (J.smooth_a 0), hV, hc, hl,
      fun p => by show J.a (Fin.last 1) p ≤ c p + V p; linarith [hV p, (hc p).1]⟩
  have hsC : IsSpan (x.I 1) (c - V) (c + V) :=
    ⟨h.smooth.sub h.smooth_width, h.smooth.add h.smooth_width, h.spanRow.lt, h.le, h.ge⟩
  have hsA : IsSpan (x.I 1) (c - V) c :=
    ⟨h.smooth.sub h.smooth_width, h.smooth, h.spanLower.lt, h.le, fun p => (hc p).1⟩
  let x₀ := x.reindex (secondSelect (SimplexCategory.δ (0 : Fin 2)) ⦋1⦌ ⦋0⦌)
  have hsB : IsSpan ((stackDegen x₀).I 1) c (c + V) :=
    ⟨h.smooth, h.smooth.add h.smooth_width, h.spanUpper.lt, fun p => (hc p).2, h.ge⟩
  obtain ⟨a, P, S, hP⟩ := exists_straightened x (rowFrame hsA)
  obtain ⟨b, Q, T, hQ⟩ := exists_straightened (stackDegen x₀) (rowFrame hsB)
  have hempty := M_stackDegen x₀
  have hb : b = 0 := hQ.eq_zero_of_empty hempty
  have v : endWord (stackDegen x₀) = wordObj T :=
    (endWord_eq_unit hempty).symm.trans (T.word_eq_nil hb).symm
  have e : wordObj S = wordObj (S.stack T) :=
    (((S.word_stack T).trans (congrArg (S.word ++ ·) (T.word_eq_nil hb))).trans
      (List.append_nil _)).symm
  obtain ⟨d, hd, hd'⟩ := Straightening.exists_slidesFrame_stack_left (F := rowFrame hsA)
    (G := rowFrame hsC) hb S T hP (by simp [rowFrame]) (by simp [rowFrame]) ⟨rfl, rfl⟩
  obtain rfl := eq_eqToHom_of_heq_strands (X := wordObj S) e hd'
  obtain ⟨f₀, hf₀⟩ := exists_standardSlide _ hQ T
  obtain ⟨φ, hφ⟩ := exists_standardSlide _ hP S
  obtain ⟨eA, eA', eB, eB', eC, eC'⟩ :
      (rowFrame hsA).left = h.lowerHalf.left ∧ (rowFrame hsA).width = h.lowerHalf.width ∧
      (rowFrame hsB).left = h.upperHalf.left ∧ (rowFrame hsB).width = h.upperHalf.width ∧
      (rowFrame hsC).left = h.longRow.left ∧ (rowFrame hsC).width = h.longRow.width := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext j p <;> fin_cases j <;> rfl
  have key := columnStack_at z (xa := x) (xb := stackDegen x₀) (xc := x)
    (vertexMap_id (P := stackLevels ⦋1⦌) (f := SimplexCategory.σ (1 : Fin 2))
      (g := SimplexCategory.δ (2 : Fin 3)) (by decide) x)
    (vertexMap_vertexMap (P := stackLevels ⦋1⦌) (f := SimplexCategory.σ (1 : Fin 2))
      (g := SimplexCategory.δ (0 : Fin 3)) (f' := SimplexCategory.δ (0 : Fin 2))
      (g' := SimplexCategory.σ (0 : Fin 1)) (by decide) x)
    (vertexMap_id (P := stackLevels ⦋1⦌) (f := SimplexCategory.σ (1 : Fin 2))
      (g := SimplexCategory.δ (1 : Fin 3)) (by decide) x)
    h (A := rowFrame hsA) (B := rowFrame hsB) (C := rowFrame hsC)
    ⟨eA, eA'⟩ ⟨eB, eB'⟩ ⟨eC, eC'⟩ hφ hf₀ (SlidesFrame.comp hφ hd)
  rw [hf₀.eq_eqToHom_of_empty hempty v] at key
  have := rightUnitor_of_slides (endWord_eq_unit hempty) _ φ v e (wordObj_stack S T) key
  refine this.trans (congrArg₂ (· ≫ ·) (congrArg (𝟙 (endWord x) ⊗ₘ ·) ?_) rfl)
  exact (Category.comp_id _).symm

end HigherFusion.Ribbon

end
