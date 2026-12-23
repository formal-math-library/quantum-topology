import Canon.HigherFusion.Ribbon.Proofs.EmptyLevels
import Canon.HigherFusion.Ribbon.Proofs.MovedSlides
import Canon.HigherFusion.Ribbon.Proofs.TensorClasses

/-!
# The left unit law of the tensor product at vertices

Repeat the first interval of a vertex and split at its middle.  The left half is empty and the
right half is a frame of the vertex that has half the width of the whole one, so the slide between
them only moves the straightening and the comparison of the words is that of the unit law.

## Main results

* `HigherFusion.Ribbon.Straightening.isMovedBy_juxtapose_right`: the right block of a
  juxtaposition.
* `HigherFusion.Ribbon.columnTensor_leftUnitorAt`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function HigherBord

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

variable {m n : ℕ}

/-- Next to no points a straightening is moved into the right half. -/
theorem Straightening.isMovedBy_juxtapose_right {P : PointConfig m} {Q : PointConfig n}
    (hm : m = 0) (S : Straightening P) (T : Straightening Q) :
    T.IsMovedBy ((S.juxtapose T).rescale (c := 1 / 2) one_half_pos) (1 / 2) (1 / 2) := by
  subst hm
  have hc : ∀ i, Fin.cast (Nat.zero_add n).symm i = Fin.natAdd 0 i := fun i => Fin.ext (by simp)
  refine ⟨one_half_pos, (Nat.zero_add n).symm, fun i s => ?_, fun i => ?_⟩ <;> rw [hc]
  · simp only [rescale, juxtapose, EndMoves.juxtapose, Fin.addCases_right, halfPoint,
      Prod.mk.injEq]
    exact ⟨⟨by ring, trivial⟩, by ring, trivial⟩
  · simp only [PointConfig.rescale, PointConfig.juxtapose, Fin.addCases_right]

/-- A slide of an empty vertex out of its standard frame is an equality of empty words. -/
theorem StandardSlide.eq_eqToHom_of_empty {a b : SimplexCategory}
    {y : OrientedTangSimplex (columnLevel a b ⦋0⦌) 0} {G : BoxFrame y.I} {P : PointConfig m}
    {S : Straightening P} {f : endWord y ⟶ wordObj S} (hy : y.M = ∅)
    (hf : StandardSlide y G S f) (e : endWord y = wordObj S) : f = eqToHom e := by
  refine eq_eqToHom_of_heq_strands e ((IsEndsClass.heq_strands_of_empty hf.2
    ((endData y).hasConfig.eq_zero_of_empty hy) (hf.hasConfig.2.eq_zero_of_empty hy)
    (eq_empty_of_forall_notMem fun _ hz => hy.subset hz.1)).trans ?_)
  exact congr_arg_heq FramedHom.strands (endWord_eq_unit hy)

/-- The unit law from a comparison read through a slide of the long word. -/
theorem leftUnitor_of_slides {A X W Y Z : TangleB.FT} (u : 𝟙_ TangleB.FT = A)
    (ψ : A ⊗ X ⟶ X) (f : X ≅ Y) (v : A = W) (e : Y = Z) (w : Z = W ⊗ Y)
    (h : eqToHom v ⊗ₘ f.hom = ψ ≫ (f.hom ≫ eqToHom e) ≫ eqToHom w) :
    (λ_ X).hom = (eqToHom u ⊗ₘ 𝟙 X) ≫ ψ := by
  subst u v e
  simp only [eqToHom_refl, id_tensorHom, Category.comp_id, MonoidalCategory.id_whiskerLeft] at h
  refine (cancel_mono f.hom).1 ?_
  simp only [eqToHom_refl, id_tensorHom_id, Category.id_comp]
  have hw : (λ_ Y).inv = 𝟙 Y := rfl
  rwa [hw, Category.comp_id] at h

/-- **The left unit law at vertices.** -/
theorem columnTensor_leftUnitorAt (x : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌) 0) :
    columnTensor.LeftUnitorAt columnTensorUnit x := by
  let z : OrientedTangSimplex (columnLevel ⦋2⦌ ⦋1⦌ ⦋0⦌) 0 :=
    x.reindex (firstSelect (SimplexCategory.σ (0 : Fin 2)) ⦋1⦌ ⦋0⦌)
  set J := x.I 0
  set c : ExtSimplex 0 → ℝ := middle J 0
  set V : ExtSimplex 0 → ℝ := fun p => J.b (Fin.last 1) p - J.a 0 p
  have hV : ∀ p, 0 < V p := fun p => sub_pos.2 (J.a_zero_lt_b_last p)
  have hc : ∀ p, c p ∈ Icc (J.a 0 p) (J.b 0 p) := fun p => (middle_mem J 0 p).1
  have hg : ∀ p, J.a (Fin.last 1) p ≤ c p + V p := fun p => by
    have := (hc p).1
    have := J.lt (Fin.last 1) p
    show J.a (Fin.last 1) p ≤ c p + (J.b (Fin.last 1) p - J.a 0 p)
    linarith
  have h : IsSplitAt (z.I 0) c V :=
    ⟨(isSmooth_frame J).2.2 0, (J.smooth_b _).sub (J.smooth_a 0), hV, hc,
      fun p => by show c p - V p ≤ J.b 0 p; linarith [hV p, (hc p).2], hg⟩
  have hsC : IsSpan (x.I 0) (c - V) (c + V) :=
    ⟨h.smooth.sub h.smooth_width, h.smooth.add h.smooth_width, h.span.lt, h.le, h.ge⟩
  have hsB : IsSpan (x.I 0) c (c + V) :=
    ⟨h.smooth, h.smooth.add h.smooth_width,
      fun p => by simp only [Pi.add_apply]; linarith [hV p], fun p => (hc p).2, h.ge⟩
  let x₁ := x.reindex (firstSelect (SimplexCategory.δ (1 : Fin 2)) ⦋1⦌ ⦋0⦌)
  have hsA : IsSpan ((tensorDegen x₁).I 0) (c - V) c :=
    ⟨h.smooth.sub h.smooth_width, h.smooth,
      fun p => by simp only [Pi.sub_apply]; linarith [hV p], h.le, fun p => (hc p).1⟩
  obtain ⟨a, P, S, hP⟩ := exists_straightened (tensorDegen x₁) (spanFrame hsA)
  obtain ⟨b, Q, T, hQ⟩ := exists_straightened x (spanFrame hsB)
  have hempty := M_tensorDegen x₁
  have ha : a = 0 := hP.eq_zero_of_empty hempty
  have hmv := Straightening.isMovedBy_juxtapose_right ha S T
  have e : wordObj T = wordObj ((S.juxtapose T).rescale (c := 1 / 2) one_half_pos) :=
    hmv.word_eq.symm
  obtain ⟨d, hd, hd'⟩ := hmv.exists_slidesFrame (F := spanFrame hsB) (G := spanFrame hsC) hQ
    (by simp [spanFrame]; ring) (by simp [spanFrame]; ring) ⟨rfl, rfl⟩
  obtain rfl := eq_eqToHom_of_heq_strands (X := wordObj T) e hd'
  obtain ⟨f₂, hf₂⟩ := exists_standardSlide _ hP S
  obtain ⟨φ, hφ⟩ := exists_standardSlide _ hQ T
  have v : endWord (tensorDegen x₁) = wordObj S :=
    (endWord_eq_unit hempty).symm.trans (S.word_eq_nil ha).symm
  obtain ⟨eA, eA', eB, eB', eC, eC'⟩ :
      (spanFrame hsA).left = h.leftHalf.left ∧ (spanFrame hsA).width = h.leftHalf.width ∧
      (spanFrame hsB).left = h.rightHalf.left ∧ (spanFrame hsB).width = h.rightHalf.width ∧
      (spanFrame hsC).left = h.long.left ∧ (spanFrame hsC).width = h.long.width := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext j p <;> fin_cases j <;> rfl
  have key := columnTensor_at z (xa := tensorDegen x₁) (xb := x) (xc := x)
    (vertexMap_vertexMap (P := tensorLevels ⦋1⦌) (f := SimplexCategory.σ (0 : Fin 2))
      (g := SimplexCategory.δ (2 : Fin 3)) (f' := SimplexCategory.δ (1 : Fin 2))
      (g' := SimplexCategory.σ (0 : Fin 1)) (by decide) x)
    (vertexMap_id (P := tensorLevels ⦋1⦌) (f := SimplexCategory.σ (0 : Fin 2))
      (g := SimplexCategory.δ (0 : Fin 3)) (by decide) x)
    (vertexMap_id (P := tensorLevels ⦋1⦌) (f := SimplexCategory.σ (0 : Fin 2))
      (g := SimplexCategory.δ (1 : Fin 3)) (by decide) x)
    h (A := spanFrame hsA) (B := spanFrame hsB) (C := spanFrame hsC)
    ⟨eA, eA'⟩ ⟨eB, eB'⟩ ⟨eC, eC'⟩ hf₂ hφ (SlidesFrame.comp hφ hd)
  rw [hf₂.eq_eqToHom_of_empty hempty v] at key
  have := leftUnitor_of_slides (endWord_eq_unit hempty) _ φ v e (wordObj_split S T) key
  refine this.trans (congrArg₂ (· ≫ ·) (congrArg (· ⊗ₘ 𝟙 (endWord x)) ?_) rfl)
  exact (Category.comp_id _).symm

end HigherFusion.Ribbon

end
