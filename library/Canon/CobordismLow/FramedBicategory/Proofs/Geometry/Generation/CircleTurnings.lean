import Canon.CobordismLow.Framed.Bicategory
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.CurveFramingIso
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.SeamTurning
import Canon.Lemmas.CobordismLow.Profiles

/-!
# Turning one of two circles turns along its seam

The uniform turning of the first circle `f ≫ g`, followed by a further closed bordism, turns along
the seam of `f`; the uniform turning of `f ≫ g` preceded by a bordism turns along the seam of `g`.

## Main results

* `CobordismLow.exists_isSeamTurning_whiskerRight`: the seam of the first factor.
* `CobordismLow.exists_isSeamTurning_whiskerLeft`: the seam of the last factor.
-/

open Set Topology Filter CategoryTheory
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface FramedBordism

variable {X Y : FramedPoints}

/-- A family turning along a seam is one after reading it on an equal bordism. -/
theorem IsSeamTurning.congr {W Z : FramedPoints} {M M' : FramedBordism W Z}
    {e : ℤ → FramedTwoCell M M} {A : FramedSurface} {J : Set ℝ} (h : IsSeamTurning e A J)
    (hM : M' = M) : IsSeamTurning
      (fun k ↦ eqToHom hM ≫ (e k : M ⟶ M) ≫ eqToHom hM.symm) A J := by
  subst hM
  simpa using h

/-- The turning of a circle followed by a closed bordism turns along the seam of the first factor
of the circle. -/
theorem exists_isSeamTurning_whiskerRight (hX : X.carrier = ∅) (f : FramedBordism X Y)
    (g : FramedBordism Y X) (D : FramedBordism X X) :
    ∃ η₀ > 0, ∀ η ∈ Ioc 0 η₀, IsSeamTurning
      (fun k ↦ FramedTwoCell.whiskerRight (rotationHom hX hX (f.comp g) k) D)
      f.toSurface (Iio (f.length + η)) := by
  set C := f.comp g
  obtain ⟨δC, hδC, hCX, hCY⟩ := C.exists_collar
  obtain ⟨δD, hδD, hDX, -⟩ := D.exists_collar
  obtain ⟨δ, hδ, hf, -⟩ := f.exists_agreeOn_comp (g.comp D)
  obtain ⟨δ', hδ', hf', -⟩ := f.exists_agreeOn_comp g
  obtain ⟨δ'', hδ'', hC, -⟩ := C.exists_agreeOn_comp D
  obtain ⟨v, hv, -, hv0, hv1, -⟩ :=
    exists_step (show C.length - δC / 2 < C.length by linarith) (zero_le_one' ℝ)
  have hCempty : ∀ q ∈ C.toSurface.carrier, q.2.1 ≤ C.length - δC := fun q hq ↦
    le_of_not_gt fun h ↦ by
      have := (hCY q h).1.1 hq
      simp [FramedPoints.sheet, hX] at this
  have hDempty : ∀ q ∈ (D.toSurface.translate 0 C.length).carrier, C.length + δD ≤ q.2.1 :=
    fun q hq ↦ le_of_not_gt fun h ↦ by
      rw [mem_translate, sub_zero] at hq
      have := (hDX _ (show q.2.1 - C.length < δD by linarith)).1.1 hq
      simp [FramedPoints.sheet, hX] at this
  have hside : ∀ q ∈ (C.comp D).toSurface.carrier,
      (q.2.1 ≤ C.length - δC ∧ q ∈ C.toSurface.carrier) ∨ C.length + δD ≤ q.2.1 := fun q hq ↦ by
    rcases le_or_gt q.2.1 C.length with h | h
    · have hq' := ((C.agreeOn_comp_of_le D) q h).1.1 hq
      exact .inl ⟨hCempty q hq', hq'⟩
    · exact .inr (hDempty q ((C.agreeOn_comp_of_gt D q h).1.1 hq))
  set w : ℝ → ℝ := fun t ↦ 1 - v t
  have hw : (C.comp D).IsIntegralWeight w := ⟨contDiff_const.sub hv, fun q hq ↦
    (hside q hq).elim (fun h ↦ ⟨1, by simp [w, hv0 _ (show q.2.1 ≤ C.length - δC / 2 by
      linarith [h.1])]⟩)
      fun h ↦ ⟨0, by simp [w, hv1 _ (show C.length ≤ q.2.1 by linarith)]⟩⟩
  have hends : ∃ a b, 0 < a ∧ ∀ q ∈ (C.comp D).toSurface.carrier,
      (q.2.1 < a ∨ b < q.2.1) → w q.2.1 = 0 :=
    let ⟨a, b, ha, h⟩ := (C.comp D).exists_ends_empty hX hX
    ⟨a, b, ha, fun q hq hab ↦ absurd hab (h q hq)⟩
  have hmk : ∀ k, FramedTwoCell.mk ((C.comp D).turningAt hw hends k 0) =
      FramedTwoCell.whiskerRight (rotationHom hX hX C k) D := fun k ↦ by
    refine (FramedTwoCell.whiskerRight_mk (isWhiskerRight_turning C D
      (contDiff_rotationAngle k).contDiffOn (contDiff_weightedTurnAt hw.1 k 0).contDiffOn rfl rfl
      rfl rfl (η := min δC δD / 2) (half_pos (lt_min hδC hδD)) (fun q hq h ↦ ?_) (fun q hq h ↦ ?_)
      fun q hq h ↦ ?_)).symm
    · linarith [hCempty q hq, min_le_left δC δD]
    · rcases hside q hq with h' | h'
      · rw [weightedTurnAt_zero]
        simp [weightedTurn, w, hv0 _ (show q.2.1 ≤ C.length - δC / 2 by linarith [h'.1]),
          isWholeTurn_zero]
      · linarith [min_le_right δC δD]
    · rcases hside q hq with h' | h'
      · linarith [h'.1, min_le_left δC δD]
      · rw [weightedTurnAt_zero]
        simp [weightedTurn, w, hv1 _ (show C.length ≤ q.2.1 by linarith), isWholeTurn_zero]
  refine ⟨min (min δ δ') δD, lt_min (lt_min hδ hδ') hδD, fun η hη ↦ ?_⟩
  have hη' := hη.2
  simp only [le_min_iff] at hη'
  have hMA : AgreeOn {q | q.2.1 ∈ Iio (f.length + η)} (C.comp D).toSurface f.toSurface := by
    rw [congrArg FramedBordism.toSurface (f.comp_assoc g D)]
    exact hf.mono fun q (hq : q.2.1 < f.length + η) ↦ show q.2.1 < f.length + δ
      by linarith [hη'.1.1]
  simp only [← hmk]
  refine isSeamTurning_of_weight _ hw hends f.isHeightInvariant isOpen_Iio hMA fun x hx hxJ ↦ ?_
  have hxJ' : x.1 < f.length + η := hxJ
  rcases hside ((0 : ℝ), x) ((hMA ((0 : ℝ), x) hxJ).1.2 hx) with h | h
  · simp [w, hv0 _ (show x.1 ≤ C.length - δC / 2 by linarith [h.1])]
  · have hlen : C.length = f.length + g.length := rfl
    linarith [h, g.length_nonneg]

/-- The turning of a circle preceded by a bordism turns along the seam of the last factor. -/
theorem exists_isSeamTurning_whiskerLeft (hX : X.carrier = ∅) (g : FramedBordism Y X)
    (f : FramedBordism X Y) (hf : 0 < f.length) :
    ∃ η₀ > 0, ∀ η ∈ Ioc 0 η₀, IsSeamTurning
      (fun k ↦ FramedTwoCell.whiskerLeft g (rotationHom hX hX (f.comp g) k))
      (g.toSurface.translate 0 (g.comp f).length) (Ioi ((g.comp f).length - η)) := by
  set C := f.comp g
  obtain ⟨δC, hδC, hCX, hCY⟩ := C.exists_collar
  obtain ⟨δg, hδg, -, hgX⟩ := g.exists_collar
  obtain ⟨δ, hδ, -, hg⟩ := (g.comp f).exists_agreeOn_comp g
  obtain ⟨v, hv, -, hv0, hv1, -⟩ :=
    exists_step (show g.length + δC / 4 < g.length + δC / 2 by linarith) (zero_le_one' ℝ)
  have hside : ∀ q ∈ (g.comp C).toSurface.carrier, q.2.1 ≤ g.length - δg ∨
      (g.length + δC ≤ q.2.1 ∧ q.2.1 ≤ g.length + C.length - δC) := fun q hq ↦ by
    refine (le_or_gt q.2.1 g.length).imp (fun h ↦ le_of_not_gt fun h' ↦ ?_) fun h ↦ ?_
    · have := (hgX q h').1.1 ((g.agreeOn_comp_of_le C q h).1.1 hq)
      simp [FramedPoints.sheet, hX] at this
    have hq' := (g.agreeOn_comp_of_gt C q h).1.1 hq
    rw [mem_translate, sub_zero] at hq'
    refine ⟨le_of_not_gt fun h' ↦ ?_, le_of_not_gt fun h' ↦ ?_⟩
    · have := (hCX _ (show q.2.1 - g.length < δC by linarith)).1.1 hq'
      simp [FramedPoints.sheet, hX] at this
    · have := (hCY _ (show C.length - δC < q.2.1 - g.length by linarith)).1.1 hq'
      simp [FramedPoints.sheet, hX] at this
  have hw : (g.comp C).IsIntegralWeight v := ⟨hv, fun q hq ↦
    (hside q hq).elim (fun h ↦ ⟨0, by simp [hv0 _ (show q.2.1 ≤ g.length + δC / 4 by linarith)]⟩)
      fun h ↦ ⟨1, by simp [hv1 _ (show g.length + δC / 2 ≤ q.2.1 by linarith [h.1])]⟩⟩
  have hends : ∃ a b, 0 < a ∧ ∀ q ∈ (g.comp C).toSurface.carrier,
      (q.2.1 < a ∨ b < q.2.1) → v q.2.1 = 0 := by
    refine ⟨g.length + δC / 4, g.length + C.length, by linarith [g.length_nonneg],
      fun q hq h ↦ h.elim (fun h ↦ hv0 _ h.le) fun h ↦ ?_⟩
    rcases hside q hq with h' | h'
    · linarith [C.length_nonneg]
    · linarith [h'.2]
  have hmk : ∀ k, FramedTwoCell.mk ((g.comp C).turningAt hw hends k 0) =
      FramedTwoCell.whiskerLeft g (rotationHom hX hX C k) := fun k ↦ by
    refine (FramedTwoCell.whiskerLeft_mk (isWhiskerLeft_turning g C
      (contDiff_rotationAngle k).contDiffOn (contDiff_weightedTurnAt hw.1 k 0).contDiffOn rfl rfl
      (η := min δC δg / 2) (half_pos (lt_min hδC hδg)) (fun q hq h ↦ ?_) fun q hq h ↦ ?_)).symm
    · rcases hside q hq with h' | h'
      · rw [weightedTurnAt_zero]
        simp [weightedTurn, hv0 _ (show q.2.1 ≤ g.length + δC / 4 by linarith), isWholeTurn_zero]
      · linarith [h'.1, min_le_left δC δg]
    · rcases hside q hq with h' | h'
      · linarith [min_le_right δC δg]
      · rw [weightedTurnAt_zero]
        simp [weightedTurn, hv1 _ (show g.length + δC / 2 ≤ q.2.1 by linarith [h'.1]),
          rotationAngle, isWholeTurn_zero]
  refine ⟨min δ (f.length / 2), lt_min hδ (half_pos hf), fun η hη ↦ ?_⟩
  have hη' := hη.2
  simp only [le_min_iff] at hη'
  have hMA : AgreeOn {q | q.2.1 ∈ Ioi ((g.comp f).length - η)} (g.comp C).toSurface
      (g.toSurface.translate 0 (g.comp f).length) := by
    rw [← congrArg FramedBordism.toSurface (g.comp_assoc f g)]
    exact hg.mono fun q (hq : _ < q.2.1) ↦
      show (g.comp f).length - δ < q.2.1 by linarith [hη'.1]
  simp only [← hmk]
  refine isSeamTurning_of_weight _ hw hends (g.isHeightInvariant.translate _) isOpen_Ioi hMA
    fun x hx hxJ ↦ ?_
  have hxJ' : g.length + f.length - η < x.1 := hxJ
  rcases hside ((0 : ℝ), x) ((hMA ((0 : ℝ), x) hxJ).1.2 hx) with h | h
  · linarith [show x.1 ≤ g.length - δg from h]
  · exact hv1 _ (show g.length + δC / 2 ≤ x.1 by linarith [show g.length + δC ≤ x.1 from h.1])

end CobordismLow
