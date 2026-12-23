/-
A coordinate of one chart that is no Laurent polynomial with natural coefficients in another.
-/
import Canon.Lemmas.ComplementaryLemmas.SpecialAtlas.CrossRatio
import Canon.Lemmas.Surface.TetrahedralSphereType

/-!
# Two charts of the sphere with four punctures

The diagonal of a square of the tetrahedral triangulation is exchanged.

## Main definitions and statements

* `ComplementaryLemmas.SpecialAtlas.flipped`: the triangulation with the other diagonal.
* `ComplementaryLemmas.SpecialAtlas.flippedValue L`: a coordinate of `L` for it.
* `ComplementaryLemmas.SpecialAtlas.flippedValue_eq_half`: it is `1 / 2` where the cross-ratios for the
  tetrahedral triangulation are `1`.
-/

open FockGoncharov Surface Surface.DiagonalExchange FurtherNotions.CrossRatioFlip TetrahedralSphere

noncomputable section

namespace ComplementaryLemmas.SpecialAtlas

universe v

variable {K : Type v} [Field K] {L : FramedLocalSystem K 2 corners}

instance : CompactSpace Space :=
  isOfType_space.compactSpace

/-- The tetrahedral triangulation with the edge `0` exchanged. -/
def flipped : IdealTriangulation ↥((corners : Set Space)ᶜ) (Fin 4) (Fin 6) :=
  triangulation.diagonalExchange (f₁ := 0) (k₁ := 0) (f₂ := 1) (k₂ := 2) (by decide) rfl

theorem exists_isMate (q : Fin 4 × Fin 3) : ∃ r, triangulation.IsMate q r :=
  (by decide : ∀ q : Fin 4 × Fin 3, ∃ r : Fin 4 × Fin 3, q ≠ r ∧ side q.1 q.2 = side r.1 r.2) q

theorem exists_isMate_flipped (q : Fin 4 × Fin 3) : ∃ r, flipped.IsMate q r := by
  obtain ⟨r, hr⟩ := exists_isMate (perm 0 0 1 2 q)
  exact ⟨(perm 0 0 1 2).symm r, (isMate_diagonalExchange _ _).2 (by rwa [Equiv.apply_symm_apply])⟩

/-- The coordinate of the edge `3` for the exchanged triangulation. -/
def flippedValue (L : FramedLocalSystem K 2 corners) : K :=
  (crossRatio ![flagAt flipped L (1, 1) 0, flagAt flipped L (3, 2) 2, flagAt flipped L (1, 1) 1,
    flagAt flipped L (1, 1) 2])⁻¹

theorem flippedValue_eq {y : Fin 6 → K} (h : HasCrossRatios flipped L y) :
    flippedValue L = (y 3)⁻¹ := by
  have hm : triangulation.IsMate (perm 0 0 1 2 (1, 1)) (perm 0 0 1 2 (3, 2)) :=
    (by decide : perm (0 : Fin 4) 0 1 2 (1, 1) ≠ perm 0 0 1 2 (3, 2) ∧
      side (perm (0 : Fin 4) 0 1 2 (1, 1)).1 (perm (0 : Fin 4) 0 1 2 (1, 1)).2 =
        side (perm (0 : Fin 4) 0 1 2 (3, 2)).1 (perm (0 : Fin 4) 0 1 2 (3, 2)).2)
  have h3 : flipped.side 1 1 = 3 := flipSide_eq 0 2 side (f₁ := 0) (f₂ := 1) (by decide) (1, 1)
  rw [flippedValue, ← (hasCrossRatios_iff.1 h _ _ ((isMate_diagonalExchange _ _).2 hm)).2]
  exact congrArg (fun e => (y e)⁻¹) h3

/-- Where the cross-ratios for the tetrahedral triangulation are `1`, this coordinate is `1 / 2`. -/
theorem flippedValue_eq_half [CharZero K] (h : HasCrossRatios triangulation L fun _ => 1) :
    flippedValue L = 1 / 2 := by
  have hy := h.diagonalExchange (f₁ := 0) (k₁ := 0) (f₂ := 1) (k₂ := 2) exists_isMate (by decide)
    rfl (X := 1) rfl (by norm_num) (y := fun e => if e = triangulation.side 0 0 then 1 else _)
    (by simp) fun e he => if_neg he
  rw [flippedValue_eq hy]
  simp [triangulation_side, side]
  norm_num

end ComplementaryLemmas.SpecialAtlas
