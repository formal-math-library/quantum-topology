/-
Haag duality across the black end of the upper half.
-/
import Canon.Lemmas.ConformalNet.Dual.SectorConjugate
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeDuality
import Canon.Lemmas.VonNeumann.Transpose

/-!
# Haag duality inside the upper half

On a vacuum sector an operator that commutes with the lower half and with the black end of the
upper half belongs to the upper interval left over around the upper point. This is duality across
the black end, for the turned sector.

## Main results

* `FieldTheoryResults.ConformalNets.exists_upper_of_commute_lower`: the duality.
-/

open Set VonNeumannAlgebra ConformalNet ConformalNet.BiInterval

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B : Net} {D : BicolouredNet A B}

/-- The black end of the upper half. -/
def upperBlackEnd : Interval := ⟨1 / 3, 1, by norm_num⟩

/-- The black end of the upper half is black. -/
theorem isBlack_upperBlackEnd : upperBlackEnd.IsBlack :=
  ⟨show (0 : ℝ) < 1 / 3 by norm_num, show (1 : ℝ) < 2 by norm_num⟩

/-- **Haag duality inside the upper half.** An operator of a vacuum sector that commutes with the
lower half and with the black end of the upper half belongs to the left part of the upper half. -/
theorem exists_upper_of_commute_lower {H : Sector D D} (hH : H.IsVacuum) (hB : B.IsConformal)
    (hD : D.IsDefect) (T : H.space →L[ℂ] H.space)
    (hl : ∀ y, Commute T (H.lower standard.reverse isLower_standard_reverse y))
    (hb : ∀ y, Commute T (H.black upperBlackEnd isBlack_upperBlackEnd y)) :
    ∃ x, T = H.upper _ isUpper_leftPart x := by
  obtain ⟨j, hj⟩ : ∃ j : H.space ≃ₗᵢ⋆[ℂ] H.space, ∀ v, j (j v) = v := by
    obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H.space
    exact ⟨(b.repr.trans (starₗᵢ ℂ)).trans b.repr.symm, fun v => by simp [star_star]⟩
  have hI : (toBlackEnd standard).IsUpper :=
    ⟨rfl, show (-2 : ℝ) < -1 by norm_num, show (5 / 3 : ℝ) < 2 by norm_num⟩
  let M := (toBlackEnd standard).reverse
  have hM : M.IsLower := hI.isLower_reverse
  have hPM : 2 - upperBlackEnd.lo ≤ M.hi := by
    show (2 : ℝ) - 1 / 3 ≤ 5 / 3
    norm_num
  let f : Emb standard.reverse M :=
    Emb.incl (I := standard.reverse) (J := M) (le_refl (-1 : ℝ))
      (show (1 : ℝ) ≤ 5 / 3 by norm_num)
  let g : BlackEmb upperBlackEnd M := BlackEmb.below isBlack_upperBlackEnd.2 hPM
  have hfg : f.toEmb.range ∪ g.toEmb.range = M.toInterval.carrier := by
    refine Subset.antisymm (union_subset ?_ ?_) fun t ht => ?_
    · rintro _ ⟨s, rfl⟩
      exact (f.toFun s).2
    · rintro _ ⟨s, rfl⟩
      exact (g.toFun s).2
    · rcases le_total t 1 with h | h
      · exact Or.inl ⟨⟨t, ht.1, h⟩, rfl⟩
      · exact Or.inr ⟨⟨2 - t, by
          show (1 / 3 : ℝ) ≤ 2 - t ∧ 2 - t ≤ (1 : ℝ)
          exact ⟨by linarith [show t ≤ (5 / 3 : ℝ) from ht.2], by linarith⟩⟩, sub_sub_cancel 2 t⟩
  have hM' : ∀ w, T ∘L H.lower M hM w = H.lower M hM w ∘L T :=
    Sector.comp_eq_of_generated (f₁ := D.map f) (f₂ := D.black g)
      (H.lower_normal _ _) (H.lower_normal _ _) (D.map_oriented f).map_star
      (D.black_oriented g).map_star (hD.additivity_black f g hfg) T
      (fun y => by
        have e : H.lower M hM (D.map f y) = H.lower _ isLower_standard_reverse y :=
          H.lower_incl isLower_standard_reverse hM _ _ y
        show T * H.lower M hM (D.map f y) = H.lower M hM (D.map f y) * T
        rw [e]
        exact hl y)
      fun y => by
        have e : H.lower M hM (D.black g y) = H.black _ isBlack_upperBlackEnd y :=
          H.lower_black isBlack_upperBlackEnd hM hPM y
        show T * H.lower M hM (D.black g y) = H.lower M hM (D.black g y) * T
        rw [e]
        exact hb y
  obtain ⟨x, hx⟩ := exists_lower_of_commute_blackEnd (hH.turned hj) hB hD hI
    (transpose j T) fun z => by
      show transpose j T * transpose j (H.lower _ hI.isLower_reverse (D.map _ z)) =
        transpose j (H.lower _ hI.isLower_reverse (D.map _ z)) * transpose j T
      rw [← transpose_mul hj, ← transpose_mul hj]
      exact congrArg (transpose j) (hM' _).symm
  refine ⟨D.map standard.leftPart.reverse.flip x,
    (transpose_transpose hj T).symm.trans ((congrArg (transpose j) hx).trans ?_)⟩
  rw [Sector.turned_lower, transpose_transpose hj]
  rfl

end FieldTheoryResults.ConformalNets

end
