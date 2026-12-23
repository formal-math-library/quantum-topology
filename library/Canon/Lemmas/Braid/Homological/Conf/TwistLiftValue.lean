import Canon.Lemmas.Braid.Homological.Conf.TwistFamily

/-!
# The lift of the half twist at the middle of its punctures

For one moving point the half twist of the standard punctures `i`, `i + 1` fixes the point midway
between them, and its lift that fixes a point above a boundary point moves the points above the
middle by one turn of the first logarithm and none of the second.

## Main results

* `Braid.Config.twistLift_eq_deck_of_middle`: that translation.
-/

open Set Metric Function UnorderedConfigurationSpace

noncomputable section

namespace Braid.Config

/-- **The lift above the middle** of the exchanged punctures adds one turn about the punctures. -/
theorem twistLift_eq_deck_of_middle {d : ℕ} (i : Fin (d - 1))
    {F : LogCover.Total (funs (P := standardPunctures d) (n := 1)) →
      LogCover.Total (funs (P := standardPunctures d) (n := 1))} (hF : Continuous F)
    (hFp : ∀ x, LogCover.proj (F x) = mapFun (halfTwist d i) (LogCover.proj x))
    (hFd : ∀ a x, F (LogCover.deck a x) = LogCover.deck a (F x))
    {x₀ : LogCover.Total (funs (P := standardPunctures d) (n := 1))}
    {w₀ : Tuples (standardPunctures d) 1} (hw₀ : ∀ k, ‖point w₀ k‖ = 1)
    (hx₀ : LogCover.proj x₀ = mk w₀) (hFx : F x₀ = x₀)
    {x : LogCover.Total (funs (P := standardPunctures d) (n := 1))}
    {w : Tuples (standardPunctures d) 1} (hw : LogCover.proj x = mk w)
    (hz : twistCoord d i (w.1 0).1 = 0) :
    F x = LogCover.deck ![1, 0] x := by
  have hu : ‖twistCoord d i (w.1 0).1‖ < 1 := by rw [hz]; simp
  have hfix : (halfTwist d i).1 (w.1 0).1 = (w.1 0).1 := by
    refine Subtype.ext (twistCoord_injective d i ?_)
    rw [← twistPath_one i, twistCoord_twistPath, hz]
    simp [turn]
  obtain ⟨e0, e1⟩ := log_lift_of_family (continuous_twistPath i) (twistPath_injective i)
    (twistPath_zero i) (twistPath_one i) hF hFp hFd hFx x
  rw [hw, hx₀, logChange_movedProd (continuous_twistPath i) (twistPath_injective i),
    logChange_movedProd (continuous_twistPath i) (twistPath_injective i), Fin.sum_univ_one,
    Fin.sum_univ_one, logChange_twistPath_prod_of_norm_lt_one i _ hu, hfix, sub_self, zero_add,
    logChange_twistPath_prod_of_norm_eq_one i _ (hw₀ 0), sub_zero] at e0
  rw [hw, hx₀, logChange_movedSep (continuous_twistPath i) (twistPath_injective i),
    logChange_movedSep (continuous_twistPath i) (twistPath_injective i)] at e1
  refine LogCover.ext ?_ fun a => ?_
  · rw [hFp, LogCover.proj_deck, hw]
    refine congrArg UnorderedConfigurationSpace.mk (Subtype.ext (funext fun k => ?_))
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact Subtype.ext hfix
  · rw [LogCover.log_deck]
    fin_cases a
    · exact e0.trans (by simp)
    · exact e1.trans (by simp)

end Braid.Config

end
