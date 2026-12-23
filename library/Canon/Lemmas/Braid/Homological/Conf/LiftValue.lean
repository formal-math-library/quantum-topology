import Canon.Lemmas.Braid.Homological.Conf.PlatTransfer
import Canon.Lemmas.Braid.Homological.Conf.TwistLiftValue

/-!
# The lifts of Bigelow's generators in the cover of the standard punctures

The lift of a transported homeomorphism becomes the lift fixing the base point in the cover of
the standard punctures.  For one pair of punctures this computes the lift of the generator: above
the point that goes to the middle of the two standard punctures it is the translation by `q`.

## Main results

* `Braid.PlatDisc.exists_standardLift`: the lifts in the cover of the standard punctures.
* `Braid.PlatDisc.lift_halfTwist_of_middle`: the lift of the generator above the middle.
-/

open Set Metric Function

noncomputable section

namespace Braid.PlatDisc

variable {n : ℕ} (D : PlatDisc n) (c : D.BaseLift)

/-- The images of the boundary points are on the boundary. -/
theorem norm_point_toStandardTuple (i : Fin n) : ‖Config.point D.toStandardTuple i‖ = 1 :=
  Complex.norm_chordMap_eq_one D.knots_spec.1 D.knots_spec.2.1 D.knots_spec.2.2.1 (D.norm_bdry i)

/-- **The lift of a transported homeomorphism**, read in the cover of the standard punctures. -/
theorem exists_standardLift (h : discHomeoGroup (standardPunctures (2 * n))) :
    ∃ F : C(LogCover.Total (Config.funs (P := standardPunctures (2 * n)) (n := n)),
        LogCover.Total (Config.funs (P := standardPunctures (2 * n)) (n := n))),
      (∀ x, LogCover.proj (F x) = Config.mapFun h (LogCover.proj x)) ∧
      (∀ a x, F (LogCover.deck a x) = LogCover.deck a (F x)) ∧
      F D.standardBase = D.standardBase ∧
      ∀ x, D.toStandardCover c (D.lift c (D.transport h) x) = F (D.toStandardCover c x) := by
  have hfix : Config.mapFun h (LogCover.proj D.standardBase) = LogCover.proj D.standardBase :=
    Config.mapFun_of_norm_eq_one h D.toStandardTuple D.norm_point_toStandardTuple
  obtain ⟨F, hc, hp, hd, hb⟩ := Config.exists_lift h hfix
  exact ⟨⟨F, hc⟩, hp, hd, hb, fun x => D.toStandardCover_lift c h hc hp hd hb x⟩

/-- **The lift of the generator of one pair** moves the points above the middle up by one turn
about the punctures. -/
theorem lift_halfTwist_of_middle (D : PlatDisc 1) (c : D.BaseLift) {x : D.Cover}
    {w : Config.Tuples D.marked 1} (hw : LogCover.proj x = UnorderedConfigurationSpace.mk w)
    (hz : (D.toStandard (w.1 0).1 : ℂ) = 0) :
    D.lift c (D.transport (halfTwist (2 * 1) 0)) x =
      Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) • x := by
  obtain ⟨F, hp, hd, hb, hl⟩ := D.exists_standardLift c (halfTwist (2 * 1) 0)
  refine (D.toStandardCover c).injective ((hl _).trans ?_)
  rw [show Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) • x = LogCover.deck ![1, 0] x from
    (D.deck_eq_smul ![1, 0] _).symm, toStandardCover_deck]
  let v : Config.Tuples (standardPunctures (2 * 1)) 1 :=
    ⟨Config.pointHomeo D.toStandard_mem_iff ∘ w.1,
      (Config.pointHomeo D.toStandard_mem_iff).injective.comp w.2⟩
  have hv : LogCover.proj (D.toStandardCover c x) = UnorderedConfigurationSpace.mk v := by
    rw [proj_toStandardCover, hw]
    rfl
  refine Config.twistLift_eq_deck_of_middle (w₀ := D.toStandardTuple) (0 : Fin (2 * 1 - 1))
    F.continuous hp hd D.norm_point_toStandardTuple rfl hb hv ?_
  show twistCoord (2 * 1) ((0 : Fin (2 * 1 - 1)) : ℕ) (D.toStandard (w.1 0).1 : ℂ) = 0
  rw [hz]
  simp [twistCoord, standardMid]

end Braid.PlatDisc

end
