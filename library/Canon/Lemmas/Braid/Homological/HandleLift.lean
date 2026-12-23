import Canon.BraidRep.Homological.Bigelow

/-!
# The end of the lifted handles

## Main result

* `Braid.PlatDisc.eq_handleEnd_iff`: a point of the covering space is the end of the lifted handles
  exactly when a lift of the path along the handles, starting at the chosen point, ends there.
-/

namespace Braid.PlatDisc

variable {n : ℕ} (D : PlatDisc n) (c : D.BaseLift)

/-- **The end of the lifted handles** is the point in which a lift to the covering space, starting
at `c̃`, of the path along the handles ends. -/
theorem eq_handleEnd_iff {x : D.Cover} : x = D.handleEnd c ↔
    ∃ γ : C(unitInterval, D.Cover), γ 0 = c.1 ∧ (∀ s, LogCover.proj (γ s) = D.handlePath s) ∧
      γ 1 = x := by
  have hcov := LogCover.isCoveringMap_proj (Config.continuous_funs (P := D.marked) (n := n))
    Config.funs_ne_zero
  have h0 := D.handlePath_zero.trans c.2.symm
  constructor
  · rintro rfl
    exact ⟨hcov.liftPath D.handlePath c.1 h0, hcov.liftPath_zero _ _ h0,
      congrFun (hcov.liftPath_lifts _ _ h0), rfl⟩
  · rintro ⟨γ, hγ, hp, rfl⟩
    exact congrArg (· 1) ((hcov.eq_liftPath_iff' h0).2 ⟨funext hp, hγ⟩)

end Braid.PlatDisc
