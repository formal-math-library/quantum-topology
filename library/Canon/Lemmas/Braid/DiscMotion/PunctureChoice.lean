import Canon.Lemmas.Braid.DiscMotion.Follow
import Canon.Lemmas.ConfigurationSpace.Asphericity
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The choice of the punctures of the disc

The configurations of `n` points of the open unit disc form a path connected space, and every path
of configurations is followed by an isotopy of the disc.  So any `n` points of the open disc, in any
order, may serve as the punctures.

## Main results

* `Braid.exists_isDiscIsotopy_standardPunctures`: an isotopy of the disc carries the standard
  punctures to any given `n` points.
-/

open Metric

namespace Braid

variable {n : ℕ}

/-- The labelled configurations of `n` points of the open unit disc form a path connected space. -/
theorem DiscConf.joined (a b : DiscConf n) : Joined a b := by
  have := ConfigurationSpace.pathConnectedSpace n
  let e : ℂ ≃ₜ ball (0 : ℂ) 1 := Homeomorph.unitBall
  have hf : ∀ c : DiscConf n, ∀ k, c.1 k ∈ ball (0 : ℂ) 1 := fun c k =>
    mem_ball_zero_iff.2 (c.2.2 k)
  let g (x : ConfigurationSpace.Tuples n) : DiscConf n :=
    ⟨fun k => e (x.1 k), fun _ _ h => x.2 (e.injective (Subtype.ext h)),
      fun k => mem_ball_zero_iff.1 (e (x.1 k)).2⟩
  have hg : Continuous g := Continuous.subtype_mk (continuous_pi fun k =>
    continuous_subtype_val.comp (e.continuous.comp
      ((continuous_apply k).comp continuous_subtype_val))) _
  have hs (c : DiscConf n) : ∃ x, g x = c :=
    ⟨⟨fun k => e.symm ⟨c.1 k, hf c k⟩, fun _ _ h => c.2.1 (congrArg Subtype.val
      (e.symm.injective h))⟩, Subtype.ext (funext fun k => by simp [g])⟩
  obtain ⟨x, rfl⟩ := hs a
  obtain ⟨y, rfl⟩ := hs b
  exact (PathConnectedSpace.joined x y).map hg

/-- **Any `n` points of the open disc may serve as the punctures.**  An isotopy of the closed disc
that fixes the boundary circle carries the standard punctures, in their order on the diameter, to
any given `n` points `b` of the open disc, for example to any real numbers
`-1 < p_1 < ⋯ < p_n < 1`. -/
theorem exists_isDiscIsotopy_standardPunctures (b : DiscConf n) :
    ∃ φ, IsDiscIsotopy φ ∧
      (∀ (j : Fin n) (z : closedBall (0 : ℂ) 1), (z : ℂ) = standardCoord n j →
        (φ 1 z : ℂ) = b.1 j) ∧
      ∀ z : closedBall (0 : ℂ) 1,
        (φ 1 z : ℂ) ∈ Set.range b.1 ↔ (z : ℂ) ∈ punctures (standardPunctures n) := by
  obtain ⟨γ⟩ := DiscConf.joined (stdConf n 1) b
  obtain ⟨φ, hφ⟩ := exists_follows γ
  refine ⟨φ, hφ.1, fun j z hz => ?_, fun z => ?_⟩
  · exact (hφ.2 1 j z hz).trans (congrArg (fun c : DiscConf n => c.1 j) γ.target)
  · have h := hφ.mem_range_iff 1 z
    rw [γ.target] at h
    rw [h, mem_punctures_standardPunctures]
    rfl

end Braid
