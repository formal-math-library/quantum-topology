/-
The lift of a mapping class to the cover of the configuration space is the one that fixes the base
point.
-/
import Canon.Braid.Homological.Representation

/-!
# The lift that fixes the base point

The covering space of the configuration space is connected as soon as there is a marked point.  A
lift of the action of a homeomorphism is then determined by its value at the base point, and it
commutes with the covering transformations.

## Main result

* `Braid.LKCover.eq_lift_iff`
-/

namespace Braid.LKCover

variable {P : Finset (Metric.ball (0 : ℂ) 1)}

/-- **The lift of `h` is the lift that fixes the base point**: if the covering space is connected,
no other continuous map of it lies above the action of `h` and fixes that point. -/
theorem eq_lift_iff [PreconnectedSpace (LKCover P)] (h : discHomeoGroup P)
    {F : LKCover P → LKCover P} :
    F = lift P h ↔ Continuous F ∧ (∀ x, proj P (F x) = PairConfig.map P h (proj P x)) ∧
      F (base P) = base P := by
  obtain ⟨hL, hLp, -, hLb⟩ : IsLift P h (lift P h) := isLift_liftFun P h
  refine ⟨fun e => ?_, fun ⟨hF, hp, hb⟩ => funext fun x => Subtype.ext ?_⟩
  · rw [e]
    exact ⟨hL, hLp, hLb⟩
  have hpx : ∀ y, proj P (F y) = proj P (lift P h y) := fun y => (hp y).trans (hLp y).symm
  refine Prod.ext (hpx x) (Prod.ext ?_ ?_)
  · have h1 := Complex.eq_of_continuous_of_forall_exists_int_mul
      (((continuous_logProd P).comp hF).sub ((continuous_logProd P).comp hL)) (fun y => by
        have h2 : Complex.exp (F y).1.2.1 = Complex.exp (lift P h y).1.2.1 := by
          rw [(F y).2.1, (lift P h y).2.1]
          exact congrArg (PairConfig.punctureProd P) (hpx y)
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
        exact ⟨n, by simp [hn]⟩) x (base P)
    simpa [hb, hLb, sub_eq_zero] using h1
  · have h1 := Complex.eq_of_continuous_of_forall_exists_int_mul
      (((continuous_logSep P).comp hF).sub ((continuous_logSep P).comp hL)) (fun y => by
        have h2 : Complex.exp (F y).1.2.2 = Complex.exp (lift P h y).1.2.2 := by
          rw [(F y).2.2, (lift P h y).2.2]
          exact congrArg (PairConfig.sepSq P) (hpx y)
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
        exact ⟨n, by simp [hn]⟩) x (base P)
    simpa [hb, hLb, sub_eq_zero] using h1

end Braid.LKCover
