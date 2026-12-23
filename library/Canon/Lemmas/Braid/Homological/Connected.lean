import Canon.Braid.Homological.PairConfig
import Canon.Lemmas.Topology.ClosedBallPairs

/-!
# Connectedness of the configuration space of pairs

The configuration space of unordered pairs of distinct unmarked points of the closed unit disc
is path connected, because the space of ordered pairs is.
-/

open Set Metric

namespace Braid

namespace PairConfig

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The unordered pair does not depend on the order of its two points. -/
theorem mk_comm (x y : closedBall (0 : ℂ) 1) (hx : (x : ℂ) ∉ punctures P)
    (hy : (y : ℂ) ∉ punctures P) (hxy : x ≠ y) :
    mk P x y hx hy hxy = mk P y x hy hx hxy.symm :=
  Quotient.sound (Or.inr rfl)

/-- The configuration space of unordered pairs is path connected. -/
instance instPathConnectedSpace : PathConnectedSpace (PairConfig P) := by
  refine ⟨⟨base P⟩, fun a b => ?_⟩
  induction a using Quotient.inductionOn with
  | _ w =>
    induction b using Quotient.inductionOn with
    | _ w' =>
      have hs : (punctures P).Countable := (P.finite_toSet.image _).countable
      obtain ⟨γ⟩ := (joinedIn_iff_joined w.2 w'.2).1
        (Complex.joinedIn_closedBall_pairs hs w.2 w'.2)
      exact ⟨γ.map continuous_quotient_mk'⟩

end PairConfig

end Braid
