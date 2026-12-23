/-
Tests for domains.
-/
import Canon.Bordism.BallsRemoved
import Canon.Bordism.Domain
import Canon.Lemmas.Bordism.RoundDisc

/-!
# Tests for domains

* A closed domain of Euclidean space is a domain of it with its standard orientation: the round
  disc is one, and with the opposite orientation of the plane it is not.
-/

namespace BordismB

namespace DomainSanity

open scoped Manifold ContDiff

/-- **Link.**  Realising a bordism as a domain of `ℝ^(m + 1)` with its standard orientation is
realising it as a closed domain of Euclidean space. -/
theorem isDomain_euclidean_iff {m : ℕ} {A B : ClosedOrientedManifold m} (W : BordismB A B)
    (ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))) :
    IsDomain (Manifold.Orientation.euclidean (m + 1)) W ι ↔ W.IsEuclideanDomain ι :=
  Iff.rfl

/-- **Real example.**  The round disc is a domain of the oriented plane. -/
theorem isDomain_roundDiscVal :
    IsDomain (Manifold.Orientation.euclidean 2) roundDisc roundDiscVal :=
  ⟨isSmoothDomain_roundDiscVal.injective, isSmoothDomain_roundDiscVal.contMDiff,
    isSmoothDomain_roundDiscVal.lift, preserves_roundDiscVal⟩

/-- **Non-example.**  The round disc is no domain of the plane with the opposite orientation. -/
theorem not_isDomain_neg_roundDiscVal :
    ¬ IsDomain (-Manifold.Orientation.euclidean 2) roundDisc roundDiscVal := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨x, -⟩ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Set.range roundDiscVal := by
    rw [range_roundDiscVal]
    exact Metric.mem_closedBall_self zero_le_one
  obtain ⟨A, hA, hA'⟩ := preserves_roundDiscVal x
  obtain ⟨B, hB, hB'⟩ := h x
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  exact Module.Ray.ne_neg_self _ (hA'.symm.trans hB')

end DomainSanity

end BordismB
