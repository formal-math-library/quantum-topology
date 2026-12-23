/-
The data of the tower over a split manifold.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.TowerFrame.Amalgam

/-!
# The tower over a split

The circles of a split die in the group of the capped surface and generate its kernel normally,
as the tower asks of its data.

## Main results

* `CyclicSurgery.Split.cap_loop_eq_one`, `mem_normalClosure_of_cap_eq_one`
-/

open Set Topology

noncomputable section

namespace CyclicSurgery.Split

universe u

variable {M : Type u} [TopologicalSpace M] (S : Split M) [PathConnectedSpace S.surface]
  (x₀ : S.surface)

/-- The circles die when the surface is capped. -/
theorem cap_loop_eq_one {C : Type*} [Group C] {cap : FundamentalGroup S.surface x₀ →* C}
    (hcap : cap.ker = S.circleKernel x₀ univ) {l : ℕ} (hl : l ≤ 2 * S.num) :
    cap (S.loop x₀ l) = 1 :=
  MonoidHom.mem_ker.1 (by
    rw [hcap, S.circleKernel_univ]
    exact Subgroup.subset_normalClosure ⟨l, hl, rfl⟩)

/-- What dies in the capped surface is generated normally by the circles. -/
theorem mem_normalClosure_of_cap_eq_one {C : Type*} [Group C]
    {cap : FundamentalGroup S.surface x₀ →* C} (hcap : cap.ker = S.circleKernel x₀ univ)
    {d : FundamentalGroup S.surface x₀} (hd : cap d = 1) :
    d ∈ Subgroup.normalClosure {d' | ∃ l ≤ 2 * S.num, d' = S.loop x₀ l} := by
  rw [← S.circleKernel_univ, ← hcap]
  exact MonoidHom.mem_ker.2 hd

end CyclicSurgery.Split

end
