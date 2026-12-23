/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.ExistsTriangulation
import Canon.Lemmas.HQFT.StateSum.Filling

/-!
# Every X-surface has a mark

A closed surface has a triangulation of class `C¹`, and each of its points is joined to the base
point of its component, which goes to the base point of the target.

## Main results

* `HQFT.StateSum.nonempty_mark`
-/

open scoped Manifold ContDiff

universe u v'

noncomputable section

namespace HQFT.StateSum

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- In an X-manifold the image of every point is joined to the base point of the target. -/
theorem joined_charMap_basepoint {n : ℕ} (M : XManifold.{u} X x n) (p : M.M) :
    Joined (M.charMap p) x := by
  have : LocallyPathConnectedSpace M.M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M.M
  obtain ⟨q, ⟨hq, hqp⟩, -⟩ := M.existsUnique_basepoint p
  rw [← pathComponent_eq_connectedComponent p] at hqp
  obtain ⟨γ⟩ : Joined p q := hqp
  exact ⟨(γ.map M.charMap.continuous).cast rfl (M.charMap_basepoint q hq).symm⟩

/-- Every X-surface has a mark. -/
theorem nonempty_mark (M : XManifold.{u} X x 2) : Nonempty (Mark x M) := by
  obtain ⟨T, hT⟩ := TriangulationB.exists_isOfClass_one (I := 𝓡 2) (M := M.M)
  exact ⟨⟨T, hT, fun v => (joined_charMap_basepoint M (T.vertex v)).somePath⟩⟩

end HQFT.StateSum

end
