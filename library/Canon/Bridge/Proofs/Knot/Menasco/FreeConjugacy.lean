/-
Free conjugacy classes of closed curves, and base points in the complement of a link of space.
-/
import Canon.Bridge.Proofs.Knot.Menasco.SmallLoops
import Canon.Bridge.Proofs.Knot.WirtingerLabels
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# Free conjugacy in the complement of a link

The classes that a closed curve represents are conjugate, and go along with a change of the base
point.  A link of space has an oriented code and a path connected complement.

## Main results

* `Canon.IsFreelyConj.isConj`, `Canon.IsFreelyConj.transfer`.
* `Knot.Link.exists_code`, `Knot.Link.pathConnectedSpace_complement`.
-/

noncomputable section

open Set Filter Topology Real FundamentalGroup
open scoped Manifold

namespace Canon

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- The classes that a closed curve represents are conjugate. -/
theorem IsFreelyConj.isConj [PathConnectedSpace X] {γ : C(Circle, X)}
    {g g' : FundamentalGroup X x} (h : IsFreelyConj γ g) (h' : IsFreelyConj γ g') :
    IsConj g g' :=
  (h (PathConnectedSpace.somePath _ x)).symm.trans (h' _)

/-- A change of base point keeps the represented classes. -/
theorem IsFreelyConj.transfer {γ : C(Circle, X)} {g : FundamentalGroup X x}
    (h : IsFreelyConj γ g) (q : Path x y) :
    IsFreelyConj γ (fundamentalGroupMulEquivOfPath q g) := fun c => by
  have h' := (fundamentalGroupMulEquivOfPath q).toMonoidHom.map_isConj (h (c.trans q.symm))
  rw [MulEquiv.coe_toMonoidHom, ← fundamentalGroupMulEquivOfPath_trans] at h'
  exact (isConj_equivOfPath c _ _).trans h'

/-- If a homomorphism to the integers has value one on a conjugate of a power of `m`, then that
is conjugate to `m` or its inverse. -/
theorem isConj_or_isConj_inv_of_zpow {G : Type*} [Group G] {m ν : G} {k : ℤ}
    (h : IsConj (m ^ k) ν) (χ : G →* Multiplicative ℤ) (hχ : χ ν = Multiplicative.ofAdd 1) :
    IsConj m ν ∨ IsConj m⁻¹ ν := by
  have h1 := congrArg Multiplicative.toAdd ((isConj_iff_eq.1 (χ.map_isConj h)).trans hχ)
  rw [map_zpow, toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at h1
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with rfl | rfl
  · exact .inl (by rwa [zpow_one] at h)
  · exact .inr (by rwa [zpow_neg_one] at h)

end Canon

namespace Knot.Link

open Canon Diagram

/-- Every link has an oriented code. -/
theorem exists_code {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o L := by
  obtain ⟨D, hD⟩ := L.exists_isDiagramOf
  obtain ⟨P, o, hP⟩ := PD.exists_presents D
  exact ⟨P, o, D, hP, hD⟩

/-- The complement of a link is path connected. -/
theorem pathConnectedSpace_complement {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    PathConnectedSpace L.complement := by
  have := isPathConnected_iff_pathConnectedSpace.1
    (Canon.Link.isPathConnected_complement L.toPeriodOne)
  exact L.complementPeriodOne.surjective.pathConnectedSpace L.complementPeriodOne.continuous

end Knot.Link

end
