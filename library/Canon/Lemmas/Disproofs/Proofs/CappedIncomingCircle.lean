/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.CircleLaws
import Canon.Lemmas.KTheory.FHT.Degree
import Canon.Lemmas.KTheory.Sections.PointGroups

/-!
# Pull-back and push-forward for a surface with a capped incoming circle

A flat connection of a disc is trivial, so the restriction of a twisted class of a compact group
acting on itself to the connections of the disc lies in a twisted group of a point, which is zero
in odd degree.  In a two-dimensional field theory the cylinder and a disc with incoming boundary
give together the map `id ⊗ θ`, which is not zero unless the theory vanishes on the circle.  So
pull-back followed by a push-forward gives the linear maps of the surfaces with outgoing boundary
only when each component has an outgoing circle.

## Main results

* `KTheory.CompactOperatorBundle.twistedKDegree_eq_zero_of_odd`: the twisted groups of a point
  vanish in odd degree.
* `BordismB.TQFT.not_forall_lTensor_circleCounit_eq`: the map of the cylinder and the disc does not
  depend on the second class through its restriction to a point alone.
-/

open BordismB
open scoped TensorProduct

noncomputable section

/-- **The twisted groups of a point vanish in odd degree.** -/
theorem KTheory.CompactOperatorBundle.twistedKDegree_eq_zero_of_odd {G X H P : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] [Subsingleton X] [Nonempty X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
    (τ : CompactOperatorBundle G X H P) {d : ℕ} (hd : Odd d) (x : τ.TwistedKDegree d) : x = 0 :=
  (τ.twistedKDegreeEquiv d).injective <| by
    obtain ⟨p, -⟩ := τ.surjective_proj (Classical.arbitrary X)
    rw [map_zero]
    exact τ.point_k0_eq_zero_of_odd p hd _

namespace BordismB.TQFT

variable {k : Type*} [CommRing k] (Z : TQFT 1 (ModuleCat k)) [Nontrivial (Z.obj circle)]

/-- The map of the cylinder and a disc with incoming boundary is not zero. -/
theorem lTensor_circleCounit_ne_zero : Z.circleCounit.lTensor (Z.obj circle) ≠ 0 := fun h => by
  obtain ⟨x, hx⟩ := exists_ne (0 : Z.obj circle)
  have h1 := LinearMap.congr_fun Z.lTensor_circleCounit_comp_circleComul x
  rw [h, LinearMap.zero_comp, LinearMap.zero_apply] at h1
  exact hx (by simpa using congrArg (TensorProduct.rid k (Z.obj circle)) h1.symm)

/-- **The map of the cylinder and a disc with incoming boundary is no push-forward of a
pull-back** to the flat connections: it does not depend on the second class only through its
restriction to a point, in odd degree. -/
theorem not_forall_lTensor_circleCounit_eq {A G X H P : Type*} [AddCommGroup A]
    (φ : A ≃+ Z.obj circle) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [Subsingleton X]
    [Nonempty X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction G P] (σ : KTheory.CompactOperatorBundle G X H P) {d : ℕ}
    (hd : Odd d) (ρ : A → σ.TwistedKDegree d) (F : A → σ.TwistedKDegree d →+ Z.obj circle ⊗[k] k) :
    ¬ ∀ x y, Z.circleCounit.lTensor (Z.obj circle) (φ x ⊗ₜ φ y) = F x (ρ y) := fun h =>
  Z.lTensor_circleCounit_ne_zero <| TensorProduct.ext' fun u v => by
    obtain ⟨x, rfl⟩ := φ.surjective u
    obtain ⟨y, rfl⟩ := φ.surjective v
    rw [h, σ.twistedKDegree_eq_zero_of_odd hd (ρ y), map_zero, LinearMap.zero_apply]

end BordismB.TQFT

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
