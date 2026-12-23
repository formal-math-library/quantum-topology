/-
The cusps of an oriented hyperbolic manifold of finite volume and their parabolic fixed points.
-/
import Canon.Hyperbolic.BlochInvariant
import Canon.Lemmas.Hyperbolic.CuspRegion
import Canon.Lemmas.Hyperbolic.CuspCompactificationSpace
import Canon.Lemmas.Hyperbolic.SiteCells.ParabolicCentres

/-!
# The cusps of an oriented hyperbolic manifold of finite volume

The parabolic fixed points of the group of an oriented structure with coordinates of its cusps
are the translates of the centres of these coordinates, and two centres are
translates of one another only for one cusp, by an element of the group of this cusp.

## Main results

* `Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_centre_eq`
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.eq_of_centre_eq`
-/

noncomputable section

open Set Matrix Topology
open scoped MatrixGroups OnePoint

namespace Hyperbolic

open UpperHalfSpace

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

namespace IsCuspCoordinates

variable {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- Translates of centres are parabolic fixed points. -/
theorem isParabolicFixedPoint_centre (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {A : SL(2, ℂ)} (hA : moebius A ∈ S.Γ) (i : Fin k) :
    IsParabolicFixedPoint S.Γ (moebiusAtInfinity (A * g i) ∞) := by
  have := isParabolicFixedPoint_cuspPoint (hΓ := hΓ) h (SiteCells.Orbit.of ⟨_, hA⟩ i)
  exact (cuspPoint_of (hΓ := hΓ) (γ := ⟨_, hA⟩) (g := g) rfl i) ▸ this

/-- **Every parabolic fixed point is a translate of a centre.** -/
theorem exists_centre_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) {p : OnePoint ℂ}
    (hp : IsParabolicFixedPoint S.Γ p) :
    ∃ (A : SL(2, ℂ)) (i : Fin k), moebius A ∈ S.Γ ∧ moebiusAtInfinity (A * g i) ∞ = p := by
  obtain ⟨v, rfl⟩ := exists_cuspPoint_eq (hΓ := hΓ) h hp
  obtain ⟨γ, i, rfl⟩ := v.exists_of_eq
  obtain ⟨A, hA⟩ := MonoidHom.mem_range.1 (hΓ γ.2)
  exact ⟨A, i, hA ▸ γ.2, (cuspPoint_of hA i).symm⟩

/-- **Two centres are translates only for one cusp**, by an element of the group of this cusp. -/
theorem eq_of_centre_eq (h : S.IsCuspCoordinates m l g a b) {i j : Fin k} {A : SL(2, ℂ)}
    (hA : moebius A ∈ S.Γ) (he : moebiusAtInfinity (A * g i) ∞ = moebiusAtInfinity (g j) ∞) :
    i = j ∧ moebius A ∈ Subgroup.closure
      {(m i : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l i : UpperHalfSpace ≃ᵢ UpperHalfSpace)} := by
  obtain ⟨c, hc, hball⟩ := exists_horoball_eq_of_infty_eq he
  refine h.eq_of_nonempty i j _ hA ⟨g j • UpperHalfSpace.mk 0 (max c 1 + 1) ?_, ?_, ?_⟩
  · positivity
  · rw [moebius_image_horoball, hball]
    exact ⟨_, lt_of_le_of_lt (le_max_left c 1) (lt_add_one _), rfl⟩
  · exact ⟨_, lt_of_le_of_lt (le_max_right c 1) (lt_add_one _), rfl⟩

end IsCuspCoordinates

end CompleteStructure

end Hyperbolic
