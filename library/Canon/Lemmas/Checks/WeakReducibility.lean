/-
Weak reducibility of Heegaard splittings by disjoint essential discs.
-/
import Canon.Manifold3.WeakReducibility

/-!
# Weakly reducible splittings have disjoint essential discs

`Manifold3.IsWeaklyReducibleSplitting` asks for essential discs of the two pieces whose boundary
circles are disjoint.  Another definition asks for essential discs which are themselves disjoint.
The two agree for every pair of pieces that meet exactly in their common boundary, in particular
for the pieces of a Heegaard splitting.

## Main results

* `Checks.WeakReducibility.isWeaklyReducibleSplitting_iff`: for pieces that meet in their boundary.
* `Checks.WeakReducibility.isWeaklyReducibleSplitting_iff_of_isSmoothHeegaardSplitting`: for smooth
  Heegaard splittings.
* `Checks.WeakReducibility.not_isWeaklyReducibleSplitting_iff`: a splitting is strongly irreducible
  exactly when every essential disc of one piece meets every essential disc of the other.
-/

open Set Manifold3
open scoped Manifold ContDiff

namespace Checks.WeakReducibility

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {H₁ H₂ : Set M}

/-- If two pieces meet exactly in their common boundary, the pair is weakly reducible exactly when
there are disjoint essential discs of the two pieces. -/
theorem isWeaklyReducibleSplitting_iff (h₁ : H₁ ∩ H₂ = frontier H₁) (h₂ : H₁ ∩ H₂ = frontier H₂) :
    IsWeaklyReducibleSplitting H₁ H₂ ↔
      ∃ D E : Set M, IsEssentialDiscIn H₁ D ∧ IsEssentialDiscIn H₂ E ∧ Disjoint D E := by
  refine exists₂_congr fun D E => and_congr_right fun hD => and_congr_right fun hE =>
    ⟨fun h => disjoint_left.2 fun x hxD hxE => ?_, fun h => h.mono inter_subset_left
      inter_subset_left⟩
  have hx : x ∈ H₁ ∩ H₂ := ⟨hD.2.1 hxD, hE.2.1 hxE⟩
  exact disjoint_left.1 h ⟨hxD, h₁ ▸ hx⟩ ⟨hxE, h₂ ▸ hx⟩

/-- Two pieces which meet exactly in their common boundary are not weakly reducible exactly when
every essential disc of the first meets every essential disc of the second. -/
theorem not_isWeaklyReducibleSplitting_iff (h₁ : H₁ ∩ H₂ = frontier H₁)
    (h₂ : H₁ ∩ H₂ = frontier H₂) : ¬ IsWeaklyReducibleSplitting H₁ H₂ ↔
      ∀ D E : Set M, IsEssentialDiscIn H₁ D → IsEssentialDiscIn H₂ E → (D ∩ E).Nonempty := by
  simp only [isWeaklyReducibleSplitting_iff h₁ h₂, not_exists, not_and,
    not_disjoint_iff_nonempty_inter]

/-- A smooth Heegaard splitting is weakly reducible exactly when there are disjoint essential discs
of its two handlebodies. -/
theorem isWeaklyReducibleSplitting_iff_of_isSmoothHeegaardSplitting [IsManifold (𝓡 3) ∞ M]
    [T2Space M] {g : ℕ} (h : IsSmoothHeegaardSplitting g H₁ H₂) :
    IsWeaklyReducibleSplitting H₁ H₂ ↔
      ∃ D E : Set M, IsEssentialDiscIn H₁ D ∧ IsEssentialDiscIn H₂ E ∧ Disjoint D E :=
  isWeaklyReducibleSplitting_iff h.inter_eq_frontier_fst h.inter_eq_frontier_snd

end Checks.WeakReducibility
