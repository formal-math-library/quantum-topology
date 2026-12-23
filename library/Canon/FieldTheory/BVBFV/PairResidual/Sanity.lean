import Canon.FieldTheory.BVBFV.PairResidual
import Canon.FieldTheory.BVBFV.PolarisedManifold.Sanity
import Canon.Lemmas.FieldTheory.BVBFV.Identification
import Canon.Lemmas.FieldTheory.BVBFV.IntervalClasses
import Canon.Lemmas.FieldTheory.BVBFV.SeamComplex
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.ResidualFields
import Canon.Models.BVBFV.IntervalGluing

/-!
# Tests for the residual fields of two pieces

The residual fields of two pieces are those of their disjoint union, by restriction, with the sum of
the pairings, an odd symplectic form.  The residual fields of every manifold glued from the pieces
embed in them, and can be fewer.
-/

noncomputable section

namespace BVBFV.PairResidualSanity

open scoped Manifold ContDiff
open Function Module Manifold IntervalModel PolarisedManifoldSanity
open QuantisationTheory.BVBFV.DisjointUnion

set_option maxSynthPendingDepth 3

variable {n : ℕ} (P₁ P₂ : PolarisedManifold n)

/-- The class of an `A`-field goes to the classes of its restrictions to the two pieces. -/
def RestrictsA (e : ∀ g, ResidualFields (P₁.disjointUnion P₂) g ≃ₗ[ℝ] PairResidual P₁ P₂ g) :
    Prop :=
  ∀ (p : ℕ) (α : (P₁.disjointUnion P₂).closedA p), ∃ (α₁ : P₁.closedA p) (α₂ : P₂.closedA p),
    α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (left P₁ P₂) α.1.1 ∧
    α₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (right P₁ P₂) α.1.1 ∧
    e _ (residualA _ p ((P₁.disjointUnion P₂).classA p α)) =
      (residualA P₁ p (P₁.classA p α₁), residualA P₂ p (P₂.classA p α₂))

/-- The class of a `B`-field goes to the classes of its restrictions to the two pieces. -/
def RestrictsB (e : ∀ g, ResidualFields (P₁.disjointUnion P₂) g ≃ₗ[ℝ] PairResidual P₁ P₂ g) :
    Prop :=
  ∀ (q : ℕ) (β : (P₁.disjointUnion P₂).closedB q), ∃ (β₁ : P₁.closedB q) (β₂ : P₂.closedB q),
    β₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (left P₁ P₂) β.1.1 ∧
    β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (right P₁ P₂) β.1.1 ∧
    e _ (residualB _ q ((P₁.disjointUnion P₂).classB q β)) =
      (residualB P₁ q (P₁.classB q β₁), residualB P₂ q (P₂.classB q β₂))

/-- The residual fields of the disjoint union are those of the pair: a class goes to its
restrictions to the two pieces, and the pairing to the sum of the pairings. -/
theorem exists_union :
    ∃ e : ∀ g, ResidualFields (P₁.disjointUnion P₂) g ≃ₗ[ℝ] PairResidual P₁ P₂ g,
      RestrictsA P₁ P₂ e ∧ RestrictsB P₁ P₂ e ∧
      ∀ g h v w, residualPairing (P₁.disjointUnion P₂) g h v w =
        pairForm (residualPairing P₁) (residualPairing P₂) g h (e g v) (e h w) :=
  exists_residualFields_union P₁ P₂

/-- The pair has no residual fields of a degree exactly when the disjoint union has none. -/
theorem subsingleton_iff_union (g : ℤ) :
    Subsingleton (PairResidual P₁ P₂ g) ↔ Subsingleton (ResidualFields (P₁.disjointUnion P₂) g) :=
  ((exists_residualFields_union P₁ P₂).choose g).toEquiv.subsingleton_congr.symm

/-- The residual fields of the pair are an odd symplectic space, with the sum of the pairings. -/
theorem isOddSymplectic_pair :
    IsOddSymplectic (pairForm (residualPairing P₁) (residualPairing P₂)) :=
  isOddSymplectic_pairForm (isResidualPairing_residualPairing P₁).isOddSymplectic
    (isResidualPairing_residualPairing P₂).isOddSymplectic

variable {P₁ P₂}

/-- The residual fields of a glued manifold embed in those of the pair of its pieces, and the
pairing is kept. -/
theorem exists_injective_of_gluing {P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) :
    ∃ Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g, (∀ g, Injective (Φ g)) ∧
      ∀ g h v w, pairForm (residualPairing P₁) (residualPairing P₂) g h (Φ g v) (Φ h w) =
        residualPairing P g h v w := by
  have h := isResidualPairing_residualPairing P
  obtain ⟨Φ, hΦ⟩ := G.exists_compatibleIdentification (isResidualPairing_residualPairing P₁)
    (isResidualPairing_residualPairing P₂) h
  refine ⟨Φ, fun g => (injective_iff_map_eq_zero _).2 fun v hv =>
    h.isOddSymplectic.2.2.2.2 g v fun k w => ?_, hΦ.1⟩
  rw [← hΦ.1, hv, map_zero, LinearMap.zero_apply]

/-- An interval without `A`-ends glued to one without `B`-ends is an interval with one end of each
kind.  It has no residual fields, while the pair of its pieces has some. -/
theorem exists_gluing_without_fields :
    ∃ P : PolarisedManifold 0, Nonempty (BoundaryGluing free (interval Set.univ) P) ∧
      (∀ g, Subsingleton (ResidualFields P g)) ∧
      Nontrivial (PairResidual free (interval Set.univ) 1) := by
  refine ⟨_, ⟨halves ∅ Set.univ (Set.notMem_empty _) (Set.mem_univ _)⟩, fun g =>
    interval_mixed_residualFields ?_ ?_ g, ?_⟩
  · exact ⟨Sum.inr 0, Or.inr ⟨Sum.inr 0, Set.mem_univ _, rfl⟩⟩
  · intro h
    rcases Set.eq_univ_iff_forall.1 h (Sum.inl 0) with ⟨_, he, _⟩ | ⟨_, _, he⟩
    exacts [he, nomatch he]
  · have := nontrivial_degree_one
    exact inferInstanceAs
      (Nontrivial (ResidualFields free 1 × ResidualFields (interval Set.univ) 1))

/-- Both pieces of two intervals without `A`-ends have a residual field of degree one, so the
residual fields of the pair have one nonzero in both components. -/
theorem exists_both_components :
    ∃ v : PairResidual free free 1, v.1 ≠ 0 ∧ v.2 ≠ 0 := by
  have := nontrivial_degree_one
  obtain ⟨w, hw⟩ := exists_ne (0 : ResidualFields free 1)
  exact ⟨(w, w), hw, hw⟩

end BVBFV.PairResidualSanity

end
