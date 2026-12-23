/-
Tests for the disjoint union of polarised manifolds.
-/
import Canon.FieldTheory.BVBFV.DisjointUnion
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.Intervals

/-!
# Tests for the disjoint union of polarised manifolds

Integrals over the disjoint union and over its boundary are the sums of those over the two parts,
and a boundary point is in the `A`-representation exactly if it is in its own manifold.  The union
is the gluing of the parts along nothing, and its residual fields are the pairs of theirs, with the
sum of the pairings.
-/

noncomputable section

namespace BVBFV.DisjointUnionSanity

open scoped Manifold ContDiff
open QuantisationTheory.BVBFV.DisjointUnion

set_option maxSynthPendingDepth 3

variable {n : ℕ} (P₁ P₂ : PolarisedManifold n)

/-- **An integral over the disjoint union** is the sum of those over the two parts. -/
theorem integral_eq_add {k : ℕ}
    {α : (x : (P₁.disjointUnion P₂).M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin k]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm (𝓡∂ (n + 1)) α) :
    Manifold.integral (𝓡∂ (n + 1)) (P₁.disjointUnion P₂).orientation α =
      Manifold.integral (𝓡∂ (n + 1)) P₁.orientation (Manifold.pullback
          (N := (P₁.disjointUnion P₂).M) (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Sum.inl α) +
        Manifold.integral (𝓡∂ (n + 1)) P₂.orientation (Manifold.pullback
          (N := (P₁.disjointUnion P₂).M) (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Sum.inr α) :=
  Manifold.integral_sum_pullback _ _ hα.continuousInCharts

/-- **So is an integral over its boundary.** -/
theorem integral_boundary_eq_add {k : ℕ}
    {β : (y : (P₁.disjointUnion P₂).N) → TangentSpace (𝓡 n) y [⋀^Fin k]→L[ℝ] ℝ}
    (hβ : Manifold.IsSmoothForm (𝓡 n) β) :
    Manifold.integral (𝓡 n) (P₁.disjointUnion P₂).boundaryOrientation β =
      Manifold.integral (𝓡 n) P₁.boundaryOrientation (Manifold.pullback
          (N := (P₁.disjointUnion P₂).N) (𝓡 n) (𝓡 n) Sum.inl β) +
        Manifold.integral (𝓡 n) P₂.boundaryOrientation (Manifold.pullback
          (N := (P₁.disjointUnion P₂).N) (𝓡 n) (𝓡 n) Sum.inr β) :=
  Manifold.integral_sum_pullback _ _ hβ.continuousInCharts

/-- **The two parts keep their polarisations.** -/
theorem preimage_aPart :
    {y : P₁.N | (Sum.inl y : P₁.N ⊕ P₂.N) ∈ (P₁.disjointUnion P₂).aPart} = P₁.aPart ∧
      {y : P₂.N | (Sum.inr y : P₁.N ⊕ P₂.N) ∈ (P₁.disjointUnion P₂).aPart} = P₂.aPart :=
  ⟨preimage_inl_aPart P₁ P₂, preimage_inr_aPart P₁ P₂⟩

/-- **The disjoint union is the gluing of its parts along nothing.** -/
theorem exists_gluing_along_nothing :
    ∃ G : BoundaryGluing P₁ P₂ (P₁.disjointUnion P₂), IsEmpty G.S ∧
      ∀ x : P₁.M ⊕ P₂.M, G.fold x = x :=
  ⟨unionGluing P₁ P₂, isEmpty_unionGluing_seam P₁ P₂, fun _ => rfl⟩

/-- **The residual fields of the disjoint union are the pairs** of residual fields of the parts, and
the pairing is the sum of the pairings. -/
theorem exists_residualFields_equiv :
    ∃ e : ∀ g, ResidualFields (P₁.disjointUnion P₂) g ≃ₗ[ℝ]
        ResidualFields P₁ g × ResidualFields P₂ g,
      ∀ g h v w, residualPairing (P₁.disjointUnion P₂) g h v w =
        residualPairing P₁ g h (e g v).1 (e h w).1 +
          residualPairing P₂ g h (e g v).2 (e h w).2 := by
  obtain ⟨e, -, -, he⟩ := exists_residualFields_union P₁ P₂
  exact ⟨e, he⟩

open IntervalEdge in
/-- **Example:** an interval with one end in the `A`-representation has no residual fields, one with
none has some, and so has their disjoint union, in the degrees `1` and `-2` alone. -/
theorem residualFields_intervals :
    Nontrivial (ResidualFields (mixed.disjointUnion none) 1) ∧
      ∀ g : ℤ, g ≠ 1 → g ≠ -2 → Subsingleton (ResidualFields (mixed.disjointUnion none) g) :=
  ⟨nontrivial_residualFields_union, fun _ => subsingleton_residualFields_union⟩

end BVBFV.DisjointUnionSanity

end
