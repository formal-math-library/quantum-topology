/-
The Alexander norm of a space, with no choice of an Alexander polynomial.
-/
import Canon.Lemmas.Manifold3.FreeFirstHomology

/-!
# The Alexander norm of a space

`Manifold3.alexanderNorm` reads the norm from an Alexander polynomial.  The sources speak of the
polynomial and of the norm of a 3-manifold: a space with finitely generated fundamental group, such
as a compact manifold, has an Alexander polynomial, unique up to factors `± h`, and all of them give
one norm.

## Main results

* `Manifold3.exists_isAlexanderPolynomial_iff`
* `Manifold3.existsUnique_alexanderNorm`
-/

open Manifold3

/-- **The Alexander polynomial is defined up to `± H`**: a space with finitely generated fundamental
group has an Alexander polynomial, and the others are its products with `± h`. -/
theorem Manifold3.exists_isAlexanderPolynomial_iff {X : Type*} [TopologicalSpace X] (x₀ : X)
    [Group.FG (FundamentalGroup X x₀)] :
    ∃ Δ₀ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀), ∀ Δ, IsAlexanderPolynomial x₀ Δ ↔
      ∃ h, Δ = Δ₀ * AddMonoidAlgebra.single h 1 ∨ Δ = Δ₀ * AddMonoidAlgebra.single h (-1) := by
  obtain ⟨_, _⟩ := free_finite_freeFirstHomology (X := X) (x₀ := x₀)
  have := AddMonoidAlgebra.uniqueFactorizationMonoid_int_of_free (FreeFirstHomology X x₀)
  have : TwoUniqueSums (FreeFirstHomology X x₀) :=
    (Module.finBasis ℤ (FreeFirstHomology X x₀)).equivFun.toAddEquiv.twoUniqueSums_iff.mpr
      inferInstance
  obtain ⟨Δ₀, hΔ₀⟩ := Module.exists_isOrder (R := AddMonoidAlgebra ℤ (FreeFirstHomology X x₀))
    (M := Alexander.MultiModule (deckClass X x₀) deckClass_surjective)
  refine ⟨Δ₀, fun Δ => hΔ₀.iff_associated.trans ⟨?_, ?_⟩⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨h, hu | hu⟩ := AddMonoidAlgebra.int_isUnit_iff.1 u.isUnit
    · exact ⟨h, .inl (by rw [hu])⟩
    · exact ⟨h, .inr (by rw [hu])⟩
  · rintro ⟨h, rfl | rfl⟩
    · exact associated_mul_unit_right _ _ (AddMonoidAlgebra.int_isUnit_iff.2 ⟨h, .inl rfl⟩)
    · exact associated_mul_unit_right _ _ (AddMonoidAlgebra.int_isUnit_iff.2 ⟨h, .inr rfl⟩)

/-- **The Alexander norm of a space**: a space with finitely generated fundamental group has an
Alexander polynomial, and all its Alexander polynomials give the same norm. -/
theorem Manifold3.existsUnique_alexanderNorm {X : Type*} [TopologicalSpace X] (x₀ : X)
    [Group.FG (FundamentalGroup X x₀)] :
    ∃! n : RealFirstCohomology X x₀ → ℝ,
      ∃ (Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)) (hΔ : IsAlexanderPolynomial x₀ Δ),
        alexanderNorm hΔ = n := by
  obtain ⟨_, _⟩ := free_finite_freeFirstHomology (X := X) (x₀ := x₀)
  have := AddMonoidAlgebra.uniqueFactorizationMonoid_int_of_free (FreeFirstHomology X x₀)
  have : UniqueSums (FreeFirstHomology X x₀) :=
    (Module.finBasis ℤ (FreeFirstHomology X x₀)).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  obtain ⟨Δ, hΔ⟩ := Module.exists_isOrder (R := AddMonoidAlgebra ℤ (FreeFirstHomology X x₀))
    (M := Alexander.MultiModule (deckClass X x₀) deckClass_surjective)
  refine ⟨_, ⟨Δ, hΔ, rfl⟩, ?_⟩
  rintro _ ⟨Δ', hΔ', rfl⟩
  exact supportWidth_congr (hΔ.iff_associated.1 hΔ')
