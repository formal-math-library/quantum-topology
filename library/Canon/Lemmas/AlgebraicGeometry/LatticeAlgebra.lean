import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.FiniteType

/-!
# The group algebra of a lattice over the rational numbers

For a free abelian group `Λ` of finite rank, the group algebra `ℚ[Λ]` is a Noetherian domain: it
is the ring of functions of the split torus over `ℚ` whose characters are the elements of `Λ`.
This file also treats its elements with natural coefficients, the sums of characters: they are
closed under sums and products, and a ring homomorphism to an ordered field which is positive on
the characters is positive on every non-zero sum of characters.
-/

namespace AddMonoidAlgebra

variable (Λ : Type*) [AddCommGroup Λ]

/-- The group algebra over `ℚ` of a free abelian group is a domain. -/
instance isDomain_of_free [Module.Free ℤ Λ] : IsDomain (AddMonoidAlgebra ℚ Λ) :=
  haveI : UniqueSums Λ :=
    (Module.Free.chooseBasis ℤ Λ).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  inferInstance

/-- The group algebra over `ℚ` of a finitely generated abelian group is a Noetherian ring. -/
instance isNoetherianRing_of_finite [Module.Finite ℤ Λ] :
    IsNoetherianRing (AddMonoidAlgebra ℚ Λ) :=
  haveI : AddMonoid.FG Λ := by
    rw [← AddGroup.fg_iff_addMonoid_fg, ← Module.Finite.iff_addGroup_fg]
    infer_instance
  Algebra.FiniteType.isNoetherianRing ℚ _

variable {Λ}

/-- The coefficients of `1` are natural numbers. -/
theorem exists_natCast_coeff_one (v : Λ) : ∃ n : ℕ, (1 : AddMonoidAlgebra ℚ Λ).coeff v = n := by
  classical
  rw [one_def, coeff_single, Finsupp.single_apply]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

omit [AddCommGroup Λ] in
/-- The coefficients of a basis element with a natural coefficient are natural numbers. -/
theorem exists_natCast_coeff_single (w : Λ) (k : ℕ) (v : Λ) :
    ∃ n : ℕ, (single w (k : ℚ) : AddMonoidAlgebra ℚ Λ).coeff v = n := by
  classical
  rw [coeff_single, Finsupp.single_apply]
  split_ifs
  · exact ⟨k, rfl⟩
  · exact ⟨0, by simp⟩

/-- A sum of two elements with natural coefficients has natural coefficients. -/
theorem exists_natCast_coeff_add {f g : AddMonoidAlgebra ℚ Λ}
    (hf : ∀ v, ∃ n : ℕ, f.coeff v = n) (hg : ∀ v, ∃ n : ℕ, g.coeff v = n) (v : Λ) :
    ∃ n : ℕ, (f + g).coeff v = n := by
  obtain ⟨a, ha⟩ := hf v
  obtain ⟨b, hb⟩ := hg v
  exact ⟨a + b, by rw [coeff_add, Finsupp.add_apply, ha, hb, Nat.cast_add]⟩

/-- A product of two elements with natural coefficients has natural coefficients. -/
theorem exists_natCast_coeff_mul {f g : AddMonoidAlgebra ℚ Λ}
    (hf : ∀ v, ∃ n : ℕ, f.coeff v = n) (hg : ∀ v, ∃ n : ℕ, g.coeff v = n) (v : Λ) :
    ∃ n : ℕ, (f * g).coeff v = n := by
  classical
  choose a ha using hf
  choose b hb using hg
  refine ⟨f.coeff.sum fun m₁ _ => g.coeff.sum fun m₂ _ => if m₁ + m₂ = v then a m₁ * b m₂ else 0,
    ?_⟩
  rw [coeff_mul]
  unfold Finsupp.sum
  push_cast
  refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
  rw [ha, hb]

/-- A ring homomorphism from the group algebra `ℚ[Λ]` to an ordered field which is positive on
the basis elements is positive on every non-zero element with natural coefficients. -/
theorem map_pos_of_natCast_coeff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (φ : AddMonoidAlgebra ℚ Λ →+* K) (hφ : ∀ v, 0 < φ (single v 1)) {f : AddMonoidAlgebra ℚ Λ}
    (hf : f ≠ 0) (hn : ∀ v, ∃ n : ℕ, f.coeff v = n) : 0 < φ f := by
  choose a ha using hn
  have hsum : φ f = ∑ v ∈ f.coeff.support, (a v : K) * φ (single v 1) := by
    conv_lhs => rw [← sum_coeff_single f]
    unfold Finsupp.sum
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h1 : (single v (f.coeff v) : AddMonoidAlgebra ℚ Λ) = (a v : AddMonoidAlgebra ℚ Λ) *
        single v 1 := by
      rw [natCast_def, single_mul_single, zero_add, mul_one, ha]
    rw [h1, map_mul, map_natCast]
  rw [hsum]
  obtain ⟨w, hw⟩ : ∃ w, f.coeff w ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf (coeff_eq_zero.mp (Finsupp.ext hc))
  refine Finset.sum_pos' (fun v _ => mul_nonneg (Nat.cast_nonneg _) (hφ v).le)
    ⟨w, Finsupp.mem_support_iff.mpr hw, mul_pos ?_ (hφ w)⟩
  have : a w ≠ 0 := fun h => hw (by rw [ha, h, Nat.cast_zero])
  exact_mod_cast Nat.pos_of_ne_zero this

end AddMonoidAlgebra
