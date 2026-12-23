/-
The multiplication rule of the quantum skein algebra of the torus gives a positive basis.
-/
import Canon.Algebra.PositiveBasis
import Canon.Lemmas.Algebra.ChebyshevFamily
import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.Algebra.Order.Ring.Int

/-!
# The product-to-sum formula gives a positive basis over the Laurent polynomials

The example of a positive basis over `ℤ[q, q⁻¹]` with which Thurston (*A positive basis for
surface skein algebras*, Equation 23) supports the conjecture that the bracelets are positive is
the rule `C_u C_v = q ^ ω(u, v) C_(u + v) + q ^ (-ω(u, v)) C_(u - v)` of Frohman and Gelca.  It
holds for the elements `C_v = e v + e (-v)` of the symmetric part of a quantum torus.

* `Checks.LaurentPositiveBasis.isLaurentPositiveBasis_threaded`: together with `1` they form a
  positive basis of the symmetric part.
-/

open Skein Skein.QuantumTorus
open scoped LaurentPolynomial

namespace Checks.LaurentPositiveBasis

variable {Λ : Type*} [AddCommGroup Λ] {R : Type*} [CommRing R] (q : Rˣ) (ω : Λ →+ Λ →+ ℤ)

/-- The unit and the elements `e v + e (-v)`, `v ≠ 0`, of the symmetric part of a quantum torus
are linearly independent, if the lattice has no element of order two. -/
theorem linearIndependent_threaded (h2 : ∀ v : Λ, v + v = 0 → v = 0) :
    LinearIndependent R fun b : ↥(insert 1 (threaded q ω '' {0}ᶜ)) =>
      (b : symmetricSubalgebra q ω) := by
  classical
  have hone : (basis q ω).repr (1 : QuantumTorus R q ω) = Finsupp.single 0 1 := by
    rw [← e_zero, repr_e]
  have ht : ∀ v : Λ, (basis q ω).repr (threaded q ω v : QuantumTorus R q ω) =
      Finsupp.single v 1 + Finsupp.single (-v) 1 := fun v => by
    rw [coe_threaded, map_add, repr_e, repr_e]
  rw [linearIndependent_iff']
  intro s g hg b hb
  -- a coordinate in which `b` is `1` and the other members are `0`
  obtain ⟨v, hv, hv'⟩ : ∃ v : Λ,
      (basis q ω).repr ((b : symmetricSubalgebra q ω) : QuantumTorus R q ω) v = 1 ∧
      ∀ c : ↥(insert 1 (threaded q ω '' {0}ᶜ)), c ≠ b →
        (basis q ω).repr ((c : symmetricSubalgebra q ω) : QuantumTorus R q ω) v = 0 := by
    obtain ⟨_, rfl | ⟨v, hv, rfl⟩⟩ := b
    · refine ⟨0, by simp [hone], ?_⟩
      rintro ⟨_, rfl | ⟨w, hw, rfl⟩⟩ hne
      · exact absurd rfl hne
      · have hw' : w ≠ 0 := hw
        simp [ht, hw']
    · have hv' : v ≠ 0 := hv
      have hneg : -v ≠ v := fun h => hv' (h2 v (by nth_rewrite 1 [← h]; exact neg_add_cancel v))
      refine ⟨v, by simp [ht, hneg], ?_⟩
      rintro ⟨_, rfl | ⟨w, hw, rfl⟩⟩ hne
      · simp [hone, hv'.symm]
      · have h1 : w ≠ v := fun h => hne (by simp [h])
        have h3 : -w ≠ v := fun h => hne (by simp [← h, threaded_neg])
        simp [ht, h1, h3]
  have h := congrArg (fun x : symmetricSubalgebra q ω =>
    (basis q ω).repr (x : QuantumTorus R q ω) v) hg
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul, map_sum, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, map_zero,
    Finsupp.zero_apply] at h
  rwa [Finset.sum_eq_single_of_mem b hb fun c _ hc => by rw [hv' c hc, mul_zero], hv,
    mul_one] at h

/-- The unit and the elements `e v + e (-v)`, `v ≠ 0`, span the symmetric part of a quantum
torus, if the lattice has no element of order two. -/
theorem span_threaded (h2 : ∀ v : Λ, v + v = 0 → v = 0) :
    Submodule.span R (Set.range fun b : ↥(insert 1 (threaded q ω '' {0}ᶜ)) =>
      (b : symmetricSubalgebra q ω)) = ⊤ := by
  rw [Subtype.range_coe, eq_top_iff]
  rintro x -
  have hle : Submodule.span R (insert 1 (Set.range fun v =>
      (threaded q ω v : QuantumTorus R q ω))) ≤
      (Submodule.span R (insert 1 (threaded q ω '' {0}ᶜ))).map
        (symmetricSubalgebra q ω).val.toLinearMap := by
    rw [Submodule.span_le]
    have h1 : (1 : symmetricSubalgebra q ω) ∈ Submodule.span R (insert 1 (threaded q ω '' {0}ᶜ)) :=
      Submodule.subset_span (Set.mem_insert _ _)
    rintro _ (rfl | ⟨v, rfl⟩)
    · exact ⟨1, h1, rfl⟩
    · refine ⟨threaded q ω v, ?_, rfl⟩
      by_cases hv : v = 0
      · rw [hv, threaded_zero, ← one_add_one_eq_two]
        exact add_mem h1 h1
      · exact Submodule.subset_span (Or.inr ⟨v, hv, rfl⟩)
  have hx : (x : QuantumTorus R q ω) ∈ Subalgebra.toSubmodule (symmetricSubalgebra q ω) := x.2
  rw [symmetricSubalgebra_toSubmodule h2] at hx
  obtain ⟨y, hy, hyx⟩ := hle hx
  rwa [← Subtype.ext hyx]

/-- **The Frohman–Gelca basis is positive.**  In the symmetric part of a quantum torus over
`ℤ[q, q⁻¹]`, the unit and the elements `e v + e (-v)`, for `v ≠ 0`, form a positive basis. -/
theorem isLaurentPositiveBasis_threaded (h2 : ∀ v : Λ, v + v = 0 → v = 0) :
    Algebra.IsLaurentPositiveBasis ℤ
      fun b : ↥(insert 1 (threaded (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ω '' {0}ᶜ)) =>
        (b : symmetricSubalgebra (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ω) := by
  classical
  set q := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit with hq
  let P := Submodule.span (LaurentPolynomial.nonneg ℤ)
    (Set.range fun b : ↥(insert 1 (threaded q ω '' {0}ᶜ)) => (b : symmetricSubalgebra q ω))
  have hmem : ∀ b ∈ insert 1 (threaded q ω '' {0}ᶜ), b ∈ P := fun b hb =>
    Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩
  have hthr : ∀ v, threaded q ω v ∈ P := fun v => by
    by_cases hv : v = 0
    · rw [hv, threaded_zero, ← one_add_one_eq_two]
      exact add_mem (hmem 1 (Or.inl rfl)) (hmem 1 (Or.inl rfl))
    · exact hmem _ (Or.inr ⟨v, hv, rfl⟩)
  have hT : ∀ (n : ℤ), ∀ y ∈ P, ((q ^ n : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) • y ∈ P := fun n y hy => by
    have hn : ((q ^ n : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) ∈ LaurentPolynomial.nonneg ℤ := fun k => by
      rw [hq, LaurentPolynomial.val_unit_T_zpow, LaurentPolynomial.T,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> decide
    exact P.smul_mem ⟨_, hn⟩ hy
  refine ⟨linearIndependent_threaded q ω h2, span_threaded q ω h2, fun i j => ?_⟩
  have hij : (i : symmetricSubalgebra q ω) * j ∈ P := by
    obtain ⟨_, rfl | ⟨v, -, rfl⟩⟩ := i
    · rw [one_mul]
      exact hmem _ j.2
    · obtain ⟨_, rfl | ⟨w, -, rfl⟩⟩ := j
      · rw [mul_one]
        exact hthr v
      · rw [threaded_mul_threaded]
        exact add_mem (hT _ _ (hthr _)) (hT _ _ (hthr _))
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hij
  refine ⟨c.mapRange Subtype.val rfl, fun k => (c k).2, hc.symm.trans (Eq.symm ?_)⟩
  exact Finsupp.sum_mapRange_index fun k => zero_smul _ _

end Checks.LaurentPositiveBasis
