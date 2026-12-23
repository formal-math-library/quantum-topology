/-
The Segal-Sugawara operator of index zero in terms of the Killing form.
-/
import Canon.Lemmas.ComplementaryLemmas.Sugawara.Level
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.VacuumCenter
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

/-!
# The Segal–Sugawara operator of index zero

The operator `L̃₀` of a smooth module can be written with the basis dual for the Killing form and
with the modes of positive index to the right (`LieAlgebra.sugawaraOperator`).  The Killing form is
`-2` times the critical form, so it differs by a scalar from the operator of the currents.

## Main results

* `ComplementaryLemmas.Sugawara.finsum_int_of_even`: the sum of an even function on the integers.
* `ComplementaryLemmas.Sugawara.dualBasis_kacMoodyForm`: the dual bases for the two forms.
* `ComplementaryLemmas.Sugawara.sugawaraSum_zero`.
-/

universe u v w

open scoped TensorProduct
open LieAlgebra FormalAffineKacMoody

noncomputable section

namespace ComplementaryLemmas.Sugawara

/-- The sum of an even function on the integers with finite support. -/
theorem finsum_int_of_even {A : Type*} [AddCommGroup A] {f : ℤ → A} (hf : f.Even)
    (hfin : f.support.Finite) : ∑ᶠ r, f r = f 0 + 2 • ∑ᶠ n : ℕ, f (n + 1) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ r : ℤ, (N : ℤ) < |r| → f r = 0 := by
    obtain ⟨N, hN⟩ := (hfin.image Int.natAbs).bddAbove
    refine ⟨N, fun r hr ↦ by_contra fun h ↦ ?_⟩
    have := hN ⟨r, h, rfl⟩
    rw [Int.abs_eq_natAbs] at hr
    omega
  rw [finsum_eq_sum_of_support_subset (s := Finset.Icc (-N : ℤ) N) f fun r hr ↦ ?_,
    Finset.sum_Icc_of_even_eq_range hf, Finset.sum_range_succ',
    finsum_eq_sum_of_support_subset (s := Finset.range N) _ fun n hn ↦ ?_]
  · push_cast
    abel
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hn (hN _ (by rw [Int.abs_eq_natAbs]; omega))
  · rw [Finset.coe_Icc, Set.mem_Icc, ← abs_le]
    by_contra h
    exact hr (hN _ (not_le.1 h))

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  [FiniteDimensional k g] [IsKilling k g]

/-- The basis dual for the critical form is `-2` times that for the Killing form. -/
theorem dualBasis_kacMoodyForm {ι : Type*} [Finite ι] [DecidableEq ι] (b : Module.Basis ι k g)
    (i : ι) : (kacMoodyForm k g).dualBasis kacMoodyForm_nondegenerate b i =
      (-2 : k) • (killingForm k g).dualBasis (IsKilling.killingForm_nondegenerate k g) b i := by
  have h : killingForm k g ((kacMoodyForm k g).dualBasis kacMoodyForm_nondegenerate b i) =
      killingForm k g ((-2 : k) •
        (killingForm k g).dualBasis (IsKilling.killingForm_nondegenerate k g) b i) :=
    b.ext fun j ↦ by
      rw [map_smul, LinearMap.smul_apply, LinearMap.BilinForm.apply_dualBasis_left,
        killingForm_eq, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.BilinForm.apply_dualBasis_left]
      norm_num
  exact LinearMap.ker_eq_bot.1 (IsKilling.killingForm_nondegenerate k g).ker_eq_bot h

variable {κ : LinearMap.BilinForm k g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {c : k}
  {M : Type w} [AddCommGroup M] [Module k M] [Module (Enveloping k g κ hκ hκs) M]
  [IsScalarTower k (Enveloping k g κ hκ hκs) M]

/-- The Segal–Sugawara operator of index zero for the critical form is `-4` times the operator for
the Killing form, which carries a factor `½`. -/
theorem sugawaraSum_zero (hc : κ = c • kacMoodyForm k g) (hM : IsSmooth k g κ hκ hκs M)
    (h : ∀ v : M, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x : g,
      loopAction k g κ hκ hκs M (HahnSeries.single (n : ℤ) (1 : k) ⊗ₜ[k] x) v = 0) :
    (levelCurrents hc hM).sugawaraSum kacMoodyForm_nondegenerate (Module.finBasis k g)
      (kacMoodyForm_isSymm k g) 0 = (-4 : k) • sugawaraOperator (loopAction k g κ hκ hκs M) h := by
  refine LinearMap.ext fun v ↦ ?_
  set J := levelCurrents hc hM
  set e := Module.finBasis k g
  set e' := (killingForm k g).dualBasis (IsKilling.killingForm_nondegenerate k g) e
  have hneg (n : ℤ) (hn : n ≤ 0) : J.orderedPair kacMoodyForm_nondegenerate e 0 n v =
      (-2 : k) • ∑ i, J.mode n (e i) (J.mode (-n) (e' i) v) := by
    rw [orderedPair_eq_ite J _ (kacMoodyForm_isSymm k g), if_pos (by omega), zero_sub,
      LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dualBasis_kacMoodyForm, map_smul, Module.End.mul_apply, LinearMap.smul_apply, map_smul]
  have hsymm (n : ℤ) (hn : 0 < n) : J.orderedPair kacMoodyForm_nondegenerate e 0 (-n) =
      J.orderedPair kacMoodyForm_nondegenerate e 0 n := by
    rw [orderedPair_eq_ite J _ (kacMoodyForm_isSymm k g), if_pos (by omega),
      orderedPair_eq_ite J _ (kacMoodyForm_isSymm k g), if_neg (by omega), zero_sub, zero_sub,
      neg_neg]
    exact LinearMap.BilinForm.sum_apply_dualBasis_comm kacMoodyForm_nondegenerate
      (kacMoodyForm_isSymm k g) e (J.mulModes (-n) n)
  have heven : (fun r ↦ J.orderedPair kacMoodyForm_nondegenerate e 0 r v).Even := fun r ↦ by
    dsimp only
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · rw [← hsymm (-r) (by omega), neg_neg]
    · rw [neg_zero]
    · rw [hsymm r hr]
  have key := finsum_int_of_even heven
    (J.finite_support_orderedPair kacMoodyForm_nondegenerate e (kacMoodyForm_isSymm k g) 0 v)
  have hs (n : ℕ) : J.orderedPair kacMoodyForm_nondegenerate e 0 (n + 1) v =
      (-2 : k) • ∑ i, J.mode (-((n + 1 : ℕ) : ℤ)) (e i) (J.mode ((n + 1 : ℕ) : ℤ) (e' i) v) := by
    rw [← hsymm _ (by omega), hneg _ (by omega), neg_neg]
    rfl
  simp only [hs] at key
  rw [LinearMap.smul_apply]
  change ∑ᶠ r, J.orderedPair kacMoodyForm_nondegenerate e 0 r v = (-4 : k) •
    (2 : k)⁻¹ • ∑ a, (J.mode 0 (e a) (J.mode 0 (e' a) v) +
      (2 : k) • ∑ᶠ n : ℕ, J.mode (-((n + 1 : ℕ) : ℤ)) (e a) (J.mode ((n + 1 : ℕ) : ℤ) (e' a) v))
  rw [key, hneg 0 le_rfl, neg_zero, ← smul_finsum, finsum_sum_comm, Finset.sum_add_distrib,
    ← Finset.smul_sum]
  · module
  · intro i _
    obtain ⟨N, hN⟩ := h v
    refine (Set.finite_Iio N).subset fun n hn ↦ by_contra fun hn' ↦ hn ?_
    have h0 : J.mode ((n + 1 : ℕ) : ℤ) (e' i) v = 0 := hN (n + 1)
      (by rw [Set.mem_Iio, not_lt] at hn'; omega) _
    dsimp only
    rw [h0, map_zero]

end ComplementaryLemmas.Sugawara
