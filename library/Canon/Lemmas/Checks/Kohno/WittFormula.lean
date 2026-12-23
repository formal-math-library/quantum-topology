import Canon.Lemmas.Checks.FreeLiePrimitives
import Canon.Lemmas.Checks.Kohno.MultisetSeries
import Canon.Lemmas.Checks.Kohno.OrderedProducts
import Canon.Lemmas.Checks.Kohno.PowerProducts

/-!
# Witt's formula

The ordered products of a homogeneous basis of the free Lie algebra on `r` generators are a basis of
the free algebra, which has dimension `r ^ n` in degree `n`. So the dimensions `w d` of the parts of
the free Lie algebra satisfy `∏ (1 - t ^ d) ^ w d = 1 - r t`, and the numbers `d * w d` for the
divisors `d` of `n` add up to `r ^ n`.

* `Checks.WittFormula.X_pow_dvd_prod_sub`: the product, up to any degree.
* `Checks.WittFormula.sum_divisors_finrank`: the sum.
* `Checks.WittFormula.finrank_gradedPart_fin_two`: the values `2, 1, 2, 3, 6` for two generators.
-/

namespace Checks.WittFormula

open FreeLieAlgebra Checks.OrderedProducts

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {X : Type*} [Finite X]

/-- The words of length `n` are a basis of the part of degree `n` of the free algebra. -/
theorem nonempty_basis_freeAlgebra (K : Type*) [Field K] (X : Type*) (n : ℕ) :
    Nonempty (Module.Basis (List.Vector X n) K (FreeAlgebra.gradedPart K X n)) := by
  have h : LinearIndependent K fun w : List.Vector X n =>
      FreeAlgebra.basisFreeMonoid K X (FreeMonoid.ofList w.1) :=
    (FreeAlgebra.basisFreeMonoid K X).linearIndependent.comp _ fun _ _ h => Subtype.ext h
  refine ⟨(Module.Basis.span h).map (LinearEquiv.ofEq _ _ ?_)⟩
  rw [FreeAlgebra.gradedPart_eq_span_basis, Set.image_eq_range]
  rfl

/-- The homogeneous parts of the free algebra are finite-dimensional. -/
instance finite_freeAlgebra_gradedPart (n : ℕ) :
    Module.Finite K (FreeAlgebra.gradedPart K X n) := by
  cases nonempty_fintype X
  obtain ⟨b⟩ := nonempty_basis_freeAlgebra K X n
  exact .of_basis b

/-- There are `r ^ n` words of length `n` in `r` letters. -/
theorem finrank_freeAlgebra_gradedPart (n : ℕ) :
    Module.finrank K (FreeAlgebra.gradedPart K X n) = Nat.card X ^ n := by
  cases nonempty_fintype X
  obtain ⟨b⟩ := nonempty_basis_freeAlgebra K X n
  rw [Module.finrank_eq_card_basis b, card_vector, Nat.card_eq_fintype_card]

variable [CharZero K]

/-- The homogeneous parts of the free Lie algebra are finite-dimensional. -/
instance finite_gradedPart (n : ℕ) : Module.Finite K (gradedPart K X n) := by
  let f : gradedPart K X n →ₗ[K] FreeAlgebra.gradedPart K X n :=
    ((toFreeAlgebra K X : FreeLieAlgebra K X →ₗ[K] FreeAlgebra K X).restrict fun _ =>
      toFreeAlgebra_mem_gradedPart)
  exact Module.Finite.of_injective f fun a b h =>
    Subtype.ext (toFreeAlgebra_injective (congrArg Subtype.val h))

open scoped TensorProduct in
/-- The ordered products of the members of a homogeneous basis of the free Lie algebra are a basis
of the free algebra: there are `r ^ n` of them in degree `n`. -/
theorem card_multiset_eq (n : ℕ) :
    Nat.card {s : Multiset (Σ d, Fin (Module.finrank K (gradedPart K X d))) //
      (s.map Sigma.fst).sum = n} = Nat.card X ^ n := by
  classical
  let : LinearOrder (Σ d, Fin (Module.finrank K (gradedPart K X d))) :=
    linearOrderOfSTO WellOrderingRel
  let T : FreeLieAlgebra K X →ₗ[K] FreeAlgebra K X := toFreeAlgebra K X
  let b d := Module.finBasis K (gradedPart K X d)
  let e := isInternal_gradedPart.collectedBasis b
  have he : ∀ i, e i = b i.1 i.2 := fun i => by simp [e]
  let x i := T (e i)
  have hx : LinearIndependent K x :=
    e.linearIndependent.map' T (LinearMap.ker_eq_bot.mpr toFreeAlgebra_injective)
  have hxd : ∀ i, x i ∈ FreeAlgebra.gradedPart K X i.1 := fun i =>
    toFreeAlgebra_mem_gradedPart (by rw [he]; exact (b i.1 i.2).2)
  have hT : ∀ d, ∀ a ∈ gradedPart K X d, T a ∈ Submodule.span K (x '' {i | i.1 = d}) := by
    intro d a ha
    have h1 := Submodule.mem_map_of_mem (f := T ∘ₗ (gradedPart K X d).subtype)
      ((b d).mem_span ⟨a, ha⟩)
    rw [Submodule.map_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨⟨d, j⟩, rfl, congrArg T (he _)⟩
  have hli := linearIndependent_orderedProd hx (Δ := Associator.freeComul K X)
    (fun i => KV.freeComul_eq_of_mem_lieSpan (by
      rw [← FreeLie.range_toFreeAlgebra]; exact ⟨_, rfl⟩))
    (fun i => algebraMapInv_toFreeAlgebra (e i))
  have hspan : Submodule.span K (orderedProd x '' {s | (s.map Sigma.fst).sum = n}) =
      FreeAlgebra.gradedPart K X n := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨s, hs, rfl⟩
      have h1 := SetLike.list_prod_map_mem_graded (A := FreeAlgebra.gradedPart K X) s.sort
        Sigma.fst x fun i _ => hxd i
      rwa [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq,
        show (s.map Sigma.fst).sum = n from hs] at h1
    · let G m := Submodule.span K {a | ∃ l : List (Σ d, Fin (Module.finrank K (gradedPart K X d))),
        (l.map Sigma.fst).sum = m ∧ (l.map x).prod = a}
      have hG : ∀ m, FreeAlgebra.gradedPart K X m ≤ G m := by
        intro m
        induction m with
        | zero =>
          rw [FreeAlgebra.gradedPart, pow_zero, Submodule.one_eq_span, Submodule.span_le]
          rintro _ rfl
          exact Submodule.subset_span ⟨[], rfl, rfl⟩
        | succ m ih =>
          have h1 : Submodule.span K (Set.range (FreeAlgebra.ι K)) ≤
              Submodule.span K (x '' {i | i.1 = 1}) := by
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨y, rfl⟩
            exact toFreeAlgebra_of (R := K) y ▸ hT 1 _ (of_mem_gradedPart_one y)
          rw [FreeAlgebra.gradedPart, pow_succ]
          refine (mul_le_mul' ih h1).trans ?_
          rw [Submodule.span_mul_span]
          refine Submodule.span_mono ?_
          rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨i, hi, rfl⟩, rfl⟩
          exact ⟨l ++ [i], by simp [hl, show i.1 = 1 from hi], by simp⟩
      refine (hG n).trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨l, rfl, rfl⟩
      refine prod_mem_span_orderedProd (fun i j => ?_) l
      have h1 := hT (i.1 + j.1) ⁅e i, e j⁆
        (lie_mem_gradedPart (by rw [he]; exact (b i.1 i.2).2) (by rw [he]; exact (b j.1 j.2).2))
      exact toFreeAlgebra_lie (R := K) (e i) (e j) ▸ h1
  rw [← finrank_freeAlgebra_gradedPart (K := K) n, ← hspan, Set.image_eq_range]
  exact (Module.finrank_eq_nat_card_basis
    (Module.Basis.span (hli.comp _ Subtype.val_injective))).symm

variable (K X)

/-- The dimensions of the parts of the free Lie algebra on `r` generators are the exponents in
`∏ (1 - t ^ d) ^ w d = 1 - r t`. -/
theorem X_pow_dvd_prod_sub (m : ℕ) :
    PowerSeries.X ^ (m + 1) ∣
      ∏ d ∈ Finset.Icc 1 m, (1 - PowerSeries.X ^ d) ^ Module.finrank K (gradedPart K X d) -
        (1 - (Nat.card X : PowerSeries ℤ) * PowerSeries.X) := by
  have h0 : Module.finrank K (gradedPart K X 0) = 0 := by
    rw [gradedPart_zero, finrank_bot]
  have h1 := MultisetSeries.X_pow_dvd_mul_prod_sub_one
    (w := fun d => Module.finrank K (gradedPart K X d)) h0 m
  simp only [card_multiset_eq, Nat.cast_pow] at h1
  have h2 := PowerProducts.mk_pow_mul (Nat.card X)
  rw [map_natCast] at h2
  have h3 := h1.mul_left (1 - (Nat.card X : PowerSeries ℤ) * PowerSeries.X)
  rwa [mul_sub, mul_one, ← mul_assoc, mul_comm (1 - _) (PowerSeries.mk _), h2, one_mul] at h3

/-- **Witt's formula.** For the free Lie algebra on `r` generators the numbers `d` times the
dimension of the part of degree `d`, for the divisors `d` of `n`, add up to `r ^ n`. -/
theorem sum_divisors_finrank {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, d * Module.finrank K (gradedPart K X d) = Nat.card X ^ n :=
  PowerProducts.sum_divisors_mul hn (X_pow_dvd_prod_sub K X n)

/-- The free Lie algebra on two generators has dimension `2, 1, 2, 3, 6` in the degrees one to
five. -/
theorem finrank_gradedPart_fin_two :
    Module.finrank K (gradedPart K (Fin 2) 1) = 2 ∧ Module.finrank K (gradedPart K (Fin 2) 2) = 1 ∧
      Module.finrank K (gradedPart K (Fin 2) 3) = 2 ∧
      Module.finrank K (gradedPart K (Fin 2) 4) = 3 ∧
      Module.finrank K (gradedPart K (Fin 2) 5) = 6 := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℕ, ∀ d, Module.finrank K (gradedPart K (Fin 2) d) = w d :=
    ⟨_, fun _ => rfl⟩
  have h : ∀ n ≠ 0, ∑ d ∈ n.divisors, d * w d = 2 ^ n := fun n hn => by
    simpa only [hw, Nat.card_fin] using sum_divisors_finrank K (Fin 2) hn
  have h1 := h 1 one_ne_zero
  have h2 := h 2 two_ne_zero
  have h3 := h 3 three_ne_zero
  have h4 := h (2 ^ 2) (pow_ne_zero 2 two_ne_zero)
  have h5 := h 5 (Nat.succ_ne_zero 4)
  rw [Nat.divisors_one, Finset.sum_singleton] at h1
  rw [Nat.prime_two.sum_divisors] at h2
  rw [Nat.prime_three.sum_divisors] at h3
  rw [Nat.sum_divisors_prime_pow Nat.prime_two, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h4
  rw [Nat.prime_five.sum_divisors] at h5
  simp only [hw]
  norm_num at h4
  omega

end Checks.WittFormula
