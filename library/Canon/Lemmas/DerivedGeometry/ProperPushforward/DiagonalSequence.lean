import Canon.Lemmas.DerivedGeometry.EtaleLift.RegularSequence
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.FiniteType

/-!
# The diagonal of a smooth algebra is cut out by a regular sequence

Let `R` be a finitely generated algebra over a field of characteristic zero and let `r₁, …, r_d`
in `R` have differentials forming a basis of `Ω[R⁄k]`. Then `1 ⊗ rⱼ - rⱼ ⊗ 1` is a weakly regular
sequence in `R ⊗ R`, and it generates the ideal of the diagonal near the diagonal: there is an
`h` congruent to `1` modulo that ideal which carries the ideal into theirs.

The proof of regularity uses only derivations: the dual basis extends to derivations of
`R ⊗ R` that take the values `δᵢⱼ` on the sequence.

## Main results

* `ProperPushforward.isWeaklyRegular_diagonalSequence`: regularity.
* `ProperPushforward.exists_mul_mem_span_diagonalSequence`: generation near the diagonal.
-/

noncomputable section

namespace ProperPushforward

open KaehlerDifferential Module RingTheory.Sequence
open scoped TensorProduct

universe u v

variable {k : Type u} [CommRing k] {R : Type v} [CommRing R] [Algebra k R] {d : ℕ}
  (r : Fin d → R)

/-- The element `1 ⊗ rⱼ - rⱼ ⊗ 1` of `R ⊗ R`. -/
abbrev diagonalElement (j : Fin d) : R ⊗[k] R := 1 ⊗ₜ r j - r j ⊗ₜ 1

/-- A derivation of `R` extended to `R ⊗ R`, linearly in the first factor. -/
def extendDerivation (δ : Derivation k R R) : R ⊗[k] R →ₗ[k] R ⊗[k] R :=
  δ.toLinearMap.lTensor R

/-- The extension of a derivation satisfies the Leibniz rule. -/
theorem extendDerivation_mul (δ : Derivation k R R) (x y : R ⊗[k] R) :
    extendDerivation δ (x * y) = x * extendDerivation δ y + y * extendDerivation δ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx', mul_add]; abel
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy', add_mul]; abel
    | tmul a' b' =>
      simp only [extendDerivation, LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul,
        TensorProduct.tmul_add]
      rw [mul_comm a' a]

/-- The derivation dual to a member of a basis of differentials. -/
def dualDerivation (b : Basis (Fin d) R Ω[R⁄k]) (i : Fin d) : Derivation k R R :=
  (b.coord i).compDer (KaehlerDifferential.D k R)

variable {r} (b : Basis (Fin d) R Ω[R⁄k]) (hb : ∀ j, b j = KaehlerDifferential.D k R (r j))

include hb in
/-- The dual derivations take the values `δᵢⱼ` on the sequence. -/
theorem extendDerivation_diagonalElement (i j : Fin d) :
    extendDerivation (dualDerivation b i) (diagonalElement (k := k) r j) =
      if j = i then 1 else 0 := by
  have h : dualDerivation b i (r j) = if j = i then 1 else 0 := by
    change b.coord i (KaehlerDifferential.D k R (r j)) = _
    rw [← hb, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  rw [diagonalElement, map_sub]
  simp only [extendDerivation, LinearMap.lTensor_tmul, Derivation.coeFn_coe,
    Derivation.map_one_eq_zero, TensorProduct.tmul_zero, sub_zero, h]
  split_ifs with hji <;> simp [Algebra.TensorProduct.one_def]

include hb in
/-- The sequence `1 ⊗ rⱼ - rⱼ ⊗ 1` is weakly regular. -/
theorem isWeaklyRegular_diagonalSequence [Algebra ℚ k] [IsNoetherianRing (R ⊗[k] R)] :
    IsWeaklyRegular (R ⊗[k] R) (List.ofFn fun j => diagonalElement (k := k) r j) := by
  let : Algebra ℚ (R ⊗[k] R) := ((algebraMap k (R ⊗[k] R)).comp (algebraMap ℚ k)).toAlgebra
  refine ⟨fun i hi => ?_⟩
  have hi' : i < d := by simpa using hi
  rw [List.getElem_ofFn]
  let δ := extendDerivation (dualDerivation b ⟨i, hi'⟩)
  let N : Submodule (R ⊗[k] R) (R ⊗[k] R) :=
    Ideal.ofList ((List.ofFn fun j => diagonalElement (k := k) r j).take i) • ⊤
  have hN : ∀ z ∈ N.toAddSubgroup, δ.toAddMonoidHom z ∈ N.toAddSubgroup := by
    intro z hz
    simp only [N, Submodule.mem_toAddSubgroup] at hz ⊢
    rw [smul_eq_mul, Ideal.mul_top] at hz ⊢
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
      have hji : j < i := by have := hj; rw [List.length_take] at this; omega
      rw [List.getElem_take, List.getElem_ofFn]
      change δ (diagonalElement (k := k) r ⟨j, hji.trans hi'⟩) ∈ _
      rw [extendDerivation_diagonalElement b hb, if_neg (by simp [Fin.ext_iff]; omega)]
      exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x hx h =>
      change δ (a * x) ∈ _
      rw [extendDerivation_mul]
      exact add_mem (Ideal.mul_mem_left _ a h) (Ideal.mul_mem_right _ _ hx)
  refine DerivedGeometry.isSMulRegular_of_leibniz _
    (QuotientAddGroup.map N.toAddSubgroup N.toAddSubgroup δ.toAddMonoidHom hN) ?_
  rintro ⟨z⟩
  change Submodule.Quotient.mk (p := N) (δ (_ * z)) =
    Submodule.Quotient.mk (p := N) (z + diagonalElement (k := k) r ⟨i, hi'⟩ * δ z)
  rw [extendDerivation_mul, extendDerivation_diagonalElement b hb, if_pos rfl, mul_one, add_comm]

include hb in
/-- Near the diagonal the sequence generates the ideal of the diagonal. -/
theorem exists_mul_mem_span_diagonalSequence [Algebra.EssFiniteType k R] :
    ∃ h : R ⊗[k] R, h - 1 ∈ ideal k R ∧
      ∀ x ∈ ideal k R, h * x ∈ Ideal.span (Set.range (diagonalElement (k := k) r)) := by
  let J := Ideal.span (Set.range (diagonalElement (k := k) r))
  have hJ : J ≤ ideal k R :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun j =>
      one_smul_sub_smul_one_mem_ideal k (r j))
  have hsup : ideal k R ≤ J ⊔ ideal k R • ideal k R := by
    intro x hx
    let c := b.repr (fromIdeal k R ⟨x, hx⟩)
    let y := ∑ j, (c j ⊗ₜ[k] (1 : R)) * diagonalElement (k := k) r j
    have hy : y ∈ J := sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    have hyx : fromIdeal k R ⟨x, hx⟩ = fromIdeal k R ⟨y, hJ hy⟩ := by
      have : (⟨y, hJ hy⟩ : ideal k R) = ∑ j, (c j ⊗ₜ[k] (1 : R)) •
          (⟨_, one_smul_sub_smul_one_mem_ideal k (r j)⟩ : ideal k R) :=
        Subtype.ext (by simp [y])
      rw [this, map_sum]
      conv_lhs => rw [← b.sum_repr (fromIdeal k R ⟨x, hx⟩)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hb]
      exact (algebraMap_smul (R ⊗[k] R) (c j) _).symm
    replace hyx := (Ideal.toCotangent_eq (I := ideal k R)).1 hyx
    refine Submodule.mem_sup.2 ⟨y, hy, x - y, ?_, by abel⟩
    rw [smul_eq_mul, ← pow_two]
    exact hyx
  obtain ⟨h, hh, hle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (ideal_fg k R) le_rfl hsup
  exact ⟨h, hh, fun x hx => hle (Submodule.smul_mem_pointwise_smul x h _ hx)⟩

end ProperPushforward
