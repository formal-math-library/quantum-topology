/-
The weights of the multiplicative group are integers.
-/
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Torus

/-!
# Weights of the multiplicative group

The Lie algebra of `𝔾_m` acts on an algebraic representation with integral eigenvalues.

## Main results

* `ComplementaryLemmas.RegularFunctions.exists_int_eigenvalue`: an eigenvalue is an integer.
-/

noncomputable section

open HopfAlgebra LaurentPolynomial

namespace ComplementaryLemmas.RegularFunctions

variable {k : Type*} [Field k]

/-- The derivative of the translates of a Laurent polynomial multiplies the coefficient of degree
`n` by `n`. -/
theorem exists_translate (ξ : PointDerivation k (units k).Ring) (p : LaurentPolynomial k) :
    ∃ q : LaurentPolynomial k, (∀ n, q.coeff n = n * p.coeff n) ∧ ∀ x : kˣ, ∃ g : (units k).Ring,
      (∀ y, (units k).eval y g = (units k).eval (x * y) (laurentToUnits k p)) ∧
        PointDerivation.toForm k _ ξ g = (units k).eval x (laurentToUnits k q) *
          PointDerivation.toForm k _ ξ (unitsCoordinate k : (units k).Ring) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p p' hp hp' =>
    obtain ⟨q, hq, h⟩ := hp
    obtain ⟨q', hq', h'⟩ := hp'
    refine ⟨q + q', fun n => ?_, fun x => ?_⟩
    · rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Finsupp.add_apply, hq, hq', mul_add]
    · obtain ⟨g, hg, e⟩ := h x
      obtain ⟨g', hg', e'⟩ := h' x
      exact ⟨g + g', fun y => by rw [map_add, map_add, map_add, hg, hg'],
        by rw [map_add, map_add, map_add, e, e', add_mul]⟩
  | C_mul_T n a =>
    refine ⟨C (n * a) * T n, fun m => ?_, fun x => ⟨(a * (x ^ n : kˣ)) •
      ((unitsCoordinate k ^ n : (units k).Ringˣ) : (units k).Ring), fun y => ?_, ?_⟩⟩
    · rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
      change Finsupp.single n (n * a) m = m * Finsupp.single n a m
      by_cases h : n = m
      · rw [h, Finsupp.single_eq_same, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne' h, Finsupp.single_eq_of_ne' h, mul_zero]
    · rw [map_smul, eval_unitsCoordinate_zpow, eval_laurentToUnits, eval₂_C_mul_T, mul_zpow,
        Units.val_mul, smul_eq_mul, mul_assoc]
      rfl
    · rw [map_smul, toForm_units_zpow, eval_laurentToUnits, eval₂_C_mul_T, smul_eq_mul]
      change a * ((x ^ n : kˣ) : k) * (n * _) = n * a * ((x ^ n : kˣ) : k) * _
      ring

/-- The element of the Lie algebra of `𝔾_m` with value `1` at the coordinate acts on an algebraic
representation with integral eigenvalues. -/
theorem exists_int_eigenvalue [Infinite k] {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : Representation k kˣ V} {a : PointDerivation k (units k).Ring → Module.End k V}
    (h : ∀ l, (units k).HasDerivative ρ a l) {ξ : PointDerivation k (units k).Ring}
    (hξ : unitsLieEquiv k ξ = 1) {v : V} (hv : v ≠ 0) {c : k} (hc : a ξ v = c • v) :
    ∃ n : ℤ, c = n := by
  obtain ⟨l, hl⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k v).1 hv)
  obtain ⟨f, hf, -⟩ := h l v
  obtain ⟨p, rfl⟩ := (laurentToUnits_bijective k).2 f
  obtain ⟨q, hq, hx⟩ := exists_translate ξ p
  have e : q = c • p := (laurentToUnits_bijective k).1 (Ring.ext fun x => by
    obtain ⟨g, hg, hg'⟩ := hx x
    obtain ⟨g', hg₁, hg₂⟩ := h (l ∘ₗ ρ x) v
    have eg : g = g' := Ring.ext fun y => by
      rw [hg, hg₁, hf, map_mul]
      rfl
    rw [← unitsLieEquiv_apply, hξ, mul_one] at hg'
    rw [← hg', eg, hg₂, hc, map_smul, map_smul, map_smul, hf]
    rfl)
  have h1 : (units k).eval 1 (laurentToUnits k p) = l v := by rw [hf, map_one, Module.End.one_apply]
  have hp : p ≠ 0 := fun h0 => hl (by rw [← h1, h0, map_zero, map_zero])
  obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 (mt AddMonoidAlgebra.coeff_eq_zero.1 hp)
  refine ⟨n, ?_⟩
  have := hq n
  rw [e] at this
  exact mul_right_cancel₀ hn this

end ComplementaryLemmas.RegularFunctions
