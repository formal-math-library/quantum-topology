/-
The Alexander polynomials of an oriented link of the 3-sphere: independence of the presentation,
comparison with the Alexander module, existence through closed braids.
-/
import Canon.Burau.Alexander.LinkPolynomial
import Canon.Lemmas.ComparisonTheorems.LinkPolynomial.ClosedBraid
import Canon.Lemmas.ComparisonTheorems.LinkPolynomial.FoxModule
import Canon.Lemmas.ComparisonTheorems.LinkPolynomial.SplitLink
import Canon.Lemmas.ComparisonTheorems.LinkPolynomial.TotalLinking

/-!
# Alexander polynomials of links

The first elementary ideal of the Fox matrix is the same for all presentations of the group of a
link by positive meridians, and its generators are the orders of the Alexander module.  Every link
is a closed braid, so every link has Alexander polynomials.

* `ComparisonTheorems.LinkPolynomial.isAlexanderPolynomial_iff`: the Alexander polynomials of a link, from
  one presentation.
* `ComparisonTheorems.LinkPolynomial.isAlexanderPolynomial_iff_isOrder`: they are the orders of the
  Alexander module.
* `ComparisonTheorems.LinkPolynomial.isAlexanderPolynomial_of_isClosure`: the quotient of the reduced
  Burau matrix is one of them for a closed braid.
* `ComparisonTheorems.LinkPolynomial.exists_isAlexanderPolynomial` and
  `ComparisonTheorems.LinkPolynomial.IsAlexanderPolynomial.iff_exists_T_mul`: existence, and uniqueness up
  to a factor `± t ^ s`.
-/

open scoped Manifold
open LaurentPolynomial Metric

namespace ComparisonTheorems.LinkPolynomial

/-- Two Laurent polynomials with integral coefficients generate the same ideal exactly when they
differ by a factor `± t ^ s`. -/
theorem span_singleton_eq_iff_exists_T_mul (p q : ℤ[T;T⁻¹]) :
    Ideal.span {p} = Ideal.span {q} ↔ ∃ (ε : ℤˣ) (s : ℤ), q = ε • (T s * p) := by
  rw [Ideal.span_singleton_eq_span_singleton]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨k, hk | hk⟩ := LaurentPolynomial.int_isUnit_iff.1 u.isUnit
    · exact ⟨1, k, by rw [one_smul, ← hu, hk, mul_comm]⟩
    · exact ⟨-1, k, by rw [← hu, hk, mul_neg, mul_comm, Units.neg_smul, one_smul]⟩
  · rintro ⟨ε, k, rfl⟩
    have h : Associated p (T k * p) := (associated_unit_mul_left p _ (isUnit_T k)).symm
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rwa [one_smul]
    · rw [Units.neg_smul, one_smul]
      exact h.neg_right

section Link

variable {μ : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ}

/-- A Laurent polynomial is an Alexander polynomial of a link exactly when it generates the first
elementary ideal of the Fox matrix of a given presentation of the group by positive meridians. -/
theorem isAlexanderPolynomial_iff (hμ : μ ≠ 0) {x : L.complement} {n k : ℕ}
    {r : Fin k → FreeGroup (Fin n)}
    (e : PresentedGroup (Set.range r) ≃* FundamentalGroup L.complement x)
    (he : ∀ j, ∃ i, L.IsMeridian i (e (PresentedGroup.of j))) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial L Δ ↔
      (Alexander.laurentMatrix r
        (FreeGroup.lift fun _ => Multiplicative.ofAdd 1)).elementaryIdeal 1 = Ideal.span {Δ} := by
  refine ⟨?_, fun h => ⟨x, n, k, r, e, he, h⟩⟩
  rintro ⟨x', n', k', r', e', he', h⟩
  have := L.pathConnectedSpace_complement_sphere
  obtain ⟨φ, hφ, -⟩ := existsUnique_monoidHom_isMeridian L x
  let p : Path x' x := PathConnectedSpace.somePath x' x
  rw [← h]
  refine elementaryIdeal_one_eq_of_presentedGroup φ (surjective_of_isMeridian hμ hφ) e
    (fun j => ?_) (e'.trans (FundamentalGroup.fundamentalGroupMulEquivOfPath p)) (fun j => ?_)
  · obtain ⟨i, hi⟩ := he j
    exact hφ i _ hi
  · obtain ⟨i, hi⟩ := he' j
    exact hφ i _ (hi.map_path p)

/-- The Alexander polynomials of a link are the orders of the Alexander module of the homomorphism
that sends every positive meridian to `1`. -/
theorem isAlexanderPolynomial_iff_isOrder (hμ : μ ≠ 0) {x : L.complement}
    (φ : FundamentalGroup L.complement x →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    (hmer : ∀ i g, L.IsMeridian i g → φ g = Multiplicative.ofAdd 1) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial L Δ ↔ Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ := by
  obtain ⟨l, m, β, hL, hβ⟩ := exists_isClosure_of_link L
  obtain ⟨n, r, e, he, h⟩ := exists_presentation_of_isClosure hL hβ x
  have he' : ∀ j, φ (e (PresentedGroup.of j)) = Multiplicative.ofAdd 1 := fun j => by
    obtain ⟨i, hi⟩ := he j
    exact hmer i _ hi
  rw [isAlexanderPolynomial_iff hμ e he, isOrder_iff_elementaryIdeal_one_eq_span φ hφ e he' h]

/-- The quotient of the reduced Burau matrix of a braid is an Alexander polynomial of every link
that is isotopic to the closure of the braid. -/
theorem isAlexanderPolynomial_of_isClosure {m : ℕ} {β : Braid.BraidGroup m}
    {l : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) μ}
    (hL : L.IsotopicB l.toSphere) (hβ : Braid.IsClosure β l) :
    IsAlexanderPolynomial L (Burau.alexanderQuotient β) := by
  have := L.pathConnectedSpace_complement_sphere
  obtain ⟨x⟩ : Nonempty L.complement := inferInstance
  obtain ⟨n, r, e, he, h⟩ := exists_presentation_of_isClosure hL hβ x
  exact ⟨x, n, n, r, e, he, h⟩

/-- Every link has an Alexander polynomial. -/
theorem exists_isAlexanderPolynomial
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ) :
    ∃ Δ, IsAlexanderPolynomial L Δ := by
  obtain ⟨l, m, β, hL, hβ⟩ := exists_isClosure_of_link L
  exact ⟨_, isAlexanderPolynomial_of_isClosure hL hβ⟩

/-- The Alexander polynomials of a link are the products of one of them by the units `± t ^ s`. -/
theorem IsAlexanderPolynomial.iff_exists_T_mul (hμ : μ ≠ 0) {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsAlexanderPolynomial L Δ) (Δ' : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial L Δ' ↔ ∃ (ε : ℤˣ) (s : ℤ), Δ' = ε • (T s * Δ) := by
  obtain ⟨x, n, k, r, e, he, h⟩ := hΔ
  rw [isAlexanderPolynomial_iff hμ e he, ← span_singleton_eq_iff_exists_T_mul]
  exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

end Link

/-- A closure of a braid on at least one strand has at least one component. -/
theorem ne_zero_of_isClosure {m μ : ℕ} (hm : 1 ≤ m) {β : Braid.BraidGroup m}
    {l : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) μ}
    (hβ : Braid.IsClosure β l) : μ ≠ 0 := by
  rintro rfl
  obtain ⟨w, l', -, ⟨f, hf, -⟩, -⟩ := hβ
  exact (hf ⟨0, hm⟩).choose.elim0

/-- The quotient of the reduced Burau matrix is zero for a braid whose closure is a split link. -/
theorem alexanderQuotient_eq_zero_of_isSplitLink {m μ : ℕ} (hm : 1 ≤ m) {β : Braid.BraidGroup m}
    {l : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) μ}
    (hβ : Braid.IsClosure β l) (hl : l.IsSplitLink) : Burau.alexanderQuotient β = 0 := by
  have hμ := ne_zero_of_isClosure hm hβ
  have := l.toSphere.pathConnectedSpace_complement_sphere
  obtain ⟨x⟩ : Nonempty l.toSphere.complement := inferInstance
  obtain ⟨φ, hφ, -⟩ := existsUnique_monoidHom_isMeridian l.toSphere x
  exact eq_zero_of_isOrder_of_isSplitLink (.refl _) hl x φ (surjective_of_isMeridian hμ hφ)
    ((isAlexanderPolynomial_iff_isOrder hμ φ _ hφ _).1
      (isAlexanderPolynomial_of_isClosure (.refl _) hβ))

end ComparisonTheorems.LinkPolynomial
