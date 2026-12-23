/-
Tests for the Alexander polynomials of oriented links with any number of components.
-/
import Canon.Burau.Alexander.LinkPolynomial
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Alexander.FreeQuotient
import Canon.Lemmas.Alexander.IntProdFreeGroup
import Canon.Lemmas.Alexander.TorusKnot
import Canon.Lemmas.ComparisonTheorems.LinkPolynomial.FourCrossings
import Canon.Lemmas.ComparisonTheorems.LinkPolynomial.Multivariable
import Canon.Lemmas.ComparisonTheorems.LinkPolynomial.Wirtinger
import Canon.Lemmas.Kirby.HopfComplement
import Canon.Lemmas.Knot.ChainLinkGroup
import Canon.Lemmas.Knot.TwoUnlinkGroup

/-!
# Tests for `ComparisonTheorems.LinkPolynomial.IsAlexanderPolynomial`

Every link has an Alexander polynomial, and its polynomials are the multiples `± t ^ k Δ` of one
of them. Every finite presentation of the group by positive meridians gives the same ones, and the
same elementary ideals; there is always one of Wirtinger's form, for which the matrix is written
out. If a presentation has one relator less than it has generators, then the determinant of its
Fox matrix without one column is a polynomial of the link; if it has as many and one follows from
the others, the row of this relator is left out too. Isotopic links have the same polynomials, and
`t⁻¹` may be put for `t`. The link without components has the units.

The polynomials are the orders of the Alexander module, for the homomorphism that sends every
positive meridian to `t`.  For a knot they are the Alexander polynomials of its complement, and for
a link with several components they are `t - 1` times the multivariable Alexander polynomials with
all variables equal to `t`.

The great circle has the units, the trefoil the associates of `t² - t + 1`, the Hopf link those of
`t - 1`, a chain of three circles those of `(t - 1)²`, and the unlink of two components `0` alone.
The closure of the braid `σ⁴` on two strands has the associates of `(t² + 1) (t - 1)`; after one of
its two components has been turned around none of these is a polynomial of the link, and it has the
associates of `2 (t - 1)`: the meridians must turn in the positive direction.
-/

namespace ComparisonTheorems.LinkPolynomial.Sanity

open scoped Manifold
open LaurentPolynomial Metric

section General

variable {μ : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ}

/-- Existence. Every link in the 3-sphere has an Alexander polynomial. -/
theorem exists_isAlexanderPolynomial
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ) :
    ∃ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial L Δ :=
  LinkPolynomial.exists_isAlexanderPolynomial L

/-- Default. The Alexander polynomials of the link without components are the units. -/
theorem empty_iff (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
    (Δ : ℤ[T;T⁻¹]) : IsAlexanderPolynomial L Δ ↔ IsUnit Δ := by
  have key : ∀ {n k : ℕ} (A : Matrix (Fin k) (Fin n) ℤ[T;T⁻¹]), (Fin n → Fin 0) →
      (A.elementaryIdeal 1 = Ideal.span {Δ} ↔ IsUnit Δ) := fun {n k} A h => by
    have hn : n ≤ 1 := not_lt.1 fun hn => (h ⟨0, by omega⟩).elim0
    rw [Matrix.elementaryIdeal_eq_top 1 A (by rwa [Fintype.card_fin]), eq_comm,
      Ideal.span_singleton_eq_top]
  constructor
  · rintro ⟨x, n, k, r, e, he, h⟩
    exact (key _ fun j => (he j).choose).1 h
  · intro hΔ
    obtain ⟨_, x, n, k, r, e, he, -⟩ := exists_isAlexanderPolynomial L
    exact ⟨x, n, k, r, e, he, (key _ fun j => (he j).choose).2 hΔ⟩

/-- Property. Any finite presentation of the group of a link, at any base point, whose generators
are positive meridians decides which Laurent polynomials are Alexander polynomials of the link:
those that generate the first elementary ideal of its Fox matrix, with every generator replaced by
`t`. -/
theorem iff_elementaryIdeal_one (hμ : μ ≠ 0) {x : L.complement} {n k : ℕ}
    (r : Fin k → FreeGroup (Fin n))
    (e : PresentedGroup (Set.range r) ≃* FundamentalGroup L.complement x)
    (he : ∀ j : Fin n, ∃ i : Fin μ, L.IsMeridian i (e (PresentedGroup.of j))) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial L Δ ↔
      (Published3.foxJacobian ((AddMonoidAlgebra.of ℤ ℤ).comp
        (FreeGroup.lift fun _ : Fin n => Multiplicative.ofAdd 1)) r).elementaryIdeal 1 =
          Ideal.span {Δ} :=
  isAlexanderPolynomial_iff hμ e he Δ

/-- Property. The matrix depends on the presentation of the group by positive meridians, but all its
elementary ideals are the same. -/
theorem elementaryIdeal_eq (hμ : μ ≠ 0) {x : L.complement} {n k n' k' : ℕ}
    (r : Fin k → FreeGroup (Fin n)) (r' : Fin k' → FreeGroup (Fin n'))
    (e : PresentedGroup (Set.range r) ≃* FundamentalGroup L.complement x)
    (e' : PresentedGroup (Set.range r') ≃* FundamentalGroup L.complement x)
    (he : ∀ j : Fin n, ∃ i : Fin μ, L.IsMeridian i (e (PresentedGroup.of j)))
    (he' : ∀ j : Fin n', ∃ i : Fin μ, L.IsMeridian i (e' (PresentedGroup.of j))) (q : ℕ) :
    (Published3.foxJacobian ((AddMonoidAlgebra.of ℤ ℤ).comp
        (FreeGroup.lift fun _ : Fin n => Multiplicative.ofAdd 1)) r).elementaryIdeal q =
      (Published3.foxJacobian ((AddMonoidAlgebra.of ℤ ℤ).comp
        (FreeGroup.lift fun _ : Fin n' => Multiplicative.ofAdd 1)) r').elementaryIdeal q := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_monoidHom_isMeridian L x
  have hs := surjective_of_isMeridian hμ hφ
  obtain ⟨f⟩ := nonempty_quotient_linearEquiv_of_presentedGroup φ hs e fun j =>
    (he j).elim fun i hi => hφ i _ hi
  obtain ⟨f'⟩ := nonempty_quotient_linearEquiv_of_presentedGroup φ hs e' fun j =>
    (he' j).elim fun i hi => hφ i _ hi
  exact Matrix.elementaryIdeal_eq_of_linearEquiv _ _ (f.trans f'.symm) q

/-- Link. The notion of the source.  The group of every oriented link has a finite presentation of
Wirtinger's form: the generators are positive meridians and every relator is a word `a b⁻¹ c⁻¹ b`.
The Alexander polynomials of the link are the generators of the ideal of the minors of size `n - 1`
of the matrix whose rows have the entry `1` at `a`, `t⁻¹ - 1` at `b` and `-t⁻¹` at `c`. -/
theorem exists_wirtinger_forall_iff (hμ : μ ≠ 0)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ) (x : L.complement) :
    ∃ (n k : ℕ) (a b c : Fin k → Fin n) (e : PresentedGroup (Set.range fun i : Fin k =>
        FreeGroup.of (a i) * (FreeGroup.of (b i))⁻¹ * (FreeGroup.of (c i))⁻¹ *
          FreeGroup.of (b i)) ≃* FundamentalGroup L.complement x),
      (∀ j : Fin n, ∃ i : Fin μ, L.IsMeridian i (e (PresentedGroup.of j))) ∧
        ∀ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial L Δ ↔
          (Matrix.of fun i : Fin k => Pi.single (a i) 1 + Pi.single (b i) (T (-1) - 1) -
            Pi.single (c i) (T (-1)) : Matrix (Fin k) (Fin n) ℤ[T;T⁻¹]).elementaryIdeal 1 =
              Ideal.span {Δ} := by
  obtain ⟨n, k, r, e, he, hr⟩ := exists_wirtinger_presentation L x
  choose a b c hr using hr
  obtain rfl : r = _ := funext hr
  refine ⟨n, k, a, b, c, e, he, fun Δ => ?_⟩
  rw [isAlexanderPolynomial_iff hμ e he, laurentMatrix_wirtinger]

/-- Property. If a presentation of the group of a link by positive meridians has `n + 1` generators
and `n` relators, then the determinant of its Fox matrix without one column, whichever it is, is an
Alexander polynomial of the link. -/
theorem det_submatrix {x : L.complement} {n : ℕ} (r : Fin n → FreeGroup (Fin (n + 1)))
    (e : PresentedGroup (Set.range r) ≃* FundamentalGroup L.complement x)
    (he : ∀ j : Fin (n + 1), ∃ i : Fin μ, L.IsMeridian i (e (PresentedGroup.of j)))
    (j : Fin (n + 1)) :
    IsAlexanderPolynomial L (((Published3.foxJacobian ((AddMonoidAlgebra.of ℤ ℤ).comp
      (FreeGroup.lift fun _ : Fin (n + 1) => Multiplicative.ofAdd 1)) r).submatrix id
        j.succAbove).det) := by
  refine ⟨x, n + 1, n, r, e, he, ?_⟩
  refine Alexander.elementaryIdeal_one_laurentMatrix_eq_span_det _ r (fun i => ?_) j ?_
  · obtain ⟨φ, hφ, -⟩ := existsUnique_monoidHom_isMeridian L x
    have h : (FreeGroup.lift fun _ : Fin (n + 1) => Multiplicative.ofAdd (1 : ℤ)) =
        (φ.comp e.toMonoidHom).comp (PresentedGroup.mk (Set.range r)) := by
      refine FreeGroup.ext_hom _ _ fun j => ?_
      obtain ⟨i, hi⟩ := he j
      rw [FreeGroup.lift_apply_of]
      exact (hφ i _ hi).symm
    have hi : PresentedGroup.mk (Set.range r) (r i) = 1 :=
      PresentedGroup.one_of_mem (Set.mem_range_self i)
    rw [h, MonoidHom.comp_apply, hi, map_one]
  · rw [FreeGroup.lift_apply_of, toAdd_ofAdd, Alexander.geom_one]
    exact isUnit_one

/-- Property. If a presentation of the group of a link by positive meridians has as many relators as
generators and one relator follows from the others, as in the Wirtinger presentation of a diagram,
then the determinant of its Fox matrix without the row of this relator and without one column,
whichever it is, is an Alexander polynomial of the link. -/
theorem det_submatrix_succAbove {x : L.complement} {n : ℕ}
    (r : Fin (n + 1) → FreeGroup (Fin (n + 1)))
    (e : PresentedGroup (Set.range r) ≃* FundamentalGroup L.complement x)
    (he : ∀ j : Fin (n + 1), ∃ i : Fin μ, L.IsMeridian i (e (PresentedGroup.of j)))
    (i : Fin (n + 1)) (hi : r i ∈ Subgroup.normalClosure (Set.range (r ∘ i.succAbove)))
    (j : Fin (n + 1)) :
    IsAlexanderPolynomial L (((Published3.foxJacobian ((AddMonoidAlgebra.of ℤ ℤ).comp
      (FreeGroup.lift fun _ : Fin (n + 1) => Multiplicative.ofAdd 1)) r).submatrix i.succAbove
        j.succAbove).det) := by
  have h : Subgroup.normalClosure (Set.range (r ∘ i.succAbove)) =
      Subgroup.normalClosure (Set.range r) := by
    refine le_antisymm (Subgroup.normalClosure_mono (Set.range_comp_subset_range _ _))
      (Subgroup.normalClosure_le_normal ?_)
    rintro _ ⟨k, rfl⟩
    obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i k
    · exact hi
    · exact Subgroup.subset_normalClosure ⟨k, rfl⟩
  exact det_submatrix (r ∘ i.succAbove) ((QuotientGroup.quotientMulEquivOfEq h).trans e) he j

/-- Two Laurent polynomials with integral coefficients differ by a unit exactly when they differ by
a factor `± t ^ k`. -/
theorem associated_iff (Δ Δ' : ℤ[T;T⁻¹]) :
    Associated Δ Δ' ↔ ∃ k : ℤ, Δ' = T k * Δ ∨ Δ' = -(T k * Δ) := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨k, hk | hk⟩ := LaurentPolynomial.int_isUnit_iff.1 u.isUnit
    · exact ⟨k, Or.inl (by rw [hk, mul_comm])⟩
    · exact ⟨k, Or.inr (by rw [hk, mul_neg, mul_comm])⟩
  · rintro ⟨k, rfl | rfl⟩
    · exact (associated_unit_mul_left _ _ (isUnit_T k)).symm
    · exact (associated_unit_mul_left _ _ (isUnit_T k)).symm.neg_right

/-- Property. The Alexander polynomials of a link are the multiples `± t ^ k Δ` of any one of them:
the polynomial does not depend on the presentation, nor on the base point. -/
theorem iff_exists_T_mul (hμ : μ ≠ 0) {Δ : ℤ[T;T⁻¹]} (h : IsAlexanderPolynomial L Δ)
    (Δ' : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial L Δ' ↔ ∃ k : ℤ, Δ' = T k * Δ ∨ Δ' = -(T k * Δ) := by
  rw [isAlexanderPolynomial_iff_associated hμ h, ← associated_iff]
  exact ⟨Associated.symm, Associated.symm⟩

/-- Property. Isotopic links have the same Alexander polynomials. -/
theorem isotopic_iff (hμ : μ ≠ 0)
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ} (h : L.IsotopicB L')
    (Δ : ℤ[T;T⁻¹]) : IsAlexanderPolynomial L Δ ↔ IsAlexanderPolynomial L' Δ := by
  obtain ⟨l, m, β, hL, hβ⟩ := exists_isClosure_of_link L'
  rw [isAlexanderPolynomial_iff_associated hμ (isAlexanderPolynomial_of_isClosure hL hβ),
    isAlexanderPolynomial_iff_associated hμ (isAlexanderPolynomial_of_isClosure (h.trans hL) hβ)]

/-- Property. The Alexander polynomials of a link are symmetric: `t⁻¹` may be put for `t`. -/
theorem invert_iff (hμ : μ ≠ 0) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial L (invert Δ) ↔ IsAlexanderPolynomial L Δ := by
  obtain ⟨l, m, β, hL, hβ⟩ := exists_isClosure_of_link L
  have h := associated_invert_alexanderQuotient β
  have hinv : ∀ p q : ℤ[T;T⁻¹], Associated p q → Associated (invert p) (invert q) := fun p q hpq =>
    hpq.map (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] _)
  rw [isAlexanderPolynomial_iff_associated hμ (isAlexanderPolynomial_of_isClosure hL hβ),
    isAlexanderPolynomial_iff_associated hμ (isAlexanderPolynomial_of_isClosure hL hβ)]
  refine ⟨fun hΔ => ?_, fun hΔ => (hinv _ _ hΔ).trans h⟩
  have := (hinv _ _ hΔ).trans h
  rwa [involutive_invert Δ] at this

/-- Link. The Alexander polynomials of a link are the orders of its Alexander module, which is made
from the homomorphism of the group onto the integers that sends every positive meridian to `1`. -/
theorem iff_isOrder (hμ : μ ≠ 0) {x : L.complement}
    (φ : FundamentalGroup L.complement x →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    (hφm : ∀ (i : Fin μ) (g : FundamentalGroup L.complement x), L.IsMeridian i g →
      φ g = Multiplicative.ofAdd 1) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial L Δ ↔ Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ :=
  isAlexanderPolynomial_iff_isOrder hμ φ hφ hφm Δ

/-- Link. The Alexander polynomials of a knot are the Alexander polynomials of its complement. -/
theorem knot_iff (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial K Δ ↔ Alexander.IsAlexanderPolynomial K.complement Δ := by
  obtain ⟨l, m, β, hL, hβ⟩ := exists_isClosure_of_link K
  rw [isAlexanderPolynomial_iff_associated one_ne_zero (isAlexanderPolynomial_of_isClosure hL hβ),
    Alexander.isAlexanderPolynomial_iff_of_isClosure hL hβ, ← associated_iff]
  have h := associated_alexanderQuotient β
  exact ⟨fun hΔ => (hΔ.trans h).symm, fun hΔ => (h.trans hΔ).symm⟩

/-- Link. The Alexander polynomials of a link with at least two components are, up to units, the
products of `t - 1` and a multivariable Alexander polynomial in which all variables are replaced by
`t`. -/
theorem iff_multivariable (hμ : 2 ≤ μ) {D : AddMonoidAlgebra ℤ (Fin μ → ℤ)}
    (hD : L.IsMultivariableAlexanderPolynomial D) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial L Δ ↔
      Associated Δ ((T 1 - 1) * AddMonoidAlgebra.mapDomain (fun v : Fin μ → ℤ => ∑ i, v i) D) := by
  obtain ⟨n, rfl⟩ : ∃ n, μ = n + 1 := ⟨μ - 1, by omega⟩
  exact isAlexanderPolynomial_iff_of_isMultivariable (by omega) hD Δ

end General

section Values

/-- Value. The Alexander polynomials of the unknot, a great circle, are the units. -/
theorem unknot_iff (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ∀ t : ℝ, ((K 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial K Δ ↔ IsUnit Δ := by
  obtain rfl : K = Knot.SphereTube.greatCircle := by
    refine Knot.Link.ext fun i t => Subtype.ext ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hK, Knot.SphereTube.coe_greatCircle]
  obtain ⟨x⟩ := (inferInstance : Nonempty Knot.SphereTube.greatCircle.complement)
  rw [knot_iff]
  exact Alexander.isAlexanderPolynomial_iff_isUnit_of_mulEquiv x (Knot.SphereTube.groupEquiv x) Δ

/-- Value. The Alexander polynomials of the trefoil are the associates of `t² - t + 1`. -/
theorem trefoil_iff (h : Int.gcd 2 3 = 1) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial (Knot.torusKnot 2 3 h) Δ ↔ Associated Δ (T 2 - T 1 + 1) := by
  rw [knot_iff]
  exact Alexander.isAlexanderPolynomial_torusKnot_two_three_complement_iff h Δ

/-- Value. The Alexander polynomials of the Hopf link, two linked great circles, are the associates
of `t - 1`. -/
theorem hopf_iff (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t]) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial L Δ ↔ Associated Δ (T 1 - 1) := by
  obtain rfl := Kirby.eq_complexHopf h₀ h₁
  obtain ⟨D, hD⟩ := Kirby.complexHopf.exists_isMultivariableAlexanderPolynomial
  have hu := hD.isUnit_of_commutator_eq_bot
    Kirby.commutator_fundamentalGroup_complement_complexHopf
  rw [iff_multivariable le_rfl hD]
  have h := associated_mul_unit_left (T 1 - 1 : ℤ[T;T⁻¹]) _
    (hu.map (AddMonoidAlgebra.mapDomainRingHom ℤ (exponentTotal 2)))
  exact ⟨fun hΔ => hΔ.trans h, fun hΔ => hΔ.trans h.symm⟩

/-- Value. A great circle and two parallel circles, each linked once with it and not with one
another: the Alexander polynomials of this chain are the associates of `(t - 1)²`. -/
theorem chain_iff (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (h₂ : ∀ t : ℝ, ((L 2 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
        !₂[√2 / 2, 0, √2 / 2 * Real.cos t, √2 / 2 * Real.sin t]) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial L Δ ↔ Associated Δ ((T 1 - 1) ^ 2) := by
  obtain rfl := Knot.ChainLink.eq_chainLink L h₀ h₁ h₂
  obtain ⟨e, he⟩ := Knot.ChainLink.exists_mulEquiv
  obtain ⟨ψ, hψ, hker, hmer⟩ :=
    Knot.ChainLink.chainLink.exists_monoidHom_meridian Knot.ChainLink.base
  have hΔ := Alexander.isOrder_multiModule_iff_single_sub_one e ψ hψ hker 0 fun j hj =>
    Knot.Link.toAdd_apply_eq_zero_of_map_complementInclusion_eq_one ψ hker hmer (he j hj)
  have hD : Knot.ChainLink.chainLink.IsMultivariableAlexanderPolynomial
      (AddMonoidAlgebra.single (Pi.single 0 1) 1 - 1) :=
    ⟨Knot.ChainLink.base, ψ, hψ, hker, hmer, (hΔ _).2 (Associated.refl _)⟩
  have h : AddMonoidAlgebra.mapDomain (fun v : Fin 3 → ℤ => ∑ i, v i)
      (AddMonoidAlgebra.single (Pi.single 0 1) 1 - 1 : AddMonoidAlgebra ℤ (Fin 3 → ℤ)) =
        (T 1 - 1 : ℤ[T;T⁻¹]) := by
    have := map_sub (AddMonoidAlgebra.mapDomainRingHom ℤ (exponentTotal 3))
      (AddMonoidAlgebra.single (Pi.single 0 1) 1) 1
    rw [map_one, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single, exponentTotal_single] at this
    exact this
  rw [iff_multivariable (by norm_num) hD, h, sq]

/-- Value. The only Alexander polynomial of the unlink of two components, two parallel circles that
bound disjoint discs, is `0`. -/
theorem unlink_iff (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) =
        !₂[√2 / 2, 0, √2 / 2 * Real.cos t, √2 / 2 * Real.sin t]) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial L Δ ↔ Δ = 0 := by
  obtain rfl := Knot.TwoUnlink.eq_unlink L h₀ h₁
  obtain ⟨ρ, hρ⟩ := Knot.TwoUnlink.exists_surjective_freeGroup
  obtain ⟨ψ, hψ, hker, hmer⟩ := Knot.TwoUnlink.unlink.exists_monoidHom_meridian Knot.TwoUnlink.base
  have hΔ := Alexander.isOrder_multiModule_iff_eq_zero_of_surjective_freeGroup ρ hρ ψ hψ hker
  have hD : Knot.TwoUnlink.unlink.IsMultivariableAlexanderPolynomial 0 :=
    ⟨Knot.TwoUnlink.base, ψ, hψ, hker, hmer, (hΔ 0).2 rfl⟩
  rw [iff_multivariable le_rfl hD, AddMonoidAlgebra.mapDomain_zero, mul_zero,
    associated_zero_iff_eq_zero]

/-- Value. The closure of the braid `σ⁴` on two strands, with any orientations of its two
components, which have linking number two or minus two: its Alexander polynomials are the associates
of `(t² + 1) (t - 1)` if both components run in the direction of the strands or both against it, and
those of `2 (t - 1)` if only one of them does. -/
theorem fourCrossings_iff {C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (hC : Braid.IsClosedBraid (n := 2) [(0, true), (0, true), (0, true), (0, true)] C)
    (ε : Fin 2 → Bool) (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial (C.toSphere.reorient ε) Δ ↔
      Associated Δ ((if ε 0 = ε 1 then T 2 + 1 else 2) * (T 1 - 1)) := by
  obtain ⟨f, hf⟩ := hC
  have := (C.toSphere.reorient ε).pathConnectedSpace_complement_sphere
  obtain ⟨x⟩ : Nonempty (C.toSphere.reorient ε).complement := inferInstance
  obtain ⟨φ, hφm, -⟩ := existsUnique_monoidHom_isMeridian (C.toSphere.reorient ε) x
  have hφ := surjective_of_isMeridian two_ne_zero hφm
  rw [iff_isOrder two_ne_zero φ hφ hφm, isOrder_reorient_iff hf ε φ hφ hφm, add_comm]

/-- Non-example. No Alexander polynomial of the closure of `σ⁴` is one of the same link after one
component has been turned around: the polynomial of a link with several components depends on the
orientations. -/
theorem not_fourCrossings_reorient {C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (hC : Braid.IsClosedBraid (n := 2) [(0, true), (0, true), (0, true), (0, true)] C)
    {ε : Fin 2 → Bool} (hε : ε 0 ≠ ε 1) {Δ : ℤ[T;T⁻¹]} (h : IsAlexanderPolynomial C.toSphere Δ) :
    ¬IsAlexanderPolynomial (C.toSphere.reorient ε) Δ := by
  have h := (fourCrossings_iff hC (fun _ => false) Δ).1 h
  rw [if_pos rfl] at h
  rw [fourCrossings_iff hC, if_neg hε]
  intro h'
  have hdvd := (h'.symm.trans h).dvd
  rw [mul_dvd_mul_iff_right (Alexander.T_sub_one_ne_zero one_ne_zero)] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  have h2 : (AddMonoidAlgebra.single 2 1 + AddMonoidAlgebra.single 0 1 : AddMonoidAlgebra ℤ ℤ) =
      c + c := hc.trans (two_mul c)
  have h3 := congrArg (fun p => p.coeff 0) h2
  simp at h3
  omega

/-- Non-example. Neither `0` nor `1` is a polynomial of the trefoil or of the Hopf link. -/
theorem not_trefoil_hopf (h : Int.gcd 2 3 = 1)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h₀ : ∀ t : ℝ, ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h₁ : ∀ t : ℝ, ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t]) :
    ¬IsAlexanderPolynomial (Knot.torusKnot 2 3 h) 0 ∧
      ¬IsAlexanderPolynomial (Knot.torusKnot 2 3 h) 1 ∧
      ¬IsAlexanderPolynomial L 0 ∧ ¬IsAlexanderPolynomial L 1 := by
  rw [trefoil_iff, trefoil_iff, hopf_iff L h₀ h₁, hopf_iff L h₀ h₁]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' := congrArg (eval₂ (RingHom.id ℤ) 1) ((associated_zero_iff_eq_zero _).1 h.symm)
    rw [map_add, map_sub, map_one, eval₂_T, eval₂_T, map_zero] at h'
    norm_num at h'
  · have h' := (h.isUnit isUnit_one).map (eval₂ (RingHom.id ℤ) (-1))
    rw [map_add, map_sub, map_one, eval₂_T, eval₂_T] at h'
    norm_num at h'
    rw [Int.isUnit_iff] at h'
    omega
  · exact Alexander.T_sub_one_ne_zero one_ne_zero ((associated_zero_iff_eq_zero _).1 h.symm)
  · have h' := (h.isUnit isUnit_one).map (eval₂ (RingHom.id ℤ) 1)
    rw [map_sub, map_one, eval₂_T] at h'
    norm_num at h'

/-- Example. The links of the tests exist: the great circle, the Hopf link, the chain of three
circles, the unlink and the closed braid. -/
theorem exists_links :
    (∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, ∀ t : ℝ,
      ((K 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        !₂[Real.cos t, Real.sin t, 0, 0]) ∧
    (∃ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2, ∀ t : ℝ,
      ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        !₂[Real.cos t, Real.sin t, 0, 0] ∧
      ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        !₂[0, 0, Real.cos t, Real.sin t]) ∧
    (∃ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3, ∀ t : ℝ,
      ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        !₂[Real.cos t, Real.sin t, 0, 0] ∧
      ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        !₂[0, 0, Real.cos t, Real.sin t] ∧
      ((L 2 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        !₂[√2 / 2, 0, √2 / 2 * Real.cos t, √2 / 2 * Real.sin t]) ∧
    (∃ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2, ∀ t : ℝ,
      ((L 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        !₂[0, 0, Real.cos t, Real.sin t] ∧
      ((L 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        !₂[√2 / 2, 0, √2 / 2 * Real.cos t, √2 / 2 * Real.sin t]) ∧
    ∃ C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      Braid.IsClosedBraid (n := 2) [(0, true), (0, true), (0, true), (0, true)] C := by
  have h₀ := fun t => (Knot.ChainLink.chainLink_apply 0 t).trans (Knot.ChainLink.curve_zero_eq t)
  have h₁ := fun t => (Knot.ChainLink.chainLink_apply 1 t).trans (Knot.ChainLink.curve_one_eq t)
  have h₂ := fun t => (Knot.ChainLink.chainLink_apply 2 t).trans (Knot.ChainLink.curve_two_eq t)
  refine ⟨⟨_, Knot.SphereTube.coe_greatCircle 0⟩,
    ⟨_, fun t => ⟨Kirby.coe_complexHopf_zero t, Kirby.coe_complexHopf_one t⟩⟩,
    ⟨_, fun t => ⟨h₀ t, h₁ t, h₂ t⟩⟩,
    ⟨Knot.TwoUnlink.unlink, fun t => ⟨(Knot.TwoUnlink.unlink_apply 0 t).trans
      (Knot.ChainLink.curve_one_eq t), (Knot.TwoUnlink.unlink_apply 1 t).trans
      (Knot.ChainLink.curve_two_eq t)⟩⟩, _, Braid.ClosedBraid.isClosedBraid_closedBraid _ id ?_⟩
  have hperm : Braid.strandPerm fourCrossings = 1 := by decide
  intro k
  simp only [id]
  rw [hperm]
  simp only [Equiv.Perm.sameCycle_one]
  exact ⟨k, rfl, fun _ h => h⟩

end Values

end ComparisonTheorems.LinkPolynomial.Sanity
