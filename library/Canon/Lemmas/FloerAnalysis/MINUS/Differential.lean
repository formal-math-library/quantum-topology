/-
The coefficients of the minus differential and of its square.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.FloerAnalysis.HAT.Differential

/-!
# The minus differential

When the discs of Maslov index one between two generators are finite in number, the coefficient
of `U^k y` in `∂⁻ x` is the number modulo two of the discs of index one from `x` to `y` whose
multiplicities at the basepoints are `k`, and the coefficient of `U^k z` in `∂⁻ (∂⁻ x)` is the
number of the pairs of such discs whose multiplicities add up to `k`.

## Main results

* `FloerAnalysis.MinusDifferential.single_apply`: the entries.
* `FloerAnalysis.MinusDifferential.coeff_single_apply`: their coefficients.
* `FloerAnalysis.MinusDifferential.coeff_comp_self`: the coefficients of the square.
* `FloerAnalysis.MinusDifferential.coeff_comp_self_eq_zero_of_fibers`: a coefficient of the square
  vanishes when the pairs come in evenly many over every value of a map on them.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace FloerAnalysis.MinusDifferential

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d l : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (q : (Fin d → S) → X) (a b : Fin d → Set S) (w : Fin l → S)
  (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The discs up to translation that give the monomial `U^k y` of the differential of `x`: a
class whose only index is one and whose only multiplicities at the basepoints are `k`, and a
point of its unparametrised moduli space. -/
abbrev Discs (k : Fin l →₀ ℕ) (x y : X) : Type _ :=
  Σ φ : {φ : WhitneyClass (torus.model q a) (torus.model q b) x y //
      HasClassMaslovIndex q a b φ 1 ∧ (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
        ∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = k i},
    unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x y φ.1

/-- The discs of index one between two points, up to translation. -/
abbrev IndexOneDiscs (x y : X) : Type _ :=
  Σ φ : {φ : WhitneyClass (torus.model q a) (torus.model q b) x y //
      HasClassMaslovIndex q a b φ 1},
    unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x y φ.1

variable {q a b w J}

/-- The discs that give one monomial are among the discs of index one. -/
theorem finite_discs {x y : X} (hfin : Finite (IndexOneDiscs q a b J x y)) (k : Fin l →₀ ℕ) :
    Finite (Discs q a b w J k x y) := by
  refine Finite.of_injective
    (fun p => (⟨⟨p.1.1, p.1.2.1⟩, p.2⟩ : IndexOneDiscs q a b J x y)) ?_
  rintro ⟨⟨φ, hφ⟩, O⟩ ⟨⟨φ', hφ'⟩, O'⟩ h
  cases h
  rfl

/-- Only finitely many monomials have discs. -/
theorem finite_exponents {x y : X} (hfin : Finite (IndexOneDiscs q a b J x y)) :
    {k : Fin l →₀ ℕ | Nonempty (Discs q a b w J k x y)}.Finite := by
  classical
  let f : IndexOneDiscs q a b J x y → (Fin l →₀ ℕ) := fun p =>
    if h : ∃ k : Fin l →₀ ℕ, ∀ i n, HasClassMultiplicity q a b (w i) p.1.1 n ↔ n = k i then
      h.choose else 0
  refine (Set.finite_range f).subset ?_
  rintro k ⟨p⟩
  obtain ⟨⟨φ, h1, _hu, hk⟩, o⟩ := p
  have h : ∃ k : Fin l →₀ ℕ, ∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = k i := ⟨k, hk⟩
  refine ⟨(⟨⟨φ, h1⟩, o⟩ : IndexOneDiscs q a b J x y), ?_⟩
  simp only [f, dif_pos h]
  ext i
  exact_mod_cast (hk i (h.choose i)).1 ((h.choose_spec i _).2 rfl)

/-- The count of the discs that give one monomial. -/
theorem diskCount_eq_natCard {x y : X} (hfin : Finite (IndexOneDiscs q a b J x y))
    (k : Fin l →₀ ℕ) :
    (diskCount q a b J x y fun φ =>
      (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
        ∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = k i) =
      (Nat.card (Discs q a b w J k x y) : ZMod 2) := by
  exact HatDifferential.diskCount_eq_natCard (finite_discs hfin k)

/-- The entry of the differential from `x` to `y`. -/
theorem single_apply [Finite ↥(torus.model q a ∩ torus.model q b)]
    (x y : ↥(torus.model q a ∩ torus.model q b)) :
    minusDifferential.model q a b w J (Finsupp.single x 1) y =
      ∑ᶠ k : Fin l →₀ ℕ, MvPolynomial.monomial k
        (diskCount q a b J (x : X) (y : X) fun φ =>
          (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
            ∀ i n, HasClassMultiplicity q a b (w i) φ n ↔ n = k i) := by
  rw [minusDifferential.model, BrokenCount.linearCombination_single_apply]

/-- The coefficient of `U^k y` in the differential of `x` is the number of its discs. -/
theorem coeff_single_apply [Finite ↥(torus.model q a ∩ torus.model q b)]
    {x y : ↥(torus.model q a ∩ torus.model q b)}
    (hfin : Finite (IndexOneDiscs q a b J (x : X) (y : X))) (k : Fin l →₀ ℕ) :
    MvPolynomial.coeff k (minusDifferential.model q a b w J (Finsupp.single x 1) y) =
      (Nat.card (Discs q a b w J k (x : X) (y : X)) : ZMod 2) := by
  classical
  have hs := finite_exponents (w := w) hfin
  have hz : ∀ k ∉ hs.toFinset, (Nat.card (Discs q a b w J k (x : X) (y : X)) : ZMod 2) = 0 :=
    fun k hk => by
      have : IsEmpty (Discs q a b w J k (x : X) (y : X)) :=
        not_nonempty_iff.1 fun h => hk (hs.mem_toFinset.2 h)
      simp
  rw [single_apply, finsum_eq_sum_of_support_subset _ (s := hs.toFinset) (fun j hj => ?_)]
  · simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, diskCount_eq_natCard hfin,
      Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (hz k h).symm
  · by_contra hjs
    rw [Function.mem_support, diskCount_eq_natCard hfin, hz j hjs] at hj
    exact hj (map_zero _)

/-- The coefficient of `U^k z` in the square of the differential of `x` is the number of the
composable pairs of discs with multiplicities adding up to `k`. -/
theorem coeff_comp_self [Finite ↥(torus.model q a ∩ torus.model q b)]
    (hfin : ∀ x y : ↥(torus.model q a ∩ torus.model q b),
      Finite (IndexOneDiscs q a b J (x : X) (y : X)))
    (x z : ↥(torus.model q a ∩ torus.model q b)) (k : Fin l →₀ ℕ) :
    MvPolynomial.coeff k (minusDifferential.model q a b w J
        (minusDifferential.model q a b w J (Finsupp.single x 1)) z) =
      (Nat.card (Σ y : ↥(torus.model q a ∩ torus.model q b),
        Σ p : ↥(Finset.HasAntidiagonal.antidiagonal k),
          Discs q a b w J p.1.1 (x : X) (y : X) × Discs q a b w J p.1.2 (y : X) (z : X)) :
        ZMod 2) := by
  classical
  have := Fintype.ofFinite ↥(torus.model q a ∩ torus.model q b)
  set f := minusDifferential.model q a b w J with hf
  have hexp : f (f (Finsupp.single x 1)) z =
      ∑ y, f (Finsupp.single x 1) y * f (Finsupp.single y 1) z := by
    conv_lhs => rw [← Finsupp.univ_sum_single (f (Finsupp.single x 1))]
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have : ∀ x y : ↥(torus.model q a ∩ torus.model q b), ∀ j,
      Finite (Discs q a b w J j (x : X) (y : X)) := fun x y j => finite_discs (hfin x y) j
  rw [hexp, MvPolynomial.coeff_sum, Nat.card_sigma, Nat.cast_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [MvPolynomial.coeff_mul, Nat.card_sigma, Nat.cast_sum,
    ← Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hf, coeff_single_apply (hfin x y), coeff_single_apply (hfin y z), Nat.card_prod, Nat.cast_mul]

/-- A coefficient of the square vanishes when, for a map on its pairs of discs such as the
juxtaposition of their classes, every fibre is even. -/
theorem coeff_comp_self_eq_zero_of_fibers [Finite ↥(torus.model q a ∩ torus.model q b)]
    (hfin : ∀ x y : ↥(torus.model q a ∩ torus.model q b),
      Finite (IndexOneDiscs q a b J (x : X) (y : X)))
    (x z : ↥(torus.model q a ∩ torus.model q b)) (k : Fin l →₀ ℕ) {C : Type*}
    (g : (Σ y : ↥(torus.model q a ∩ torus.model q b),
      Σ p : ↥(Finset.HasAntidiagonal.antidiagonal k),
        Discs q a b w J p.1.1 (x : X) (y : X) × Discs q a b w J p.1.2 (y : X) (z : X)) → C)
    (h : ∀ φ, (Nat.card {t // g t = φ} : ZMod 2) = 0) :
    MvPolynomial.coeff k (minusDifferential.model q a b w J
      (minusDifferential.model q a b w J (Finsupp.single x 1)) z) = 0 := by
  have : ∀ x y : ↥(torus.model q a ∩ torus.model q b), ∀ j,
      Finite (Discs q a b w J j (x : X) (y : X)) := fun x y j => finite_discs (hfin x y) j
  rw [coeff_comp_self hfin x z k]
  exact BrokenCount.natCard_eq_zero_of_fibers g h

end FloerAnalysis.MinusDifferential
