/-
The minus differential lowers the Maslov grading and respects the Alexander filtration.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Differential
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws

/-!
# The minus complex is a filtered complex

A monomial `U^k y` of `∂⁻ x` comes from a class of index one with multiplicities `k` at the
basepoints `w` that has a disc.  So `M x - M y = 1 - 2 |k|`, and, the disc being non-negative at
the basepoints `z`, `A y - k ≤ A x`: the minus complex is a filtered complex once its square
vanishes.

## Main result

* `FloerAnalysis.MinusDifferential.isFilteredComplex`.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace FloerAnalysis.MinusDifferential

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d l r : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {q : (Fin d → S) → X} {a b : Fin d → Set S} {w z : Fin l → S}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- A monomial of the differential of a generator comes from a counted class with a disc. -/
theorem exists_class_of_mem_support [Finite ↥(torus.model q a ∩ torus.model q b)]
    {x y : ↥(torus.model q a ∩ torus.model q b)}
    (hfin : Finite (IndexOneDiscs q a b J (x : X) (y : X))) {k : Fin l →₀ ℕ}
    (hk : k ∈ (minusDifferential.model q a b w J (Finsupp.single x 1) y).support) :
    ∃ φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X),
      HasClassMaslovIndex q a b φ 1 ∧ (∀ i, HasClassMultiplicity q a b (w i) φ (k i)) ∧
        (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) (x : X) (y : X)
          φ).Nonempty := by
  rw [MvPolynomial.mem_support_iff, coeff_single_apply hfin] at hk
  have : Nonempty (Discs q a b w J k (x : X) (y : X)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hk
  obtain ⟨⟨⟨φ, h1, _h2, h3⟩, o⟩⟩ := this
  exact ⟨φ, h1, fun i => (h3 i _).2 rfl, ⟨o.1, o.2⟩⟩

/-- **The minus complex is a filtered complex** when the gradings change along classes as the
index and the multiplicities say, discs are non-negative at `z`, and the square vanishes. -/
theorem isFilteredComplex [Finite ↥(torus.model q a ∩ torus.model q b)] (comp : Fin l → Fin r)
    (M : ↥(torus.model q a ∩ torus.model q b) → ℤ)
    (A : ↥(torus.model q a ∩ torus.model q b) → Fin r → ℚ)
    (hfin : ∀ x y : ↥(torus.model q a ∩ torus.model q b),
      Finite (IndexOneDiscs q a b J (x : X) (y : X)))
    (hM : ∀ (x y : ↥(torus.model q a ∩ torus.model q b))
      (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)) (μ : ℤ)
      (nw : Fin l → ℤ), HasClassMaslovIndex q a b φ μ →
      (∀ i, HasClassMultiplicity q a b (w i) φ (nw i)) → M x - M y = maslovDifference μ nw)
    (hA : ∀ (x y : ↥(torus.model q a ∩ torus.model q b))
      (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)) (j : Fin r)
      (nw nz : Fin l → ℤ), (∀ i, comp i = j → HasClassMultiplicity q a b (w i) φ (nw i)) →
      (∀ i, comp i = j → HasClassMultiplicity q a b (z i) φ (nz i)) →
      A x j - A y j = alexanderDifference comp nw nz j)
    (hz : ∀ (x y : ↥(torus.model q a ∩ torus.model q b))
      (φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X)),
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) (x : X) (y : X)
        φ).Nonempty → ∀ i, ∃ n, 0 ≤ n ∧ HasClassMultiplicity q a b (z i) φ n)
    (hd : minusDifferential.model q a b w J ∘ₗ minusDifferential.model q a b w J = 0) :
    Grid.IsFilteredComplex (fun i : Fin l => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) (minusDifferential.model q a b w J) := by
  classical
  have := Fintype.ofFinite ↥(torus.model q a ∩ torus.model q b)
  refine MinusLaws.isFilteredComplex M comp A _ (fun x y k hk => ?_) (fun x y k hk j => ?_) hd
  · obtain ⟨φ, h1, hkw, -⟩ := exists_class_of_mem_support (hfin x y) hk
    have := hM x y φ 1 (fun i => (k i : ℤ)) h1 hkw
    rw [maslovDifference] at this
    linarith
  · obtain ⟨φ, -, hkw, hne⟩ := exists_class_of_mem_support (hfin x y) hk
    choose nz hnz hzφ using hz x y φ hne
    have h := hA x y φ j (fun i => (k i : ℤ)) nz (fun i _ => hkw i) fun i _ => hzφ i
    simp only [alexanderDifference, Finset.sum_sub_distrib, Int.cast_natCast] at h
    have h0 : (0 : ℚ) ≤ ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (nz i : ℚ) :=
      Finset.sum_nonneg fun i _ => Int.cast_nonneg (hnz i)
    linarith

end FloerAnalysis.MinusDifferential
