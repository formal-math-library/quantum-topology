/-
The hat differential of a diagram of a link inside its minus differential.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.FloerAnalysis.MINUS.Differential
import Mathlib.Data.Finsupp.Weight

/-!
# The hat differential with one pair of basepoints on every component

The Maslov grading bounds the exponents in an entry of `∂⁻`, so the constant coefficient of an
entry is the count of the discs that avoid every `w_i`.  Such a disc has multiplicity at `z_i` the
drop of the Alexander grading of the component `i`.  So the hat differential consists of the
entries of constant coefficient between generators of one multi-grading.  In particular a
generator of top degree that is a cycle of the hat complex is a cycle of the minus complex.

## Main results

* `FloerAnalysis.Link.coeff_minusDifferential_apply`: the coefficients of an entry.
* `FloerAnalysis.Link.minusDifferential_eq_zero_of_top`: cycles of top degree.
* `FloerAnalysis.Link.hatFloerDifferential_eq_ite_constantCoeff`: the entries.
-/

open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} {a b : Fin d → Set S} {w z : Fin l → S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  [Finite ↥(torus a ∩ torus b)]
  {M : ↥(torus a ∩ torus b) → ℤ} {A : ↥(torus a ∩ torus b) → Fin l → ℚ}
  (hM : ∀ (x y : ↥(torus a ∩ torus b))
    (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (μ : ℤ)
    (nw : Fin l → ℤ),
    HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ →
    (∀ i, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ (nw i)) →
      M x - M y = maslovDifference μ nw)
  (hA : ∀ (x y : ↥(torus a ∩ torus b))
    (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (j : Fin l)
    (nw nz : Fin l → ℤ),
    (∀ i, id i = j → HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ (nw i)) →
    (∀ i, id i = j → HasClassMultiplicity SymmetricProductSpace.mk a b (z i) φ (nz i)) →
      A x j - A y j = alexanderDifference id nw nz j)
  (hz : ∀ i, z i ∈ offCurves a b)

include hM in
/-- The coefficient of `U^m` in an entry of `∂⁻` is the count of the discs with multiplicity
`m_i` at every `w_i`. -/
theorem coeff_minusDifferential_apply (x y : ↥(torus a ∩ torus b)) (m : Fin l →₀ ℕ) :
    MvPolynomial.coeff m (minusDifferential a b w J (Finsupp.single x 1) y) =
      diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y fun φ =>
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧
          ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ n ↔ n = m i := by
  classical
  have : Finite
      ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b) :=
    ‹Finite ↥(torus a ∩ torus b)›
  refine (congrArg (MvPolynomial.coeff m) (MinusDifferential.single_apply
    (q := SymmetricProductSpace.mk) (w := w) x y)).trans ?_
  set c : (Fin l →₀ ℕ) → ZMod 2 := fun k =>
    diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y fun φ =>
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧
        ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ n ↔ n = k i
  -- the gradings fix the total exponent
  have hsub : {k | c k ≠ 0} ⊆ {k | k.degree ≤ (M y - M x + 1).toNat} := fun k hk => by
    obtain ⟨φ, h1, ⟨-, hk'⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hk
    have h2 := hM x y φ 1 (fun i => (k i : ℤ)) h1 fun i => (hk' i _).2 rfl
    have h3 : ((k.degree : ℕ) : ℤ) = ∑ i, (k i : ℤ) := by
      rw [Finsupp.degree_eq_sum]
      push_cast
      rfl
    simp only [maslovDifference, ← h3] at h2
    change k.degree ≤ _
    omega
  have hfin : (Function.support fun k => MvPolynomial.monomial k (c k)).Finite :=
    ((Finsupp.finite_of_degree_le _).subset hsub).subset fun k hk h0 => hk (by simp [h0])
  change MvPolynomial.coeff m (∑ᶠ k, MvPolynomial.monomial k (c k)) = _
  rw [← MvPolynomial.coeffAddMonoidHom_apply, AddMonoidHom.map_finsum _ hfin,
    finsum_eq_single _ m fun k hk => by simp [MvPolynomial.coeff_monomial, hk]]
  simp [c]

include hM in
/-- The constant coefficient of an entry of `∂⁻` is the count of the discs avoiding every `w_i`. -/
theorem constantCoeff_minusDifferential_apply (x y : ↥(torus a ∩ torus b)) :
    MvPolynomial.constantCoeff (minusDifferential a b w J (Finsupp.single x 1) y) =
      diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y fun φ =>
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧
          ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ n ↔ n = 0 := by
  simpa [MvPolynomial.constantCoeff_eq] using coeff_minusDifferential_apply (J := J) hM x y 0

include hM in
/-- **A cycle of top degree.**  A generator of greatest Maslov degree that is a cycle of the hat
complex is a cycle of the minus complex. -/
theorem minusDifferential_eq_zero_of_top {θ : ↥(torus a ∩ torus b)} (htop : ∀ y, M y ≤ M θ)
    (hθ : hatFloerDifferential SymmetricProductSpace.mk a b w w J (Finsupp.single θ 1) = 0) :
    minusDifferential a b w J (Finsupp.single θ 1) = 0 := by
  have : Finite
      ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b) :=
    ‹Finite ↥(torus a ∩ torus b)›
  refine Finsupp.ext fun y => MvPolynomial.ext _ _ fun m => ?_
  rw [Finsupp.zero_apply, MvPolynomial.coeff_zero, coeff_minusDifferential_apply hM]
  by_contra hne
  obtain ⟨φ, h1, ⟨-, hm⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hne
  have h2 := hM θ y φ 1 (fun i => (m i : ℤ)) h1 fun i => (hm i _).2 rfl
  have h3 := htop y
  simp only [maslovDifference] at h2
  have h0 : ∑ i, (m i : ℤ) = 0 := by
    have := Finset.sum_nonneg (s := Finset.univ) fun i _ => Int.natCast_nonneg (m i)
    linarith
  obtain rfl : m = 0 := Finsupp.ext fun i => Int.ofNat_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Int.natCast_nonneg (m i)).1 h0 i
      (Finset.mem_univ i))
  refine hne (Eq.trans ?_ ((HatDifferential.single_apply (q := SymmetricProductSpace.mk)
    (J := J) (w := w) θ y).symm.trans (DFunLike.congr_fun hθ y)))
  simp

include hM hA hz in
/-- **The hat differential** consists of the entries of constant coefficient between generators of
one multi-grading. -/
theorem hatFloerDifferential_eq_ite_constantCoeff (x y : ↥(torus a ∩ torus b)) :
    hatFloerDifferential SymmetricProductSpace.mk a b w z J (Finsupp.single x 1) y =
      if A x = A y then
        MvPolynomial.constantCoeff (minusDifferential a b w J (Finsupp.single x 1) y)
      else 0 := by
  have : Finite
      ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b) :=
    ‹Finite ↥(torus a ∩ torus b)›
  rw [constantCoeff_minusDifferential_apply hM]
  have hz' : ∀ (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (i : Fin l),
      HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ 0 →
      ∃ n : ℤ, A x i - A y i = n ∧
        ∀ n', HasClassMultiplicity SymmetricProductSpace.mk a b (z i) φ n' ↔ n' = n := by
    intro φ i hw
    obtain ⟨f, hf⟩ := exists_isDomain φ
    refine ⟨f (z i), ?_, hf (z i) (hz i)⟩
    have h := hA x y φ i (fun _ => 0) (fun k => f (z k))
      (fun k hk => by obtain rfl : k = i := hk; exact hw) fun k _ => (hf (z k) (hz k) _).2 rfl
    simpa [alexanderDifference, Finset.filter_eq'] using h
  refine (BrokenCount.linearCombination_single_apply _ x y).trans ?_
  split_ifs with h
  · refine HatDifferential.diskCount_congr fun φ _ =>
      and_congr_right fun _ => forall_congr' fun i => and_iff_left_of_imp fun hw n => ?_
    obtain ⟨n₀, hn₀, hiff⟩ := hz' φ i ((hw 0).2 rfl)
    rw [h, sub_self] at hn₀
    rw [hiff, show n₀ = 0 by exact_mod_cast hn₀.symm]
  · by_contra h0
    obtain ⟨φ, -, ⟨-, hp⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero h0
    refine h (funext fun i => ?_)
    obtain ⟨n₀, hn₀, hiff⟩ := hz' φ i (((hp i).1 0).2 rfl)
    rw [show n₀ = 0 from ((hiff 0).1 (((hp i).2 0).2 rfl)).symm, Int.cast_zero, sub_eq_zero] at hn₀
    exact hn₀

end FloerAnalysis.Link
