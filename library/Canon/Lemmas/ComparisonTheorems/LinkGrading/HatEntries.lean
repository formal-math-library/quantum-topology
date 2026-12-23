/-
The hat differential of a diagram of a link with any number of pairs of basepoints.
-/
import Canon.Lemmas.FloerAnalysis.LINK.HatEntries

/-!
# The hat differential with several pairs of basepoints on a component

Let a component of a link carry several pairs of basepoints.  A class that avoids every `w_i` and
joins generators of one Alexander multi-grading has multiplicities at the points `z_i` of a
component that add up to zero.  When it has a holomorphic disc they are not negative, so all of
them vanish.  So the hat differential consists of the entries of constant coefficient of `∂⁻`
between generators of one multi-grading, as with one pair on every component.

## Main results

* `ComparisonTheorems.LinkGrading.hatFloerDifferential_eq_ite_constantCoeff`: the entries.
-/

open HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.LinkGrading

/-- The count of disks depends only on the truth of the predicate at the classes of index one that
have a disk. -/
theorem diskCount_congr_of_nonempty {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {q : (Fin d → S) → X} {a b : Fin d → Set S}
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {x y : X} {P P' : WhitneyClass (torus.model q a) (torus.model q b) x y → Prop}
    (h : ∀ φ, HasClassMaslovIndex q a b φ 1 →
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x y φ).Nonempty →
      (P φ ↔ P' φ)) :
    diskCount q a b J x y P = diskCount q a b J x y P' := by
  classical
  unfold diskCount
  refine finsum_congr fun φ => ?_
  by_cases h1 : HasClassMaslovIndex q a b φ 1
  · rcases (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x y
      φ).eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    · simp only [h1, true_and, h φ h1 h0]
  · simp [h1]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k r : ℕ} {a b : Fin d → Set S} {w z : Fin k → S} {comp : Fin k → Fin r}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  [Finite ↥(torus a ∩ torus b)]
  {M : ↥(torus a ∩ torus b) → ℤ} {A : ↥(torus a ∩ torus b) → Fin r → ℚ}

/-- **The hat differential** consists of the entries of constant coefficient between generators of
one multi-grading, when the gradings change along the classes by the index and the multiplicities
and the discs are non-negative at the points `z`. -/
theorem hatFloerDifferential_eq_ite_constantCoeff
    (hM : ∀ (x y : ↥(torus a ∩ torus b))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (μ : ℤ)
      (nw : Fin k → ℤ),
      HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ →
      (∀ i, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ (nw i)) →
        M x - M y = maslovDifference μ nw)
    (hA : ∀ (x y : ↥(torus a ∩ torus b))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (j : Fin r)
      (nw nz : Fin k → ℤ),
      (∀ i, comp i = j → HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ (nw i)) →
      (∀ i, comp i = j → HasClassMultiplicity SymmetricProductSpace.mk a b (z i) φ (nz i)) →
        A x j - A y j = alexanderDifference comp nw nz j)
    (hz : ∀ i, z i ∈ offCurves a b)
    (hpos : ∀ (x y : ↥(torus a ∩ torus b))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y),
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) (x : SymmetricProductSpace S d) y
        φ).Nonempty →
      ∀ i, ∃ n, 0 ≤ n ∧ HasClassMultiplicity SymmetricProductSpace.mk a b (z i) φ n)
    (x y : ↥(torus a ∩ torus b)) :
    hatFloerDifferential SymmetricProductSpace.mk a b w z J (Finsupp.single x 1) y =
      if A x = A y then
        MvPolynomial.constantCoeff (minusDifferential a b w J (Finsupp.single x 1) y)
      else 0 := by
  have : Finite
      ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b) :=
    ‹Finite ↥(torus a ∩ torus b)›
  rw [Link.constantCoeff_minusDifferential_apply hM]
  refine (BrokenCount.linearCombination_single_apply _ x y).trans ?_
  split_ifs with h
  · refine diskCount_congr_of_nonempty fun φ _ hne => and_congr_right fun _ =>
      ⟨fun hp i => (hp i).1, fun hw i => ⟨hw i, fun n => ?_⟩⟩
    obtain ⟨f, hf⟩ := exists_isDomain φ
    have hf0 : ∀ i, 0 ≤ f (z i) := fun i => by
      obtain ⟨n, hn, hi⟩ := hpos x y φ hne i
      rwa [← (hf (z i) (hz i) n).1 hi]
    have hsum := hA x y φ (comp i) (fun _ => 0) (fun i => f (z i)) (fun i _ => (hw i 0).2 rfl)
      fun i _ => (hf (z i) (hz i) _).2 rfl
    simp only [h, sub_self, alexanderDifference, Int.cast_zero, sub_zero] at hsum
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Int.cast_nonneg (hf0 i)).1 hsum.symm i
      (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)
    exact Int.cast_eq_zero.1 h0 ▸ hf (z i) (hz i) n
  · by_contra h0
    obtain ⟨φ, -, ⟨-, hp⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero h0
    refine h (funext fun j => sub_eq_zero.1 ?_)
    rw [hA x y φ j (fun _ => 0) (fun _ => 0) (fun i _ => ((hp i).1 0).2 rfl)
      fun i _ => ((hp i).2 0).2 rfl]
    simp [alexanderDifference]

end ComparisonTheorems.LinkGrading
