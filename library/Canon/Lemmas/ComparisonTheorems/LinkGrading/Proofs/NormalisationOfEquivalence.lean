/-
An equivalence with the grid complex compares the two normalisations of the gradings.
-/
import Canon.Lemmas.ComparisonTheorems.LinkGrading.GradingOfEquivalence
import Canon.Lemmas.ComparisonTheorems.LinkGrading.HatNonzero
import Canon.Lemmas.ComparisonTheorems.LinkGrading.Normalisation
import Canon.Lemmas.ComparisonTheorems.LinkGrading.Proofs.EulerCharacteristic

/-!
# The two normalisations for a complex that is the grid complex

Let a diagram of a link have gradings for which `CF⁻` is quasi-isomorphic as a filtered complex to
the grid complex of a presentation of the link, and let any two generators be joined by a class of
Whitney disks.  The gradings are then normalised by symmetry and by the Alexander polynomial of the
link, and the two normalisations agree (`ComparisonTheorems.LinkGrading.NormalisationsAgree`).

## Main results

* `ComparisonTheorems.LinkGrading.normalisationsAgree_of_filteredQuasiIsomorphic`.
-/

open HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.LinkGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k r n : ℕ} {a b : Fin d → Set S} {w z : Fin k → S} {comp : Fin k → Fin r}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  [Finite ↥(torus a ∩ torus b)]
  {M : ↥(torus a ∩ torus b) → ℤ} {A : ↥(torus a ∩ torus b) → Fin r → ℚ}

/-- **The two normalisations** of the gradings of a diagram of a link, when `CF⁻` is
quasi-isomorphic as a filtered complex to the grid complex. -/
theorem normalisationsAgree_of_filteredQuasiIsomorphic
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
    (hY : Grid.IsFilteredComplex (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) (minusDifferential a b w J))
    {G : _root_.Grid.Diagram n} {start : Fin r → Fin n}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) r}
    (hG : G.PresentsAt start L) {u : Fin k → Fin n} (hu : Function.Injective u)
    (huc : ∀ i, G.comp (u i) = G.comp (start (comp i)))
    (h : letI := (MvPolynomial.rename u : MvPolynomial (Fin k) (ZMod 2) →ₐ[ZMod 2]
        MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
      Grid.FilteredQuasiIsomorphic (fun i : Fin k => Pi.single (G.comp (u i)) (1 : ℚ))
        (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
        (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
          (MvPolynomial (Fin k) (ZMod 2)))
        ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
          (MvPolynomial (Fin k) (ZMod 2)))
        (maslovPiece M) (fun s => alexanderLevel comp A fun j => s (G.comp (start j)))
        (minusDifferential a b w J))
    (hr : 1 ≤ r) (hcomp : Function.Surjective comp)
    (hjoin : ∀ x y : ↥(torus a ∩ torus b),
      ∃ (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (μ : ℤ)
        (nw nz : Fin k → ℤ), IsMaslovIndex a b φ μ ∧ (∀ i, IsClassMultiplicity a b (w i) φ (nw i)) ∧
          ∀ i, IsClassMultiplicity a b (z i) φ (nz i)) :
    NormalisationsAgree L a b w z J comp := by
  obtain ⟨i, -⟩ := hcomp ⟨0, hr⟩
  have hgr := isGrading_of_filteredQuasiIsomorphic hM hA hz hpos hY hG hu huc h hcomp
    (Nat.one_le_iff_ne_zero.2 fun hk => (Fin.cast hk i).elim0)
  obtain ⟨Δ, hΔ⟩ := exists_isSymmetrizedAlexanderPolynomial hr L
  obtain ⟨ε, hε⟩ := exists_gradedEulerChar_eq_smul_eulerPolynomial hr hG hΔ hcomp hu huc
    (H := fun e s => hatHomology J (isRelativeGrading_of_isGrading hgr) e s) fun e s => by
      rw [hatHomology_eq_model]
      exact nonempty_hatHomology_linearEquiv_gridHomology hM hA hz hpos hY hG hu huc h e s
  obtain ⟨c, -, hc⟩ := hgr.2.2.1
  exact normalisationsAgree_of_isGrading hjoin hgr hΔ hε
    (exists_finrank_bigradedHomology_ne_zero hY
      (hatFloerDifferential_eq_ite_constantCoeff hM hA hz hpos) ⟨c, hc⟩)

end ComparisonTheorems.LinkGrading
