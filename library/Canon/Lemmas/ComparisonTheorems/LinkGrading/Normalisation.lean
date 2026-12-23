/-
The gradings normalised by symmetry and those normalised by the Alexander polynomial.
-/
import Canon.Algebra.GradedEulerChar
import Canon.Lemmas.ComparisonTheorems.LinkGrading.EulerPolynomial
import Canon.Lemmas.ComparisonTheorems.LinkGrading.HatHomology
import Canon.Lemmas.ComparisonTheorems.LinkGrading.Uniqueness

/-!
# The two normalisations of the gradings of a link

Let a link Floer complex have finitely many generators, any two of them joined by a class of Whitney
disks, and let its hat homology not be zero.  Suppose that it has normalised gradings
(`HeegaardFloer.IsGrading`) for which the Euler characteristic of the hat homology is the one given
by a symmetrised Alexander polynomial `Δ` of the link.  These gradings are then the only normalised
ones.  If `Δ` is not zero, they are also the only relative gradings with this Euler characteristic
and with the top class of the homology of `CF⁻` in grading `0`, because a Laurent polynomial that is
not zero differs from its products with monomials, also up to sign.  If `Δ` is zero, so is the Euler
characteristic, for every shift of the multi-grading.

## Main definitions

* `ComparisonTheorems.LinkGrading.NormalisationsAgree`: how the two normalisations compare.

## Main results

* `ComparisonTheorems.LinkGrading.normalisationsAgree_of_isGrading`: the comparison.
-/

open HeegaardFloer FloerAnalysis AddMonoidAlgebra
open scoped Manifold

noncomputable section

namespace ComparisonTheorems.LinkGrading

/-- The product of a Laurent polynomial that is not zero with a monomial other than `1` is not a
multiple of the polynomial by an integer. -/
theorem eq_zero_of_mapDomain_add_eq_smul {r : ℕ} {P : AddMonoidAlgebra ℤ (Fin r → ℚ)}
    {v : Fin r → ℚ} (hP : P ≠ 0) {c : ℤ} (h : mapDomain (fun s => s + v) P = c • P) : v = 0 := by
  refine eq_zero_of_forall_add_mem (F := (P.coeff.support : Set (Fin r → ℚ)))
    (Finset.finite_toSet _) ?_ fun s hs => ?_
  · exact Finset.coe_nonempty.2 (Finsupp.support_nonempty_iff.2 fun h => hP (coeff_eq_zero.1 h))
  · have h1 : Finsupp.mapDomain (fun s => s + v) P.coeff (s + v) = c • P.coeff (s + v) :=
      congrArg (fun P => P.coeff (s + v)) h
    rw [Finsupp.mapDomain_apply (add_left_injective v)] at h1
    exact Finsupp.mem_support_iff.2 fun h2 => Finsupp.mem_support_iff.1 hs (by
      rw [h1, h2, smul_zero])

/-- The elements `E` and `-E` are the multiples of `E` by units of the integers. -/
theorem mem_pair_neg_iff {R : Type*} [AddCommGroup R] {x E : R} :
    x ∈ ({E, -E} : Set R) ↔ ∃ ε : ℤˣ, x = (ε : ℤ) • E := by
  refine ⟨?_, fun ⟨ε, h⟩ => ?_⟩
  · rintro (rfl | rfl)
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
  · rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [h]

/-- The two normalisations of the gradings of a diagram of the link `L` agree: the gradings
normalised by symmetry exist, are unique and have the Euler characteristic of the Alexander
polynomial `Δ` of `L`.  If `Δ` is not zero, they are the only relative gradings with this Euler
characteristic and the top class in grading `0`.  If `L` has several components and `Δ` is zero,
every shift of the multi-grading has this Euler characteristic, but only the shift by zero is
normalised by symmetry. -/
def NormalisationsAgree {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d k r : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) r)
    (a b : Fin d → Set S) (w z : Fin k → S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (comp : Fin k → Fin r) : Prop :=
  (∃! p : (↥(torus a ∩ torus b) → ℤ) × (↥(torus a ∩ torus b) → Fin r → ℚ),
      IsGrading a b w z J comp p.1 p.2) ∧
    ∀ Δ P E : AddMonoidAlgebra ℤ (Fin r → ℚ), L.IsSymmetrizedAlexanderPolynomial Δ →
      (P = if r = 1 then Δ else
        (∏ j, (single (Pi.single j (1 / 2)) 1 - single (Pi.single j (-1 / 2)) 1)) * Δ) →
      E = (∏ j, (1 - single (Pi.single j (-1)) 1) ^
        ((Finset.univ.filter fun i => comp i = j).card - 1)) * P →
      (∀ M A, IsGrading a b w z J comp M A → ∃ h : IsRelativeGrading a b w z comp M A,
        Module.gradedEulerChar (ZMod 2) (fun e s => hatHomology J h e s) ∈ ({E, -E} : Set _)) ∧
      (Δ ≠ 0 → ∀ M A (h : IsRelativeGrading a b w z comp M A),
        (IsGrading a b w z J comp M A ↔
          IsGreatest {e | ∃ c ∈ maslovPiece M e, minusDifferential a b w J c = 0 ∧
            c ∉ LinearMap.range (minusDifferential a b w J)} 0 ∧
          Module.gradedEulerChar (ZMod 2) (fun e s => hatHomology J h e s) ∈
            ({E, -E} : Set _))) ∧
      (1 < r → Δ = 0 → ∀ M A, IsGrading a b w z J comp M A → ∀ v : Fin r → ℚ,
        (∃ h : IsRelativeGrading a b w z comp M fun x => A x + v,
          Module.gradedEulerChar (ZMod 2) (fun e s => hatHomology J h e s) ∈ ({E, -E} : Set _)) ∧
          (IsGrading a b w z J comp M (fun x => A x + v) ↔ v = 0))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k r : ℕ} {a b : Fin d → Set S} {w z : Fin k → S} {comp : Fin k → Fin r}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {M : ↥(torus a ∩ torus b) → ℤ} {A : ↥(torus a ∩ torus b) → Fin r → ℚ}

/-- A relative multi-grading stays one when it is shifted. -/
theorem IsRelativeGrading.add_right (h : IsRelativeGrading a b w z comp M A) (v : Fin r → ℚ) :
    IsRelativeGrading a b w z comp M fun x => A x + v := fun x y φ μ nw nz hμ hw hz =>
  ⟨(h x y φ μ nw nz hμ hw hz).1, fun j =>
    (add_sub_add_right_eq_sub _ _ _).trans ((h x y φ μ nw nz hμ hw hz).2 j)⟩

/-- Shifting the multi-grading multiplies the Euler characteristic of the hat homology by a
monomial. -/
theorem gradedEulerChar_hatHomology_add (h : IsRelativeGrading a b w z comp M A) {v : Fin r → ℚ}
    (h' : IsRelativeGrading a b w z comp M fun x => A x + v) :
    Module.gradedEulerChar (ZMod 2) (fun e s => hatHomology J h' e s) =
      mapDomain (fun s => s + v)
        (Module.gradedEulerChar (ZMod 2) fun e s => hatHomology J h e s) := by
  rw [← Module.mapDomain_gradedEulerChar (fun s : Fin r → ℚ => s + v) (add_left_injective v)
    (fun e s => hatHomology J h' e s) fun e s hs => absurd ⟨s - v, sub_add_cancel s v⟩ hs]
  refine congrArg _ (Module.gradedEulerChar_congr _ _ fun e s => ?_)
  refine congrArg (fun V : ModuleCat (ZMod 2) => Module.finrank (ZMod 2) V) ?_
  rw [hatHomology_eq_model, hatHomology_eq_model]
  refine (bigradedHomology_add _ M A v e (s + v)).trans ?_
  rw [add_sub_cancel_right]
  rfl

/-- **The two normalisations agree** when some gradings normalised by symmetry have the Euler
characteristic of the Alexander polynomial, the hat homology is not zero and any two generators are
joined by a class. -/
theorem normalisationsAgree_of_isGrading [Finite ↥(torus a ∩ torus b)]
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) r}
    (hjoin : ∀ x y : ↥(torus a ∩ torus b),
      ∃ (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (μ : ℤ)
        (nw nz : Fin k → ℤ), IsMaslovIndex a b φ μ ∧ (∀ i, IsClassMultiplicity a b (w i) φ (nw i)) ∧
          ∀ i, IsClassMultiplicity a b (z i) φ (nz i))
    (h : IsGrading a b w z J comp M A) {Δ : AddMonoidAlgebra ℤ (Fin r → ℚ)}
    (hΔ : L.IsSymmetrizedAlexanderPolynomial Δ) {ε : ℤˣ}
    (hχ : Module.gradedEulerChar (ZMod 2)
        (fun e s => hatHomology J (isRelativeGrading_of_isGrading h) e s) =
      (ε : ℤ) • eulerPolynomial comp Δ)
    (hne : ∃ e s, Module.finrank (ZMod 2)
      (hatLinkHomology.model SymmetricProductSpace.mk a b w z J M A e s) ≠ 0) :
    NormalisationsAgree L a b w z J comp := by
  have huniq : ∀ M' A', IsGrading a b w z J comp M' A' → M' = M ∧ A' = A := fun M' A' h' =>
    eq_of_isGrading hjoin h h' hne
  refine ⟨⟨(M, A), h, fun p hp => Prod.ext (huniq _ _ hp).1 (huniq _ _ hp).2⟩, ?_⟩
  intro Δ' P E hΔ' hP hE
  obtain ⟨ε', rfl⟩ := exists_eq_smul_of_isSymmetrizedAlexanderPolynomial hΔ' hΔ
  rw [eulerPolynomial_smul, smul_smul, ← Units.val_mul,
    show eulerPolynomial comp Δ' = E by rw [hE, hP]; rfl] at hχ
  have hmem := mem_pair_neg_iff.2 ⟨_, hχ⟩
  refine ⟨fun M' A' h' => ?_, fun h0 M' A' hrel => ⟨fun h' => ?_, fun ⟨h1, h2⟩ => ?_⟩,
    fun _ h0 M' A' h' v => ?_⟩
  · obtain ⟨rfl, rfl⟩ := huniq M' A' h'
    exact ⟨_, hmem⟩
  · obtain ⟨rfl, rfl⟩ := huniq M' A' h'
    exact ⟨isGreatest_of_isGrading h, hmem⟩
  · obtain ⟨m, v, hm, rfl⟩ := exists_eq_add hjoin (isRelativeGrading_of_isGrading h) hrel
    obtain rfl : m = 0 := eq_zero_of_top_class (isGreatest_of_isGrading h) (hm ▸ h1)
    obtain rfl : M' = M := hm.trans (funext fun x => add_zero _)
    obtain ⟨ε'', h3⟩ := mem_pair_neg_iff.1 h2
    rw [gradedEulerChar_hatHomology_add (isRelativeGrading_of_isGrading h)] at h3
    have hE0 : E ≠ 0 := by
      rw [hE, hP]
      exact eulerPolynomial_ne_zero h0
    obtain rfl : v = 0 := eq_zero_of_mapDomain_add_eq_smul (c := ε'' * ↑(ε * ε'))
      (hχ ▸ smul_ne_zero (Units.ne_zero _) hE0) (h3.trans (by
        rw [hχ, smul_smul, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]))
    simpa only [add_zero] using h
  · obtain ⟨rfl, rfl⟩ := huniq M' A' h'
    refine ⟨⟨(isRelativeGrading_of_isGrading h).add_right v, mem_pair_neg_iff.2 ⟨1, ?_⟩⟩,
      fun hv => ?_, ?_⟩
    · have hE0 : E = 0 := by
        rw [hE, hP, h0]
        exact eulerPolynomial_zero
      rw [gradedEulerChar_hatHomology_add (isRelativeGrading_of_isGrading h), hχ, hE0, smul_zero,
        smul_zero, mapDomain_zero]
    · exact eq_zero_of_forall_finsum_finrank_eq (G := ↥(torus a ∩ torus b)) h.2.2.2.2 hv.2.2.2.2 hne
    · rintro rfl
      simpa only [add_zero] using h

end ComparisonTheorems.LinkGrading
