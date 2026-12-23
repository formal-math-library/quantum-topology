/-
The flows are polynomial in the time.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Flow
import Canon.Lemmas.FieldTheory.BV.Quantum.FlowUnique
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Lagrange

/-!
# Interpolation along the flows

On a test kernel each coefficient along a path of the flow of interactions, or of its
linearisation, is a polynomial in the time with a degree that depends on the coefficient alone: by
interpolation the coefficients of lower rank are combinations of their values at integer times, and
the right hand side is bilinear.

## Main results

* `BVTheory.eval_eq_sum_basis`: interpolation at integer nodes.
* `BVTheory.exists_natDegree_interactionPath`, `BVTheory.exists_natDegree_observablePath`: the
  polynomials.
-/

open scoped Manifold ContDiff
open Set Finset Polynomial

noncomputable section

universe u

namespace BVTheory

/-- A polynomial of degree at most `N` is interpolated at the nodes `0, …, N`. -/
theorem eval_eq_sum_basis {N : ℕ} {Q : ℝ[X]} (hQ : Q.natDegree ≤ N) (t : ℝ) :
    Q.eval t = ∑ r ∈ range (N + 1),
      (Lagrange.basis (range (N + 1)) (fun r : ℕ => (r : ℝ)) r).eval t * Q.eval (r : ℝ) := by
  have hdeg : Q.degree < #(range (N + 1)) := by
    rw [card_range]
    exact (Q.degree_le_natDegree.trans (WithBot.coe_le_coe.2 hQ)).trans_lt
      (WithBot.coe_lt_coe.2 (Nat.lt_succ_self N))
  conv_lhs => rw [Lagrange.eq_interpolate (v := fun r : ℕ => (r : ℝ)) Nat.cast_injective.injOn hdeg]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  exact Finset.sum_congr rfl fun r _ => by rw [eval_C_mul, mul_comm]

/-- The degree of an interpolation basis. -/
theorem natDegree_basis_range_le {N r : ℕ} (hr : r ∈ range (N + 1)) :
    (Lagrange.basis (range (N + 1)) (fun r : ℕ => (r : ℝ)) r).natDegree ≤ N := by
  rw [Lagrange.natDegree_basis Nat.cast_injective.injOn hr, card_range, Nat.add_sub_cancel]

/-- A polynomial has a primitive of one degree more. -/
theorem exists_primitive (Q : ℝ[X]) :
    ∃ Q' : ℝ[X], derivative Q' = Q ∧ Q'.natDegree ≤ Q.natDegree + 1 := by
  refine ⟨∑ r ∈ range (Q.natDegree + 1), monomial (r + 1) (Q.coeff r / (r + 1)), ?_,
    natDegree_sum_le_of_forall_le _ _ fun r hr =>
      (natDegree_monomial_le _).trans (by rw [Finset.mem_range] at hr; omega)⟩
  rw [derivative_sum]
  conv_rhs => rw [as_sum_range Q]
  exact Finset.sum_congr rfl fun r _ => by
    rw [derivative_monomial, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      div_mul_cancel₀ _ (by positivity)]

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M}

/-- A function whose derivative is a polynomial is a polynomial. -/
theorem exists_eval_of_hasDerivAt {f : ℝ → ℝ} {Q : ℝ[X]} {N : ℕ} (hQ : Q.natDegree ≤ N)
    (hf : ∀ t, HasDerivAt f (Q.eval t) t) :
    ∃ Q' : ℝ[X], Q'.natDegree ≤ N + 1 ∧ ∀ t, f t = Q'.eval t := by
  obtain ⟨Q', hd, hdeg⟩ := exists_primitive Q
  refine ⟨Q' + C (f 0 - Q'.eval 0), (natDegree_add_C).trans_le (hdeg.trans (by omega)), fun t =>
    eq_of_hasDerivAt_eq (g := fun s => (Q' + C (f 0 - Q'.eval 0)).eval s) hf (fun s => ?_)
      (by simp) t⟩
  have h := (Q' + C (f 0 - Q'.eval 0)).hasDerivAt s
  rwa [derivative_add, derivative_C, add_zero, hd] at h

/-- A combination of polynomials of bounded degree with coefficients. -/
theorem natDegree_sum_mul_C_le {ι : Type*} (s : Finset ι) {L : ι → ℝ[X]} {N : ℕ}
    (hL : ∀ i ∈ s, (L i).natDegree ≤ N) (c : ι → ℝ) : (∑ i ∈ s, L i * C (c i)).natDegree ≤ N :=
  natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_mul_C_le _ _).trans (hL i hi)

/-- A finite set of indices that contains those of bounded weight. -/
def weightIndices (N : ℕ) : Finset (ℕ × ℕ) := range (N + 1) ×ˢ range (N + 1)

/-- The indices of bounded weight are in the finite set. -/
theorem mem_weightIndices {N : ℕ} {b : ℕ × ℕ} (h : 2 * b.1 + b.2 ≤ N) : b ∈ weightIndices N :=
  Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩

/-- **Interactions along a path of the flow are polynomial in the time**, on test kernels. -/
theorem exists_natDegree_interactionPath (a : ℕ × ℕ) :
    ∃ N, ∀ (P : Kernel E 2) (γ : ℝ → Series E), IsContractionKernel P →
      (∀ t, IsInteraction (γ t)) →
      (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
        HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
          (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) →
      ∀ w : Kernel E a.2, IsTestKernel w →
        ∃ Q : ℝ[X], Q.natDegree ≤ N ∧ ∀ t, γ t a.1 a.2 w = Q.eval t := by
  classical
  suffices ∀ r, ∀ a : ℕ × ℕ, seriesRank a = r →
      ∃ N, ∀ (P : Kernel E 2) (γ : ℝ → Series E), IsContractionKernel P →
        (∀ t, IsInteraction (γ t)) →
        (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
          HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
            (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) →
        ∀ w : Kernel E a.2, IsTestKernel w →
          ∃ Q : ℝ[X], Q.natDegree ≤ N ∧ ∀ t, γ t a.1 a.2 w = Q.eval t from this _ a rfl
  clear a
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro a hr
  choose! N hN using fun b (h : seriesRank b < seriesRank a) => ih (seriesRank b) (hr ▸ h) b rfl
  refine ⟨2 * (weightIndices (2 * a.1 + a.2)).sup N + 1, fun P γ hP hγ hd w hw => ?_⟩
  set N₀ := (weightIndices (2 * a.1 + a.2)).sup N
  obtain ⟨i, m⟩ := a
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, by simp, fun t => by simp [(hγ t).apply_zero]⟩
  let L : ℕ → ℝ[X] := Lagrange.basis (range (N₀ + 1)) fun r : ℕ => (r : ℝ)
  have hlow : ∀ t : ℝ, ∀ j l, seriesRank (j, l) < seriesRank (i, m) → ∀ s, IsTestKernel s →
      γ t j l s = ∑ r ∈ range (N₀ + 1), (L r).eval t * γ r j l s := fun t j l hb s hs => by
    obtain ⟨Q, hQ, hQe⟩ := hN (j, l) hb P γ hP hγ hd s hs
    simp only [show ∀ t, γ t j l s = Q.eval t from hQe]
    refine eval_eq_sum_basis (hQ.trans (Finset.le_sup (mem_weightIndices ?_))) t
    rcases seriesRank_lt_iff.1 hb with h | h
    exacts [h.le, h.1.le]
  obtain ⟨Q, hQ, hQe⟩ : ∃ Q : ℝ[X], Q.natDegree ≤ 2 * N₀ ∧ ∀ t, Q.eval t =
      hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w := by
    refine ⟨(∑ r ∈ range (N₀ + 1), L r * C (hbarShift (fun _ => contract P) (γ r) i m w)) +
      C (1 / 2 : ℝ) * ∑ p ∈ range (N₀ + 1) ×ˢ range (N₀ + 1),
        L p.1 * L p.2 * C (seriesCross P (γ p.1) (γ p.2) i m w), ?_, fun t => ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le ((natDegree_sum_mul_C_le _
        (fun r hr => natDegree_basis_range_le hr) _).trans (by omega)) ?_)
      refine (natDegree_C_mul_le _ _).trans (natDegree_sum_mul_C_le _ (fun p hp => ?_) _)
      rw [Finset.mem_product] at hp
      refine natDegree_mul_le.trans ?_
      have h1 := natDegree_basis_range_le hp.1
      have h2 := natDegree_basis_range_le hp.2
      show (L p.1).natDegree + (L p.2).natDegree ≤ 2 * N₀
      simp only [L]
      omega
    · have e := flowField_eq_sum hP (hγ t) (As := fun r : ℕ => γ r) (fun r _ => hγ r) hm
        (hlow t) hw
      rw [flowField, onSmooth_apply _ hw.1, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
      rw [e]
      simp [eval_finsetSum, Finset.sum_product, mul_assoc]
  obtain ⟨Q', hQ', hQe'⟩ := exists_eval_of_hasDerivAt (f := fun t => γ t i m w) hQ fun t =>
    hQe t ▸ hd i m hm w hw t
  exact ⟨Q', hQ', hQe'⟩

/-- **Observables along a path of the linearised flow are polynomial in the time**, on test
kernels. -/
theorem exists_natDegree_observablePath (a : ℕ × ℕ) :
    ∃ N, ∀ (P : Kernel E 2) (γ η : ℝ → Series E), IsContractionKernel P →
      (∀ t, IsInteraction (γ t)) →
      (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
        HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
          (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) →
      (∀ t i k, IsDistribution (η t i k) ∧ HasCompactSupportIn (η t i k) univ) →
      (∀ i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ, HasDerivAt (fun t => η t i m w)
        (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t) →
      ∀ w : Kernel E a.2, IsTestKernel w →
        ∃ Q : ℝ[X], Q.natDegree ≤ N ∧ ∀ t, η t a.1 a.2 w = Q.eval t := by
  classical
  suffices ∀ r, ∀ a : ℕ × ℕ, seriesRank a = r →
      ∃ N, ∀ (P : Kernel E 2) (γ η : ℝ → Series E), IsContractionKernel P →
        (∀ t, IsInteraction (γ t)) →
        (∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
          HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
            (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t) →
        (∀ t i k, IsDistribution (η t i k) ∧ HasCompactSupportIn (η t i k) univ) →
        (∀ i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ, HasDerivAt (fun t => η t i m w)
          (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t) →
        ∀ w : Kernel E a.2, IsTestKernel w →
          ∃ Q : ℝ[X], Q.natDegree ≤ N ∧ ∀ t, η t a.1 a.2 w = Q.eval t from this _ a rfl
  clear a
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro a hr
  choose! N hN using fun b (h : seriesRank b < seriesRank a) => ih (seriesRank b) (hr ▸ h) b rfl
  choose Ng hNg using exists_natDegree_interactionPath (E := E)
  refine ⟨2 * (weightIndices (2 * a.1 + a.2 + 1)).sup (fun b => max (N b) (Ng b)) + 1,
    fun P γ η hP hγ hdγ hη hd w hw => ?_⟩
  set N₀ := (weightIndices (2 * a.1 + a.2 + 1)).sup fun b => max (N b) (Ng b)
  obtain ⟨i, m⟩ := a
  let L : ℕ → ℝ[X] := Lagrange.basis (range (N₀ + 1)) fun r : ℕ => (r : ℝ)
  have hN₀ : ∀ b : ℕ × ℕ, 2 * b.1 + b.2 ≤ 2 * i + m + 1 → max (N b) (Ng b) ≤ N₀ := fun b hb =>
    Finset.le_sup (f := fun b => max (N b) (Ng b)) (mem_weightIndices hb)
  have hγlow : ∀ t : ℝ, ∀ j l, 2 * j + l ≤ 2 * i + m + 1 → ∀ s, IsTestKernel s →
      γ t j l s = ∑ r ∈ range (N₀ + 1), (L r).eval t * γ r j l s := fun t j l hb s hs => by
    obtain ⟨Q, hQ, hQe⟩ := hNg (j, l) P γ hP hγ hdγ s hs
    simp only [show ∀ t, γ t j l s = Q.eval t from hQe]
    exact eval_eq_sum_basis (hQ.trans ((le_max_right _ _).trans (hN₀ (j, l) hb))) t
  have hηlow : ∀ t : ℝ, ∀ j l, seriesRank (j, l) < seriesRank (i, m) → ∀ s, IsTestKernel s →
      η t j l s = ∑ r ∈ range (N₀ + 1), (L r).eval t * η r j l s := fun t j l hb s hs => by
    obtain ⟨Q, hQ, hQe⟩ := hN (j, l) hb P γ η hP hγ hdγ hη hd s hs
    simp only [show ∀ t, η t j l s = Q.eval t from hQe]
    refine eval_eq_sum_basis (hQ.trans ((le_max_left _ _).trans (hN₀ (j, l) ?_))) t
    show 2 * j + l ≤ 2 * i + m + 1
    rcases seriesRank_lt_iff.1 hb with h | h <;> simp only at h <;> omega
  have hηp : ∀ t j l, IsDistribution (η t j l) ∧ HasProperSupport (η t j l) := fun t j l =>
    ⟨(hη t j l).1, hasProperSupport_of_isCompact (hη t j l).2.isCompact_distSupport⟩
  have hγp : ∀ t j l, IsDistribution (γ t j l) ∧ HasProperSupport (γ t j l) := fun t j l =>
    ⟨(hγ t).isDistribution j l, (hγ t).hasProperSupport j l⟩
  obtain ⟨Q, hQ, hQe⟩ : ∃ Q : ℝ[X], Q.natDegree ≤ 2 * N₀ ∧ ∀ t, Q.eval t =
      hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w := by
    refine ⟨(∑ r ∈ range (N₀ + 1), L r * C (hbarShift (fun _ => contract P) (η r) i m w)) +
      ∑ p ∈ range (N₀ + 1) ×ˢ range (N₀ + 1),
        L p.1 * L p.2 * C (seriesCross P (γ p.1) (η p.2) i m w), ?_, fun t => ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le ((natDegree_sum_mul_C_le _
        (fun r hr => natDegree_basis_range_le hr) _).trans (by omega))
        (natDegree_sum_mul_C_le _ (fun p hp => ?_) _))
      rw [Finset.mem_product] at hp
      refine natDegree_mul_le.trans ?_
      have h1 := natDegree_basis_range_le hp.1
      have h2 := natDegree_basis_range_le hp.2
      show (L p.1).natDegree + (L p.2).natDegree ≤ 2 * N₀
      simp only [L]
      omega
    · have hbar : hbarShift (fun _ => contract P) (η t) i m w =
          ∑ r ∈ range (N₀ + 1), (L r).eval t * hbarShift (fun _ => contract P) (η r) i m w :=
        hbarShift_contract_eq_sum hP.isSmoothKernel hw.1 (fun j => hηp t j _)
          (fun r _ j => hηp r j _) (fun j hj => hηlow t j _
            (seriesRank_lt_iff.2 (Or.inr ⟨by simp only; omega, by simp only; omega⟩)))
          (.inl ⟨fun j => (hη t j _).2.isCompact_distSupport,
            fun r _ j => (hη r j _).2.isCompact_distSupport⟩)
      have hcross : seriesCross P (γ t) (η t) i m w = ∑ p ∈ range (N₀ + 1), ∑ q ∈ range (N₀ + 1),
          (L p).eval t * (L q).eval t * seriesCross P (γ p) (η q) i m w := by
        refine seriesCross_eq_sum_of_terms fun q hq p₁ p₂ hp => ?_
        rw [Finset.mem_antidiagonal] at hq
        by_cases h₁ : 3 ≤ 2 * q.1 + (1 + p₁)
        · exact crossContract_eq_sum hP.isSmoothKernel hP.isProper
            (Fa := fun r : ℕ => γ r q.1 (1 + p₁)) (Gb := fun r : ℕ => η r q.2 (1 + p₂))
            (hγp t _ _) (fun r _ => hγp r _ _) (hηp t _ _) (fun r _ => hηp r _ _)
            (hγlow t q.1 (1 + p₁) (by omega))
            (hηlow t q.2 (1 + p₂) (seriesRank_lt_of_weight_lt (by simp only; omega)))
            (hw.1.castKernel _)
            (.inl ⟨(hη t _ _).2.isCompact_distSupport,
              fun r _ => (hη r _ _).2.isCompact_distSupport⟩)
        · have hzero : ∀ t, γ t q.1 (1 + p₁) = 0 := fun t =>
            ((hγ t).eq_zero_or_weight _ _).resolve_right h₁
          rw [hzero, crossContract_zero_left, Pi.zero_apply]
          refine (Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun r' _ => ?_).symm
          rw [hzero, crossContract_zero_left, Pi.zero_apply, mul_zero]
      rw [hbar, hcross]
      simp [eval_finsetSum, Finset.sum_product, mul_assoc]
  obtain ⟨Q', hQ', hQe'⟩ := exists_eval_of_hasDerivAt (f := fun t => η t i m w) hQ fun t =>
    hQe t ▸ hd i m w hw t
  exact ⟨Q', hQ', hQe'⟩

end BVTheory
