/-
The square of the minus differential of a valid diagram with several pairs vanishes.
-/
import Canon.Lemmas.FloerAnalysis.LINK.HatEntries
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.ScalarConstant
import Canon.Lemmas.FloerAnalysis.LINK.SquareVanishing
import Canon.Lemmas.FloerAnalysis.LINK.Triangle.Quadruple

/-!
# The square vanishes when the hat homology does not

On a valid diagram with at least two pairs the square at good paths is one combination of the
variables times the identity, the same for all data.  A cycle of the hat complex of one good path
that is no boundary makes it zero.

## Main results

* `FloerAnalysis.Link.LinkPointed.hatDifferential_apply`: the hat differential as constant
  coefficients.
* `FloerAnalysis.Link.LinkPointed.IsGood.differential_comp_self`: the square vanishes.
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ} {comp : Fin k → Fin r} {P : LinkPointed k}

/-- An entry of the hat differential is the constant coefficient of that of the minus
differential. -/
theorem hatDifferential_apply (hP : P.IsValid comp) (J : P.Path) (x y : P.D.Generator) :
    P.D.hatDifferential J (Finsupp.single x 1) y =
      MvPolynomial.constantCoeff (P.differential J (Finsupp.single x 1) y) := by
  obtain ⟨M, L, hM⟩ := hP.gradings
  have := P.D.finite_generator
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ P.D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ P.D.upper)) := P.D.finite_generator
  rw [PointedDiagram.hatDifferential, ← hatFloerDifferential_congr_range P.range_w]
  exact (HatDifferential.single_apply _ _).trans
    (constantCoeff_minusDifferential_apply (J := J) hM.1 x y).symm

/-- **The square vanishes** at every good path of a valid diagram with at least two pairs when at
one of them a cycle of the hat complex is no boundary. -/
theorem IsGood.differential_comp_self (hF : TriangleFredholmInputs) (hE : TriangleEndsInputs)
    (hk : 2 ≤ k) (hP : P.IsValid comp) {A₁ : AnalyticData P.D} {J₁ : P.Path}
    (h₁ : IsGood P A₁ J₁) {v : P.D.Generator →₀ ZMod 2} (hv : P.D.hatDifferential J₁ v = 0)
    (hne : v ∉ LinearMap.range (P.D.hatDifferential J₁))
    {A : AnalyticData P.D} {J : P.Path} (hJ : IsGood P A J) :
    P.differential J ∘ₗ P.differential J = 0 := by
  classical
  have := P.D.finite_generator
  have := Fintype.ofFinite P.D.Generator
  obtain ⟨u, hu⟩ := h₁.exists_sq_eq hF hE hk hP
  obtain ⟨M, L, hM⟩ := hP.gradings
  have hS := h₁.squareFacts hP
  have happ : ∀ (b : P.D.Generator →₀ ZMod 2) y, P.D.hatDifferential J₁ b y =
      ∑ x, b x * MvPolynomial.constantCoeff (P.differential J₁ (Finsupp.single x 1) y) := by
    intro b y
    rw [MinusDual.apply_eq_sum]
    simp only [hatDifferential_apply hP]
  have hscalar : ∀ x, squareScalar P.D J₁ P.w x = u := fun x => by
    rw [squareScalar, hu x, Finsupp.single_eq_same]
  have hu0 : u = 0 := by
    refine scalar_eq_zero_of_cycle (P.differential J₁) hu (fun e he => ?_) v
      (fun y => by rw [← happ, hv]; rfl) fun b => ?_
    · obtain ⟨x⟩ : Nonempty P.D.Generator := by
        by_contra h
        rw [not_nonempty_iff] at h
        exact hne ⟨0, by rw [map_zero]; exact Finsupp.ext fun x => h.elim x⟩
      obtain ⟨φ, hμ, hφ⟩ := hS.exists_class P.w_mem_offCurves x (e := e) (by rw [hscalar]; exact he)
      have h := hM.1 x x φ 2 (fun i => (e i : ℤ)) hμ hφ
      simp only [maslovDifference, sub_self] at h
      have hsum : ∑ i, e i = 1 := by
        rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum]
        push_cast
        linarith
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
      refine ⟨i, Finsupp.ext fun j => ?_⟩
      have hle : ∀ m, e m ≤ 1 := fun m =>
        hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
      by_cases hj : j = i
      · subst hj
        rw [Finsupp.single_eq_same]
        exact le_antisymm (hle j) (Nat.one_le_iff_ne_zero.2 hi)
      · rw [Finsupp.single_eq_of_ne hj]
        have h2 : e i + e j ≤ 1 := by
          rw [← hsum, ← Finset.sum_pair (f := fun m => e m) (Ne.symm hj)]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        have := Nat.one_le_iff_ne_zero.2 hi
        omega
    · by_contra! h
      refine hne ⟨Finsupp.equivFunOnFinite.symm b, Finsupp.ext fun y => ?_⟩
      rw [happ]
      simpa using h y
  refine MinusDual.ext_entries fun x y => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.zero_apply,
    (hJ.squareFacts hP).sq_single P.w_mem_offCurves x,
    squareScalar_eq_of_isGood hP hJ h₁ P.w_mem_offCurves (fun m => ?_) x, hscalar, hu0,
    Finsupp.single_zero, Finsupp.zero_apply]
  exact (show P.D.w m ∈ range P.w from P.range_w ▸ mem_range_self m)

end FloerAnalysis.Link.LinkPointed

end
