/-
Dual coordinates on the residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ResidualBasis

/-!
# Dual coordinates on residual fields

The residual fields of a polarised manifold have finitely many coordinates `x i` of pure `A` kind
and `y i` of pure `B` kind, isotropic and dual for the BV pairing, which span them.

## Main results

* `BVBFV.IsResidualPairing.exists_dualCoordinates`
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- The values of a pairing depend only on the vectors with their degrees. -/
theorem pairing_congr_sigma {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
    (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) {g g' h h' : ℤ} {v : V g} {v' : V g'} {w : V h} {w' : V h'}
    (hv : (⟨g, v⟩ : Σ e, V e) = ⟨g', v'⟩) (hw : (⟨h, w⟩ : Σ e, V e) = ⟨h', w'⟩) :
    b g h v w = b g' h' v' w' := by
  cases hv
  cases hw
  rfl

variable {n : ℕ} {P : PolarisedManifold n}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}

/-- A residual field named with another degree has components of the same kinds. -/
theorem fst_eq_zero_of_sigma_eq {g g' : ℤ} {v : ResidualFields P g} {v' : ResidualFields P g'}
    (hv : (⟨g, v⟩ : Σ e, ResidualFields P e) = ⟨g', v'⟩) (h : v'.1 = 0) : v.1 = 0 := by
  cases hv
  exact h

/-- **Dual coordinates of the residual fields**: `x i = [a i]` of pure `A` kind and `y i` of pure
`B` kind, isotropic, dual, and spanning. -/
theorem IsResidualPairing.exists_dualCoordinates (hb : IsResidualPairing P b) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (p : ι → ℕ)
      (a : ∀ i, P.cohomologyA (p i)) (c : ∀ i, P.cohomologyB (n + 1 - p i))
      (y : ∀ i, ResidualFields P (-1 - (1 - (p i : ℤ)))),
      (∀ i, p i ≤ n + 1) ∧
      (∀ i, (⟨_, y i⟩ : Σ e, ResidualFields P e) = ⟨_, residualB P (n + 1 - p i) (c i)⟩) ∧
      (∀ i, (y i).1 = 0) ∧
      (∀ i j, b (1 - p i) (1 - p j) (residualA P (p i) (a i)) (residualA P (p j) (a j)) = 0) ∧
      (∀ i j, b (-1 - (1 - p i)) (-1 - (1 - p j)) (y i) (y j) = 0) ∧
      (∀ i j, b (1 - p i) (-1 - (1 - p j)) (residualA P (p i) (a i)) (y j) =
        if i = j then 1 else 0) ∧
      ∀ d, Submodule.span ℝ
        ({v : ResidualFields P d |
            ∃ i, (⟨(1 : ℤ) - p i, residualA P (p i) (a i)⟩ : Σ e, ResidualFields P e) = ⟨d, v⟩} ∪
          {v : ResidualFields P d |
            ∃ i, (⟨-1 - (1 - (p i : ℤ)), y i⟩ : Σ e, ResidualFields P e) = ⟨d, v⟩}) = ⊤ := by
  let k : ℕ → ℕ := fun p => finrank ℝ (P.cohomologyA p)
  have hfin : ∀ p, FiniteDimensional ℝ (P.cohomologyA p) := P.finiteDimensional_cohomologyA
  let hA : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p) := fun p => finBasis ℝ _
  obtain ⟨hB, hdual⟩ := exists_dual_classes P hA
  obtain ⟨e, he⟩ := exists_isMadeOf hdual
  have hy : ∀ i : Σ p : Fin (n + 2), Fin (k p), ∃ y : ResidualFields P (-1 - (1 - ((i.1 : ℕ) : ℤ))),
      (⟨_, y⟩ : Σ e, ResidualFields P e) = ⟨_, residualB P (n + 1 - i.1) (hB i.1 i.2)⟩ := by
    intro i
    have hd : ((n : ℤ) - 1 - (n + 1 - (i.1 : ℕ) : ℕ)) = -1 - (1 - ((i.1 : ℕ) : ℤ)) := by
      have := i.1.2
      omega
    exact ⟨hd ▸ residualB P (n + 1 - i.1) (hB i.1 i.2), Sigma.ext hd.symm (eqRec_heq _ _)⟩
  choose y hy using hy
  refine ⟨Σ p : Fin (n + 2), Fin (k p), inferInstance, inferInstance, fun i => i.1,
    fun i => hA i.1 i.2, fun i => hB i.1 i.2, y, fun i => Nat.lt_succ_iff.1 i.1.2, hy,
    fun i => fst_eq_zero_of_sigma_eq (hy i) rfl, fun i j => hb.2.2.1 _ _ _ _, fun i j =>
      (pairing_congr_sigma b (hy i) (hy j)).trans (hb.2.2.2.1 _ _ _ _), fun i j => ?_, fun d => ?_⟩
  · refine (pairing_congr_sigma b rfl (hy j)).trans ?_
    by_cases hij : (i.1 : ℕ) = j.1
    · obtain ⟨pi, si⟩ := i
      obtain ⟨pj, sj⟩ := j
      obtain rfl : pi = pj := Fin.ext hij
      rw [hb.1, hb.eq_residualPairing]
      refine (hdual _ (Nat.lt_succ_iff.1 pi.2) sj si).trans ?_
      simp [eq_comm]
    · rw [hb.2.1 _ _ (by have := j.1.2; push_cast [Nat.cast_sub (Nat.lt_succ_iff.1 j.1.2)]; omega),
        LinearMap.zero_apply, LinearMap.zero_apply,
        if_neg fun h : i = j => hij (congrArg (fun i : Σ p : Fin (n + 2), Fin (k p) => (i.1 : ℕ)) h)]
  · refine eq_top_iff.2 ((e d).span_eq.symm.le.trans (Submodule.span_le.2 ?_))
    intro v hv
    refine Submodule.subset_span ?_
    rcases (he d v).1 hv with ⟨p, hp, l, hl⟩ | ⟨p, hp, l, hl⟩
    · exact .inl ⟨⟨⟨p, by omega⟩, l⟩, hl.symm⟩
    · exact .inr ⟨⟨⟨p, by omega⟩, l⟩, (hy _).trans hl.symm⟩

end BVBFV
