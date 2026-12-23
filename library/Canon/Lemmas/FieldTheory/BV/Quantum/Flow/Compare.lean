/-
Comparison of the end points of the linearised flow.
-/
import Canon.Lemmas.FieldTheory.BV.Descent
import Canon.Lemmas.FieldTheory.BV.Quantum.FlowUnique

/-!
# Comparison of linearised flows

The linearised flow is unipotent and triangular for the rank: end points agree below a rank where
the starting values do, and in the first coefficient where these differ they differ by as much.

## Main results

* `BVTheory.IsObservableFlow.coeff_eq`, `BVTheory.IsObservableFlow.unique`: agreement.
* `BVTheory.IsObservableFlow.coeff_sub_eq`: the first difference.
* `BVTheory.IsObservableFlow.coeff_eq_zero`: series without low coefficients stay so.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

universe u

namespace BVTheory.IsObservableFlow

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {P : Kernel E 2}
  {A O O' R R' : Series E}

/-- End points agree below a rank below which the starting values agree. -/
theorem coeff_eq (h : IsObservableFlow P A O R) (h' : IsObservableFlow P A O' R') {N : ℕ}
    (h0 : ∀ i m, seriesRank (i, m) < N → ∀ w, IsTestKernel w → O i m w = O' i m w) {i m : ℕ}
    (hN : seriesRank (i, m) < N) : R i m = R' i m := by
  obtain ⟨γ, η, hγ0, hγ, hη0, hη1, hηd, hdγ, hdη⟩ := h
  obtain ⟨γ', η', hγ0', hγ', hη0', hη1', hηd', hdγ', hdη'⟩ := h'
  have hγγ : ∀ t, γ' t = γ t := interactionPath_unique hγ' hγ hdγ' hdγ (hγ0'.trans hγ0.symm)
  rw [← hη1, ← hη1']
  exact observablePath_unique hγ (fun t a b => ⟨(hηd t a b).1, (hηd t a b).2.2⟩)
    (fun t a b => ⟨(hηd' t a b).1, (hηd' t a b).2.2⟩) hdη
    (fun a b w hw t => by simpa only [hγγ] using hdη' a b w hw t)
    (fun a b hab w hw => (hη0 a b w hw).trans ((h0 a b hab w hw).trans (hη0' a b w hw).symm)) hN 1

/-- **The linearised flow has one end point.** -/
theorem unique (h : IsObservableFlow P A O R) (h' : IsObservableFlow P A O R') : R = R' :=
  funext fun i => funext fun m =>
    h.coeff_eq h' (fun _ _ _ _ _ => rfl) (Nat.lt_succ_self (seriesRank (i, m)))

/-- In the first coefficient where the starting values differ the end points differ by as much. -/
theorem coeff_sub_eq (h : IsObservableFlow P A O R) (h' : IsObservableFlow P A O' R') {i m : ℕ}
    (h0 : ∀ j l, seriesRank (j, l) < seriesRank (i, m) → ∀ w, IsTestKernel w →
      O j l w = O' j l w) {w : Kernel E m} (hw : IsTestKernel w) :
    R i m w - R' i m w = O i m w - O' i m w := by
  obtain ⟨γ, η, hγ0, hγ, hη0, hη1, hηd, hdγ, hdη⟩ := h
  obtain ⟨γ', η', hγ0', hγ', hη0', hη1', hηd', hdγ', hdη'⟩ := h'
  have hγγ : ∀ t, γ' t = γ t := interactionPath_unique hγ' hγ hdγ' hdγ (hγ0'.trans hγ0.symm)
  have hlow : ∀ t j l, seriesRank (j, l) < seriesRank (i, m) → η' t j l = η t j l :=
    fun t j l hj => observablePath_unique hγ (fun t a b => ⟨(hηd' t a b).1, (hηd' t a b).2.2⟩)
      (fun t a b => ⟨(hηd t a b).1, (hηd t a b).2.2⟩)
      (fun a b v hv t => by simpa only [hγγ] using hdη' a b v hv t) hdη
      (fun a b hab v hv => (hη0' a b v hv).trans ((h0 a b hab v hv).symm.trans
        (hη0 a b v hv).symm)) hj t
  rw [← hη1, ← hη1', ← hη0 i m w hw, ← hη0' i m w hw]
  refine eq_of_hasDerivAt_eq (f' := fun _ => 0) (f := fun t => η t i m w - η' t i m w)
    (g := fun _ => η 0 i m w - η' 0 i m w) (fun t => ?_) (fun t => hasDerivAt_const t _) rfl 1
  have hd' := hdη' i m w hw t
  rw [hbarShift_congr (hlow t), hγγ, seriesCross_congr (hγ t) (B' := η t) fun j l hj =>
    hlow t j l (seriesRank_lt_of_weight_lt hj)] at hd'
  exact ((hdη i m w hw t).sub hd').congr_deriv (sub_self _)

/-- Along any flow the zero series flows to zero. -/
theorem zero (h : IsObservableFlow P A O R) : IsObservableFlow P A (0 : Series E) 0 := by
  obtain ⟨γ, η, hγ0, hγ, -, -, -, hdγ, -⟩ := h
  refine ⟨γ, 0, hγ0, hγ, fun _ _ _ _ => rfl, rfl, fun t i k => ?_, hdγ, fun i m w _ t => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := (observableTerms E k (univ : Set M) 0).zero_mem
    exact ⟨h1, h3, h2⟩
  · have hs : hbarShift (fun _ => contract P) (0 : Series E) i m w = 0 := by
      rcases i with _ | i
      · rfl
      · simp [hbarShift, contract]
    show HasDerivAt (fun _ : ℝ => (0 : ℝ))
      (hbarShift (fun _ => contract P) (0 : Series E) i m w +
        seriesCross P (γ t) (0 : Series E) i m w) t
    rw [hs, seriesCross_eq_zero (B := (0 : Series E)) (hγ t) fun _ _ _ => rfl, Pi.zero_apply,
      add_zero]
    exact hasDerivAt_const t 0

/-- A series without coefficients below a rank flows to one without. -/
theorem coeff_eq_zero (h : IsObservableFlow P A O R) {N : ℕ}
    (h0 : ∀ i m, seriesRank (i, m) < N → ∀ w, IsTestKernel w → O i m w = 0) {i m : ℕ}
    (hN : seriesRank (i, m) < N) : R i m = 0 :=
  h.coeff_eq h.zero h0 hN

end BVTheory.IsObservableFlow
