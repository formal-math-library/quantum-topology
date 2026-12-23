/-
Derivatives of arrays in one place.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.TwoPoint
import Canon.Lemmas.FurtherNotions.BV.PolyDifferential

/-!
# Derivatives of arrays in one place

## Main results

* `FurtherNotions.PolyDifferential.slotDeriv_reindex`: the derivative of an array with permuted places.
* `FurtherNotions.PolyDifferential.slotDeriv_apply`: the derivative is taken in each component.
* `FurtherNotions.PolyDifferential.slotDeriv_comp`: the chain rule for repeated points.
* `FurtherNotions.PolyDifferential.slotDeriv_append`: some of the points fixed.
* `FurtherNotions.PolyDifferential.slotDeriv_comm`: derivatives in two points commute.
-/

open scoped ContDiff

noncomputable section

namespace FurtherNotions.PolyDifferential

open BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {s : Kernel E k}

/-- The derivative in one point of an array with permuted places. -/
theorem slotDeriv_reindex (i : Fin k) (v : EuclideanSpace ℝ (Fin n)) (π : Equiv.Perm (Fin k))
    (hs : ContDiff ℝ ∞ s) :
    slotDeriv i v (reindex π s) = reindex π (slotDeriv (π.symm i) v s) := by
  let P : (Fin k → EuclideanSpace ℝ (Fin n)) →L[ℝ] Fin k → EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (π j)
  let L : ((Fin k → Fin E.size) → ℝ) →L[ℝ] (Fin k → Fin E.size) → ℝ :=
    ContinuousLinearMap.pi fun α => koszulSign π α • ContinuousLinearMap.proj (α ∘ π)
  funext y
  have h : HasFDerivAt (reindex π s) (L.comp ((fderiv ℝ s (P y)).comp P)) y :=
    L.hasFDerivAt.comp y ((hs.differentiable (by simp) (P y)).hasFDerivAt.comp y P.hasFDerivAt)
  have hw : P (Pi.single i v) = Pi.single (π.symm i) v := funext fun j => by
    simp [P, Pi.single_apply, Equiv.eq_symm_apply]
  show fderiv ℝ (reindex π s) y (Pi.single i v) = _
  rw [h.fderiv]
  show L (fderiv ℝ s (P y) (P (Pi.single i v))) = _
  rw [hw]
  rfl

/-- The derivative of an array with its two places exchanged, on the diagonal. -/
theorem slotDeriv_reindex_swap (i : Fin 2) (v : EuclideanSpace ℝ (Fin n)) {s : Kernel E 2}
    (hs : ContDiff ℝ ∞ s) (x : EuclideanSpace ℝ (Fin n)) (b c : Fin E.size) :
    slotDeriv i v (reindex (Equiv.swap 0 1) s) (fun _ => x) ![b, c] =
      (-1) ^ (E.degree b * E.degree c) * slotDeriv (Equiv.swap 0 1 i) v s (fun _ => x) ![c, b] := by
  rw [slotDeriv_reindex i _ _ hs, reindex_swap_apply]
  exact congrArg _ (congrArg₂ _ (funext fun j => by fin_cases j <;> rfl) rfl)

/-- Derivatives in one point are taken in each component. -/
theorem slotDeriv_apply (i : Fin k) (v : EuclideanSpace ℝ (Fin n)) (hs : ContDiff ℝ ∞ s)
    (y : Fin k → EuclideanSpace ℝ (Fin n)) (α : Fin k → Fin E.size) :
    slotDeriv i v s y α = fderiv ℝ (fun z => s z α) y (Pi.single i v) := by
  rw [slotDeriv, fderiv_apply (hs.differentiable (by simp) y)]
  rfl

/-- The derivative in one point of an array whose places hold some of the points, perhaps several
times: the sum over the places that hold it. -/
theorem slotDeriv_comp {m : ℕ} (f : Fin k → Fin m)
    (φ : (Fin m → Fin E.size) → Fin k → Fin E.size) (hs : ContDiff ℝ ∞ s) (j : Fin m)
    (v : EuclideanSpace ℝ (Fin n)) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (γ : Fin m → Fin E.size) :
    slotDeriv (E := E) j v (fun y γ => s (y ∘ f) (φ γ)) y γ =
      ∑ i, if f i = j then slotDeriv i v s (y ∘ f) (φ γ) else 0 := by
  let P : (Fin m → EuclideanSpace ℝ (Fin n)) →L[ℝ] Fin k → EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (f i)
  let L : ((Fin k → Fin E.size) → ℝ) →L[ℝ] (Fin m → Fin E.size) → ℝ :=
    ContinuousLinearMap.pi fun γ => ContinuousLinearMap.proj (φ γ)
  have h : HasFDerivAt (fun y γ => s (y ∘ f) (φ γ)) (L.comp ((fderiv ℝ s (P y)).comp P)) y :=
    L.hasFDerivAt.comp y ((hs.differentiable (by simp) (P y)).hasFDerivAt.comp y P.hasFDerivAt)
  have hw : P (Pi.single j v) = ∑ i, if f i = j then Pi.single i v else 0 := funext fun i => by
    simp only [Finset.sum_apply]
    refine Eq.trans ?_ (Finset.sum_eq_single i (fun b _ hb => ?_) (by simp)).symm
    · by_cases hi : f i = j <;> simp [P, hi]
    · split_ifs <;> simp [hb.symm]
  show fderiv ℝ (fun y γ => s (y ∘ f) (φ γ)) y (Pi.single j v) γ = _
  rw [h.fderiv]
  show fderiv ℝ s (P y) (P (Pi.single j v)) (φ γ) = _
  rw [hw, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · simp

/-- The derivative in one of the first points of an array, the others fixed. -/
theorem slotDeriv_append {l : ℕ} {s : Kernel E (k + l)} (hs : ContDiff ℝ ∞ s) (i : Fin k)
    (v : EuclideanSpace ℝ (Fin n)) (y : Fin k → EuclideanSpace ℝ (Fin n))
    (z : Fin l → EuclideanSpace ℝ (Fin n)) (α : Fin k → Fin E.size) (β : Fin l → Fin E.size) :
    slotDeriv (E := E) i v (fun y α => s (Fin.append y z) (Fin.append α β)) y α =
      slotDeriv (Fin.castAdd l i) v s (Fin.append y z) (Fin.append α β) := by
  let P : (Fin k → EuclideanSpace ℝ (Fin n)) →L[ℝ] Fin (k + l) → EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.pi (Fin.append (fun i => ContinuousLinearMap.proj i) 0)
  let L : ((Fin (k + l) → Fin E.size) → ℝ) →L[ℝ] (Fin k → Fin E.size) → ℝ :=
    ContinuousLinearMap.pi fun α => ContinuousLinearMap.proj (Fin.append α β)
  have hP : ∀ y, Fin.append y z = P y + Fin.append 0 z := fun y => funext fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [P]
  have h : HasFDerivAt (fun y α => s (Fin.append y z) (Fin.append α β))
      (L.comp ((fderiv ℝ s (Fin.append y z)).comp P)) y := by
    refine L.hasFDerivAt.comp y ((hs.differentiable (by simp) _).hasFDerivAt.comp y ?_)
    exact (P.hasFDerivAt.add_const (Fin.append 0 z)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hP)
  have hw : P (Pi.single i v) = Pi.single (Fin.castAdd l i) v := funext fun j => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · by_cases hj : j = i
      · subst hj
        simp [P]
      · simp [P, hj]
    · simp [P, Pi.single_apply, Fin.ext_iff]
      omega
  show fderiv ℝ (fun y α => s (Fin.append y z) (Fin.append α β)) y (Pi.single i v) α = _
  rw [h.fderiv]
  show fderiv ℝ s (Fin.append y z) (P (Pi.single i v)) (Fin.append α β) = _
  rw [hw]
  rfl

/-- Derivatives of smooth arrays are smooth. -/
theorem contDiff_slotDeriv (i : Fin k) (v : EuclideanSpace ℝ (Fin n)) (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ (slotDeriv i v s) :=
  (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Derivatives in two points commute. -/
theorem slotDeriv_comm (i j : Fin k) (v w : EuclideanSpace ℝ (Fin n)) (hs : ContDiff ℝ ∞ s) :
    slotDeriv i v (slotDeriv j w s) = slotDeriv j w (slotDeriv i v s) := by
  have hd : Differentiable ℝ (fderiv ℝ s) :=
    (hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have h : ∀ (y : Fin k → EuclideanSpace ℝ (Fin n)) (a b : Fin k → EuclideanSpace ℝ (Fin n)),
      fderiv ℝ (fun y => fderiv ℝ s y a) y b = fderiv ℝ (fderiv ℝ s) y b a := fun y a b => by
    rw [fderiv_clm_apply (hd y) (differentiableAt_const a)]
    simp
  funext y
  exact (h y _ _).trans (((hs.contDiffAt.isSymmSndFDerivAt
    (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))) _ _).trans (h y _ _).symm)

end FurtherNotions.PolyDifferential
