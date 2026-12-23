/-
Supports of the differential of observables at one scale.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.SlotSum
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Observables

/-!
# Locality of the differential

Where the kernel and the interaction link only nearby points the differential at one scale
vanishes on the arrays that avoid the places linked to the supports of the observable.

## Main results

* `BVTheory.regularisedDifferential_eq_zero`: arrays on which the differential at one scale
  vanishes.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M}

/-- The parity twist does not enlarge the support. -/
theorem tsupport_parity_subset {k : ℕ} (s : Kernel E k) : tsupport (parity s) ⊆ tsupport s :=
  closure_mono fun x hx h0 => hx (funext fun α => by simp [parity, h0])

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] {Q : FieldOp E} {e : ℤ} {K : Kernel E 2}
  {A O : Series E} {i m : ℕ} {V : Set (Fin 2 → M)} {C₀ C₁ C₂ : Set M}

/-- **The differential at one scale vanishes** on arrays that avoid a compact set, when the kernel
and the interaction link only nearby points, the observable lies in a compact set and two steps
between nearby points from there stay in the first. -/
theorem regularisedDifferential_eq_zero (hQ : IsFieldOperator e Q) (hA : ∀ j l, IsDistribution (A j l))
    (hO : ∀ j l, IsDistribution (O j l)) (hV : IsDiagonalNhd V)
    (hAV : ∀ j l, 2 * j + l ≤ 2 * i + m + 1 → ∀ x ∈ distSupport (A j l), ∀ p q,
      IsLinked V (x p) (x q))
    (hOC : ∀ j l, 2 * j + l ≤ 2 * i + m + 1 → distSupport (O j l) ⊆ univ.pi fun _ => C₀)
    (hKV : tsupport K ⊆ V) (h02 : C₀ ⊆ C₂)
    (h01 : ∀ a b, a ∈ C₀ → IsLinked V a b → b ∈ C₁)
    (h12 : ∀ a b, a ∈ C₁ → IsLinked V a b → b ∈ C₂)
    {w : Kernel E m} (hw : IsSmoothKernel w)
    (hwC : Disjoint (tsupport w) (univ.pi fun _ => C₂)) :
    opDerivation Q (O i m) w + regularisedBracket K A O i m w +
      hbarShift (fun _ => bvLaplacian K) O i m w = 0 := by
  have hpw : Disjoint (tsupport (parity w)) (univ.pi fun _ => C₂) :=
    hwC.mono_left (tsupport_parity_subset w)
  have h1 : opDerivation Q (O i m) w = 0 :=
    Finset.sum_eq_zero fun q _ => (hO i m).apply_eq_zero_of_disjoint
      (hpw.mono (hQ.tsupport_applyAt_subset 1 q hw.parity)
        ((hOC i m (by omega)).trans (pi_mono fun _ _ => h02)))
  have h2 : seriesCross K A O i m (parity w) = 0 :=
    seriesCross_apply_eq_zero fun i₁ i₂ k l hi hkl =>
      crossContract_eq_zero (hA _ _) (hO _ _) K (isDiagonalNhd_setOf_linked hV).1
        (hAV i₁ (1 + k) (by omega)) fun x hx y hy p q hpq z hz hzxy => by
        have hy' : ∀ r, y r ∈ C₀ := fun r => hOC i₂ (1 + l) (by omega) hy r trivial
        have hxp : x p ∈ C₁ := h01 _ _ (hy' q) (hpq.symm.imp (fun h => hKV h) fun h => hKV h)
        refine disjoint_left.1 hpw (tsupport_castKernel_subset hkl.symm (parity w) hz :
          z ∘ Fin.cast hkl.symm ∈ tsupport (parity w)) fun r _ => ?_
        rcases hzxy (Fin.cast hkl.symm r) with ⟨r', hr'⟩ | ⟨r', hr'⟩
        · show z (Fin.cast hkl.symm r) ∈ C₂
          exact hr' ▸ h12 _ _ hxp (hx p r')
        · show z (Fin.cast hkl.symm r) ∈ C₂
          exact hr' ▸ h02 (hy' r')
  have h3 : hbarShift (fun _ => bvLaplacian K) O i m w = 0 := by
    rcases i with _ | j
    · simp [hbarShift]
    · show -contract K (O j (2 + m)) (parity w) = 0
      rw [contract_eq_zero (hO _ _) K fun x hx _ hxw => disjoint_left.1 hpw hxw
        fun r _ => h02 (hOC j (2 + m) (by omega) hx _ trivial), neg_zero]
  show opDerivation Q (O i m) w + -seriesCross K A O i m (parity w) + _ = 0
  rw [h1, h2, h3]
  simp

end BVTheory
