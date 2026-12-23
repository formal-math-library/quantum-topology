/-
The classical observables of a classical BV theory satisfy descent for Weiss covers.
-/
import Canon.Lemmas.FieldTheory.BV.DegreeBound
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Basic
import Canon.Lemmas.FieldTheory.BV.ObservableMul
import Canon.Lemmas.FieldTheory.BV.WeissRows
import Canon.Lemmas.FieldTheory.WeissDescentCriterion

/-!
# Descent for the classical observables of a BV theory

A differential `Q + {I, -}` on classical observables looks, for the coefficient of degree `k`, at
the coefficients of degree at most `k` only, since the interaction `I` is at least cubic.  The rows
of the Čech complex of a Weiss cover being exact, the classical observables satisfy descent for any
such differential.

## Main results

* `BVTheory.ClassicalTheory.isObservableDifferential_congr`: the dependence on the coefficients of
  at most the same degree.
* `BVTheory.ClassicalTheory.classicalObservables_satisfiesWeissDescent`: the descent.
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

section Jets

variable {E : FieldBundle n M}

/-- The terms of the bracket with the zero functional vanish. -/
theorem crossId_zero_left [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    (hμ : IsSmoothPositiveDensity n μ) (coev : M → Matrix (Fin E.size) (Fin E.size) ℝ) {k l : ℕ}
    {G : Functional E (1 + l)} (hG : IsDistribution G) :
    crossId μ coev (0 : Functional E (1 + k)) G = 0 := by
  have hzero {j : ℕ} : IsDistribution (0 : Functional E j) :=
    (observableTerms E j Set.univ 0).zero_mem.1
  have h : firstDerivative μ (0 : Functional E (1 + k)) = 0 :=
    IsFirstDerivative.firstDerivative_eq isCompact_empty (by simp [distSupport_zero]) hμ hzero
      ⟨fun _ _ => hzero, fun _ _ _ => contMDiff_const, fun _ _ => by simp⟩
  funext w
  refine Finset.sum_eq_zero fun π _ => ?_
  simp only [h, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  exact hG.map_zero

/-- The bracket with coefficients that have no linear one, in degree `k`, depends on the
coefficients of degree at most `k`. -/
theorem bracketId_congr_right [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    (hμ : IsSmoothPositiveDensity n μ) (coev : M → Matrix (Fin E.size) (Fin E.size) ℝ)
    {A x y : Jet E} (hA : A 1 = 0) (hx : ∀ j, IsDistribution (x j)) (hy : ∀ j, IsDistribution (y j))
    {k : ℕ} (h : ∀ j ≤ k, x j = y j) : bracketId μ coev A x k = bracketId μ coev A y k := by
  refine congrArg Neg.neg (Finset.sum_congr rfl fun ⟨⟨a, b⟩, hab⟩ _ => ?_)
  replace hab : a + b = k := Finset.mem_antidiagonal.mp hab
  by_cases hb : 1 + b ≤ k
  · rw [h (1 + b) hb]
  · obtain rfl : a = 0 := by omega
    rw [show A (1 + 0) = 0 from hA, crossId_zero_left hμ _ (hx _), crossId_zero_left hμ _ (hy _)]

/-- Classical observables are those with coefficients in the pieces of the given degree. -/
theorem isClassicalObservable_iff_coeff {U : Set M} {q : ℤ} {x : Jet E} :
    IsClassicalObservable U q x ↔ ∀ k, x k ∈ observableTerms E k U q :=
  ⟨fun h k => h.coeff k, isClassicalObservable_of_coeff⟩

/-- The observables are cut out degree by degree, so a differential that looks, in each degree, at
the coefficients of at most that degree makes them a locally finite complex. -/
theorem isLocallyFiniteComplex_observables {d : Jet E → Jet E}
    (hmem : ∀ (U : Opens M) (p : ℤ) (O : Jet E), IsClassicalObservable (U : Set M) p O →
      IsClassicalObservable (U : Set M) (p + 1) (d O))
    (hcongr : ∀ (U : Opens M) (p : ℤ) (O O' : Jet E), IsClassicalObservable (U : Set M) p O →
      IsClassicalObservable (U : Set M) p O' → ∀ k, (∀ j ≤ k, O j = O' j) → d O k = d O' k)
    (hadd : ∀ (U : Opens M) (p : ℤ) (O O' : Jet E), IsClassicalObservable (U : Set M) p O →
      IsClassicalObservable (U : Set M) p O' → d (O + O') = d O + d O')
    (hsq : ∀ (U : Opens M) (p : ℤ) (O : Jet E), IsClassicalObservable (U : Set M) p O →
      d (d O) = 0) :
    Cech.IsLocallyFiniteComplex
      (fun (U : Opens M) q k => (observableTerms E k (U : Set M) q).toAddSubgroup)
      (fun k => Finset.range (k + 1)) d where
  mono h _ _ := observableTerms_mono h
  bound k := by
    obtain ⟨N, hN⟩ := exists_observableTerms_eq_bot E k
    exact ⟨N, fun U q hq => by simp [hN (U : Set M) q hq]⟩
  d_mem U q x hx := isClassicalObservable_iff_coeff.1
    (hmem U q x (isClassicalObservable_iff_coeff.2 hx))
  d_add U q x y hx hy := hadd U q x y (isClassicalObservable_iff_coeff.2 hx)
    (isClassicalObservable_iff_coeff.2 hy)
  d_congr U q x y hx hy k h := hcongr U q x y (isClassicalObservable_iff_coeff.2 hx)
    (isClassicalObservable_iff_coeff.2 hy) k fun j hj => h j (Finset.mem_range.2 (by omega))
  d_d U q x hx := hsq U q x (isClassicalObservable_iff_coeff.2 hx)

end Jets

namespace ClassicalTheory

variable [MeasurableSpace M] (T : ClassicalTheory n M)

/-- **The differential of an observable, in degree `k`, depends on the coefficients of degree at
most `k`.** -/
theorem isObservableDifferential_congr {U : Set M} {p q : ℤ} {x y x' y' : Jet T.bundle}
    (hx : IsClassicalObservable U p x) (hy : IsClassicalObservable U p y)
    (hx' : IsClassicalObservable U q x') (hy' : IsClassicalObservable U q y')
    (hdx : T.IsObservableDifferential x x') (hdy : T.IsObservableDifferential y y') {k : ℕ}
    (h : ∀ j ≤ k, x j = y j) : x' k = y' k := by
  refine (hx'.isDistribution k).ext_testKernel (hy'.isDistribution k)
    (hx'.hasCompactSupportIn k).isCompact_distSupport
    (hy'.hasCompactSupportIn k).isCompact_distSupport fun w hw => ?_
  have := T.borelSpace
  rw [hdx k w hw, hdy k w hw, h k le_rfl, bracketId_congr_right T.isSmoothPositiveDensity _
    (T.interaction_eq_zero 1 (by norm_num)) hx.isDistribution hy.isDistribution h]

variable (dcl : Jet T.bundle → Jet T.bundle)
  (hmem : ∀ (U : Opens M) (p : ℤ) (O : Jet T.bundle), IsClassicalObservable (U : Set M) p O →
    IsClassicalObservable (U : Set M) (p + 1) (dcl O))
  (hdiff : ∀ (U : Opens M) (p : ℤ) (O : Jet T.bundle), IsClassicalObservable (U : Set M) p O →
    T.IsObservableDifferential O (dcl O))
  (hadd : ∀ (U : Opens M) (p : ℤ) (O O' : Jet T.bundle),
    IsClassicalObservable (U : Set M) p O → IsClassicalObservable (U : Set M) p O' →
    dcl (O + O') = dcl O + dcl O')
  (hsq : ∀ (U : Opens M) (p : ℤ) (O : Jet T.bundle), IsClassicalObservable (U : Set M) p O →
    dcl (dcl O) = 0)
include hmem hdiff hadd hsq

/-- The classical observables are cut out degree by degree, and a differential that is `Q + {I, -}`
on test kernels looks at finitely many degrees for each. -/
theorem isLocallyFiniteComplex_classicalObservables :
    Cech.IsLocallyFiniteComplex
      (fun (U : Opens M) q k => (observableTerms T.bundle k (U : Set M) q).toAddSubgroup)
      (fun k => Finset.range (k + 1)) dcl :=
  isLocallyFiniteComplex_observables hmem (fun U p _ _ hO hO' _ =>
    T.isObservableDifferential_congr hO hO' (hmem U p _ hO) (hmem U p _ hO') (hdiff U p _ hO)
      (hdiff U p _ hO')) hadd hsq

/-- **Classical observables satisfy descent for Weiss covers**, for any differential that is
`Q + {I, -}` on test kernels, keeps observables and squares to zero there. -/
theorem classicalObservables_satisfiesWeissDescent :
    SatisfiesWeissDescent (P := fun k => Functional T.bundle k)
      (fun (U : Opens M) p => {O | IsClassicalObservable (U : Set M) p O}) dcl :=
  satisfiesWeissDescent_of_exact
    (T.isLocallyFiniteComplex_classicalObservables dcl hmem hdiff hadd hsq)
    (fun _ _ => Finset.mem_range_succ_iff.1) (fun _ _ _ => isClassicalObservable_iff_coeff)
    fun _ _ _ hV _ _ => isStablePiece_observableTerms.cech_exact hV

end ClassicalTheory

end BVTheory
