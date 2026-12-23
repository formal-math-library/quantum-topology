/-
The classical limit of quantum observables as a linear map.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.ObservableMul
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.Operations
import Canon.Lemmas.FieldTheory.BV.Quantum.Closure
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Shrinking

/-!
# The classical limit is linear

When it exists for every observable, the classical limit is linear, and a series in `ħ` acts on it
by its constant term.

## Main results

* `BVTheory.QuantisationOf.limitOf_add`, `BVTheory.QuantisationOf.limitOf_smul`: linearity.
-/

open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- The classical observables of degree `p` on `U` as a subspace. -/
def classicalSubmodule (E : FieldBundle n M) (U : Set M) (p : ℤ) : Submodule ℝ (Jet E) where
  carrier := {O | IsClassicalObservable U p O}
  add_mem' hA hB :=
    isClassicalObservable_of_coeff fun k => Submodule.add_mem _ (hA.coeff k) (hB.coeff k)
  zero_mem' := isClassicalObservable_of_coeff fun _ => Submodule.zero_mem _
  smul_mem' c _ hA :=
    isClassicalObservable_of_coeff fun k => Submodule.smul_mem _ c (hA.coeff k)

variable [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle}
  (I : QuantisationOf G S₀)

namespace QuantisationOf

variable {U V : Set M} {p q : ℤ} {O O' : QuantumSeries G}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The classical limit of a multiple by a series in `ħ` is the multiple by its constant term. -/
theorem IsClassicalLimit.powerSeries_smul {o : Jet T.bundle} (c : PowerSeries ℝ)
    (h : I.IsClassicalLimit O.family o) :
    I.IsClassicalLimit (c • O).family (PowerSeries.constantCoeff c • o) := fun Φ hΦ hp k w hw => by
  refine ((h Φ hΦ hp k w hw).const_mul (PowerSeries.constantCoeff c)).congr fun j => ?_
  show _ = (c • O) (0, k) (Φ j) w
  rw [QuantumSeries.smul_apply]
  simp [QuantumSeries.family]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The classical limit of a sum is the sum. -/
theorem IsClassicalLimit.add {o o' : Jet T.bundle} (h : I.IsClassicalLimit O.family o)
    (h' : I.IsClassicalLimit O'.family o') : I.IsClassicalLimit (O + O').family (o + o') :=
  fun Φ hΦ hp k w hw => (h Φ hΦ hp k w hw).add (h' Φ hΦ hp k w hw)

variable [SecondCountableTopology M] [BorelSpace M]
  (hlim : ∀ (U : Opens M) p (O : QuantumSeries G), I.IsObservable U p O.family →
  ∃ o, IsClassicalObservable (U : Set M) p o ∧ I.IsClassicalLimit O.family o)
include hlim

/-- The classical limit of an observable is a classical observable on the same open. -/
theorem limitOf_spec {U : Opens M} {p : ℤ} {O : QuantumSeries G}
    (hO : I.IsObservable U p O.family) :
    IsClassicalObservable (U : Set M) p (I.limitOf O) ∧
      I.IsClassicalLimit O.family (I.limitOf O) := by
  obtain ⟨o, ho, h⟩ := hlim U p O hO
  rw [I.limitOf_eq ho h]
  exact ⟨ho, h⟩

/-- The classical limit is additive. -/
theorem limitOf_add {U : Opens M} {p : ℤ} (hO : I.IsObservable U p O.family)
    (hO' : I.IsObservable U p O'.family) : I.limitOf (O + O') = I.limitOf O + I.limitOf O' :=
  I.limitOf_eq ((classicalSubmodule T.bundle (U : Set M) p).add_mem
    (I.limitOf_spec hlim hO).1 (I.limitOf_spec hlim hO').1)
    ((I.limitOf_spec hlim hO).2.add I (I.limitOf_spec hlim hO').2)

/-- The classical limit is linear over series in `ħ` acting by their constant terms. -/
theorem limitOf_smul {U : Opens M} {p : ℤ} (c : PowerSeries ℝ) (hO : I.IsObservable U p O.family) :
    I.limitOf (c • O) = PowerSeries.constantCoeff c • I.limitOf O :=
  I.limitOf_eq ((classicalSubmodule T.bundle (U : Set M) p).smul_mem _
    (I.limitOf_spec hlim hO).1) ((I.limitOf_spec hlim hO).2.powerSeries_smul I c)

/-- A coefficient of the limit sees that of order zero. -/
theorem limitOf_apply_eq_zero {U : Opens M} {p : ℤ} (hO : I.IsObservable U p O.family) {k : ℕ}
    (h : O (0, k) = 0) : I.limitOf O k = 0 := by
  obtain ⟨ho, hl⟩ := I.limitOf_spec hlim hO
  obtain ⟨Φ, hΦ, hΦp⟩ := exists_tendsToZero_parametrices G
  refine (ho.isDistribution k).ext_testKernel (observableTerms T.bundle k (U : Set M) p).zero_mem.1
    (ho.hasCompactSupportIn k).isCompact_distSupport (by simp [distSupport_zero]) fun w hw => ?_
  refine tendsto_nhds_unique (hl Φ hΦ hΦp k w hw) (tendsto_const_nhds.congr fun j => ?_)
  exact (congrFun (congrFun h (Φ j)) w).symm

end QuantisationOf

end BVTheory

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M]
variable [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G)
variable {U V : Set M} {p q : ℤ} {O O' : QuantumSeries G}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The classical limit of a multiple by a series in `ħ` is the multiple by its constant term. -/
theorem IsClassicalLimit.powerSeries_smul {o : Jet T.bundle} (c : PowerSeries ℝ)
    (h : I.IsClassicalLimit O.family o) :
    I.IsClassicalLimit (c • O).family (PowerSeries.constantCoeff c • o) :=
  QuantisationOf.IsClassicalLimit.powerSeries_smul I.toQuantisationOf c h

end

section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M]
variable [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G)
variable {U V : Set M} {p q : ℤ} {O O' : QuantumSeries G}
variable [SecondCountableTopology M] [BorelSpace M]
  (hlim : ∀ (U : Opens M) p (O : QuantumSeries G), I.IsObservable U p O.family →
  ∃ o, IsClassicalObservable (U : Set M) p o ∧ I.IsClassicalLimit O.family o)
include hlim

/-- The classical limit of an observable is a classical observable on the same open. -/
theorem limitOf_spec {U : Opens M} {p : ℤ} {O : QuantumSeries G}
    (hO : I.IsObservable U p O.family) :
    IsClassicalObservable (U : Set M) p (I.limitOf O) ∧
      I.IsClassicalLimit O.family (I.limitOf O) := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.limitOf_spec hlim hO

/-- The classical limit is additive. -/
theorem limitOf_add {U : Opens M} {p : ℤ} (hO : I.IsObservable U p O.family)
    (hO' : I.IsObservable U p O'.family) : I.limitOf (O + O') = I.limitOf O + I.limitOf O' := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.limitOf_add hlim hO hO'

/-- The classical limit is linear over series in `ħ` acting by their constant terms. -/
theorem limitOf_smul {U : Opens M} {p : ℤ} (c : PowerSeries ℝ) (hO : I.IsObservable U p O.family) :
    I.limitOf (c • O) = PowerSeries.constantCoeff c • I.limitOf O := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.limitOf_smul hlim c hO

/-- A coefficient of the limit sees that of order zero. -/
theorem limitOf_apply_eq_zero {U : Opens M} {p : ℤ} (hO : I.IsObservable U p O.family) {k : ℕ}
    (h : O (0, k) = 0) : I.limitOf O k = 0 := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.limitOf_apply_eq_zero hlim hO h

end

end BVTheory.Quantisation
