/-
The differential, the product and the classical limit of quantum observables as functions.
-/
import Canon.Lemmas.FieldTheory.BV.Descent
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Shrinking
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.Unique

/-!
# The operations on quantum observables

An observable has at most one differential, two observables have at most one product and an
observable has at most one classical limit.  So the relations that define them give functions
on series, with value zero where nothing is related.

## Main definitions

* `BVTheory.QuantisationOf.differentialOf`, `BVTheory.QuantisationOf.productOf`,
  `BVTheory.QuantisationOf.limitOf`, `BVTheory.ClassicalTheory.differentialOf`: the functions.

## Main results

* `BVTheory.QuantisationOf.differentialOf_eq`, `BVTheory.QuantisationOf.productOf_eq`,
  `BVTheory.QuantisationOf.limitOf_eq`: their values.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {S₀ : Jet T.bundle}
  (I : QuantisationOf G S₀)

open scoped Classical in
/-- The differential of an observable, zero where there is none. -/
def QuantisationOf.differentialOf (O : QuantumSeries G) : QuantumSeries G :=
  if h : ∃ R : QuantumSeries G, (∃ r, I.IsObservable univ r R.family) ∧
      I.IsObservableDifferential O.family R.family then
    h.choose else 0

open scoped Classical in
/-- The product of two observables read at small scales, zero where there is none. -/
def QuantisationOf.productOf (O O' : QuantumSeries G) : QuantumSeries G :=
  if h : ∃ R : QuantumSeries G, (∃ r, I.IsObservable univ r R.family) ∧
      I.IsSmallScaleProduct O.family O'.family R.family then h.choose else 0

open scoped Classical in
/-- The classical limit of an observable, zero where there is none. -/
def QuantisationOf.limitOf (O : QuantumSeries G) : Jet T.bundle :=
  if h : ∃ o, (∃ r, IsClassicalObservable univ r o) ∧ I.IsClassicalLimit O.family o then
    h.choose else 0

open scoped Classical in
/-- The differential of a classical observable, zero where there is none. -/
def ClassicalTheory.differentialOf (T : ClassicalTheory n M) (o : Jet T.bundle) : Jet T.bundle :=
  if h : ∃ o', (∃ r, IsClassicalObservable univ r o') ∧ T.IsObservableDifferential o o' then
    h.choose else 0

variable {I} in
/-- An observable on an open set is one on every larger open set. -/
theorem QuantisationOf.IsObservable.mono {U V : Set M} {p : ℤ} {O : I.Family}
    (hO : I.IsObservable U p O) (hV : IsOpen V) (h : U ⊆ V) : I.IsObservable V p O :=
  ⟨hV, hO.isDistribution, hO.isSymmetric, hO.isOfDegree, hO.hasCompactSupportIn,
    hO.isObservableFlow, fun i k =>
      let ⟨C, hC, rest⟩ := hO.support i k
      ⟨C, hC.trans h, rest⟩⟩

theorem IsClassicalObservable.mono {U V : Set M} {p : ℤ} {o : Jet T.bundle}
    (ho : IsClassicalObservable U p o) (h : U ⊆ V) : IsClassicalObservable V p o :=
  ⟨ho.isDistribution, ho.isSymmetric, ho.isOfDegree, fun k =>
    let ⟨C, hC, rest⟩ := ho.hasCompactSupportIn k
    ⟨C, hC.trans h, rest⟩⟩

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] {U V : Set M} {p q : ℤ} {O R R' : QuantumSeries G}

/-- Observables with the same values on test kernels are equal. -/
theorem QuantisationOf.eq_of_forall_testKernel (hR : I.IsObservable U p R.family)
    (hR' : I.IsObservable V q R'.family)
    (h : ∀ Φ i m (w : Kernel T.bundle m), IsTestKernel w → R (i, m) Φ w = R' (i, m) Φ w) :
    R = R' :=
  funext fun a => funext fun Φ => (hR.isDistribution Φ a.1 a.2).ext_testKernel
    (hR'.isDistribution Φ a.1 a.2) (hR.hasCompactSupportIn Φ a.1 a.2).isCompact_distSupport
    (hR'.hasCompactSupportIn Φ a.1 a.2).isCompact_distSupport fun w hw => h Φ a.1 a.2 w hw

/-- An observable has at most one differential. -/
theorem QuantisationOf.differential_unique (hK : ∀ Φ : Parametrix G, ∃ K, IsRegularisedKernel Φ K)
    (hR : I.IsObservable U p R.family) (hR' : I.IsObservable V q R'.family)
    (h : I.IsObservableDifferential O.family R.family)
    (h' : I.IsObservableDifferential O.family R'.family) : R = R' :=
  I.eq_of_forall_testKernel hR hR' fun Φ i m w hw => by
    obtain ⟨K, hKΦ⟩ := hK Φ
    exact (h Φ K hKΦ i m w hw).trans (h' Φ K hKΦ i m w hw).symm

/-- The differential is any observable that is one. -/
theorem QuantisationOf.differentialOf_eq (hK : ∀ Φ : Parametrix G, ∃ K, IsRegularisedKernel Φ K)
    (hR : I.IsObservable U p R.family) (h : I.IsObservableDifferential O.family R.family) :
    I.differentialOf O = R := by
  have hR' := hR.mono isOpen_univ (subset_univ U)
  have hex : ∃ R : QuantumSeries G, (∃ r, I.IsObservable univ r R.family) ∧
      I.IsObservableDifferential O.family R.family := ⟨R, ⟨p, hR'⟩, h⟩
  rw [QuantisationOf.differentialOf, dif_pos hex]
  obtain ⟨r, hr⟩ := hex.choose_spec.1
  exact I.differential_unique hK hr hR' hex.choose_spec.2 h

/-- The product is any observable that is one at small scales. -/
theorem QuantisationOf.productOf_eq
    (hP : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
    (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W) {O' : QuantumSeries G}
    (hR : I.IsObservable U p R.family) (h : I.IsSmallScaleProduct O.family O'.family R.family) :
    I.productOf O O' = R := by
  have hR' := hR.mono isOpen_univ (subset_univ U)
  have hex : ∃ R : QuantumSeries G, (∃ r, I.IsObservable univ r R.family) ∧
      I.IsSmallScaleProduct O.family O'.family R.family := ⟨R, ⟨p, hR'⟩, h⟩
  rw [QuantisationOf.productOf, dif_pos hex]
  obtain ⟨r, hr⟩ := hex.choose_spec.1
  refine congrArg (fun f : I.Family => (fun (a : ℕ × ℕ) Φ => f Φ a.1 a.2 : QuantumSeries G))
    (QuantisationOf.IsObservable.ext_of_scales hP hwithin hr hR' fun i m => ?_)
  obtain ⟨W, hW, hs⟩ := h i m
  obtain ⟨W', hW', hs'⟩ := hex.choose_spec.2 i m
  exact ⟨W ∩ W', hW.inter hW', fun Ψ hΨ w hw =>
    (hs' Ψ (hΨ.trans inter_subset_right) w hw).trans
      (hs Ψ (hΨ.trans inter_subset_left) w hw).symm⟩

/-- The classical limit is any classical observable that is one. -/
theorem QuantisationOf.limitOf_eq [SecondCountableTopology M] [BorelSpace M] {o : Jet T.bundle}
    (ho : IsClassicalObservable U p o) (h : I.IsClassicalLimit O.family o) : I.limitOf O = o := by
  have ho' := ho.mono (subset_univ U)
  have hex : ∃ o, (∃ r, IsClassicalObservable univ r o) ∧ I.IsClassicalLimit O.family o :=
    ⟨o, ⟨p, ho'⟩, h⟩
  rw [QuantisationOf.limitOf, dif_pos hex]
  obtain ⟨r, hr⟩ := hex.choose_spec.1
  obtain ⟨Φ, hΦ, hΦp⟩ := exists_tendsToZero_parametrices G
  funext k
  exact (hr.isDistribution k).ext_testKernel (ho'.isDistribution k)
    (hr.hasCompactSupportIn k).isCompact_distSupport
    (ho'.hasCompactSupportIn k).isCompact_distSupport
    fun w hw => tendsto_nhds_unique (hex.choose_spec.2 Φ hΦ hΦp k w hw) (h Φ hΦ hΦp k w hw)

/-- The classical differential is any classical observable that is one. -/
theorem ClassicalTheory.differentialOf_eq {o o' : Jet T.bundle}
    (ho : IsClassicalObservable U p o') (h : T.IsObservableDifferential o o') :
    T.differentialOf o = o' := by
  have ho' := ho.mono (subset_univ U)
  have hex : ∃ o', (∃ r, IsClassicalObservable univ r o') ∧ T.IsObservableDifferential o o' :=
    ⟨o', ⟨p, ho'⟩, h⟩
  rw [ClassicalTheory.differentialOf, dif_pos hex]
  obtain ⟨r, hr⟩ := hex.choose_spec.1
  funext k
  exact (hr.isDistribution k).ext_testKernel (ho'.isDistribution k)
    (hr.hasCompactSupportIn k).isCompact_distSupport
    (ho'.hasCompactSupportIn k).isCompact_distSupport
    fun w hw => (hex.choose_spec.2 k w hw).trans (h k w hw).symm

end BVTheory

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G)

/-- The differential of an observable, zero where there is none. -/
abbrev differentialOf (O : QuantumSeries G) : QuantumSeries G :=
  I.toQuantisationOf.differentialOf O

/-- The product of two observables read at small scales, zero where there is none. -/
abbrev productOf (O O' : QuantumSeries G) : QuantumSeries G :=
  I.toQuantisationOf.productOf O O'

/-- The classical limit of an observable, zero where there is none. -/
abbrev limitOf (O : QuantumSeries G) : Jet T.bundle :=
  I.toQuantisationOf.limitOf O

variable {I} in
/-- An observable on an open set is one on every larger open set. -/
theorem IsObservable.mono {U V : Set M} {p : ℤ} {O : I.Family}
    (hO : I.IsObservable U p O) (hV : IsOpen V) (h : U ⊆ V) : I.IsObservable V p O := by
  rw [I.isObservable_eq] at *
  exact QuantisationOf.IsObservable.mono hO hV h

end

section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} (I : Quantisation G)
variable [T2Space M] [IsManifold (𝓡 n) ∞ M] {U V : Set M} {p q : ℤ} {O R R' : QuantumSeries G}

/-- Observables with the same values on test kernels are equal. -/
theorem eq_of_forall_testKernel (hR : I.IsObservable U p R.family)
    (hR' : I.IsObservable V q R'.family)
    (h : ∀ Φ i m (w : Kernel T.bundle m), IsTestKernel w → R (i, m) Φ w = R' (i, m) Φ w) :
    R = R' := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.eq_of_forall_testKernel hR hR' h

/-- An observable has at most one differential. -/
theorem differential_unique (hK : ∀ Φ : Parametrix G, ∃ K, IsRegularisedKernel Φ K)
    (hR : I.IsObservable U p R.family) (hR' : I.IsObservable V q R'.family)
    (h : I.IsObservableDifferential O.family R.family)
    (h' : I.IsObservableDifferential O.family R'.family) : R = R' := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.differential_unique hK hR hR' h h'

/-- The differential is any observable that is one. -/
theorem differentialOf_eq (hK : ∀ Φ : Parametrix G, ∃ K, IsRegularisedKernel Φ K)
    (hR : I.IsObservable U p R.family) (h : I.IsObservableDifferential O.family R.family) :
    I.differentialOf O = R := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.differentialOf_eq hK hR h

/-- The classical limit is any classical observable that is one. -/
theorem limitOf_eq [SecondCountableTopology M] [BorelSpace M] {o : Jet T.bundle}
    (ho : IsClassicalObservable U p o) (h : I.IsClassicalLimit O.family o) : I.limitOf O = o :=
  I.toQuantisationOf.limitOf_eq ho h

end

end BVTheory.Quantisation
