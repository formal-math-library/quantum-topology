/-
The differential of quantum observables.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.Operations
import Canon.Lemmas.FieldTheory.BV.Quantum.Differential.Linear
import Canon.Lemmas.FieldTheory.BV.Quantum.Differential.Support
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Flow
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.ContractionKernel
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.KernelProperties
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Scale

/-!
# The differential of quantum observables

Each parametrix has exactly one regularised kernel, so an observable has a candidate differential,
the differential at each scale.  Its coefficients have compact supports and raise the degree by
one, and by locality of the interaction they are supported in a compact subset of the open on
small scales.  As it commutes with the flow it is an observable on the same open.

## Main results

* `BVTheory.QuantisationOf.exists_observableDifferential`: the differential exists.
* `BVTheory.QuantisationOf.differentialOf_family`, `BVTheory.QuantisationOf.differentialOf_add`,
  `BVTheory.QuantisationOf.differentialOf_smul`: its values and linearity.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {Φ : Parametrix G}
  {K K' : Kernel T.bundle 2}

variable {S₀ : Jet T.bundle} (I : QuantisationOf G S₀) {U : Set M} {p : ℤ} {O R : QuantumSeries G}

omit [SecondCountableTopology M] [BorelSpace M] in
/-- The coefficients of an observable at one scale are functionals with compact supports. -/
theorem QuantisationOf.family_mem_observableTerms (hO : I.IsObservable U p O.family)
    (Φ : Parametrix G)
    (j l : ℕ) : O.family Φ j l ∈ observableTerms T.bundle l univ p :=
  ⟨hO.isDistribution Φ j l, hO.hasCompactSupportIn Φ j l, hO.isSymmetric Φ j l,
    hO.isOfDegree Φ j l⟩

/-- **The differential of an observable is the differential at each scale.** -/
theorem QuantisationOf.IsObservableDifferential.family_eq (hO : I.IsObservable U p O.family)
    {V : Set M} {q : ℤ} (hR : I.IsObservable V q R.family)
    (h : I.IsObservableDifferential O.family R.family) (hK : IsRegularisedKernel Φ K) :
    R.family Φ = scaleDifferential T.differential K (I.interaction Φ) (O.family Φ) := by
  funext i m
  have hm := scaleDifferential_mem T.isEllipticComplex.isFieldOperator hK.1
    hK.isProper (fun x α => hK.apply_of_wordDegree_ne x)
    (I.isInteraction Φ) (I.family_mem_observableTerms hO Φ) i m
  exact (hR.isDistribution Φ i m).ext_testKernel hm.1
    (hR.hasCompactSupportIn Φ i m).isCompact_distSupport hm.2.1.isCompact_distSupport fun w hw =>
    (h Φ K hK i m w hw).trans (scaleDifferential_apply _ _ _ _ _ _ hw.1).symm

/-- The differential at each scale is supported in a compact subset of the open on small
scales. -/
theorem QuantisationOf.exists_support_scaleDifferential (hU : IsOpen U)
    (hO : I.IsObservable U p O.family) (i m : ℕ) :
    ∃ C ⊆ U, IsCompact C ∧ ∃ W, IsDiagonalNhd W ∧ ∀ Φ : Parametrix G, Φ.IsWithin W →
      ∀ K, IsRegularisedKernel Φ K →
        distSupport (scaleDifferential T.differential K (I.interaction Φ) (O.family Φ) i m) ⊆
          univ.pi fun _ => C := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨s, hsw⟩ := exists_finset_weight_le (2 * i + m + 1)
  choose C hCU hC W hW hs using fun b : s => hO.support b.1.1 b.1.2
  obtain ⟨C₁, hC₁, h01, hC₁U, V₁, hV₁, hl₁⟩ :=
    exists_link_compact (isCompact_iUnion hC) hU (iUnion_subset hCU)
  obtain ⟨C₂, hC₂, h12, hC₂U, V₂, hV₂, hl₂⟩ := exists_link_compact hC₁ hU hC₁U
  choose W' hW' hloc using fun b : s =>
    I.locality b.1.1 b.1.2 _ (isDiagonalNhd_setOf_linked (hV₁.inter hV₂))
  refine ⟨C₂, hC₂U, hC₂, (V₁ ∩ V₂) ∩ ((⋂ b, W b) ∩ ⋂ b, W' b),
    (hV₁.inter hV₂).inter ((IsDiagonalNhd.iInter hW).inter (IsDiagonalNhd.iInter hW')),
    fun Φ hΦ K hK x hx => ?_⟩
  by_contra hxC
  refine notMem_distSupport (isCompact_univ_pi fun _ => hC₂).isClosed.isOpen_compl hxC
    (fun w hw hwC => ?_) hx
  rw [scaleDifferential_apply _ _ _ _ _ _ hw.1]
  refine regularisedDifferential_eq_zero T.isEllipticComplex.isFieldOperator
    (I.isInteraction Φ).isDistribution (hO.isDistribution Φ) (hV₁.inter hV₂)
    (fun j l hjl y hy a b =>
      hloc ⟨(j, l), hsw _ hjl⟩ Φ (fun z hz => mem_iInter.1 (hΦ hz).2.2 _) hy a b)
    (fun j l hjl => (hs ⟨(j, l), hsw _ hjl⟩ Φ fun z hz => mem_iInter.1 (hΦ hz).2.1 _).trans
      (pi_mono fun _ _ => subset_iUnion C _))
    (hK.tsupport_subset.trans (union_subset (fun y hy => ?_) fun y hy => (hΦ hy).1))
    (h01.trans h12) (fun a b ha hab => hl₁ a b ha (hab.mono inter_subset_left))
    (fun a b ha hab => hl₂ a b ha (hab.mono inter_subset_right)) hw.1
    (disjoint_left.2 fun y hy hy' => hwC hy hy')
  have hy : y 0 = y 1 := hy
  convert (hV₁.inter hV₂).2 (y 0) using 1
  funext r
  fin_cases r <;> simp [hy]

/-- **The differential of an observable is an observable on the same open.** -/
theorem QuantisationOf.exists_observableDifferential
    (hU : IsOpen U) (hO : I.IsObservable U p O.family) :
    ∃ R : QuantumSeries G, I.IsObservable U (p + 1) R.family ∧
      I.IsObservableDifferential O.family R.family := by
  choose k hk using fun Φ : Parametrix G => exists_isRegularisedKernel Φ
  have hm := fun (Φ : Parametrix G) (i m : ℕ) =>
    scaleDifferential_mem T.isEllipticComplex.isFieldOperator (hk Φ).1
      (hk Φ).isProper (fun x α => (hk Φ).apply_of_wordDegree_ne x)
      (I.isInteraction Φ) (I.family_mem_observableTerms hO Φ) i m
  refine ⟨fun a Φ => scaleDifferential T.differential (k Φ) (I.interaction Φ) (O.family Φ) a.1 a.2,
    ⟨hU, fun Φ i m => (hm Φ i m).1, fun Φ i m => (hm Φ i m).2.2.1, fun Φ i m => (hm Φ i m).2.2.2,
      fun Φ i m => (hm Φ i m).2.1, fun Φ Ψ P hP => I.isObservableFlow_scaleDifferential hP (hk Φ)
        (hk Ψ) (I.family_mem_observableTerms hO Φ) (hO.isObservableFlow Φ Ψ P hP), fun i m => ?_⟩,
    fun Φ K hK i m w hw => ?_⟩
  · obtain ⟨C, hCU, hC, W, hW, h⟩ := I.exists_support_scaleDifferential hU hO i m
    exact ⟨C, hCU, hC, W, hW, fun Φ hΦ => h Φ hΦ _ (hk Φ)⟩
  · rw [hK.unique (hk Φ)]
    exact scaleDifferential_apply _ _ _ _ i m hw.1

section Operations

variable (hdiff : ∀ (U : Opens M) p (O : QuantumSeries G), I.IsObservable U p O.family →
    ∃ R : QuantumSeries G, I.IsObservable U (p + 1) R.family ∧
      I.IsObservableDifferential O.family R.family) {U : Opens M}
include hdiff

/-- The value of the differential of an observable at one scale. -/
theorem QuantisationOf.differentialOf_family (hO : I.IsObservable U p O.family)
    (hK : IsRegularisedKernel Φ K) :
    (I.differentialOf O).family Φ =
      scaleDifferential T.differential K (I.interaction Φ) (O.family Φ) := by
  obtain ⟨R, hR, h⟩ := hdiff U p O hO
  rw [I.differentialOf_eq exists_isRegularisedKernel hR h]
  exact h.family_eq I hO hR hK

/-- **The differential is additive.** -/
theorem QuantisationOf.differentialOf_add {O' : QuantumSeries G} (hO : I.IsObservable U p O.family)
    (hO' : I.IsObservable U p O'.family) :
    I.differentialOf (O + O') = I.differentialOf O + I.differentialOf O' := by
  have hOO' := I.isObservable_add (fun _ _ _ h => h.isContractionKernel) hO hO'
  funext a Φ
  obtain ⟨K, hK⟩ := exists_isRegularisedKernel Φ
  show (I.differentialOf (O + O')).family Φ a.1 a.2 =
    (I.differentialOf O).family Φ a.1 a.2 + (I.differentialOf O').family Φ a.1 a.2
  rw [I.differentialOf_family hdiff hO hK, I.differentialOf_family hdiff hO' hK,
    I.differentialOf_family hdiff hOO' hK]
  exact scaleDifferential_add hK.1 hK.isProper
    (fun x α => hK.apply_of_wordDegree_ne x) (I.isInteraction Φ)
    (I.family_mem_observableTerms hO Φ) (I.family_mem_observableTerms hO' Φ) a.1 a.2

/-- **The differential commutes with series in `ħ`.** -/
theorem QuantisationOf.differentialOf_smul (c : PowerSeries ℝ) (hO : I.IsObservable U p O.family) :
    I.differentialOf (c • O) = c • I.differentialOf O := by
  have hcO := I.isObservable_powerSeries_smul (fun _ _ _ h => h.isContractionKernel) c hO
  funext a Φ
  obtain ⟨K, hK⟩ := exists_isRegularisedKernel Φ
  show (I.differentialOf (c • O)).family Φ a.1 a.2 =
    seriesSMul c ((I.differentialOf O).family Φ) a.1 a.2
  rw [I.differentialOf_family hdiff hO hK, I.differentialOf_family hdiff hcO hK]
  exact scaleDifferential_seriesSMul hK.1 hK.isProper
    (fun x α => hK.apply_of_wordDegree_ne x) (I.isInteraction Φ) c
    (I.family_mem_observableTerms hO Φ) a.1 a.2

end Operations

end BVTheory

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] {T : ClassicalTheory n M} {G : GaugeFixing T} {Φ : Parametrix G}
  {K K' : Kernel T.bundle 2}
variable (I : Quantisation G) {U : Set M} {p : ℤ} {O R : QuantumSeries G}

omit [SecondCountableTopology M] [BorelSpace M] in
/-- The coefficients of an observable at one scale are functionals with compact supports. -/
theorem family_mem_observableTerms (hO : I.IsObservable U p O.family) (Φ : Parametrix G)
    (j l : ℕ) : O.family Φ j l ∈ observableTerms T.bundle l univ p := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.family_mem_observableTerms hO Φ j l

/-- **The differential of an observable is the differential at each scale.** -/
theorem IsObservableDifferential.family_eq (hO : I.IsObservable U p O.family)
    {V : Set M} {q : ℤ} (hR : I.IsObservable V q R.family)
    (h : I.IsObservableDifferential O.family R.family) (hK : IsRegularisedKernel Φ K) :
    R.family Φ = scaleDifferential T.differential K (I.interaction Φ) (O.family Φ) := by
  rw [I.isObservable_eq] at *
  exact QuantisationOf.IsObservableDifferential.family_eq I.toQuantisationOf hO hR h hK

/-- **The differential of an observable is an observable on the same open.** -/
theorem exists_observableDifferential
    (hU : IsOpen U) (hO : I.IsObservable U p O.family) :
    ∃ R : QuantumSeries G, I.IsObservable U (p + 1) R.family ∧
      I.IsObservableDifferential O.family R.family := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.exists_observableDifferential hU hO

end BVTheory.Quantisation
