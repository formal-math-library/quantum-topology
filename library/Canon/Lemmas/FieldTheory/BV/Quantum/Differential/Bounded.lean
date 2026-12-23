/-
The differential of quantum observables on bounded sets.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.Operations
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.BoundedValues
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Observables
import Canon.Lemmas.FieldTheory.BV.Quantum.Differential.Support

/-!
# The differential is bounded

For observables with supports in one compact subset of `U` at small scales the differential has
its supports in a slightly larger one, since at small scales the regularised kernel and the
interaction only link nearby points.  At each scale its value on a test kernel is a finite sum of
values of the observable at fixed arrays.  So the differential takes bounded sets of observables to
bounded sets.

## Main results

* `BVTheory.QuantisationOf.isScalarlyBoundedMap_differentialOf`: boundedness.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T}

variable {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)

/-- **The differential takes bounded sets of observables to bounded sets.** -/
theorem QuantisationOf.isScalarlyBoundedMap_differentialOf
    (hex : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
    (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    (hdiff : ∀ (U : Opens M) p (O : QuantumSeries G), I.IsObservable U p O.family →
      ∃ R : QuantumSeries G, I.IsObservable U (p + 1) R.family ∧
      I.IsObservableDifferential O.family R.family) (U : Opens M) (p : ℤ) :
    IsScalarlyBoundedMap (ObservableProbe.eval (G := G) (U := (U : Set M)))
      (ObservableProbe.eval (G := G) (U := (U : Set M)))
          {O | I.IsObservable U p O.family} I.differentialOf := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  intro B hB hbd
  obtain ⟨hs, hb⟩ := (I.isScalarlyBounded_iff_observables hex hwithin U.isOpen hB).1 hbd
  have hspec : ∀ O ∈ B, I.IsObservable U (p + 1) (I.differentialOf O).family ∧
      I.IsObservableDifferential O.family (I.differentialOf O).family := fun O hO => by
    obtain ⟨R, hR, h⟩ := hdiff U p O (hB hO)
    rw [I.differentialOf_eq (fun Φ => exists_isRegularisedKernel Φ) hR h]
    exact ⟨hR, h⟩
  have hB' : I.differentialOf '' B ⊆ {O | I.IsObservable U (p + 1) O.family} := by
    rintro _ ⟨O, hO, rfl⟩
    exact (hspec O hO).1
  refine (I.isScalarlyBounded_iff_observables hex hwithin U.isOpen hB').2
    ⟨I.hasSupportsOverCompacts_of_common (exists_difference_supported hex) hwithin U.isOpen hB'
      fun a => ?_, fun a Φ w hw => ?_⟩
  · obtain ⟨i, m⟩ := a
    obtain ⟨s, hsw⟩ := exists_finset_weight_le (2 * i + m + 1)
    choose C hCU hC V' K' hV' _ hsupp using fun b : s => hs b.1
    obtain ⟨C₁, hC₁, h01, hC₁U, V₁, hV₁, hl₁⟩ :=
      exists_link_compact (isCompact_iUnion hC) U.isOpen (iUnion_subset hCU)
    obtain ⟨C₂, hC₂, h12, hC₂U, V₂, hV₂, hl₂⟩ := exists_link_compact hC₁ U.isOpen hC₁U
    choose Wl hWl hloc using fun b : s =>
      I.locality b.1.1 b.1.2 _ (isDiagonalNhd_setOf_linked (hV₁.inter hV₂))
    refine ⟨C₂, hC₂U, hC₂, (⋂ b, V' b) ∩ ((V₁ ∩ V₂) ∩ ⋂ b, Wl b),
      (IsDiagonalNhd.iInter hV').inter ((hV₁.inter hV₂).inter (IsDiagonalNhd.iInter hWl)), ?_⟩
    rintro _ ⟨O, hO, rfl⟩ Φ hΦ x hx
    by_contra hxC
    refine notMem_distSupport (isCompact_univ_pi fun _ => hC₂).isClosed.isOpen_compl hxC
      (fun w hw hwC => ?_) hx
    obtain ⟨K, hK⟩ := exists_isRegularisedKernel Φ
    refine ((hspec O hO).2 Φ K hK i m w hw).trans (regularisedDifferential_eq_zero
      T.isEllipticComplex.isFieldOperator (I.isInteraction Φ).isDistribution
      (fun j l => (hB hO).isDistribution Φ j l) (hV₁.inter hV₂)
      (fun j l hjl y hy p q =>
        hloc ⟨(j, l), hsw _ hjl⟩ Φ (fun z hz => mem_iInter.1 (hΦ hz).2.2 _) hy p q)
      (fun j l hjl => (hsupp ⟨(j, l), hsw _ hjl⟩ O hO Φ
        fun z hz => mem_iInter.1 (hΦ hz.1).1 _).trans (pi_mono fun _ _ => subset_iUnion C _))
      (hK.tsupport_subset.trans (union_subset (fun y hy => ?_) fun y hy => (hΦ hy).2.1))
      (h01.trans h12) (fun a b ha hab => hl₁ a b ha (hab.mono inter_subset_left))
      (fun a b ha hab => hl₂ a b ha (hab.mono inter_subset_right)) hw.1
      (disjoint_left.2 fun y hy hy' => hwC hy hy'))
    convert (hV₁.inter hV₂).2 (y 0) using 1
    funext r
    fin_cases r
    · rfl
    · exact hy.symm
  · obtain ⟨K, hK⟩ := exists_isRegularisedKernel Φ
    obtain ⟨c, hc⟩ := exists_bound_regularisedDifferential (S := B) (O := fun O => O.family Φ)
      (fun O hO j l => ((hB hO).isClassicalObservable Φ j).coeff l)
      (fun j l => I.exists_common_compact (exists_difference_supported hex) hwithin hB hs (j, l) Φ)
      (fun j l => hb (j, l) Φ) hK.1 hK.isProper
      (I.isInteraction Φ) T.isEllipticComplex.isFieldOperator a.1 a.2 hw
    refine ⟨c, ?_⟩
    rintro _ ⟨O, hO, rfl⟩
    refine le_of_eq_of_le (congrArg abs ?_) (hc O hO)
    exact (hspec O hO).2 Φ K hK a.1 a.2 w hw

end BVTheory

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {T : ClassicalTheory n M} {G : GaugeFixing T}
variable (I : Quantisation G)

/-- **The differential takes bounded sets of observables to bounded sets.** -/
theorem isScalarlyBoundedMap_differentialOf
    (hex : ∀ Φ Ψ : Parametrix G, ∃ P, IsPropagatorDifference Φ Ψ P)
    (hwithin : ∀ W, IsDiagonalNhd W → ∃ Φ : Parametrix G, Φ.IsWithin W)
    (hdiff : ∀ (U : Opens M) p (O : QuantumSeries G), I.IsObservable U p O.family →
      ∃ R : QuantumSeries G, I.IsObservable U (p + 1) R.family ∧
      I.IsObservableDifferential O.family R.family) (U : Opens M) (p : ℤ) :
    IsScalarlyBoundedMap (ObservableProbe.eval (G := G) (U := (U : Set M)))
      (ObservableProbe.eval (G := G) (U := (U : Set M)))
          {O | I.IsObservable U p O.family} I.differentialOf := by
  rw [I.isObservable_eq] at *
  exact I.toQuantisationOf.isScalarlyBoundedMap_differentialOf hex hwithin hdiff U p

end BVTheory.Quantisation
