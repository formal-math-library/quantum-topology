/-
The differential of quantum observables squares to zero.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Differential.Observables
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Flow

/-!
# The square of the differential

At one scale the square of `Q + {A, -}_K + ħ Δ_K` is the bracket with the master equation, so it
vanishes when the master equation holds, `Q` squares to zero and `K` is closed.

## Main results

* `BVTheory.scaleDifferential_scaleDifferential`: the square at one scale.
* `BVTheory.QuantisationOf.differentialOf_differentialOf`: the differential of quantum observables
  squares to zero.
-/

open scoped Manifold ContDiff
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **The differential at one scale squares to zero** on series with compact supports, at a
solution of the master equation. -/
theorem scaleDifferential_scaleDifferential {E : FieldBundle n M} {p : ℤ} {K : Kernel E 2}
    {Q : FieldOp E} {A O : Series E} (hQ : IsFieldOperator 1 Q)
    (hQ2 : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q (Q u) = 0) (hK : IsSmoothKernel K)
    (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
    (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0) (hKQ : ∑ j, applyAt 1 Q j K = 0)
    (hA : IsInteraction A) (hO : ∀ j l, O j l ∈ observableTerms E l Set.univ p)
    (hME : ∀ j l, 0 < l → ∀ v, IsTestKernel v →
      opDerivation Q (A j l) v + flowField K A j l v = 0) (i m : ℕ) :
    scaleDifferential Q K A (scaleDifferential Q K A O) i m = 0 := by
  have hdO := scaleDifferential_mem hQ hK hKp hKe hA hO
  have hmem := scaleDifferential_mem hQ hK hKp hKe hA hdO i m
  refine hmem.1.ext_testKernel (observableTerms E m Set.univ (p + 1 + 1)).zero_mem.1
    hmem.2.1.isCompact_distSupport
    (by rw [distSupport_zero]; exact isCompact_empty) fun w hw => ?_
  let δO : Series E := fun j l => opDerivationSmooth Q (O j l)
  let LO : Series E := flowOperator K A O
  have hδO : ∀ j l, δO j l ∈ observableTerms E l Set.univ (p + 1) := fun j l =>
    opDerivationSmooth_mem_observableTerms hQ (hO j l)
  have hd : ∀ j l, scaleDifferential Q K A O j l = δO j l + (-1 : ℝ) ^ p • LO j l :=
    scaleDifferential_eq hK hKp hKe hA hO
  have hLO : ∀ j l, LO j l ∈ observableTerms E l Set.univ (p + 1) := fun j l => by
    have h' := Submodule.smul_mem _ ((-1 : ℝ) ^ p) (Submodule.sub_mem _ (hdO j l) (hδO j l))
    rwa [hd, add_sub_cancel_left, smul_smul, neg_one_zpow_sq, one_smul] at h'
  have hOd : ∀ j l, IsDistribution (O j l) ∧ IsCompact (distSupport (O j l)) :=
    fun j l => ⟨(hO j l).1, (hO j l).2.1.isCompact_distSupport⟩
  have hδOd : ∀ j l, IsDistribution (δO j l) ∧ IsCompact (distSupport (δO j l)) :=
    fun j l => ⟨(hδO j l).1, (hδO j l).2.1.isCompact_distSupport⟩
  have hLOd : ∀ j l, IsDistribution (LO j l) ∧ IsCompact (distSupport (LO j l)) :=
    fun j l => ⟨(hLO j l).1, (hLO j l).2.1.isCompact_distSupport⟩
  -- the compact set that the cut-off has to keep
  obtain ⟨D₁, hD₁, h₁⟩ := exists_box_flowOperator hK hKp hA hOd i m
  obtain ⟨D₂, hD₂, h₂⟩ := exists_box_flowOperator hK hKp hA hδOd i m
  obtain ⟨D₃, hD₃, h₃⟩ := exists_box_flowOperator hK hKp hA hLOd i m
  have h₄ := fun j l => exists_box_flowOperator hK hKp hA hOd j l
  choose D₄ hD₄ h₄ using h₄
  obtain ⟨D₅, hD₅, h₅⟩ := exists_box_seriesCross_left hK hKp hOd
    (X := fun χ => flowField K fun j l => mulFunctional (χ l) (A j l)) (X₀ := flowField K A)
    (fun j l hl v hv => exists_box_flowField hK hKp hA j hl hv) i hw
  obtain ⟨D₆, hD₆, h₆⟩ := exists_box_seriesCross_left hK hKp hOd
    (X := fun χ j l => opDerivationSmooth Q (mulFunctional (χ l) (A j l)))
    (X₀ := fun j l => opDerivationSmooth Q (A j l))
    (fun j l _ v hv => by
      obtain ⟨D, hD, h⟩ := exists_box_opDerivation hQ (hA.isDistribution j l) hv
      exact ⟨D, hD, fun χ hχ => by
        rw [opDerivationSmooth_apply _ _ hv.1, opDerivationSmooth_apply _ _ hv.1, h χ hχ]⟩) i hw
  obtain ⟨D, hD, hsub⟩ : ∃ D, IsCompact D ∧ D₁ ∪ D₂ ∪ D₃ ∪ D₅ ∪ D₆ ∪
      (⋃ j ∈ Finset.range (i + 1), ⋃ l ∈ Finset.range (m + 3), D₄ j l) ⊆ D :=
    ⟨_, ((((hD₁.union hD₂).union hD₃).union hD₅).union hD₆).union ((Finset.range
      (i + 1)).isCompact_biUnion fun j _ => (Finset.range (m + 3)).isCompact_biUnion
        fun l _ => hD₄ j l), subset_rfl⟩
  choose χ hχ hχc hχs hχ1 using fun l => exists_symmetric_cutoff (n := n) l hD
  have hfam : IsCutoffFamily (n := n) D χ := ⟨hχ, hχc, hχ1⟩
  simp only [Set.union_subset_iff] at hsub
  obtain ⟨⟨⟨⟨⟨s₁, s₂⟩, s₃⟩, s₅⟩, s₆⟩, s₄⟩ := hsub
  set A' : Series E := fun j l => mulFunctional (χ l) (A j l)
  have hA' : ∀ j, IsClassicalObservable Set.univ 0 (A' j) := fun j =>
    isClassicalObservable_of_coeff fun l => hA.mulFunctional_mem j (hχ l) (hχc l) (hχs l)
  have eLL : flowOperator K A' (flowOperator K A' O) i m = flowOperator K A LO i m := by
    rw [← h₃ χ (hfam.mono s₃)]
    exact flowOperator_congr_le fun j hj l hl => h₄ j l χ (hfam.mono
      (((subset_biUnion_of_mem (u := fun l => D₄ j l)
        (Finset.mem_range.2 (show l < m + 3 by omega))).trans
        (subset_biUnion_of_mem (u := fun j => ⋃ l ∈ Finset.range (m + 3), D₄ j l)
          (Finset.mem_range.2 (show j < i + 1 by omega)))).trans s₄))
  -- the identities of the cut-off series
  have hOc : ∀ j, IsClassicalObservable Set.univ p (O j) := fun j =>
    isClassicalObservable_of_coeff (hO j)
  have k₁ := congrFun (congrFun (observableDerivation_flowOperator (b := 1) hQ hK hKe hA' hOc i)
    m) w
  have k₂ := congrFun (congrFun (flowOperator_flowOperator_comm (a := 1) (b := 1) hK hKe hK hKe
    hA' hOc i) m) w
  have j₁ : ∀ X : Series E,
      (∑ q ∈ antidiagonal i, observableCross K (X q.1) (O q.2)) m w = seriesCross K X O i m w :=
    fun X => (seriesCross_eq_jets K X O i hw.1).symm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, zpow_one] at k₁ k₂
  rw [j₁ (fun j => observableDerivation Q (A' j))] at k₁
  rw [j₁, eLL] at k₂
  have hz : flowOperator (∑ j, applyAt 1 Q j K) A' O i m w = 0 := by
    rw [hKQ, ← zero_smul ℝ K]
    simp only [flowOperator, onSmooth_apply _ hw.1, Pi.add_apply]
    rw [seriesCross_smul_kernel 0 K (fun j l => ((hA' j).coeff l).1) (fun j l => (hO j l).1)]
    rcases i with _ | j
    · simp [hbarShift]
    · show contract ((0 : ℝ) • K) (O j (2 + m)) w + _ = 0
      rw [contract_smul_kernel 0 K (hO j (2 + m)).1]
      simp
  rw [show observableDerivation Q (flowOperator K A' O i) m w =
      opDerivation Q (flowOperator K A' O i m) w from opDerivationSmooth_apply _ _ hw.1,
    h₁ χ (hfam.mono s₁),
    show flowOperator K A' (fun j => observableDerivation Q (O j)) i m =
      flowOperator K A δO i m from h₂ χ (hfam.mono s₂),
    show seriesCross K (fun j => observableDerivation Q (A' j)) O i m w = _ from
      h₆ χ (hfam.mono s₆), hz] at k₁
  rw [h₅ χ (hfam.mono s₅)] at k₂
  have hzero : seriesCross K (flowField K A) O i m w =
      -seriesCross K (fun j l => opDerivationSmooth Q (A j l)) O i m w := by
    rw [seriesCross_eq_sum_left_of_testKernel hK hKp (t := {()}) (c := fun _ => -1)
      (Xs := fun _ j l => opDerivationSmooth Q (A j l)) hOd (fun j _ l hl _ v hv => by
        rw [Finset.sum_singleton, opDerivationSmooth_apply _ _ hv.1]
        linarith [hME j l hl v hv]) hw]
    simp
  have hδδ : opDerivation Q (δO i m) w = 0 := by
    have h := congrFun (congrFun (observableDerivation_observableDerivation hQ hQ2 (hOc i)) m) w
    rwa [observableDerivation, opDerivationSmooth_apply _ _ hw.1] at h
  have hL : flowOperator K A (scaleDifferential Q K A O) i m w =
      flowOperator K A δO i m w + (-1 : ℝ) ^ p * flowOperator K A LO i m w := by
    have h := flowOperator_sum_right hK hKp hA (u := (Finset.univ : Finset Bool))
      (e := fun b => cond b 1 ((-1 : ℝ) ^ p)) (Os := fun b => cond b δO LO) (i := i) (m := m)
      hdO (fun b _ => by cases b <;> assumption) fun j _ l _ v _ => by rw [hd]; simp
    rw [h]
    simp
  rw [scaleDifferential_eq hK hKp hKe hA hdO, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd,
    map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hL,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, Pi.zero_apply,
    opDerivationSmooth_apply _ _ hw.1, opDerivationSmooth_apply _ _ hw.1, hδδ]
  have k₁' : opDerivation Q (LO i m) w = flowOperator K A δO i m w + (-1 : ℝ) ^ p * 0 +
      seriesCross K (fun j l => opDerivationSmooth Q (A j l)) O i m w := k₁
  linear_combination (-1 : ℝ) ^ p * k₁' + (-1 : ℝ) ^ p * hzero - (1 / 2 : ℝ) * k₂ -
    flowOperator K A LO i m w * neg_one_zpow_sq p

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {T : ClassicalTheory n M} {G : GaugeFixing T}

open TopologicalSpace in
/-- **The differential of quantum observables squares to zero.** -/
theorem QuantisationOf.differentialOf_differentialOf {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)
    (hdiff : ∀ (U : Opens M) p (O : QuantumSeries G), I.IsObservable U p O.family →
      ∃ R : QuantumSeries G, I.IsObservable U (p + 1) R.family ∧
      I.IsObservableDifferential O.family R.family)
    {U : Opens M} {p : ℤ} {O : QuantumSeries G} (hO : I.IsObservable U p O.family) :
    I.differentialOf (I.differentialOf O) = 0 := by
  obtain ⟨R, hR, h⟩ := hdiff U p O hO
  have hdO : I.IsObservable U (p + 1) (I.differentialOf O).family :=
    I.differentialOf_eq exists_isRegularisedKernel hR h ▸ hR
  funext a Φ
  obtain ⟨K, hK⟩ := exists_isRegularisedKernel Φ
  show (I.differentialOf (I.differentialOf O)).family Φ a.1 a.2 = 0
  rw [I.differentialOf_family hdiff hdO hK, I.differentialOf_family hdiff hO hK]
  exact scaleDifferential_scaleDifferential T.isEllipticComplex.isFieldOperator
    T.isEllipticComplex.apply_apply hK.1 hK.isProper (fun x _ => hK.apply_of_wordDegree_ne x)
    hK.sum_applyAt_differential (I.isInteraction Φ) (I.family_mem_observableTerms hO Φ)
    (fun j l hl v hv => I.opDerivation_add_flowField hK j hl hv) a.1 a.2

end BVTheory
