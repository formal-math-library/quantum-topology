/-
The differential at one scale and the operator of the linearised flow.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Defs
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Series
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Pairs
import Canon.Lemmas.FieldTheory.BV.Quantum.TwoPoint

/-!
# The differential and the operator of the linearised flow

Let the master equation for a kernel `K` of degree one hold for an interaction `A`.  Then the
operator `L` of the linearised flow of a kernel `P` of degree zero commutes with the differential
`d` of `A` and `K` up to the change of `d` along the flow: the bracket with the flow field of `A`
and the operator of minus the derivative of `P`.

## Main results

* `BVTheory.IsContractionKernel.sum_applyAt`: the derivative of a contraction kernel.
* `BVTheory.exists_box_seriesCross_left`: cut-offs of series in the first factor of cross terms.
* `BVTheory.flowOperator_scaleDifferential`: the commutation.
-/

open scoped Manifold ContDiff
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {p : ℤ} {P K : Kernel E 2}
  {Q : FieldOp E} {A O : Series E}

/-- The sum over the places of an operator of degree one on a contraction kernel is a smooth
proper kernel of degree one. -/
theorem IsContractionKernel.sum_applyAt (hP : IsContractionKernel P) (hQ : IsFieldOperator 1 Q) :
    IsSmoothKernel (∑ j, applyAt 1 Q j P) ∧
      (∀ (j : Fin 2) (C : Set M), IsCompact C →
        IsCompact (tsupport (∑ b, applyAt 1 Q b P) ∩ {x | x j ∈ C})) ∧
      ∀ x α, E.wordDegree α ≠ 1 → (∑ j, applyAt 1 Q j P) x α = 0 := by
  refine ⟨isSmoothKernel_sum _ fun j _ => hQ.isSmoothKernel_applyAt 1 j hP.isSmoothKernel,
    fun j C hC => (hP.isProper j C hC).of_isClosed_subset
      ((isClosed_tsupport _).inter (hC.isClosed.preimage (continuous_apply j))) fun x hx => ?_,
    fun x α hα => ?_⟩
  · refine ⟨by_contra fun hn => notMem_tsupport_iff_eventuallyEq.2 ?_ hx.1, hx.2⟩
    have h0 : ∀ b : Fin 2, applyAt 1 Q b P =ᶠ[nhds x] 0 := fun b =>
      notMem_tsupport_iff_eventuallyEq.1 fun h =>
        hn (hQ.tsupport_applyAt 1 b hP.isSmoothKernel h)
    filter_upwards [h0 0, h0 1] with y h₀ h₁
    simp [Fin.sum_univ_two, h₀, h₁]
  · simp only [Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ => hQ.applyAt_apply_eq_zero 1 j hP.isSmoothKernel
      (p := E.wordDegree α - 1) (fun y β hβ => hP.apply_eq_zero y β (by omega)) x α (by omega)

/-- If the values of a family of series on each test kernel see only the cut-off near a compact
set, so do their cross terms with an observable. -/
theorem exists_box_seriesCross_left (hK : IsSmoothKernel K)
    (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
    (hO : ∀ j l, IsDistribution (O j l) ∧ IsCompact (distSupport (O j l)))
    {X : ((l : ℕ) → (Fin l → M) → ℝ) → Series E} {X₀ : Series E}
    (h : ∀ j l, 0 < l → ∀ v, IsTestKernel v → ∃ D : Set M, IsCompact D ∧
      ∀ χ, IsCutoffFamily (n := n) D χ → X χ j l v = X₀ j l v)
    (i : ℕ) {m : ℕ} {w : Kernel E m} (hw : IsTestKernel w) :
    ∃ D : Set M, IsCompact D ∧ ∀ χ, IsCutoffFamily (n := n) D χ →
      seriesCross K (X χ) O i m w = seriesCross K X₀ O i m w := by
  have h' : ∀ (q : ℕ × ℕ) (r : antidiagonal m) (π : crossShuffles r.1.1 r.1.2),
      ∃ D : Set M, IsCompact D ∧ ∀ χ, IsCutoffFamily (n := n) D χ →
        ∀ v, v = (fun x α => O q.2 (1 + r.1.2) (tensorSlice x α (crossArray K π.1
            (castKernel (Finset.mem_antidiagonal.mp r.2).symm w)))) →
          X χ q.1 (1 + r.1.1) v = X₀ q.1 (1 + r.1.1) v := by
    intro q r π
    obtain ⟨D, hD, hX⟩ := h q.1 (1 + r.1.1) (by omega) _ (isTestKernel_apply_crossArray hK hKp
      (hO q.2 (1 + r.1.2)).1 (hO q.2 (1 + r.1.2)).2 π.2
      (hw.castKernel (Finset.mem_antidiagonal.mp r.2).symm))
    exact ⟨D, hD, fun χ hχ v hv => hv ▸ hX χ hχ⟩
  choose D hD hX using h'
  refine ⟨⋃ q ∈ antidiagonal i, ⋃ r, ⋃ π, D q r π, (antidiagonal i).isCompact_biUnion fun q _ =>
    isCompact_iUnion fun r => isCompact_iUnion (hD q r), fun χ hχ => ?_⟩
  simp only [seriesCross, jetCross, Finset.sum_apply, castFunctional, crossContract_apply]
  refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r _ =>
    congrArg (_ * ·) (Finset.sum_congr rfl fun π hπ => ?_)
  refine hX q r ⟨π, hπ⟩ χ (hχ.mono ?_) _ rfl
  exact ((subset_iUnion (fun π => D q r π) ⟨π, hπ⟩).trans
    (subset_iUnion (fun r => ⋃ π, D q r π) r)).trans
    (subset_biUnion_of_mem (u := fun q => ⋃ r, ⋃ π, D q r π) hq)

/-- The derivation at a test kernel sees a functional only near a compact set. -/
theorem exists_box_opDerivation (hQ : IsFieldOperator 1 Q) {l : ℕ} {F : Functional E l}
    (hF : IsDistribution F) {v : Kernel E l} (hv : IsTestKernel v) :
    ∃ D : Set M, IsCompact D ∧ ∀ χ, IsCutoffFamily (n := n) D χ →
      opDerivation Q (mulFunctional (χ l) F) v = opDerivation Q F v := by
  have hpv : IsTestKernel (parity v) :=
    ⟨hv.1.parity, hv.2.mono fun x hx h => hx (funext fun α => by simp [parity, congrFun h α])⟩
  have hu := fun b => hQ.isTestKernel_applyAt 1 b hpv
  refine ⟨⋃ b, ⋃ a, (fun x : Fin l → M => x a) '' tsupport (applyAt 1 Q b (parity v)),
    isCompact_iUnion fun b => isCompact_iUnion_image (hu b).2, fun χ hχ => ?_⟩
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mulFunctional_apply (hu b).1]
  refine hF.apply_mul_fun_of_isAdmissible ((hu b).isAdmissible F) (hχ.contMDiff l) fun x hx => ?_
  exact hχ.eventually_eq_one l x (Set.pi_mono (fun _ _ => subset_iUnion
    (fun b => ⋃ a, (fun x : Fin l → M => x a) '' tsupport (applyAt 1 Q b (parity v))) b)
    (subset_pi_iUnion_image _ hx.1))

/-- **The differential at one scale and the operator of the linearised flow**: the derivative
along the flow of the differential of a moving observable is the operator applied to the
differential. -/
theorem flowOperator_scaleDifferential (hQ : IsFieldOperator 1 Q) (hP : IsContractionKernel P)
    (hK : IsSmoothKernel K)
    (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
    (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0) (hA : IsInteraction A)
    (hO : ∀ j l, O j l ∈ observableTerms E l Set.univ p)
    (hME : ∀ j l, 0 < l → ∀ v, IsTestKernel v →
      opDerivation Q (A j l) v + flowField K A j l v = 0)
    {ι : Type*} {t : Finset ι} {c : ι → ℝ} {B : ι → Series E} {i m : ℕ}
    (hB : ∀ j ≤ i, ∀ l, 0 < l → l ≤ m + 1 → ∀ v, IsTestKernel v →
      flowField P A j l v = ∑ x ∈ t, c x * B x j l v)
    {w : Kernel E m} (hw : IsTestKernel w) :
    flowOperator P A (scaleDifferential Q K A O) i m w =
      opDerivation Q (flowOperator P A O i m) w + (-1 : ℝ) ^ p *
        (flowOperator K A (flowOperator P A O) i m w + (∑ x ∈ t, c x * seriesCross K (B x) O i m w)
          - flowOperator (∑ j, applyAt 1 Q j P) A O i m w) := by
  set qP : Kernel E 2 := ∑ j, applyAt 1 Q j P with hqPdef
  obtain ⟨hq, hqp, -⟩ := hP.sum_applyAt hQ
  have hOd : ∀ j l, IsDistribution (O j l) ∧ IsCompact (distSupport (O j l)) :=
    fun j l => ⟨(hO j l).1, (hO j l).2.1.isCompact_distSupport⟩
  let δO : Series E := fun j l => opDerivationSmooth Q (O j l)
  have hδO : ∀ j l, δO j l ∈ observableTerms E l Set.univ (p + 1) := fun j l =>
    opDerivationSmooth_mem_observableTerms hQ (hO j l)
  have hδOd : ∀ j l, IsDistribution (δO j l) ∧ IsCompact (distSupport (δO j l)) :=
    fun j l => ⟨(hδO j l).1, (hδO j l).2.1.isCompact_distSupport⟩
  have hLP := flowOperator_mem hP hA hO
  have hLK : ∀ j l, flowOperator K A O j l ∈ observableTerms E l Set.univ (p + 1) := fun j l => by
    obtain h := scaleDifferential_mem (Q := Q) hQ hK hKp hKe hA hO j l
    rw [scaleDifferential_eq hK hKp hKe hA hO] at h
    have h' := Submodule.smul_mem _ ((-1 : ℝ) ^ p) (Submodule.sub_mem _ h (hδO j l))
    rwa [add_sub_cancel_left, smul_smul, neg_one_zpow_sq, one_smul] at h'
  have hLPd : ∀ j l, IsDistribution (flowOperator P A O j l) ∧
      IsCompact (distSupport (flowOperator P A O j l)) :=
    fun j l => ⟨(hLP j l).1, (hLP j l).2.1.isCompact_distSupport⟩
  have hLKd : ∀ j l, IsDistribution (flowOperator K A O j l) ∧
      IsCompact (distSupport (flowOperator K A O j l)) :=
    fun j l => ⟨(hLK j l).1, (hLK j l).2.1.isCompact_distSupport⟩
  -- the compact set that the cut-off has to keep
  obtain ⟨D₁, hD₁, h₁⟩ := exists_box_flowOperator hP.isSmoothKernel hP.isProper hA hOd i m
  obtain ⟨D₂, hD₂, h₂⟩ := exists_box_flowOperator hP.isSmoothKernel hP.isProper hA hδOd i m
  obtain ⟨D₃, hD₃, h₃⟩ := exists_box_flowOperator hq hqp hA hOd i m
  obtain ⟨D₄, hD₄, h₄⟩ := exists_box_flowOperator hP.isSmoothKernel hP.isProper hA hLKd i m
  obtain ⟨D₅, hD₅, h₅⟩ := exists_box_flowOperator hK hKp hA hLPd i m
  have h₆ := fun j l => exists_box_flowOperator hP.isSmoothKernel hP.isProper hA hOd j l
  choose D₆ hD₆ h₆ using h₆
  have h₇ := fun j l => exists_box_flowOperator hK hKp hA hOd j l
  choose D₇ hD₇ h₇ using h₇
  obtain ⟨D₈, hD₈, h₈⟩ := exists_box_seriesCross_left hK hKp hOd
    (X := fun χ => flowField P fun j l => mulFunctional (χ l) (A j l)) (X₀ := flowField P A)
    (fun j l hl v hv => exists_box_flowField hP.isSmoothKernel hP.isProper hA j hl hv) i hw
  obtain ⟨D₉, hD₉, h₉⟩ := exists_box_seriesCross_left hP.isSmoothKernel hP.isProper hOd
    (X := fun χ => flowField K fun j l => mulFunctional (χ l) (A j l)) (X₀ := flowField K A)
    (fun j l hl v hv => exists_box_flowField hK hKp hA j hl hv) i hw
  obtain ⟨D₀, hD₀, h₀⟩ := exists_box_seriesCross_left hP.isSmoothKernel hP.isProper hOd
    (X := fun χ j l => opDerivationSmooth Q (mulFunctional (χ l) (A j l)))
    (X₀ := fun j l => opDerivationSmooth Q (A j l))
    (fun j l _ v hv => by
      obtain ⟨D, hD, h⟩ := exists_box_opDerivation hQ (hA.isDistribution j l) hv
      exact ⟨D, hD, fun χ hχ => by
        rw [opDerivationSmooth_apply _ _ hv.1, opDerivationSmooth_apply _ _ hv.1, h χ hχ]⟩) i hw
  obtain ⟨D, hD, hsub⟩ : ∃ D, IsCompact D ∧
      D₁ ∪ D₂ ∪ D₃ ∪ D₄ ∪ D₅ ∪ D₈ ∪ D₉ ∪ D₀ ∪
        (⋃ j ∈ Finset.range (i + 1), ⋃ l ∈ Finset.range (m + 3), D₆ j l ∪ D₇ j l) ⊆ D :=
    ⟨_, (((((((hD₁.union hD₂).union hD₃).union hD₄).union hD₅).union hD₈).union hD₉).union
      hD₀).union ((Finset.range (i + 1)).isCompact_biUnion fun j _ =>
        (Finset.range (m + 3)).isCompact_biUnion fun l _ => (hD₆ j l).union (hD₇ j l)), subset_rfl⟩
  choose χ hχ hχc hχs hχ1 using fun l => exists_symmetric_cutoff (n := n) l hD
  have hfam : IsCutoffFamily (n := n) D χ := ⟨hχ, hχc, hχ1⟩
  simp only [Set.union_subset_iff] at hsub
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨s₁, s₂⟩, s₃⟩, s₄⟩, s₅⟩, s₈⟩, s₉⟩, s₀⟩, s⟩ := hsub
  have hin : ∀ j ≤ i, ∀ l ≤ m + 2, D₆ j l ⊆ D ∧ D₇ j l ⊆ D := fun j hj l hl => by
    have h := ((subset_biUnion_of_mem (u := fun l => D₆ j l ∪ D₇ j l)
      (Finset.mem_range.2 (show l < m + 3 by omega))).trans
      (subset_biUnion_of_mem (u := fun j => ⋃ l ∈ Finset.range (m + 3), D₆ j l ∪ D₇ j l)
        (Finset.mem_range.2 (show j < i + 1 by omega)))).trans s
    exact Set.union_subset_iff.1 h
  set A' : Series E := fun j l => mulFunctional (χ l) (A j l)
  have hA' : ∀ j, IsClassicalObservable Set.univ 0 (A' j) := fun j =>
    isClassicalObservable_of_coeff fun l => hA.mulFunctional_mem j (hχ l) (hχc l) (hχs l)
  -- the composites with the cut-off interaction
  have ePK : flowOperator P A' (flowOperator K A' O) i m =
      flowOperator P A (flowOperator K A O) i m := by
    rw [← h₄ χ (hfam.mono s₄)]
    exact flowOperator_congr_le fun j hj l hl => h₇ j l χ (hfam.mono (hin j hj l hl).2)
  have eKP : flowOperator K A' (flowOperator P A' O) i m =
      flowOperator K A (flowOperator P A O) i m := by
    rw [← h₅ χ (hfam.mono s₅)]
    exact flowOperator_congr_le fun j hj l hl => h₆ j l χ (hfam.mono (hin j hj l hl).1)
  have hzero : seriesCross P (flowField K A) O i m w =
      -seriesCross P (fun j l => opDerivationSmooth Q (A j l)) O i m w := by
    rw [seriesCross_eq_sum_left_of_testKernel hP.isSmoothKernel hP.isProper (t := {()})
      (c := fun _ => -1) (Xs := fun _ j l => opDerivationSmooth Q (A j l)) hOd
      (fun j _ l hl _ v hv => by
        rw [Finset.sum_singleton, opDerivationSmooth_apply _ _ hv.1]
        linarith [hME j l hl v hv]) hw]
    simp
  have hXK : seriesCross K (flowField P A) O i m w = ∑ x ∈ t, c x * seriesCross K (B x) O i m w :=
    seriesCross_eq_sum_left_of_testKernel hK hKp hOd hB hw
  -- the identities of the cut-off series
  have hOc : ∀ j, IsClassicalObservable Set.univ p (O j) := fun j =>
    isClassicalObservable_of_coeff (hO j)
  have k₁ := congrFun (congrFun (observableDerivation_flowOperator (b := 0) hQ hP.isSmoothKernel
    hP.apply_eq_zero hA' hOc i) m) w
  have k₂ := congrFun (congrFun (flowOperator_flowOperator_comm (a := 1) (b := 0) hK hKe
    hP.isSmoothKernel hP.apply_eq_zero hA' hOc i) m) w
  have hsplit : flowOperator P A (scaleDifferential Q K A O) i m w =
      flowOperator P A δO i m w + (-1 : ℝ) ^ p * flowOperator P A (flowOperator K A O) i m w := by
    have h := flowOperator_sum_right hP.isSmoothKernel hP.isProper hA
      (u := (Finset.univ : Finset Bool))
      (e := fun b => cond b 1 ((-1 : ℝ) ^ p)) (Os := fun b => cond b δO (flowOperator K A O))
      (i := i) (m := m) (scaleDifferential_mem hQ hK hKp hKe hA hO)
      (fun b _ => by cases b <;> assumption) fun j _ l _ v _ => by
        rw [scaleDifferential_eq hK hKp hKe hA hO]
        simp [δO]
    rw [h]
    simp
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, zpow_zero, one_mul, mul_zero]
    at k₁ k₂
  have j₁ : ∀ (R : Kernel E 2) (X : Series E),
      (∑ q ∈ antidiagonal i, observableCross R (X q.1) (O q.2)) m w = seriesCross R X O i m w :=
    fun R X => (seriesCross_eq_jets R X O i hw.1).symm
  rw [j₁ P (fun j => observableDerivation Q (A' j))] at k₁
  rw [j₁, j₁, ePK, eKP] at k₂
  rw [show observableDerivation Q (flowOperator P A' O i) m w =
      opDerivation Q (flowOperator P A' O i m) w from opDerivationSmooth_apply _ _ hw.1,
    h₁ χ (hfam.mono s₁),
    show flowOperator P A' (fun j => observableDerivation Q (O j)) i m =
      flowOperator P A δO i m from h₂ χ (hfam.mono s₂),
    show flowOperator qP A' O i m = flowOperator qP A O i m from h₃ χ (hfam.mono s₃),
    show seriesCross P (fun j => observableDerivation Q (A' j)) O i m w = _ from
      h₀ χ (hfam.mono s₀)] at k₁
  rw [h₈ χ (hfam.mono s₈), h₉ χ (hfam.mono s₉), hzero, hXK] at k₂
  rw [hsplit]
  linear_combination -k₁ - (-1 : ℝ) ^ p * k₂ +
    seriesCross P (fun j l => opDerivationSmooth Q (A j l)) O i m w * neg_one_zpow_sq p

end BVTheory
