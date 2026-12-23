/-
The second order identities of the flow operators.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Flow
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Commute
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Cutoff
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Jets
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Product

/-!
# Commutation of the mixed derivatives of the linearised flow

For two kernels `P`, `Q` and an interaction `A` the operators `{X_P A, -}_Q + L_Q L_P` and
`{X_Q A, -}_P + L_P L_Q` on observables agree, where `X` is the right hand side of the flow of
interactions and `L` that of observables along `A`.

## Main results

* `BVTheory.mixed_derivative_flowOperator`
-/

open scoped Manifold ContDiff Topology
open Set Filter Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M]
  {E : FieldBundle n M} {P Q : Kernel E 2} {d : ℤ}

variable (E d) in
/-- The product of observables of degree zero and of degree `d`, bundled. -/
def observableMulHom : observableJets E 0 →+ observableJets E d →+ observableJets E d :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
    (fun x => ⟨observableMul a.1 x.1, observableMul_mem_observableJets a.2 x.2⟩)
    fun x y => Subtype.ext (observableMul_add_right a.2 x.2 y.2))
    fun _ _ => AddMonoidHom.ext fun _ => Subtype.ext (observableMul_add_left _ _ _)

variable (d) in
/-- The contraction of observables, bundled. -/
def observableContractHom (hP : IsContractionKernel P) :
    observableJets E d →+ observableJets E d :=
  AddMonoidHom.mk' (fun x => ⟨observableContract P x.1, observableContract_mem hP x.2⟩)
    fun _ _ => Subtype.ext (observableContract_add P _ _)

variable (d) in
/-- The cross terms of observables of degree zero and of degree `d`, bundled. -/
def observableCrossHom (hP : IsContractionKernel P) :
    observableJets E 0 →+ observableJets E d →+ observableJets E d :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
    (fun x => ⟨observableCross P a.1 x.1, by simpa using observableCross_mem hP a.2 x.2⟩)
    fun x y => Subtype.ext (observableCross_add_right hP a.2 x.2 y.2))
    fun _ _ => AddMonoidHom.ext fun _ => Subtype.ext (observableCross_add_left P _ _ _)

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The linearised flow at a coefficient sees finitely many coefficients of the observable. -/
theorem flowOperator_congr_le {A O O' : Series E} {i m : ℕ}
    (h : ∀ j ≤ i, ∀ l ≤ m + 2, O j l = O' j l) :
    flowOperator P A O i m = flowOperator P A O' i m := by
  refine onSmooth_congr fun w _ => ?_
  have hs : hbarShift (fun _ => contract P) O i m = hbarShift (fun _ => contract P) O' i m := by
    rcases i with _ | i
    · rfl
    · exact congrArg (contract P) (h i (by omega) _ (by omega))
  simp only [Pi.add_apply, hs, seriesCross, jetCross, Finset.sum_apply]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun p _ => ?_)
  have hp := Finset.mem_antidiagonal.mp p.2
  rw [h q.2 (by have := Finset.mem_antidiagonal.mp hq; omega) (1 + p.1.2) (by omega)]

/-- **The commutation for series of observables with compact support.** -/
theorem seriesCross_flowField_add_flowOperator_comm (hP : IsContractionKernel P)
    (hQ : IsContractionKernel Q) {A O : Series E} (hA : ∀ j, A j ∈ observableJets E 0)
    (hO : ∀ j, O j ∈ observableJets E d) (i m : ℕ) {w : Kernel E m} (hw : IsSmoothKernel w) :
    seriesCross Q (flowField P A) O i m w + flowOperator Q A (flowOperator P A O) i m w =
      seriesCross P (flowField Q A) O i m w + flowOperator P A (flowOperator Q A O) i m w := by
  let mul := observableMulHom E d
  let mul₀ := observableMulHom E 0
  let bP := observableCrossHom d hP
  let bQ := observableCrossHom d hQ
  let bP₀ := observableCrossHom 0 hP
  let bQ₀ := observableCrossHom 0 hQ
  let dP := observableContractHom d hP
  let dQ := observableContractHom d hQ
  let dP₀ := observableContractHom 0 hP
  let dQ₀ := observableContractHom 0 hQ
  let a : ℕ → observableJets E 0 := fun j => ⟨A j, hA j⟩
  let o : ℕ → observableJets E d := fun j => ⟨O j, hO j⟩
  have h₁ : ∀ x, dP (dQ x) = dQ (dP x) := fun x =>
    Subtype.ext (observableContract_observableContract hP.isSmoothKernel hP.apply_eq_zero hQ.isSmoothKernel x.2)
  have h₁' : ∀ x, dP₀ (dQ₀ x) = dQ₀ (dP₀ x) := fun x =>
    Subtype.ext (observableContract_observableContract hP.isSmoothKernel hP.apply_eq_zero hQ.isSmoothKernel x.2)
  have hl : ∀ {R : Kernel E 2} (hR : IsContractionKernel R) (e : ℤ) (a : observableJets E 0) x,
      observableContractHom e hR (observableMulHom E e a x) =
        observableMulHom E e (observableContractHom 0 hR a) x +
          observableMulHom E e a (observableContractHom e hR x) + observableCrossHom e hR a x :=
    fun {R} hR e a x => Subtype.ext <| by
      have h := observableContract_observableMul (e := 0) hR.isSmoothKernel hR.apply_eq_zero
        (isClassicalObservable_of_mem a.2) (isClassicalObservable_of_mem x.2)
      rw [zero_mul, zpow_zero, one_smul] at h
      exact h
  have hb : ∀ {R : Kernel E 2} (hR : IsContractionKernel R) (a b : observableJets E 0)
      (x : observableJets E d), observableCrossHom d hR (observableMulHom E 0 a b) x =
        observableMulHom E d a (observableCrossHom d hR b x) +
          observableMulHom E d b (observableCrossHom d hR a x) :=
    fun {R} hR a b x => Subtype.ext <| by
      have h := observableCross_observableMul_left (K := R) hR.isSmoothKernel
        (isClassicalObservable_of_mem a.2) (isClassicalObservable_of_mem b.2)
        (isClassicalObservable_of_mem x.2)
      rw [zero_mul, zpow_zero, one_smul] at h
      exact h
  let X : ∀ {R : Kernel E 2}, IsContractionKernel R → ℕ → observableJets E 0 := fun {R} hR j =>
    shiftSeq (observableContractHom 0 hR) a j +
      (1 / 2 : ℝ) • ∑ p ∈ antidiagonal j, observableCrossHom 0 hR (a p.1) (a p.2)
  let Y : ∀ {R : Kernel E 2}, IsContractionKernel R → ℕ → observableJets E d := fun {R} hR j =>
    shiftSeq (observableContractHom d hR) o j +
      ∑ p ∈ antidiagonal j, observableCrossHom d hR (a p.1) (o p.2)
  have hXX : ∀ {R : Kernel E 2} (hR : IsContractionKernel R) j, X hR j + X hR j =
      shiftSeq (observableContractHom 0 hR) a j + shiftSeq (observableContractHom 0 hR) a j +
        ∑ p ∈ antidiagonal j, observableCrossHom 0 hR (a p.1) (a p.2) := fun hR j => by
    simp only [X]
    rw [add_add_add_comm, ← add_smul]
    norm_num
  have key := mixed_derivative_symm bP bQ bP₀ bQ₀ dP₀ dQ₀ dP dQ h₁
    (contract_bracket_symm mul bP bQ dP₀ dQ₀ dP dQ (hl hP d) (hl hQ d) h₁' h₁)
    (bracket_bracket_symm mul bP bQ mul₀ bP₀ bQ₀ dP₀ dQ₀ dP dQ (hl hP d) (hl hQ d) (hl hP 0)
      (hl hQ 0) (hb hP) (hb hQ) h₁' h₁)
    a o (X hP) (X hQ) (Y hP) (Y hQ) (hXX hP) (hXX hQ) (fun _ => rfl) (fun _ => rfl) i
  have hshift : ∀ {e : ℤ} {R : Kernel E 2} (hR : IsContractionKernel R)
      (s : ℕ → observableJets E e) (j : ℕ), ((shiftSeq (observableContractHom e hR) s j :
        observableJets E e) : Jet E) = shiftSeq (observableContract R) (fun j => (s j : Jet E)) j :=
    fun hR s j => by rcases j with _ | j <;> rfl
  have hX : ∀ {R : Kernel E 2} (hR : IsContractionKernel R) j,
      (X hR j : Jet E) = flowField R A j := fun hR j => by
    simp only [X, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum, hshift,
      flowField_eq_jets]
    rfl
  have hY : ∀ {R : Kernel E 2} (hR : IsContractionKernel R) j,
      (Y hR j : Jet E) = flowOperator R A O j := fun hR j => by
    simp only [Y, Submodule.coe_add, Submodule.coe_sum, hshift, flowOperator_eq_jets]
    rfl
  have e := congrFun (congrFun (congrArg Subtype.val key) m) w
  simp only [Submodule.coe_add, Submodule.coe_sum, add_assoc] at e
  rw [seriesCross_eq_jets _ _ _ _ hw, seriesCross_eq_jets _ _ _ _ hw, flowOperator_eq_jets,
    flowOperator_eq_jets]
  simp only [bP, bQ, dP, dQ, a, o, observableCrossHom, AddMonoidHom.mk'_apply, hshift, hX, hY] at e
  simp only [Pi.add_apply] at e ⊢
  exact e

/-- **The mixed derivatives of the linearised flow commute**: on test kernels, for an interaction
and observables with compact support, and any representations on test kernels of the two right
hand sides of the flow of interactions. -/
theorem mixed_derivative_flowOperator (hP : IsContractionKernel P) (hQ : IsContractionKernel Q)
    {A O : Series E} (hA : IsInteraction A)
    (hO : ∀ j l, O j l ∈ observableTerms E l Set.univ d) {ι κ : Type*} {t : Finset ι}
    {u : Finset κ} {c : ι → ℝ} {c' : κ → ℝ} {B : ι → Series E} {B' : κ → Series E} {i m : ℕ}
    (hB : ∀ j ≤ i, ∀ l, 0 < l → l ≤ m + 1 → ∀ v, IsTestKernel v →
      flowField P A j l v = ∑ a ∈ t, c a * B a j l v)
    (hB' : ∀ j ≤ i, ∀ l, 0 < l → l ≤ m + 1 → ∀ v, IsTestKernel v →
      flowField Q A j l v = ∑ a ∈ u, c' a * B' a j l v)
    {w : Kernel E m} (hw : IsTestKernel w) :
    (∑ a ∈ t, c a * seriesCross Q (B a) O i m w) +
        flowOperator Q A (flowOperator P A O) i m w =
      (∑ a ∈ u, c' a * seriesCross P (B' a) O i m w) +
        flowOperator P A (flowOperator Q A O) i m w := by
  classical
  have hOd : ∀ j l, IsDistribution (O j l) ∧ IsCompact (distSupport (O j l)) :=
    fun j l => ⟨(hO j l).1, (hO j l).2.1.isCompact_distSupport⟩
  have hηd : ∀ {R : Kernel E 2}, IsContractionKernel R → ∀ j l,
      IsDistribution (flowOperator R A O j l) ∧ IsCompact (distSupport (flowOperator R A O j l)) :=
    fun hR j l => ⟨(flowOperator_mem hR hA hO j l).1,
      (flowOperator_mem hR hA hO j l).2.1.isCompact_distSupport⟩
  -- the values that the cut-off has to keep
  have side : ∀ {R S : Kernel E 2} (hR : IsContractionKernel R) (hS : IsContractionKernel S),
      ∃ D : Set M, IsCompact D ∧ ∀ χ, IsCutoffFamily (n := n) D χ →
        seriesCross S (flowField R fun j l => mulFunctional (χ l) (A j l)) O i m w =
            seriesCross S (flowField R A) O i m w ∧
          flowOperator S (fun j l => mulFunctional (χ l) (A j l))
              (flowOperator R (fun j l => mulFunctional (χ l) (A j l)) O) i m =
            flowOperator S A (flowOperator R A O) i m := by
    intro R S hR hS
    obtain ⟨D₁, hD₁, h₁⟩ := exists_box_flowOperator hS.isSmoothKernel hS.isProper hA (hηd hR) i m
    have h₂ := fun (j : ℕ) (l : ℕ) => exists_box_flowOperator hR.isSmoothKernel hR.isProper hA hOd j l
    choose D₂ hD₂ h₂ using h₂
    have h₃ : ∀ (q : ℕ × ℕ) (p : antidiagonal m) (π : crossShuffles p.1.1 p.1.2),
        ∃ D : Set M, IsCompact D ∧ ∀ χ, IsCutoffFamily (n := n) D χ →
          ∀ v, v = (fun x α => O q.2 (1 + p.1.2) (tensorSlice x α (crossArray S π.1
              (castKernel (Finset.mem_antidiagonal.mp p.2).symm w)))) →
            flowField R (fun j l => mulFunctional (χ l) (A j l)) q.1 (1 + p.1.1) v =
              flowField R A q.1 (1 + p.1.1) v := by
      intro q p π
      have hv := isTestKernel_apply_crossArray hS.isSmoothKernel hS.isProper (hOd q.2 (1 + p.1.2)).1 (hOd q.2 (1 + p.1.2)).2
        π.2 (hw.castKernel (Finset.mem_antidiagonal.mp p.2).symm)
      obtain ⟨D, hD, h⟩ := exists_box_flowField hR.isSmoothKernel hR.isProper hA q.1 (by omega) hv
      exact ⟨D, hD, fun χ hχ v hv' => hv' ▸ h χ hχ⟩
    choose D₃ hD₃ h₃ using h₃
    refine ⟨D₁ ∪ (⋃ j ∈ Finset.range (i + 1), ⋃ l ∈ Finset.range (m + 3), D₂ j l) ∪
      ⋃ q ∈ antidiagonal i, ⋃ p, ⋃ π, D₃ q p π,
      (hD₁.union ((Finset.range (i + 1)).isCompact_biUnion fun j _ =>
        (Finset.range (m + 3)).isCompact_biUnion fun l _ => hD₂ j l)).union
        ((antidiagonal i).isCompact_biUnion fun q _ =>
          isCompact_iUnion fun p => isCompact_iUnion (hD₃ q p)), fun χ hχ => ⟨?_, ?_⟩⟩
    · simp only [seriesCross, jetCross, Finset.sum_apply, castFunctional, crossContract_apply]
      refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun p _ =>
        congrArg (_ * ·) (Finset.sum_congr rfl fun π hπ => ?_)
      refine h₃ q p ⟨π, hπ⟩ χ (hχ.mono ?_) _ rfl
      exact (((subset_iUnion (fun π => D₃ q p π) ⟨π, hπ⟩).trans
        (subset_iUnion (fun p => ⋃ π, D₃ q p π) p)).trans
        (subset_biUnion_of_mem (u := fun q => ⋃ p, ⋃ π, D₃ q p π) hq)).trans subset_union_right
    · rw [← h₁ χ (hχ.mono (subset_union_left.trans subset_union_left))]
      refine flowOperator_congr_le fun j hj l hl => h₂ j l χ (hχ.mono ?_)
      exact ((subset_biUnion_of_mem (u := fun l => D₂ j l)
        (Finset.mem_range.2 (show l < m + 3 by omega))).trans
        (subset_biUnion_of_mem (u := fun j => ⋃ l ∈ Finset.range (m + 3), D₂ j l)
          (Finset.mem_range.2 (show j < i + 1 by omega)))).trans
        (subset_union_right.trans subset_union_left)
  obtain ⟨D, hD, h⟩ := side hP hQ
  obtain ⟨D', hD', h'⟩ := side hQ hP
  choose χ hχ hχc hχs hχ1 using fun l => exists_symmetric_cutoff (n := n) l (hD.union hD')
  have hfam : IsCutoffFamily (n := n) (D ∪ D') χ := ⟨hχ, hχc, hχ1⟩
  have hA' : ∀ j, (fun l => mulFunctional (χ l) (A j l)) ∈ observableJets E 0 := fun j =>
    mem_observableJets.2 fun l => hA.mulFunctional_mem j (hχ l) (hχc l) (hχs l)
  have key := seriesCross_flowField_add_flowOperator_comm hP hQ hA'
    (fun j => mem_observableJets.2 (hO j)) i m hw.1
  rw [(h χ (hfam.mono subset_union_left)).1, (h χ (hfam.mono subset_union_left)).2,
    (h' χ (hfam.mono subset_union_right)).1, (h' χ (hfam.mono subset_union_right)).2,
    seriesCross_eq_sum_left_of_testKernel hQ.isSmoothKernel
      hQ.isProper hOd hB hw,
    seriesCross_eq_sum_left_of_testKernel hP.isSmoothKernel
      hP.isProper hOd hB' hw] at key
  exact key

end BVTheory
