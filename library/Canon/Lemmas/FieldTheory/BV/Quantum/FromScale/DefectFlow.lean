/-
The defect of the master equation along the flow of interactions with compact supports.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.ExistsInteraction
import Canon.Lemmas.FieldTheory.BV.Quantum.FromScale.Defect
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Flow

/-!
# The defect of the master equation flows

Along the flow of interactions with compact supports by a kernel `P` the defect of the master
equation at the time `t` for the kernel `K - t Q P` solves the equation of the linearised flow.

## Main results

* `BVTheory.hasDerivAt_flowField`: the right hand side of another flow along a flow.
* `BVTheory.hasDerivAt_masterDefect`: the defect along the flow.
-/

open scoped Manifold ContDiff
open Set Finset Polynomial

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {P K R : Kernel E 2} {Q : FieldOp E} {A O O' : Series E}

/-- The linearised flow sees only finitely many coefficients, all of positive degree. -/
theorem flowOperator_congr_pos {i m : ℕ} (h : ∀ j ≤ i, ∀ l, 0 < l → l ≤ m + 2 → O j l = O' j l) :
    flowOperator P A O i m = flowOperator P A O' i m := by
  refine onSmooth_congr fun w _ => ?_
  have hs : hbarShift (fun _ => contract P) O i m = hbarShift (fun _ => contract P) O' i m := by
    rcases i with _ | i
    · rfl
    · exact congrArg (contract P) (h i (by omega) _ (by omega) (by omega))
  simp only [Pi.add_apply, hs, seriesCross, jetCross, Finset.sum_apply]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun p _ => ?_)
  have hp := Finset.mem_antidiagonal.mp p.2
  rw [h q.2 (by have := Finset.mem_antidiagonal.mp hq; omega) (1 + p.1.2) (by omega) (by omega)]

/-- The cross terms with the zero series vanish. -/
theorem seriesCross_zero_series_left (R : Kernel E 2) (O : Series E) (i m : ℕ) (w : Kernel E m) :
    seriesCross R 0 O i m w = 0 := by
  rw [seriesCross_apply]
  exact Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ => by
    rw [Pi.zero_apply, Pi.zero_apply, crossContract_zero_left, Pi.zero_apply]

/-- The linearised flow along an interaction is that along zero with the cross terms. -/
theorem flowOperator_eq_add_seriesCross (R : Kernel E 2) (A O : Series E) (i : ℕ) {m : ℕ}
    {w : Kernel E m} (hw : IsSmoothKernel w) :
    flowOperator R A O i m w = flowOperator R 0 O i m w + seriesCross R A O i m w := by
  simp only [flowOperator, onSmooth_apply _ hw, Pi.add_apply, seriesCross_zero_series_left,
    add_zero]

/-- The right hand side of the flow is the mean of the linearised flows along the interaction and
along zero. -/
theorem flowField_eq_flowOperator (R : Kernel E 2) (A : Series E) (i m : ℕ) :
    flowField R A i m = (1 / 2 : ℝ) • (flowOperator R A A i m + flowOperator R 0 A i m) := by
  funext w
  by_cases hw : IsSmoothKernel w
  · simp only [flowField, flowOperator, onSmooth_apply _ hw, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, seriesCross_zero_series_left]
    ring
  · simp [flowField, flowOperator, onSmooth_of_not _ hw]

/-- The value of the defect at a smooth array. -/
theorem masterDefect_apply (Q : FieldOp E) (K : Kernel E 2) (A : Series E) (i m : ℕ)
    {w : Kernel E m} (hw : IsSmoothKernel w) :
    masterDefect Q K A i m w = opDerivation Q (A i m) w + flowField K A i m w := by
  show observableDerivation Q (A i) m w + _ = _
  rw [observableDerivation, opDerivationSmooth_apply _ _ hw]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

variable (E) in
/-- The zero series is an interaction. -/
theorem isInteraction_zero_series : IsInteraction (0 : Series E) :=
  isInteraction_of_mem (fun _ _ => Submodule.zero_mem _) fun _ _ _ => rfl

section Flow

variable (hP : IsContractionKernel P) {γ : ℝ → Series E} (hγ : ∀ t, IsInteraction (γ t))
  (hγc : ∀ t i m, γ t i m ∈ observableTerms E m univ 0)
  (hdγ : ∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
    HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
      (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t)
include hP hγ hγc hdγ

/-- **The right hand side of the flow with one kernel along the flow with another**, for
interactions with compact supports. -/
theorem hasDerivAt_flowField (hR : IsSmoothKernel R)
    (hRp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport R ∩ {x | x j ∈ C}))
    (i : ℕ) {m : ℕ} {w : Kernel E m} (hw : IsTestKernel w) (t : ℝ) :
    HasDerivAt (fun s => flowField R (γ s) i m w)
      (flowOperator R (γ t) (flowField P (γ t)) i m w) t := by
  have hγJ : ∀ t j, IsClassicalObservable univ 0 (γ t j) := fun t j =>
    isClassicalObservable_of_coeff (hγc t j)
  set F : Series E := flowField P (γ t) with hF
  have hFJ : ∀ j, IsClassicalObservable univ 0 (F j) :=
    isClassicalObservable_flowField hP.isSmoothKernel hP.apply_eq_zero (hγJ t)
  -- the weights of interpolation
  choose Ng hNg using exists_natDegree_interactionPath (E := E)
  set N := (weightIndices (2 * i + m + 2)).sup Ng
  have hN : ∀ j l, 2 * j + l ≤ 2 * i + m + 2 → Ng (j, l) ≤ N := fun j l h =>
    Finset.le_sup (f := Ng) (mem_weightIndices (b := (j, l)) h)
  let L : ℕ → ℝ[X] := Lagrange.basis (range (N + 1)) fun r : ℕ => (r : ℝ)
  let L' : ℕ → ℝ := fun a => (derivative (L a)).eval t
  have hL : ∀ a, HasDerivAt (fun s => (L a).eval s) (L' a) t := fun a => (L a).hasDerivAt t
  have hγrep : ∀ (s : ℝ) j l, 2 * j + l ≤ 2 * i + m + 2 → ∀ v : Kernel E l, IsTestKernel v →
      γ s j l v = ∑ a ∈ range (N + 1), (L a).eval s * γ a j l v := fun s j l h v hv => by
    obtain ⟨R, hR, hRe⟩ := hNg (j, l) P γ hP hγ hdγ v hv
    simp only [show ∀ s, γ s j l v = R.eval s from hRe]
    exact eval_eq_sum_basis (hR.trans (hN j l h)) s
  let γb : ℝ → Series E := fun s j l => ∑ a ∈ range (N + 1), (L a).eval s • γ a j l
  have hγb : ∀ (s : ℝ) j l, 2 * j + l ≤ 2 * i + m + 2 → γb s j l = γ s j l := fun s j l h => by
    have hc : γb s j l ∈ observableTerms E l univ 0 :=
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hγc a j l)
    refine hc.1.ext_testKernel (hγc s j l).1 hc.2.1.isCompact_distSupport
      (hγc s j l).2.1.isCompact_distSupport fun v hv => ?_
    rw [hγrep s j l h v hv]
    simp only [γb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let γb' : Series E := fun j l => ∑ a ∈ range (N + 1), L' a • γ a j l
  have hγb' : ∀ j l, 0 < l → 2 * j + l ≤ 2 * i + m + 2 → γb' j l = F j l := fun j l hl h => by
    have hc : γb' j l ∈ observableTerms E l univ 0 :=
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hγc a j l)
    have hFc := (hFJ j).coeff l
    refine hc.1.ext_testKernel hFc.1 hc.2.1.isCompact_distSupport
      hFc.2.1.isCompact_distSupport fun v hv => ?_
    have h1 : HasDerivAt (fun s => γ s j l v) (F j l v) t := by
      simpa only [hF, flowField, onSmooth_apply _ hv.1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        using hdγ j l hl v hv t
    have h2 : HasDerivAt (fun s => γ s j l v) (γb' j l v) t := by
      rw [show (fun s => γ s j l v) = fun s => ∑ a ∈ range (N + 1), (L a).eval s * γ a j l v from
        funext fun s => hγrep s j l h v hv]
      simp only [γb', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact HasDerivAt.fun_sum fun a _ => (hL a).mul_const _
    exact h2.unique h1
  have h₁ := hasDerivAt_flowOperator hR hRp (t := range (N + 1)) (u := range (N + 1))
    (c := fun a s => (L a).eval s) (e := fun a s => (L a).eval s)
    (As := fun a : ℕ => γ a) (Os := fun a : ℕ => γ a) (η := γb) (η' := γb') (i := i) (m := m)
    (s₀ := t) hγ (fun a _ => hγ a) (fun a _ => hγc a)
    (fun s q hq r hr v hv => hγrep s q (1 + r) (by omega) v hv) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (fun a _ => hL a) (fun a _ => hL a) hw.1
  have h₂ := hasDerivAt_flowOperator hR hRp (t := (∅ : Finset ℕ)) (u := range (N + 1))
    (c := fun a s => (L a).eval s) (e := fun a s => (L a).eval s) (γ := fun _ => 0)
    (As := fun a : ℕ => γ a) (Os := fun a : ℕ => γ a) (η := γb) (η' := γb') (i := i) (m := m)
    (s₀ := t) (fun _ => isInteraction_zero_series E) (fun a _ => hγ a) (fun a _ => hγc a)
    (fun s q hq r hr v hv => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (fun a _ => hL a) (fun a _ => hL a) hw.1
  have e₁ : ∀ A s, flowOperator R A (γb s) i m = flowOperator R A (γ s) i m := fun A s =>
    flowOperator_congr_le fun j hj l hl => hγb s j l (by omega)
  have e₂ : ∀ A, flowOperator R A γb' i m = flowOperator R A F i m := fun A =>
    flowOperator_congr_pos fun j hj l hl hlm => hγb' j l hl (by omega)
  have e₃ : ∀ a : ℕ, seriesCross R (γ a) (γb t) i m = seriesCross R (γ a) (γ t) i m := fun a =>
    seriesCross_congr (hγ a) fun j l h => hγb t j l (by omega)
  have e₄ : ∑ a ∈ range (N + 1), L' a * seriesCross R (γ a) (γ t) i m w =
      seriesCross R (γ t) F i m w := by
    rw [← seriesCross_eq_sum_left_of_testKernel hR hRp (t := range (N + 1)) (c := L')
        (Xs := fun a : ℕ => γ a) (X := F) (fun j l => ⟨(hγc t j l).1,
          (hγc t j l).2.1.isCompact_distSupport⟩) (fun j hj l hl hlm v _ => by
        rw [← hγb' j l hl (by omega)]
        simp only [γb', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]) hw,
      seriesCross_eq_jets _ _ _ _ hw.1, seriesCross_eq_jets _ _ _ _ hw.1,
      ← Finset.Nat.sum_antidiagonal_swap]
    exact congrFun (congrFun (Finset.sum_congr rfl fun q _ =>
      observableCross_comm_of_zero hR (hFJ _) (hγJ t _)) m) w
  simp only [e₁, e₂, e₃, e₄, Finset.sum_empty, zero_add] at h₁ h₂
  simp only [flowField_eq_flowOperator R, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  refine ((h₁.add h₂).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [flowOperator_eq_add_seriesCross R (γ t) F i hw.1]
  ring

/-- **The defect of the master equation flows**: along a flow by `P` of interactions with compact
supports the defect at the time `t` for the kernel `K - t Q P` solves the equation of the linearised
flow. -/
theorem hasDerivAt_masterDefect (hQ : IsFieldOperator 1 Q) (hK : IsSmoothKernel K)
    (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
    (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0) (i : ℕ) {m : ℕ} (hm : 0 < m) {w : Kernel E m}
    (hw : IsTestKernel w) (t : ℝ) :
    HasDerivAt (fun s : ℝ => masterDefect Q (K - s • ∑ b, applyAt 1 Q b P) (γ s) i m w)
      (flowOperator P (γ t) (masterDefect Q (K - t • ∑ b, applyAt 1 Q b P) (γ t)) i m w) t := by
  obtain ⟨hq, hqp, hqe⟩ := hP.sum_applyAt hQ
  have hγJ : ∀ j, IsClassicalObservable univ 0 (γ t j) := fun j =>
    isClassicalObservable_of_coeff (hγc t j)
  have hKs : IsSmoothKernel (K - t • ∑ b, applyAt 1 Q b P) := by
    rw [sub_eq_add_neg, ← neg_smul]
    exact hK.add (hq.const_smul _)
  rw [flowOperator_masterDefect hQ hP.isSmoothKernel hP.apply_eq_zero hKs (fun x α h => by
    rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hKe x α h, hqe x α h, smul_zero,
      sub_zero]) hγJ]
  set qP : Kernel E 2 := ∑ b, applyAt 1 Q b P
  have hsub : ∀ s : ℝ, masterDefect Q (K - s • qP) (γ s) i m w =
      opDerivation Q (γ s i m) w + (flowField K (γ s) i m w - s * flowField qP (γ s) i m w) :=
    fun s => by
      rw [masterDefect_apply _ _ _ _ _ hw.1]
      simp only [flowField_eq_flowOperator,
        flowOperator_sub_smul_kernel hK hKp hq hqp (hγ s) (hγc s),
        flowOperator_sub_smul_kernel hK hKp hq hqp (isInteraction_zero_series E) (hγc s),
        Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      ring
  have hF : ∀ j l, flowField P (γ t) j l ∈ observableTerms E l univ 0 := fun j =>
    (isClassicalObservable_flowField hP.isSmoothKernel hP.apply_eq_zero hγJ j).coeff
  simp only [hsub]
  refine ((hasDerivAt_opDerivation hQ (F := fun s => γ s i m) (F' := flowField P (γ t) i m)
    (fun v hv => by
      simpa only [flowField, onSmooth_apply _ hv.1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        using hdγ i m hm v hv t) hw).add
    ((hasDerivAt_flowField hP hγ hγc hdγ hK hKp i hw t).sub
      ((hasDerivAt_id t).mul (hasDerivAt_flowField hP hγ hγc hdγ hq hqp i hw t)))).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, flowOperator_sub_smul_kernel hK hKp hq hqp (hγ t) hF,
    Pi.smul_apply, smul_eq_mul, observableDerivation, opDerivationSmooth_apply _ _ hw.1, id]
  ring

end Flow

end BVTheory
