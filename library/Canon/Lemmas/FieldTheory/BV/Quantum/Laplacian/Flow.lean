/-
The differential at moving scales along the linearised flow.
-/
import Canon.Lemmas.FieldTheory.BV.LocalOrder.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Exists
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.InteractionLine
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Square
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Commute
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.ContractionKernel

/-!
# The differential commutes with the linearised flow

Let interactions flow by a kernel `P` and solve at the time `t` the master equation for the kernel
`K - t Q P`.  If observables flow by `P` along them, so do their differentials at the moving
scales.  For a quantisation this says that the differential at one scale flows to the differential
at the other.

## Main results

* `BVTheory.flowField_apply_parity`: the degree of the right hand side of the flow.
* `BVTheory.hasDerivAt_scaleDifferential`: the differentials at moving scales flow.
* `BVTheory.QuantisationOf.opDerivation_add_flowField`: the master equation through the flow field.
* `BVTheory.QuantisationOf.isObservableFlow_scaleDifferential`: the differentials of a quantisation.
-/

open scoped Manifold ContDiff
open Set Finset Polynomial

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M]

section Abstract

variable {E : FieldBundle n M} {e p : ℤ} {P K : Kernel E 2} {Q : FieldOp E} {A O : Series E}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Parity keeps test kernels. -/
theorem IsTestKernel.parity {k : ℕ} {w : Kernel E k} (hw : IsTestKernel w) :
    IsTestKernel (BVTheory.parity w) :=
  ⟨hw.1.parity, hw.2.mono fun x hx h => hx (funext fun α => by
    simp [BVTheory.parity, congrFun h α])⟩

/-- The right hand side of the flow of an interaction by a kernel of degree `e` has degree `e`. -/
theorem flowField_apply_parity (hK : IsSmoothKernel K)
    (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
    (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0) (hA : IsInteraction A) (i : ℕ) {m : ℕ}
    (hm : 0 < m) {w : Kernel E m} (hw : IsTestKernel w) :
    flowField K A i m (parity w) = (-1 : ℝ) ^ e * flowField K A i m w := by
  obtain ⟨D, hD, h⟩ := exists_box_flowField hK hKp hA i hm hw
  obtain ⟨D', hD', h'⟩ := exists_box_flowField hK hKp hA i hm hw.parity
  choose χ hχ hχc hχs hχ1 using fun l => exists_symmetric_cutoff (n := n) l (hD.union hD')
  have hfam : IsCutoffFamily (n := n) (D ∪ D') χ := ⟨hχ, hχc, hχ1⟩
  have hA' : ∀ j, IsClassicalObservable (univ : Set M) 0
      (fun l => mulFunctional (χ l) (A j l)) := fun j =>
    isClassicalObservable_of_coeff fun l => hA.mulFunctional_mem j (hχ l) (hχc l) (hχs l)
  have hmem : flowField K (fun j l => mulFunctional (χ l) (A j l)) i m ∈
      observableTerms E m univ e := by
    rw [flowField_eq_jets]
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
    · rcases i with _ | j
      · exact Submodule.zero_mem _
      · simpa [shiftSeq] using ((hA' j).observableContract hK hKe).coeff m
    · rw [Finset.sum_apply]
      exact Submodule.sum_mem _ fun q _ => by
        simpa using ((hA' q.1).observableCross hK hKe (hA' q.2)).coeff m
  rw [← h χ (hfam.mono subset_union_left), ← h' χ (hfam.mono subset_union_right)]
  exact hmem.2.2.2.apply_parity hmem.1 hmem.2.1.isCompact_distSupport hw.1

/-- **The right hand side of the flow with a kernel of degree one** is made of the Laplacian and the
bracket of the kernel. -/
theorem flowField_eq_bvLaplacian_add (hK : IsSmoothKernel K)
    (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
    (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0) (hA : IsInteraction A) (i : ℕ) {m : ℕ}
    (hm : 0 < m) {w : Kernel E m} (hw : IsTestKernel w) :
    flowField K A i m w = hbarShift (fun _ => bvLaplacian K) A i m w +
      (1 / 2 : ℝ) * regularisedBracket K A A i m w := by
  have e := flowField_apply_parity hK hKp hKe hA i hm hw
  have hb : hbarShift (fun _ => bvLaplacian K) A i m w =
      -hbarShift (fun _ => contract K) A i m (parity w) := by
    rcases i with _ | i <;> simp [hbarShift, bvLaplacian]
  rw [zpow_one, neg_one_mul, flowField, onSmooth_apply _ hw.parity.1, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at e
  rw [hb, regularisedBracket, flowField]
  linarith

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- A multiple of a proper kernel is proper. -/
theorem isProper_smul [T2Space M]
    (hP : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    (c : ℝ) (j : Fin 2) (C : Set M) (hC : IsCompact C) :
    IsCompact (tsupport (c • P) ∩ {x | x j ∈ C}) :=
  (hP j C hC).of_isClosed_subset
    ((isClosed_tsupport _).inter (hC.isClosed.preimage (continuous_apply j)))
    (inter_subset_inter_left _ (tsupport_smul_subset_right (fun _ => c) P))

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Subtracting a multiple of a proper kernel keeps kernels proper. -/
theorem isProper_sub_smul [T2Space M]
    (hK : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
    (hP : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    (c : ℝ) (j : Fin 2) (C : Set M) (hC : IsCompact C) :
    IsCompact (tsupport (K - c • P) ∩ {x | x j ∈ C}) := by
  refine ((hK j C hC).union (isProper_smul hP c j C hC)).of_isClosed_subset
    ((isClosed_tsupport _).inter (hC.isClosed.preimage (continuous_apply j))) fun x hx => ?_
  rcases (tsupport_sub K (c • P) hx.1) with h | h
  · exact Or.inl ⟨h, hx.2⟩
  · exact Or.inr ⟨h, hx.2⟩

/-- The operator of the linearised flow at `K - c P`. -/
theorem flowOperator_sub_smul_kernel (hK : IsSmoothKernel K)
    (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
    (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    (hA : IsInteraction A) (hO : ∀ j l, O j l ∈ observableTerms E l univ p) (c : ℝ) (i m : ℕ) :
    flowOperator (K - c • P) A O i m = flowOperator K A O i m - c • flowOperator P A O i m := by
  rw [sub_eq_add_neg, ← neg_smul,
    flowOperator_add_kernel hK hKp (hP.const_smul _) (isProper_smul hPp _) hA hO,
    flowOperator_smul_kernel _ _ hA fun j l => (hO j l).1, neg_smul, ← sub_eq_add_neg]

/-- The derivation commutes with derivatives of paths of functionals on test kernels. -/
theorem hasDerivAt_opDerivation (hQ : IsFieldOperator 1 Q) {k : ℕ} {F : ℝ → Functional E k}
    {F' : Functional E k} {t : ℝ}
    (h : ∀ v, IsTestKernel v → HasDerivAt (fun t => F t v) (F' v) t)
    {w : Kernel E k} (hw : IsTestKernel w) :
    HasDerivAt (fun t => opDerivation Q (F t) w) (opDerivation Q F' w) t :=
  HasDerivAt.fun_sum fun b _ => h _ (hQ.isTestKernel_applyAt 1 b hw.parity)

/-- **The differentials at moving scales flow**: along a flow of interactions by `P` that solve
at the time `t` the master equation for `K - t Q P`, the differentials of flowing observables
solve the linearised flow equation. -/
theorem hasDerivAt_scaleDifferential (hQ : IsFieldOperator 1 Q) (hP : IsContractionKernel P)
    (hK : IsSmoothKernel K)
    (hKp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport K ∩ {x | x j ∈ C}))
    (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0) {γ η : ℝ → Series E}
    (hγ : ∀ t, IsInteraction (γ t))
    (hdγ : ∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t)
    (hη : ∀ t j l, η t j l ∈ observableTerms E l univ p)
    (hdη : ∀ i m, ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => η t i m w)
        (hbarShift (fun _ => contract P) (η t) i m w + seriesCross P (γ t) (η t) i m w) t)
    (hME : ∀ (t : ℝ) j l, 0 < l → ∀ v : Kernel E l, IsTestKernel v →
      opDerivation Q (γ t j l) v + flowField (K - t • ∑ b, applyAt 1 Q b P) (γ t) j l v = 0)
    (i m : ℕ) {w : Kernel E m} (hw : IsTestKernel w) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => scaleDifferential Q (K - s • ∑ b, applyAt 1 Q b P) (γ s) (η s) i m w)
      (hbarShift (fun _ => contract P)
          (scaleDifferential Q (K - t • ∑ b, applyAt 1 Q b P) (γ t) (η t)) i m w +
        seriesCross P (γ t)
          (scaleDifferential Q (K - t • ∑ b, applyAt 1 Q b P) (γ t) (η t)) i m w) t := by
  obtain ⟨hq, hqp, hqe⟩ := hP.sum_applyAt hQ
  set qP : Kernel E 2 := ∑ b, applyAt 1 Q b P
  have hKs : ∀ s : ℝ, IsSmoothKernel (K - s • qP) ∧
      (∀ x α, E.wordDegree α ≠ 1 → (K - s • qP) x α = 0) := fun s =>
    ⟨by rw [sub_eq_add_neg, ← neg_smul]; exact hK.add (hq.const_smul _),
      fun x α h => by simp [hKe x α h, hqe x α h]⟩
  -- the weights of interpolation
  choose Ng hNg using exists_natDegree_interactionPath (E := E)
  choose No hNo using exists_natDegree_observablePath (E := E)
  set W := 2 * i + m + 2 with hW
  set N := (weightIndices W).sup fun b => max (Ng b) (No b)
  have hN : ∀ j l, 2 * j + l ≤ W → max (Ng (j, l)) (No (j, l)) ≤ N := fun j l h =>
    Finset.le_sup (f := fun b => max (Ng b) (No b)) (mem_weightIndices (b := (j, l)) h)
  let L : ℕ → ℝ[X] := Lagrange.basis (range (N + 1)) fun r : ℕ => (r : ℝ)
  let L' : ℕ → ℝ := fun a => (derivative (L a)).eval t
  have hL : ∀ a, HasDerivAt (fun s => (L a).eval s) (L' a) t := fun a => (L a).hasDerivAt t
  have hγrep : ∀ (s : ℝ) j l, 2 * j + l ≤ W → ∀ v : Kernel E l, IsTestKernel v →
      γ s j l v = ∑ a ∈ range (N + 1), (L a).eval s * γ a j l v := fun s j l h v hv => by
    obtain ⟨R, hR, hRe⟩ := hNg (j, l) P γ hP hγ hdγ v hv
    simp only [show ∀ s, γ s j l v = R.eval s from hRe]
    exact eval_eq_sum_basis (hR.trans ((le_max_left _ _).trans (hN j l h))) s
  let ηb : ℝ → Series E := fun s j l => ∑ a ∈ range (N + 1), (L a).eval s • η a j l
  have hηrep : ∀ (s : ℝ) j l, 2 * j + l ≤ W → ηb s j l = η s j l := fun s j l h => by
    have hc : ηb s j l ∈ observableTerms E l univ p :=
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hη a j l)
    refine hc.1.ext_testKernel (hη s j l).1 hc.2.1.isCompact_distSupport
      (hη s j l).2.1.isCompact_distSupport fun v hv => ?_
    obtain ⟨R, hR, hRe⟩ := hNo (j, l) P γ η hP hγ hdγ
      (fun t j l => ⟨(hη t j l).1, (hη t j l).2.1⟩) hdη v hv
    simp only [ηb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      show ∀ s, η s j l v = R.eval s from hRe]
    exact (eval_eq_sum_basis (hR.trans ((le_max_right _ _).trans (hN j l h))) s).symm
  -- the two derivatives in the time
  set η' : Series E := flowOperator P (γ t) (η t)
  have hη' : ∀ j l, η' j l ∈ observableTerms E l univ p := flowOperator_mem hP (hγ t) (hη t)
  let ηb' : Series E := fun j l => ∑ a ∈ range (N + 1), L' a • η a j l
  have hηb' : ∀ j l, 2 * j + l ≤ W → ηb' j l = η' j l := fun j l h => by
    have hc : ηb' j l ∈ observableTerms E l univ p :=
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hη a j l)
    refine hc.1.ext_testKernel (hη' j l).1 hc.2.1.isCompact_distSupport
      (hη' j l).2.1.isCompact_distSupport fun v hv => ?_
    have h1 : HasDerivAt (fun s => η s j l v) (η' j l v) t := by
      simpa only [η', flowOperator, onSmooth_apply _ hv.1, Pi.add_apply] using hdη j l v hv t
    have h2 : HasDerivAt (fun s => η s j l v) (ηb' j l v) t := by
      rw [show (fun s => η s j l v) = fun s => ηb s j l v from
        funext fun s => by rw [hηrep s j l h]]
      simp only [ηb, ηb', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact HasDerivAt.fun_sum fun a _ => (hL a).mul_const _
    exact h2.unique h1
  have hB : ∀ j ≤ i, ∀ l, 0 < l → l ≤ m + 1 → ∀ v : Kernel E l, IsTestKernel v →
      flowField P (γ t) j l v = ∑ a ∈ range (N + 1), L' a * γ a j l v := by
    intro j hj l hl hlm v hv
    have h1 : HasDerivAt (fun s => γ s j l v) (flowField P (γ t) j l v) t := by
      simpa only [flowField, onSmooth_apply _ hv.1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        using hdγ j l hl v hv t
    refine h1.unique ?_
    rw [show (fun s => γ s j l v) = fun s => ∑ a ∈ range (N + 1), (L a).eval s * γ a j l v from
      funext fun s => hγrep s j l (by omega) v hv]
    exact HasDerivAt.fun_sum fun a _ => (hL a).mul_const _
  have hd : ∀ {R : Kernel E 2}, IsSmoothKernel R →
      (∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport R ∩ {x | x j ∈ C})) →
      HasDerivAt (fun s => flowOperator R (γ s) (η s) i m w)
        ((∑ a ∈ range (N + 1), L' a * seriesCross R (γ a) (η t) i m w) +
          flowOperator R (γ t) η' i m w) t := by
    intro R hR hRp
    have h := hasDerivAt_flowOperator hR hRp (t := range (N + 1)) (u := range (N + 1))
      (c := fun a s => (L a).eval s) (e := fun a s => (L a).eval s)
      (As := fun a : ℕ => γ a) (Os := fun a : ℕ => η a) (η := ηb) (η' := ηb') (i := i) (m := m)
      (s₀ := t) hγ (fun a _ => hγ a) (fun a _ => hη a)
      (fun s q hq r hr v hv => hγrep s q (1 + r) (by omega) v hv) (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun a _ => hL a) (fun a _ => hL a) hw.1
    have e₁ : ∀ s, flowOperator R (γ s) (ηb s) i m = flowOperator R (γ s) (η s) i m := fun s =>
      flowOperator_congr_le fun j hj l hl => hηrep s j l (by omega)
    have e₂ : ∀ a : ℕ, seriesCross R (γ a) (ηb t) i m = seriesCross R (γ a) (η t) i m := fun a =>
      seriesCross_congr (hγ a) fun j l h => hηrep t j l (by omega)
    have e₃ : flowOperator R (γ t) ηb' i m = flowOperator R (γ t) η' i m :=
      flowOperator_congr_le fun j hj l hl => hηb' j l (by omega)
    simpa only [e₁, e₂, e₃] using h
  have hζ : ∀ s : ℝ, scaleDifferential Q (K - s • qP) (γ s) (η s) i m w =
      opDerivation Q (η s i m) w + (-1 : ℝ) ^ p *
        (flowOperator K (γ s) (η s) i m w - s * flowOperator qP (γ s) (η s) i m w) := fun s => by
    rw [scaleDifferential_eq (hKs s).1 (isProper_sub_smul hKp hqp s) (hKs s).2 (hγ s) (hη s),
      flowOperator_sub_smul_kernel hK hKp hq hqp (hγ s) (hη s), Pi.add_apply, Pi.smul_apply,
      opDerivationSmooth_apply _ _ hw.1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hmain := ((hasDerivAt_opDerivation hQ (F := fun s => η s i m) (F' := η' i m)
    (fun v hv => by
      simpa only [η', flowOperator, onSmooth_apply _ hv.1, Pi.add_apply] using hdη i m v hv t)
    hw).add ((((hd hK hKp).sub ((hasDerivAt_id t).mul (hd hq hqp)))).const_mul ((-1 : ℝ) ^ p)))
  simp only [hζ]
  refine hmain.congr_deriv ?_
  have hgoal := flowOperator_scaleDifferential hQ hP (hKs t).1 (isProper_sub_smul hKp hqp t)
    (hKs t).2 (hγ t) (hη t) (hME t) (t := range (N + 1)) (c := L') (B := fun a : ℕ => γ a)
    (i := i) (m := m) hB hw
  rw [flowOperator, onSmooth_apply _ hw.1, Pi.add_apply] at hgoal
  rw [hgoal, flowOperator_sub_smul_kernel hK hKp hq hqp (hγ t) hη', Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  have hX : ∀ a : ℕ, seriesCross (K - t • qP) (γ a) (η t) i m w =
      seriesCross K (γ a) (η t) i m w - t * seriesCross qP (γ a) (η t) i m w := fun a => by
    rw [sub_eq_add_neg, ← neg_smul, seriesCross_add_kernel hK hKp (hq.const_smul _)
      (isProper_smul hqp _)
      (hγ a) (hη t) i m hw.1,
      seriesCross_smul_kernel _ _ (hγ a).isDistribution fun j l => (hη t j l).1]
    ring
  simp only [hX, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ t, ← Finset.mul_sum, id]
  ring

end Abstract

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {T : ClassicalTheory n M} {G : GaugeFixing T}

namespace QuantisationOf

variable {S₀ : Jet T.bundle} (I : QuantisationOf G S₀)

/-- The master equation through the right hand side of the flow of the regularised kernel. -/
theorem opDerivation_add_flowField {Φ : Parametrix G} {K : Kernel T.bundle 2}
    (hK : IsRegularisedKernel Φ K) (i : ℕ) {m : ℕ} (hm : 0 < m) {w : Kernel T.bundle m}
    (hw : IsTestKernel w) :
    opDerivation T.differential (I.interaction Φ i m) w +
      flowField K (I.interaction Φ) i m w = 0 := by
  rw [flowField_eq_bvLaplacian_add hK.1 hK.isProper (fun x _ => hK.apply_of_wordDegree_ne x)
    (I.isInteraction Φ) i hm hw, ← add_assoc]
  exact I.master_equation Φ K hK i m hm w hw

/-- **The differential commutes with the flow of quantum observables**: the differential at one
scale flows to the differential at the other. -/
theorem isObservableFlow_scaleDifferential {Φ Ψ : Parametrix G} {P K K' : Kernel T.bundle 2}
    (hP : IsPropagatorDifference Φ Ψ P) (hK : IsRegularisedKernel Φ K)
    (hK' : IsRegularisedKernel Ψ K') {p : ℤ} {O R : Series T.bundle}
    (hO : ∀ i m, O i m ∈ observableTerms T.bundle m univ p)
    (h : IsObservableFlow P (I.interaction Φ) O R) :
    IsObservableFlow P (I.interaction Φ) (scaleDifferential T.differential K (I.interaction Φ) O)
      (scaleDifferential T.differential K' (I.interaction Ψ) R) := by
  have hQ := T.isEllipticComplex.isFieldOperator
  have hPc := hP.isContractionKernel
  set qP := ∑ b, applyAt 1 T.differential b P with hqP
  let γ : ℝ → Series T.bundle := fun t => I.interaction (Parametrix.line Φ Ψ t)
  have hγ : ∀ t, IsInteraction (γ t) := fun t => I.isInteraction _
  have hdγ : ∀ i m, 0 < m → ∀ w : Kernel T.bundle m, IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t := fun i m hm w hw t =>
      I.hasDerivAt_interaction (x := Parametrix.line Φ Ψ)
        (fun a b => Parametrix.isPropagatorDifference_line hP a b) i hm hw t
  -- the regularised kernels along the line
  have hKt : ∀ t : ℝ, IsRegularisedKernel (Parametrix.line Φ Ψ t) (K - t • qP) := fun t => by
    obtain ⟨Kt, hKt⟩ := exists_isRegularisedKernel (Parametrix.line Φ Ψ t)
    have hl : IsPropagatorDifference Φ (Parametrix.line Φ Ψ t) (t • P) := by
      simpa [Parametrix.line_zero] using Parametrix.isPropagatorDifference_line hP 0 t
    have e := hK.sub_eq hKt hl
    simp only [hQ.applyAt_smul 1 _ t hP.1, ← Finset.smul_sum, ← hqP] at e
    rwa [show K - t • qP = Kt by rw [sub_eq_add_neg, ← e]; abel]
  have hK1 : K - (1 : ℝ) • qP = K' := by
    rw [one_smul, sub_eq_add_neg, hqP, ← hK.sub_eq hK' hP]
    abel
  obtain ⟨η, hη0, hη, hdη⟩ := exists_observablePath hPc hγ hdγ hO
  obtain ⟨γ', ζ, hγ0, hγ', hζ0, hζ1, hζ, hdγ', hdζ⟩ := h
  have e : ∀ t, γ' t = γ t :=
    interactionPath_unique hγ' hγ hdγ' hdγ (by rw [hγ0]; simp [γ, Parametrix.line_zero])
  have hR : η 1 = R := by
    rw [← hζ1]
    funext i m
    exact observablePath_unique (N := seriesRank (i, m) + 1) hγ
      (fun t j l => ⟨(hη t j l).1, (hη t j l).2.1⟩) (fun t j l => ⟨(hζ t j l).1, (hζ t j l).2.2⟩)
      hdη (fun j l w hw t => by simpa only [e] using hdζ j l w hw t)
      (fun j l _ w hw => by rw [hη0, hζ0 j l w hw]) (Nat.lt_succ_self _) 1
  refine ⟨γ, fun t => scaleDifferential T.differential (K - t • qP) (γ t) (η t),
    by simp [γ, Parametrix.line_zero], hγ, fun i m w _ => by simp [γ, Parametrix.line_zero, hη0],
    by simp only [γ, Parametrix.line_one, hR, hK1], fun t i k => ?_, hdγ, fun i m w hw t =>
      hasDerivAt_scaleDifferential hQ hPc hK.1 hK.isProper
        (fun x _ => hK.apply_of_wordDegree_ne x) hγ hdγ hη hdη
        (fun t j l hl v hv => I.opDerivation_add_flowField (hKt t) j hl hv) i m hw t⟩
  have hmem := scaleDifferential_mem hQ (hKt t).1 (hKt t).isProper
    (fun x _ => (hKt t).apply_of_wordDegree_ne x) (hγ t) (hη t) i k
  exact ⟨hmem.1, hmem.2.2.1, hmem.2.1⟩

end QuantisationOf

end BVTheory

/-! ### The quantisations of a theory -/

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M]
variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {T : ClassicalTheory n M} {G : GaugeFixing T}
variable (I : Quantisation G)

/-- The master equation through the right hand side of the flow of the regularised kernel. -/
theorem opDerivation_add_flowField {Φ : Parametrix G} {K : Kernel T.bundle 2}
    (hK : IsRegularisedKernel Φ K) (i : ℕ) {m : ℕ} (hm : 0 < m) {w : Kernel T.bundle m}
    (hw : IsTestKernel w) :
    opDerivation T.differential (I.interaction Φ i m) w +
      flowField K (I.interaction Φ) i m w = 0 :=
  I.toQuantisationOf.opDerivation_add_flowField hK i hm hw

end BVTheory.Quantisation
