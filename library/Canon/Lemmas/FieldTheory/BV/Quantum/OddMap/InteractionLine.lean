/-
Affine vector fields along the flow of interactions.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Differential.Support
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.Local
import Canon.Lemmas.FieldTheory.BV.Quantum.FromScale.Defect
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Flow
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.Affine
import Canon.Lemmas.FieldTheory.BV.Quantum.OddMap.Quadratic
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.KernelForm
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Cutoff

/-!
# Affine vector fields along the flow of interactions

The contraction of a cubic interaction with a field `g` of ghost degree is a quadratic functional,
whose field with the propagator `P` is a map `B`.  If the affine vector field `g + A` takes an
interaction to this functional, then so does `g + A + t B` at the time `t` of the flow with `P`.

## Main definitions

* `BVTheory.IsAffineFlow`: the kernel, the vector field and the map.

## Main results

* `BVTheory.IsAffineFlow.affineDerivation_eq`: the value of the moving vector field on the
  interaction is constant along the flow.
-/

open scoped Manifold ContDiff Topology
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {P : Kernel E 2}
  {g : M → Fin E.size → ℝ} {A B : FieldOp E} {J : Series E} {k : ℕ}

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The arrays with a point in a closed set form a closed set. -/
theorem isClosed_setOf_meets {C : Set M} (hC : IsClosed C) :
    IsClosed {x : Fin k → M | ∃ a, x a ∈ C} := by
  simp only [ofPred_exists]
  exact isClosed_iUnion_of_finite fun a => hC.preimage (continuous_apply a)

/-- A proper map in one place takes test kernels to test kernels. -/
theorem IsProperFieldMap.isTestKernel_applyAt (hA : IsProperFieldMap A) (d : ℤ) (i : Fin k)
    {s : Kernel E k} (hs : IsTestKernel s) : IsTestKernel (applyAt d A i s) := by
  obtain ⟨C, hC, h⟩ := hA.exists_tsupport_applyAt d i
    (isCompact_iUnion fun j : Fin k => hs.2.image (continuous_apply j))
  exact ⟨hA.isSmoothKernel_applyAt d i hs.1, (isCompact_univ_pi fun _ => hC).of_isClosed_subset
    (isClosed_tsupport _) (h s hs.1 fun x hx j _ => mem_iUnion.2 ⟨j, x, hx, rfl⟩)⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- A proper map in one place takes arrays with a point in a compact set to arrays with a point in
a larger one. -/
theorem IsProperFieldMap.exists_meets_applyAt (hA : IsProperFieldMap A) (d : ℤ) {C : Set M}
    (hC : IsCompact C) : ∃ C', IsCompact C' ∧ ∀ {k : ℕ} (i : Fin k) (s : Kernel E k),
      IsSmoothKernel s → tsupport s ⊆ {x | ∃ a, x a ∈ C} →
        tsupport (applyAt d A i s) ⊆ {x | ∃ a, x a ∈ C'} := by
  obtain ⟨C₁, hC₁, h1⟩ := hA.exists_output C hC
  refine ⟨C ∪ C₁, hC.union hC₁, fun {k} i s hs hsC => closure_minimal (fun x hx => by_contra
    fun hn => hx (funext fun α => ?_)) (isClosed_setOf_meets (hC.union hC₁).isClosed)⟩
  have hn' : ∀ a, x a ∉ C ∪ C₁ := fun a ha => hn ⟨a, ha⟩
  rw [applyAt_eq, h1 _ (hs.contMDiff_slotField i x α) (closure_minimal (fun y hy => by_contra
    fun hyC => hy (funext fun c => ?_)) hC.isClosed) (x i) fun h => hn' i (.inr h)]
  · simp
  · show s (Function.update x i y) (Function.update α i c) = 0
    rw [image_eq_zero_of_notMem_tsupport (f := s) fun h => ?_]
    · rfl
    obtain ⟨a, ha⟩ := hsC h
    rcases eq_or_ne a i with rfl | hai
    · exact hyC (by simpa using ha)
    · exact hn' a (.inl (by simpa [Function.update_of_ne hai] using ha))

/-- **A derivation of odd degree passes the right hand side of the flow**: it gives the operator of
the linearised flow on its values on the interaction. -/
theorem IsOddDerivation.map_flowField {a : ℤ} {D : Jet E →ₗ[ℝ] Jet E} (hD : IsOddDerivation a D)
    (hP : IsSmoothKernel P) (hP0 : ∀ x α, E.wordDegree α ≠ 0 → P x α = 0)
    (hPD : IsInvariantContraction P D) {X : Series E}
    (hX : ∀ j, IsClassicalObservable univ 0 (X j)) (i : ℕ) :
    D (flowField P X i) = flowOperator P X (fun j => D (X j)) i := by
  have hshift : D (shiftSeq (observableContract P) X i) =
      shiftSeq (observableContract P) (fun j => D (X j)) i := by
    rcases i with _ | j
    · exact map_zero D
    · exact (hPD 0 (X j) (hX j)).symm
  have hsum : ∑ q ∈ antidiagonal i, observableCross P (D (X q.1)) (X q.2) =
      ∑ q ∈ antidiagonal i, observableCross P (X q.1) (D (X q.2)) := by
    rw [← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun q _ =>
      (observableCross_comm_of_zero hP (hX _) (hD.mem 0 _ (hX _))).symm
  rw [flowField_eq_jets, flowOperator_eq_jets, map_add, map_smul, map_sum, hshift]
  simp only [hD.map_observableCross hP hP0 hPD (hX _) (hX _), zpow_zero, one_smul,
    Finset.sum_add_distrib, hsum]
  module

omit [IsManifold (𝓡 n) ∞ M] in
/-- The operator of the linearised flow is local: over a compact set it vanishes on a series whose
terms of lower rank stay away from a larger one. -/
theorem exists_flowOperator_eq_zero (hP : IsContractionKernel P) {X : Series E}
    (hX : ∀ i k, HasProperSupport (X i k)) (i : ℕ) {m : ℕ} {C : Set M} (hC : IsCompact C) :
    ∃ K, IsCompact K ∧ ∀ Y O : Series E, IsInteraction Y →
      (∀ j l, distSupport (Y j l) ⊆ distSupport (X j l)) → (∀ j l, IsDistribution (O j l)) →
      (∀ j l, seriesRank (j, l) < seriesRank (i, m) → 0 < l →
        ∀ x ∈ distSupport (O j l), ∀ p, x p ∉ K) →
      ∀ w : Kernel E m, IsTestKernel w → (∀ x ∈ tsupport w, ∃ p, x p ∈ C) →
        flowOperator P Y O i m w = 0 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨s₁, hs₁⟩ := exists_finset_weight_le (2 * i + m + 1)
  choose L hL hconf using fun b : s₁ => exists_isConfinedOver (hX b.1.1 b.1.2) hC
  obtain ⟨L₁, hL₁, hLL₁⟩ := exists_compact_superset (isCompact_iUnion hL)
  obtain ⟨L₂, hL₂, hPL⟩ := exists_isConfinedOver hP.isProper hL₁
  refine ⟨C ∪ L₂, hC.union hL₂, fun Y O hY hYX hO hOK w hw hwC => ?_⟩
  rw [flowOperator, onSmooth_apply _ hw.1, Pi.add_apply]
  have hc : hbarShift (fun _ => contract P) O i m w = 0 := by
    rcases i with _ | i
    · rfl
    · refine contract_eq_zero (hO i (2 + m)) P fun x hx _ hxw => ?_
      obtain ⟨p, hp⟩ := hwC _ hxw
      exact hOK i (2 + m) (seriesRank_lt_iff.2 (Or.inr ⟨by simp only; omega, Nat.lt_succ_self i⟩))
        (by omega) x hx (Fin.natAdd 2 p) (.inl hp)
  have hx : seriesCross P Y O i m w = 0 := by
    refine seriesCross_apply_eq_zero fun i₁ i₂ k l hi hkl => ?_
    rcases hY.eq_zero_or_weight i₁ (1 + k) with h1 | h1
    · rw [h1, crossContract_zero_left, Pi.zero_apply]
    have hlt₂ : seriesRank (i₂, 1 + l) < seriesRank (i, m) :=
      seriesRank_lt_of_weight_lt (by simp only; omega)
    subst hkl
    refine crossContract_eq_zero (hY.isDistribution _ _) (hO _ _) P
      (isOpen_setOf_confined hC.isClosed (isOpen_interior (s := L₁)))
      (fun x hx => ((hconf ⟨(i₁, 1 + k), hs₁ _ (by simp only; omega)⟩).mono
        ((subset_iUnion L _).trans hLL₁)) x (hYX _ _ hx))
      fun x hx y hy q q' hqq z hz' hmem => ?_
    obtain ⟨p, hzp⟩ := hwC z (tsupport_castKernel_subset _ _ hz')
    have hy' := hOK i₂ (1 + l) hlt₂ (by omega) y hy
    rcases hmem p with ⟨q₀, hq₀⟩ | ⟨q₀, hq₀⟩
    · have hxq : x q ∈ L₁ := interior_subset (hx q₀ (hq₀ ▸ hzp) q)
      exact hy' q' (.inr (hqq.elim (fun h => hPL _ h 0 hxq 1) fun h => hPL _ h 1 hxq 0))
    · exact hy' q₀ (.inl (hq₀ ▸ hzp))
  rw [hc, hx, add_zero]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The support of a row of a kernel. -/
theorem tsupport_kernelRow_subset (P : Kernel E 2) (z : M) (c : Fin E.size) :
    tsupport (kernelRow P z c) ⊆ {y | ![z, y] ∈ tsupport P} := by
  refine closure_minimal (fun y hy => subset_tsupport _ fun h0 => hy (funext fun b => ?_))
    ((isClosed_tsupport P).preimage ?_)
  · simp [kernelRow, h0]
  · exact continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The derivation of a constant vector field. -/
theorem affineDerivation_zero_apply (g : M → Fin E.size → ℝ) {X : Jet E}
    (hX : ∀ l, IsDistribution (X l)) {w : Kernel E k} (hw : IsSmoothKernel w) :
    affineDerivation g 0 X k w = X (1 + k) (insertField g (parity w)) := by
  rw [affineDerivation_apply _ _ _ hw, opDerivation, Finset.sum_eq_zero, add_zero]
  refine fun i _ => (congrArg (X k) ?_).trans (hX k).map_zero
  exact funext₂ fun x α => by simp [applyAt_eq]

/-- The affine vector field `g + A` moves by the map `B` along the flow with the kernel `P`: all of
them annihilate `P`, and `B` is the field of `P` and of the quadratic functional that `g` makes of
the cubic interaction `J`. -/
structure IsAffineFlow (P : Kernel E 2) (g : M → Fin E.size → ℝ) (A B : FieldOp E)
    (J : Series E) : Prop where
  isOddAffineField : IsOddAffineField (-1) g A
  isOddFieldMap : IsOddFieldMap (-1) B
  sum_applyAt : ∑ j, applyAt 1 A j P = 0
  sum_applyAt_map : ∑ j, applyAt 1 B j P = 0
  isInteraction : IsInteraction J
  apply_eq_zero : ∀ i l, ¬(i = 0 ∧ l = 3) → J i l = 0
  kernelField_eq : ∀ v : Kernel E 1, IsSmoothKernel v →
    kernelField P (-1) (affineDerivation g 0 (J 0)) 1 v = linearInsertion B 1 v

/-- The sum of the operator `A` and a multiple of `B`. -/
theorem opDerivation_add_smul {F : Functional E k} (hF : IsDistribution F)
    (hA : IsProperFieldMap A) (hB : IsProperFieldMap B) (t : ℝ) {w : Kernel E k}
    (hw : IsTestKernel w) :
    opDerivation (A + t • B) F w = opDerivation A F w + t * opDerivation B F w := by
  have e : ∀ i, applyAt 1 (A + t • B) i (parity w) =
      applyAt 1 A i (parity w) + t • applyAt 1 B i (parity w) := fun i => funext₂ fun x α => by
    simp only [applyAt_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [opDerivation, e, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := (hA.isTestKernel_applyAt 1 i hw.parity).isAdmissible F
  have h2 := hB.isTestKernel_applyAt 1 i hw.parity
  have h3 : IsTestKernel (t • applyAt 1 B i (parity w)) :=
    ⟨h2.1.const_smul t, h2.2.of_isClosed_subset (isClosed_tsupport _) (closure_mono
      (Function.support_const_smul_subset t _))⟩
  rw [hF.map_add _ _ h1 (h3.isAdmissible F), hF.map_smul _ _ (h2.isAdmissible F)]

namespace IsAffineFlow

variable (h : IsAffineFlow P g A B J)
include h

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The vector field at another time. -/
theorem shift (t : ℝ) : IsAffineFlow P g (A + t • B) B J where
  isOddAffineField :=
    { isProperFieldMap := h.isOddAffineField.isProperFieldMap.add
        (h.isOddFieldMap.isProperFieldMap.const_smul t)
      isHomogeneousFieldMap := h.isOddAffineField.isHomogeneousFieldMap.add
        (h.isOddFieldMap.isHomogeneousFieldMap.const_smul t)
      odd := h.isOddFieldMap.odd
      contMDiff := h.isOddAffineField.contMDiff
      apply_eq_zero := h.isOddAffineField.apply_eq_zero
      projectField_eq := h.isOddAffineField.projectField_eq }
  isOddFieldMap := h.isOddFieldMap
  sum_applyAt := by
    have e : ∀ i, applyAt 1 (A + t • B) i P = applyAt 1 A i P + t • applyAt 1 B i P :=
      fun i => funext₂ fun x α => by
        simp only [applyAt_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    simp only [e, Finset.sum_add_distrib, ← Finset.smul_sum, h.sum_applyAt, h.sum_applyAt_map,
      smul_zero, add_zero]
  sum_applyAt_map := h.sum_applyAt_map
  isInteraction := h.isInteraction
  apply_eq_zero := h.apply_eq_zero
  kernelField_eq := h.kernelField_eq

/-- Over a compact set the quadratic functional is an observable. -/
theorem exists_quadratic {C : Set M} (hC : IsCompact C) :
    ∃ q : Jet E, IsClassicalObservable univ (-1) q ∧ (∀ l, l ≠ 2 → q l = 0) ∧
      ∀ (l : ℕ) (w : Kernel E l), IsSmoothKernel w → tsupport w ⊆ {x | ∃ a, x a ∈ C} →
        q l w = affineDerivation g 0 (J 0) l w := by
  obtain ⟨J', hJ', hJc, hJs, hJJ⟩ := h.isInteraction.exists_hasCompactSupportIn hC
  have h0 : IsOddAffineField (-1) g (0 : FieldOp E) :=
    { isProperFieldMap := by simpa using h.isOddFieldMap.isProperFieldMap.const_smul 0
      isHomogeneousFieldMap := by simpa using h.isOddFieldMap.isHomogeneousFieldMap.const_smul 0
      odd := h.isOddFieldMap.odd
      contMDiff := h.isOddAffineField.contMDiff
      apply_eq_zero := h.isOddAffineField.apply_eq_zero
      projectField_eq := h.isOddAffineField.projectField_eq }
  have hobs : IsClassicalObservable univ 0 (J' 0) := isClassicalObservable_of_coeff fun l =>
    ⟨hJ'.isDistribution 0 l, hJc 0 l, hJ'.isSymmetric 0 l, hJ'.isOfDegree 0 l⟩
  have hd := hJ'.isDistribution 0
  refine ⟨affineDerivation g 0 (J' 0), by simpa using h0.isOddDerivation.mem 0 _ hobs,
    fun l hl => funext fun w => ?_, fun l w hw hwC => ?_⟩
  · by_cases hw : IsSmoothKernel w
    · rw [affineDerivation_zero_apply g hd hw]
      refine (hd (1 + l)).apply_eq_zero_of_disjoint
        (disjoint_left.2 fun x _ hx => ?_)
      have := hJs 0 (1 + l) hx
      rw [h.apply_eq_zero 0 (1 + l) (by omega), distSupport_zero] at this
      exact this
    · simp [affineDerivation, onSmooth_of_not _ hw]
  · rw [affineDerivation_zero_apply g hd hw,
      affineDerivation_zero_apply g (h.isInteraction.isDistribution 0) hw]
    refine hJJ 0 (1 + l) _ (isSmoothKernel_insertField h0.contMDiff hw.parity) fun x hx => ?_
    obtain ⟨a, ha⟩ := hwC (tsupport_parity_subset w (tsupport_insertField_subset g _ hx).2)
    exact ⟨Fin.natAdd 1 a, ha⟩

/-- The derivative of the vector field applied to an interaction with compact supports, along the
flow: the operator of the linearised flow applied to the difference from the quadratic
observable. -/
theorem derivative_eq (hP : IsContractionKernel P) {X : Series E}
    (hX : ∀ j, IsClassicalObservable univ 0 (X j)) {q : Jet E}
    (hq : IsClassicalObservable univ (-1) q) (hq2 : ∀ l, l ≠ 2 → q l = 0) (i : ℕ) {m : ℕ}
    (hm : 0 < m) {O : Set M} (hO : IsOpen O) (hXO : distSupport (X i m) ⊆ univ.pi fun _ => O)
    (hqB : ∀ v : Kernel E 1, IsSmoothKernel v → ∀ z ∈ O,
      kernelField P (-1) q 1 v z = linearInsertion B 1 v z)
    {w : Kernel E m} (hw : IsSmoothKernel w) :
    affineDerivation g A (flowField P X i) m w + opDerivation B (X i m) w =
      flowOperator P X
        (fun j => affineDerivation g A (X j) - (Pi.single 0 q : Series E) j) i m w := by
  have hD := h.isOddAffineField.isOddDerivation
  have hPD := h.isOddAffineField.isInvariantContraction hP.isSmoothKernel hP.apply_eq_zero
    h.sum_applyAt
  have hDX : ∀ j, IsClassicalObservable univ (-1) (affineDerivation g A (X j)) := fun j => by
    simpa using hD.mem 0 _ (hX j)
  have hq' : ∀ j, IsClassicalObservable univ (-1) ((Pi.single 0 q : Series E) j) := fun j => by
    rcases eq_or_ne j 0 with rfl | hj
    · simpa using hq
    · rw [Pi.single_eq_of_ne hj]
      exact isClassicalObservable_of_coeff fun _ => Submodule.zero_mem _
  have hsub : ∀ j l, observableCross P (X j)
      (affineDerivation g A (X l) - (Pi.single 0 q : Series E) l) =
        observableCross P (X j) (affineDerivation g A (X l)) -
          observableCross P (X j) ((Pi.single 0 q : Series E) l) := fun j l => by
    have hc := fun {Y : Jet E} (hY : IsClassicalObservable univ (-1) Y) =>
      observableCross_comm_of_zero hP.isSmoothKernel (hX j) hY
    rw [hc (hDX l), hc (hq' l), hc (Y := _ - _) (isClassicalObservable_of_coeff fun k =>
      Submodule.sub_mem _ ((hDX l).coeff k) ((hq' l).coeff k)), eq_sub_iff_add_eq,
      ← observableCross_add_left, sub_add_cancel]
  have hcross : ∑ p ∈ antidiagonal i, observableCross P (X p.1) ((Pi.single 0 q : Series E) p.2) =
      observableCross P (X i) q := by
    rw [Finset.sum_eq_single (i, 0)]
    · rw [Pi.single_eq_same]
    · intro p hp hne
      rw [Pi.single_eq_of_ne fun h0 => hne (Prod.ext (by
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        simp only
        omega) h0), observableCross_comm_of_zero hP.isSmoothKernel (hX _) (g := 0) (Y := 0)
          (isClassicalObservable_of_coeff fun _ => Submodule.zero_mem _), observableCross_zero_left]
    · exact fun hn => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero i)) hn
  have hshift : shiftSeq (observableContract P)
      (fun j => affineDerivation g A (X j) - (Pi.single 0 q : Series E) j) i m w =
        shiftSeq (observableContract P) (fun j => affineDerivation g A (X j)) i m w := by
    rcases i with _ | i
    · rfl
    · simp only [shiftSeq, observableContract, onSmooth_apply _ hw, contract, Pi.sub_apply]
      rcases eq_or_ne i 0 with rfl | hi
      · simp [hq2 (2 + m) (by omega)]
      · simp [Pi.single_eq_of_ne hi]
  rw [hD.map_flowField hP.isSmoothKernel hP.apply_eq_zero hPD hX, flowOperator_eq_jets,
    flowOperator_eq_jets]
  simp only [hsub, Finset.sum_sub_distrib, hcross, Pi.add_apply, Pi.sub_apply, hshift,
    observableCross_comm_of_zero hP.isSmoothKernel (hX i) hq,
    observableCross_quadratic hP h.isOddFieldMap hq hq2 (hX i) hO hXO hqB hw]
  ring

omit [T2Space M] in
/-- The value of the derivation sees a functional only over a compact set. -/
theorem affineDerivation_congr {X Y : Jet E} {C C' : Set M}
    (hAC : ∀ {k : ℕ} (i : Fin k) (s : Kernel E k), IsSmoothKernel s →
      tsupport s ⊆ {x | ∃ a, x a ∈ C} → tsupport (applyAt 1 A i s) ⊆ {x | ∃ a, x a ∈ C'})
    {l : ℕ} (hXY : ∀ k (s : Kernel E k), IsSmoothKernel s → tsupport s ⊆ {x | ∃ a, x a ∈ C ∪ C'} →
      X k s = Y k s) {v : Kernel E l} (hv : IsSmoothKernel v)
    (hvC : tsupport v ⊆ {x | ∃ a, x a ∈ C}) :
    affineDerivation g A X l v = affineDerivation g A Y l v := by
  have hpC : tsupport (parity v) ⊆ {x | ∃ a, x a ∈ C} := (tsupport_parity_subset v).trans hvC
  rw [affineDerivation_apply _ _ _ hv, affineDerivation_apply _ _ _ hv]
  refine congrArg₂ (· + ·) (hXY _ _ (isSmoothKernel_insertField h.isOddAffineField.contMDiff
    hv.parity) fun x hx => ?_) (Finset.sum_congr rfl fun j _ => hXY _ _
      (h.isOddAffineField.isProperFieldMap.isSmoothKernel_applyAt 1 j hv.parity)
      fun x hx => (hAC j _ hv.parity hpC hx).imp fun _ => .inr)
  obtain ⟨a, ha⟩ := hpC (tsupport_insertField_subset g _ hx).2
  exact ⟨Fin.natAdd 1 a, .inl ha⟩

/-- The derivative of the vector field applied to an interaction along the flow vanishes on a test
kernel if on the terms of lower rank the vector field gives the quadratic functional. -/
theorem exists_derivative_eq_zero (hP : IsContractionKernel P) {X : Series E}
    (hX : IsInteraction X) {i m : ℕ} (hm : 0 < m)
    (h0 : ∀ j l, seriesRank (j, l) < seriesRank (i, m) → 0 < l → ∀ v : Kernel E l,
      IsTestKernel v → affineDerivation g A (X j) l v = affineDerivation g 0 (J j) l v)
    {w : Kernel E m} (hw : IsTestKernel w) :
    ∃ L : Set M, IsCompact L ∧ ∀ χ : (Fin (1 + m) → M) → ℝ,
      ContMDiff (powModel n (1 + m)) 𝓘(ℝ, ℝ) ∞ χ → IsCompact (tsupport χ) →
      (∀ x ∈ univ.pi (fun _ : Fin (1 + m) => L), χ =ᶠ[𝓝 x] 1) →
        flowField P X i (1 + m) (χ • insertField g (parity w)) +
          opDerivation A (flowField P X i m) w + opDerivation B (X i m) w = 0 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have hA := h.isOddAffineField.isProperFieldMap
  have hB := h.isOddFieldMap.isProperFieldMap
  have hpw := hw.parity
  obtain ⟨C, hC, hwC⟩ := exists_meets_compact hw.2 hm
  have hpC : tsupport (parity w) ⊆ {x | ∃ a, x a ∈ C} := (tsupport_parity_subset w).trans hwC
  obtain ⟨C₁, hC₁, hAC⟩ := hA.exists_meets_applyAt 1 hC
  obtain ⟨C₂, hC₂, hBC⟩ := hB.exists_meets_applyAt 1 hC
  have hK₁ := (hC.union hC₁).union hC₂
  -- the flow is local
  obtain ⟨s₁, hs₁⟩ := exists_finset_weight_le (2 * i + m + 1)
  choose L hL hconf using fun b : s₁ => exists_isConfinedOver (hX.hasProperSupport b.1.1 b.1.2) hK₁
  obtain ⟨K', hK', hfield⟩ := exists_eqOver_flowField hP.isSmoothKernel hP.isProper hK₁
    (isCompact_iUnion hL)
  -- the interaction with compact supports
  obtain ⟨K₂, hK₂, hzero⟩ := exists_flowOperator_eq_zero hP hX.hasProperSupport i (m := m) hC
  obtain ⟨K₃, hK₃, hKK₃⟩ := exists_compact_superset hK₂
  obtain ⟨C₃, hC₃, hAC'⟩ := hA.exists_meets_applyAt 1 hK₃
  obtain ⟨X', hX', hXc, hXs, hXX⟩ :=
    hX.exists_hasCompactSupportIn ((hK'.union hK₁).union (hK₃.union hC₃))
  have hobs : ∀ j, IsClassicalObservable univ 0 (X' j) := fun j =>
    isClassicalObservable_of_coeff fun l =>
      ⟨hX'.isDistribution j l, hXc j l, hX'.isSymmetric j l, hX'.isOfDegree j l⟩
  -- the quadratic observable
  obtain ⟨D, hD, hXD⟩ := exists_compact_superset (isCompact_iUnion_image
    (hXc i m).isCompact_distSupport)
  obtain ⟨D₂, hD₂, hPD⟩ := exists_isConfinedOver hP.isProper hD
  obtain ⟨q, hq, hq2, hqJ⟩ := h.exists_quadratic (hK₃.union hD₂)
  have hqB : ∀ v : Kernel E 1, IsSmoothKernel v → ∀ z ∈ interior D,
      kernelField P (-1) q 1 v z = linearInsertion B 1 v z := fun v hv z hz => by
    rw [← h.kernelField_eq v hv]
    funext c
    refine congrArg (_ * ·) (hqJ 2 _ (isSmoothKernel_insertField (contMDiff_kernelRow
      hP.isSmoothKernel z c) hv) fun x hx => ⟨Fin.castAdd 1 0, .inr ?_⟩)
    exact hPD ![z, x (Fin.castAdd 1 0)] (tsupport_kernelRow_subset P z c
      (tsupport_insertField_subset _ _ hx).1) 0 (interior_subset hz) 1
  have e := h.derivative_eq hP hobs hq hq2 i hm isOpen_interior ((subset_pi_iUnion_image _).trans
    (pi_mono fun _ _ => hXD)) hqB hw.1
  have hq' : ∀ j, IsClassicalObservable univ (-1) ((Pi.single 0 q : Series E) j) := fun j => by
    rcases eq_or_ne j 0 with rfl | hj
    · simpa using hq
    · rw [Pi.single_eq_of_ne hj]
      exact isClassicalObservable_of_coeff fun _ => Submodule.zero_mem _
  have hO : ∀ j, IsClassicalObservable univ (-1)
      (affineDerivation g A (X' j) - (Pi.single 0 q : Series E) j) := fun j =>
    isClassicalObservable_of_coeff fun l => Submodule.sub_mem _
      ((by simpa using h.isOddAffineField.isOddDerivation.mem 0 _ (hobs j) :
        IsClassicalObservable univ (-1) (affineDerivation g A (X' j))).coeff l) ((hq' j).coeff l)
  have hlow : ∀ j l, seriesRank (j, l) < seriesRank (i, m) → 0 < l →
      ∀ x ∈ distSupport ((affineDerivation g A (X' j) - (Pi.single 0 q : Series E) j) l), ∀ p,
        x p ∉ K₂ := fun j l hjl hl x hx p hp => by
    refine notMem_distSupport (W := (fun z : Fin l → M => z p) ⁻¹' interior K₃)
      (isOpen_interior.preimage (continuous_apply p)) (hKK₃ hp) (fun v hv hvK => ?_) hx
    have hv3 : tsupport v ⊆ {x | ∃ a, x a ∈ K₃} := fun z hz => ⟨p, interior_subset (hvK hz)⟩
    rw [Pi.sub_apply, Pi.sub_apply, h.affineDerivation_congr hAC' (Y := X j) (fun k s hs hsK =>
      hXX j k s hs fun z hz => (hsK hz).imp fun _ => .inr) hv.1 hv3, h0 j l hjl hl v hv,
      sub_eq_zero]
    rcases eq_or_ne j 0 with rfl | hj
    · rw [Pi.single_eq_same]
      exact (hqJ l v hv.1 fun z hz => (hv3 hz).imp fun _ => .inl).symm
    · rw [Pi.single_eq_of_ne hj, show J j = 0 from funext fun l =>
        h.apply_eq_zero j l fun h => hj h.1, map_zero]
  rw [hzero X' _ hX' hXs (fun j => (hO j).isDistribution) hlow w hw hwC,
    affineDerivation_apply _ _ _ hw.1] at e
  have hF := isClassicalObservable_flowField hP.isSmoothKernel hP.apply_eq_zero hobs i
  have hFc := (hF.hasCompactSupportIn (1 + m)).isCompact_distSupport
  refine ⟨_, isCompact_iUnion_image hFc, fun χ hχ hχc hχ1 => ?_⟩
  have hins := isSmoothKernel_insertField h.isOddAffineField.contMDiff hpw.1
  have hloc : ∀ l, 0 < l → l ≤ m + 1 → EqOver (C ∪ C₁ ∪ C₂) (flowField P X i l)
      (flowField P X' i l) := fun l hl hlm => by
    refine hfield hl hX hX' (fun j k hjk => ?_) fun j k hjk v hv hvK => ?_
    · exact (hconf ⟨(j, k), hs₁ _ ((weight_le_of_seriesRank_lt hjk).trans (by simp only; omega))⟩
        ).mono (subset_iUnion L _)
    · exact (hXX j k v hv.1 fun z hz => (hvK z hz).imp fun _ h => .inl (.inl h)).symm
  have h1 : flowField P X i (1 + m) (χ • insertField g (parity w)) =
      flowField P X' i (1 + m) (insertField g (parity w)) := by
    rw [hloc (1 + m) (by omega) (by omega) _ (hins.isTestKernel_mul_fun hχ hχc) fun x hx => ?_]
    · exact (hF.isDistribution _).apply_mul_fun hFc hχ
        (fun x hx => hχ1 x (subset_pi_iUnion_image _ hx)) hins
    · obtain ⟨a, ha⟩ := hpC (tsupport_insertField_subset g _
        (tsupport_smul_subset_right χ (insertField g (parity w)) hx)).2
      exact ⟨Fin.natAdd 1 a, .inl (.inl ha)⟩
  have h2 : opDerivation A (flowField P X i m) w = opDerivation A (flowField P X' i m) w :=
    Finset.sum_congr rfl fun j _ => hloc m hm (by omega) _ (hA.isTestKernel_applyAt 1 j hpw)
      fun x hx => (hAC j _ hpw.1 hpC hx).imp fun _ h => .inl (.inr h)
  have h3 : opDerivation B (X i m) w = opDerivation B (X' i m) w :=
    Finset.sum_congr rfl fun j _ => (hXX i m _ (hB.isSmoothKernel_applyAt 1 j hpw.1) fun x hx =>
      (hBC j _ hpw.1 hpC hx).imp fun _ h => .inl (.inr (.inr h))).symm
  rw [h1, h2, h3, e]

/-- **The value of the moving vector field on the interaction is constant along the flow** if on the
terms of lower rank it is the quadratic functional. -/
theorem affineDerivation_eq (hP : IsContractionKernel P) {γ : ℝ → Series E}
    (hγ : IsInteractionLine P γ) {i m : ℕ} (hm : 0 < m)
    (h0 : ∀ j l, seriesRank (j, l) < seriesRank (i, m) → 0 < l → ∀ v : Kernel E l,
      IsTestKernel v → affineDerivation g A (γ 0 j) l v = affineDerivation g 0 (J j) l v)
    (t : ℝ) {w : Kernel E m} (hw : IsTestKernel w) :
    affineDerivation g (A + t • B) (γ t i) m w = affineDerivation g A (γ 0 i) m w := by
  induction hr : seriesRank (i, m) using Nat.strong_induction_on generalizing i m t with
  | _ r ih =>
  subst hr
  have hlow : ∀ t j l, seriesRank (j, l) < seriesRank (i, m) → 0 < l → ∀ v : Kernel E l,
      IsTestKernel v → affineDerivation g (A + t • B) (γ t j) l v =
        affineDerivation g 0 (J j) l v := fun t j l hjl hl v hv =>
    (ih _ hjl hl (fun j' l' h' => h0 j' l' (h'.trans hjl)) t hv rfl).trans (h0 j l hjl hl v hv)
  have hpw := hw.parity
  have hins := isSmoothKernel_insertField h.isOddAffineField.contMDiff hpw.1
  obtain ⟨C, hC, hwC⟩ := exists_meets_compact hw.2 hm
  have hiC : tsupport (insertField g (parity w)) ⊆ {x | ∃ a, x a ∈ C} := fun x hx =>
    have ⟨a, ha⟩ := hwC _ (tsupport_parity_subset w (tsupport_insertField_subset g _ hx).2)
    ⟨Fin.natAdd 1 a, ha⟩
  obtain ⟨L₁, hL₁, hconf⟩ := exists_isConfinedOver_interactionLine hP
    (hγ.isInteraction 0).hasProperSupport (i, 1 + m) hC
  have key (t : ℝ) : HasDerivAt (fun t => affineDerivation g (A + t • B) (γ t i) m w) 0 t := by
    obtain ⟨L, hL, hzero⟩ := (h.shift t).exists_derivative_eq_zero hP (hγ.isInteraction t) hm
      (hlow t) hw
    obtain ⟨χ, hχ, hχc, -, hχ1⟩ := exists_symmetric_cutoff (n := n) (1 + m) (hL.union hL₁)
    have hT := hins.isTestKernel_mul_fun hχ hχc
    have hd : ∀ {k : ℕ}, 0 < k → ∀ {v : Kernel E k}, IsTestKernel v →
        HasDerivAt (fun t => γ t i k v) (flowField P (γ t) i k v) t := fun hk v hv => by
      have := hγ.hasDerivAt i _ hk v hv t
      rwa [flowField, onSmooth_apply _ hv.1]
    have hop : ∀ {F : FieldOp E}, IsProperFieldMap F → HasDerivAt
        (fun t => opDerivation F (γ t i m) w) (opDerivation F (flowField P (γ t) i m) w) t :=
      fun hF => HasDerivAt.fun_sum fun j _ => hd hm (hF.isTestKernel_applyAt 1 j hpw)
    have hAt := (h.shift t).isOddAffineField.isProperFieldMap
    have hB := h.isOddFieldMap.isProperFieldMap
    have hsum := ((hd (by omega) hT).add (hop hAt)).add
      (((hasDerivAt_id t).sub_const t).mul (hop hB))
    refine (hsum.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · simpa using hzero χ hχ hχc fun x hx => hχ1 x (pi_mono (fun _ _ => Set.subset_union_left) hx)
    · have e : A + s • B = (A + t • B) + (s - t) • B := by module
      have hs := (hγ.isInteraction s).isDistribution i
      simp only [affineDerivation_apply _ _ _ hw.1, Pi.add_apply, Pi.mul_apply, id]
      rw [e, opDerivation_add_smul (hs m) hAt hB (s - t) hw, ← add_assoc]
      have hsub : tsupport (insertField g (parity w)) ∩ distSupport (γ s i (1 + m)) ⊆
          univ.pi fun _ => L₁ := fun x hx p _ =>
        have ⟨a, ha⟩ := hiC hx.1
        hconf γ hγ (fun _ => subset_rfl) s x hx.2 a ha p
      refine congrArg (· + _ + _) ((hs (1 + m)).apply_mul_fun_of_isAdmissible ⟨hins, ?_⟩ hχ
        fun x hx => hχ1 x (pi_mono (fun _ _ => Set.subset_union_right) (hsub hx))).symm
      exact (isCompact_univ_pi fun _ => hL₁).of_isClosed_subset
        ((isClosed_tsupport _).inter (isClosed_distSupport _)) hsub
  simpa using eq_apply_zero_of_hasDerivAt_zero key t

end IsAffineFlow

end BVTheory
