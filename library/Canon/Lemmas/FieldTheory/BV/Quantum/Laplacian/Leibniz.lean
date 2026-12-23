/-
The derivation of a proper map of fields on products of observables.
-/
import Canon.Lemmas.FieldTheory.BV.CESquare
import Canon.Lemmas.FieldTheory.BV.Insertion.Leibniz
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Derivation
import Canon.Lemmas.FieldTheory.BV.Quantum.SlotCommute
import Canon.Lemmas.FieldTheory.BV.Quantum.TwoPoint
import Canon.Lemmas.FieldTheory.LocalConstancy.CELeading

/-!
# The derivation of a map of fields is a derivation

A proper map of odd degree is an insertion with one argument, and the coderivation of this insertion
is the derivation that the map induces.  So this derivation obeys the Leibniz rule for the product
of observables, at first for maps with values in a compact set and then, as observables have compact
supports, for all.

## Main definitions

* `BVTheory.linearInsertion`: a map of fields as a family of operators with several arguments.

## Main results

* `BVTheory.IsOddFieldMap.observableDerivation_observableMul`: the Leibniz rule.
-/

open scoped Manifold ContDiff Nat Topology
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {U : Set M} {a f g : ℤ} {Q R : FieldOp E} {A B : Jet E}

/-- A map of fields as a family of operators with several arguments, only the one with one argument
not zero. -/
def linearInsertion (Q : FieldOp E) : (k : ℕ) → MultiOp E k
  | 1 => fun s => Q fun y c => s (fun _ => y) fun _ => c
  | _ => 0

/-- Only one argument gives an operator that is not zero. -/
theorem linearInsertion_of_ne (Q : FieldOp E) {k : ℕ} (hk : k ≠ 1) : linearInsertion Q k = 0 := by
  rcases k with _ | _ | k <;> first | rfl | exact absurd rfl hk

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **A proper map of fields is an insertion** of its degree. -/
theorem IsProperFieldMap.isInsertion_linearInsertion (hQ : IsProperFieldMap Q)
    (hQf : IsHomogeneousFieldMap f Q) (k : ℕ) : IsInsertion f (linearInsertion Q k) := by
  by_cases hk : k = 1
  swap
  · rw [linearInsertion_of_ne Q hk]
    exact isInsertion_zero f k
  subst hk
  refine ⟨fun z c => (hQ.evalFieldMap_spec c).1, fun z c => (hQ.evalFieldMap_spec c).2,
    fun z c w hw h0 => ?_, fun s hs => hQ.projectField_apply _ hs.contMDiff_const_slot,
    fun π s _ => by rw [Subsingleton.elim π 1, reindex_one], fun m j i Φ hΦ => ?_⟩
  · rw [show evalFunctional (linearInsertion Q 1) z c w =
      linearInsertion Q 1 w z c from onSmooth_apply _ hw.1]
    refine hQf _ hw.1.contMDiff_const_slot c z fun y b hb => h0 _ _ ?_
    simp only [FieldBundle.wordDegree, Fin.sum_univ_one]
    omega
  · have hΨ : ContMDiff (((𝓡 m).prod (powModel n j)).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
        fun q : (EuclideanSpace ℝ (Fin m) × (Fin j → M)) × M =>
          (fun c => Φ q.1.1 q.1.2 (fun _ => q.2) fun _ => c) :=
      contMDiff_pi_space.2 fun c => (contMDiff_pi_space.1 hΦ fun _ => c).comp
        (contMDiff_fst.prodMk (contMDiff_pow_iff.2 fun _ => contMDiff_snd))
    exact (hQ.contMDiff_pow_family (Φ := fun p : EuclideanSpace ℝ (Fin m) × (Fin j → M) =>
      fun y c => Φ p.1 p.2 (fun _ => y) fun _ => c) hΨ).comp
      (contMDiff_id.prodMk ((contMDiff_pow_apply i).comp contMDiff_snd))

/-- **An operator on fields is an insertion** of its degree. -/
theorem IsFieldOperator.isInsertion_linearInsertion (hQ : IsFieldOperator f Q) (k : ℕ) :
    IsInsertion f (linearInsertion Q k) :=
  hQ.isProperFieldMap.isInsertion_linearInsertion hQ.isHomogeneousFieldMap k

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The values of the zero family have no support. -/
theorem distSupport_evalFunctional_zero {k : ℕ} (z : M) (c : Fin E.size) :
    distSupport (evalFunctional (0 : MultiOp E k) z c) = ∅ := by
  rw [show evalFunctional (0 : MultiOp E k) z c = 0 from funext fun v => by
    by_cases hv : IsSmoothKernel v
    · simp [evalFunctional, onSmooth_apply _ hv]
    · simp [evalFunctional, onSmooth_of_not _ hv], distSupport_zero]

/-- The value of an operator at a point is supported there. -/
theorem IsFieldOperator.exists_compact_linearInsertion (hQ : IsFieldOperator f Q) (U : Set M)
    (k : ℕ) : ∃ C ⊆ U, IsCompact C ∧ ∀ z c,
      distSupport (evalFunctional (linearInsertion Q k) z c) ⊆ univ.pi fun _ => insert z C := by
  refine ⟨∅, empty_subset U, isCompact_empty, fun z c x hx => ?_⟩
  by_cases hk : k = 1
  · subst hk
    rw [(hQ.pointFunctional_spec z c).2 hx]
    exact fun _ _ => .inl rfl
  · rw [linearInsertion_of_ne Q hk, distSupport_evalFunctional_zero] at hx
    exact hx.elim

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- In the coderivation of an operator only the terms with one argument count. -/
theorem sum_coderivationArray_linearInsertion {m : ℕ} (hA : IsClassicalObservable U g A)
    (w : Kernel E m) (p : antidiagonal m) (hp : p.1.1 ≠ 1) :
    ∑ π ∈ shuffles p.1.1 p.1.2, A (1 + p.1.2) (coderivationArray f (linearInsertion Q p.1.1)
      (Finset.mem_antidiagonal.mp p.2) π w) = 0 :=
  Finset.sum_eq_zero fun π _ => by
    rw [coderivationArray, linearInsertion_of_ne Q hp]
    exact (hA.isDistribution _).map_zero

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The coderivation of an operator has no constant term. -/
theorem coderivation_linearInsertion_zero (hA : IsClassicalObservable U g A) {w : Kernel E 0}
    (hw : IsSmoothKernel w) : coderivation f (linearInsertion Q) A 0 w = 0 := by
  rw [coderivation_apply _ _ hw]
  refine Finset.sum_eq_zero fun p _ => sum_coderivationArray_linearInsertion hA w p ?_
  have := Finset.mem_antidiagonal.mp p.2
  omega

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- **The coderivation of an operator** puts it in the first place, over all shuffles. -/
theorem coderivation_linearInsertion_apply (hA : IsClassicalObservable U g A) {l : ℕ}
    {w : Kernel E (1 + l)} (hw : IsSmoothKernel w) :
    coderivation f (linearInsertion Q) A (1 + l) w = ∑ π ∈ shuffles 1 l,
      A (1 + l) (applyFirst (linearInsertion Q 1) (reindex π (degreeTwist f w))) := by
  rw [coderivation_apply _ _ hw, Finset.sum_eq_single ⟨(1, l), Finset.mem_antidiagonal.2 rfl⟩
    (fun p _ hp => sum_coderivationArray_linearInsertion hA w p fun h => hp <| Subtype.ext <|
      Prod.ext h <| by
        have := Finset.mem_antidiagonal.mp p.2
        simp only
        omega) fun hnot => absurd (Finset.mem_univ _) hnot]
  simp only [coderivationArray, castKernel_rfl]

/-- **The coderivation of a map of odd degree is its derivation.** -/
theorem IsOddFieldMap.coderivation_linearInsertion (hQ : IsOddFieldMap a Q)
    (hA : IsClassicalObservable U f A) :
    coderivation a (linearInsertion Q) A = observableDerivation Q A := by
  have ht : ∀ {k : ℕ} (s : Kernel E k), degreeTwist a s = parity s := fun s =>
    funext fun x => funext fun α => by simp [degreeTwist, parity, zpow_mul, hQ.odd.neg_one_zpow]
  funext m w
  by_cases hw : IsSmoothKernel w
  swap
  · simp [coderivation, onSmooth_of_not _ hw, observableDerivation, opDerivationSmooth, hw]
  rw [observableDerivation, opDerivationSmooth_apply _ _ hw]
  rcases m with _ | m
  · exact (coderivation_linearInsertion_zero hA hw).trans (by simp [opDerivation])
  obtain ⟨l, hl⟩ : ∃ l, m + 1 = 1 + l := ⟨m, Nat.add_comm m 1⟩
  revert w
  rw [hl]
  intro w hw
  rw [coderivation_linearInsertion_apply hA hw, ht]
  exact sum_shuffles_applyFirst (B := linearInsertion Q 1) hQ (hA.isDistribution _)
    (hA.hasCompactSupportIn _).isCompact_distSupport (hA.isSymmetric _) hw

omit [T2Space M] in
/-- The derivations of two maps agree on a functional if their values agree near the points of a
compact set over which it is supported. -/
theorem opDerivationSmooth_congr {k : ℕ} (hQ : IsProperFieldMap Q) (hR : IsProperFieldMap R)
    {C : Set M} (hC : IsCompact C)
    (h : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q u y = R u y)
    {F : Functional E k} (hF : IsDistribution F) (hFC : distSupport F ⊆ univ.pi fun _ => C) :
    opDerivationSmooth Q F = opDerivationSmooth R F := by
  funext w
  by_cases hw : IsSmoothKernel w
  swap
  · simp [opDerivationSmooth, hw]
  rw [opDerivationSmooth_apply _ _ hw, opDerivationSmooth_apply _ _ hw]
  refine Finset.sum_congr rfl fun i _ => hF.apply_congr
    ((isCompact_univ_pi fun _ => hC).of_isClosed_subset (isClosed_distSupport F) hFC)
    (hQ.isSmoothKernel_applyAt 1 i hw.parity) (hR.isSmoothKernel_applyAt 1 i hw.parity)
    fun y hy => ?_
  filter_upwards [(continuous_apply i).continuousAt.eventually (h (y i) (hFC hy i trivial))]
    with x hx
  funext α
  rw [applyAt_eq, applyAt_eq, hx _ (hw.parity.contMDiff_slotField i x α)]

omit [IsManifold (𝓡 n) ∞ M] in
/-- A proper map with values in a compact set depends on the argument near a compact set only. -/
theorem IsProperFieldMap.exists_compact_linearInsertion (hQ : IsProperFieldMap Q) {L : Set M}
    (hL : IsCompact L)
    (h : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ x ∉ L, Q u x = 0) (k : ℕ) :
    ∃ C ⊆ univ, IsCompact C ∧ ∀ z c,
      distSupport (evalFunctional (linearInsertion Q k) z c) ⊆ univ.pi fun _ => insert z C := by
  obtain ⟨C, hC, hin⟩ := hQ.exists_input L hL
  refine ⟨C, subset_univ C, hC, fun z c => ?_⟩
  by_cases hk : k = 1
  swap
  · rw [linearInsertion_of_ne Q hk, distSupport_evalFunctional_zero]
    exact empty_subset _
  subst hk
  refine (distSupport_subset_of_eq_zero (isCompact_univ_pi fun _ => hC).isClosed
    fun t ht hd => ?_).trans (pi_mono fun _ _ => subset_insert z C)
  rw [show evalFunctional (linearInsertion Q 1) z c t = linearInsertion Q 1 t z c from
    onSmooth_apply _ ht.1]
  refine congrFun (?_ : Q _ z = 0) c
  by_cases hz : z ∈ L
  · refine hin _ ht.1.contMDiff_const_slot (fun y hy => ?_) z hz
    have hy0 := notMem_tsupport_iff_eventuallyEq.1
      (disjoint_right.1 hd (show (fun _ : Fin 1 => y) ∈ univ.pi fun _ => C from fun _ _ => hy))
    filter_upwards [(continuous_pi fun _ : Fin 1 => continuous_id).continuousAt.eventually hy0]
      with x hx
    funext b
    exact congrFun hx _
  · exact h _ ht.1.contMDiff_const_slot z hz

/-- A proper map of odd degree can be cut off: near a compact set another one, with values in a
compact set, agrees with it. -/
theorem IsOddFieldMap.exists_cutoff (hQ : IsOddFieldMap a Q) {C : Set M} (hC : IsCompact C) :
    ∃ R : FieldOp E, IsOddFieldMap a R ∧
      (∃ L, IsCompact L ∧ ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ x ∉ L, R u x = 0) ∧
      ∀ x ∈ C, ∀ᶠ y in 𝓝 x, ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q u y = R u y := by
  obtain ⟨χ, hχ, hc, h1⟩ := exists_cutoff_eq_one_nhds (n := n) hC
  have hR : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
      χ • E.projectField (Q u) = χ • Q u := fun u hu => by
    rw [hQ.isProperFieldMap.projectField_apply u hu]
  refine ⟨(fun u => χ • E.projectField u : FieldOp E) ∘ Q,
    ⟨(isProperFieldMap_mul_projectField hχ).comp hQ.isProperFieldMap, fun u hu b x h => ?_, hQ.odd⟩,
    ⟨tsupport χ, hc, fun u hu x hx => ?_⟩, fun x hx => (h1 x hx).mono fun y hy u hu => ?_⟩
  · rw [Function.comp_apply, hR u hu, Pi.smul_apply', Pi.smul_apply,
      hQ.isHomogeneousFieldMap u hu b x h, smul_zero]
  · rw [Function.comp_apply, hR u hu, Pi.smul_apply', image_eq_zero_of_notMem_tsupport hx,
      zero_smul]
  · rw [Function.comp_apply, hR u hu, Pi.smul_apply', hy, Pi.one_apply, one_smul]

/-- **The Leibniz rule** of the derivation of a proper map of odd degree. -/
theorem IsOddFieldMap.observableDerivation_observableMul (hQ : IsOddFieldMap a Q)
    (hA : IsClassicalObservable univ f A) (hB : IsClassicalObservable univ g B) :
    observableDerivation Q (observableMul A B) =
      observableMul (observableDerivation Q A) B +
        (-1 : ℝ) ^ f • observableMul A (observableDerivation Q B) := by
  funext m
  choose CA _ hCA hA' using hA.hasCompactSupportIn
  choose CB _ hCB hB' using hB.hasCompactSupportIn
  obtain ⟨D, -, hD, hAB⟩ := (observableMul_mem hA hB).hasCompactSupportIn m
  have hC := ((Finset.range (m + 1)).isCompact_biUnion fun j _ => (hCA j).union (hCB j)).union hD
  obtain ⟨R, hR, ⟨L, hL, hout⟩, hQR⟩ := hQ.exists_cutoff hC
  have e : ∀ {k : ℕ} {F : Functional E k} {K : Set M}, IsDistribution F →
      distSupport F ⊆ univ.pi (fun _ => K) →
      K ⊆ (⋃ j ∈ Finset.range (m + 1), CA j ∪ CB j) ∪ D →
      opDerivationSmooth Q F = opDerivationSmooth R F := fun hF hFK hK =>
    opDerivationSmooth_congr hQ.isProperFieldMap hR.isProperFieldMap hC hQR hF
      (hFK.trans (pi_mono fun _ _ => hK))
  have hj : ∀ j ≤ m, CA j ∪ CB j ⊆ (⋃ j ∈ Finset.range (m + 1), CA j ∪ CB j) ∪ D := fun j hj =>
    (subset_biUnion_of_mem (u := fun j => CA j ∪ CB j) (by simp; omega)).trans subset_union_left
  have key := congrFun (coderivation_observableMul (P := linearInsertion R)
    (hR.isProperFieldMap.isInsertion_linearInsertion hR.isHomogeneousFieldMap)
    (hR.isProperFieldMap.exists_compact_linearInsertion hL hout) hA hB) m
  rw [hR.coderivation_linearInsertion (observableMul_mem hA hB), hR.coderivation_linearInsertion hA,
    hR.coderivation_linearInsertion hB, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ,
    Int.cast_negOnePow ℝ, zpow_mul, hQ.odd.neg_one_zpow] at key
  rw [observableDerivation, e ((observableMul_mem hA hB).isDistribution m) hAB subset_union_right]
  refine key.trans ?_
  simp only [Pi.add_apply, Pi.smul_apply]
  refine congrArg₂ (· + ·) ?_ (congrArg ((-1 : ℝ) ^ f • ·) ?_) <;>
  · rw [observableMul_eq_sum, observableMul_eq_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq := Finset.mem_antidiagonal.1 hq
    simp only [observableDerivation]
    first
      | rw [e (hA.isDistribution q.1) (hA' q.1) (subset_union_left.trans (hj q.1 (by omega)))]
      | rw [e (hB.isDistribution q.2) (hB' q.2) (subset_union_right.trans (hj q.2 (by omega)))]

/-- **The Leibniz rule** of the derivation of an operator of degree one. -/
theorem observableDerivation_observableMul (hQ : IsFieldOperator 1 Q)
    (hA : IsClassicalObservable U f A) (hB : IsClassicalObservable U g B) :
    observableDerivation Q (observableMul A B) =
      observableMul (observableDerivation Q A) B +
        (-1 : ℝ) ^ f • observableMul A (observableDerivation Q B) :=
  (hQ.isOddFieldMap odd_one).observableDerivation_observableMul
    (isClassicalObservable_of_coeff fun k => observableTerms_mono (subset_univ U) (hA.coeff k))
    (isClassicalObservable_of_coeff fun k => observableTerms_mono (subset_univ U) (hB.coeff k))

end BVTheory
