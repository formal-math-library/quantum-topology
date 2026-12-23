/-
The cut-off pairing functionals of the brackets.
-/
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Determined
import Canon.Lemmas.FieldTheory.BV.Insertion.Brackets
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Basic

/-!
# The cut-off action

The pairing functionals of the brackets, cut off by a function `χ` with compact support, are the
coefficients of an observable of degree zero: their symmetry is the invariance of the pairing.
It has a smooth first derivative, and where `χ` is one its Hamiltonian field is that of the
brackets.

## Main definitions

* `BVTheory.LInfinityTheory.cutoffPairing`: the observable.

## Main results

* `BVTheory.LInfinityTheory.cutoffPairing_mem`: it is an observable of degree zero.
* `BVTheory.LInfinityTheory.hasSmoothFirstDerivative_cutoffPairing`
* `BVTheory.LInfinityTheory.hamiltonianField_cutoffPairing`: its field where `χ` is one.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M]

namespace LInfinityTheory

variable (T : LInfinityTheory n M) (χ : M → ℝ) {k : ℕ}

/-- The first derivative of the cut-off pairing functional of the bracket of `k` arguments. -/
def cutoffDerivative (k : ℕ) (x : M) (c : Fin T.bundle.size) : Functional T.bundle k :=
  -∑ a, ((-1 : ℝ) ^ T.bundle.degree c * (χ x * T.pairing x a c)) •
    mulFunctional (fun z : Fin k → M => ∏ i, χ (z i)) (evalFunctional (T.bracket k) x a)

/-- The pairing functionals of the brackets, cut off by `χ`, the point first. -/
def cutoffPairing : Jet T.bundle
  | 0 => 0
  | k + 1 => castFunctional (Nat.add_comm 1 k)
      (onSmooth fun v => ∫ x, ∑ c, T.cutoffDerivative χ k x c (sliceFirst x c v) ∂T.density)

/-- The coefficient with `k` arguments behind the point. -/
theorem cutoffPairing_one_add (k : ℕ) : T.cutoffPairing χ (1 + k) =
    onSmooth fun v => ∫ x, ∑ c, T.cutoffDerivative χ k x c (sliceFirst x c v) ∂T.density := by
  have h : ∀ j (h : 1 + k = j), T.cutoffPairing χ j = castFunctional h
      (onSmooth fun v => ∫ x, ∑ c, T.cutoffDerivative χ k x c (sliceFirst x c v) ∂T.density) := by
    intro j h
    obtain rfl : j = k + 1 := by omega
    rfl
  exact (h _ rfl).trans rfl

variable {T χ} [T2Space M] [IsManifold (𝓡 n) ∞ M]

omit [MeasurableSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The product of a cut-off function over the places is smooth. -/
theorem contMDiff_prod_cutoff (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (k : ℕ) :
    ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ fun z : Fin k → M => ∏ i, χ (z i) :=
  contMDiff_finsetProd fun i _ => hχ.comp (contMDiff_pow_apply i)

omit [MeasurableSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- It is supported in the power of the support. -/
theorem tsupport_prod_cutoff_subset (k : ℕ) :
    tsupport (fun z : Fin k → M => ∏ i, χ (z i)) ⊆ univ.pi fun _ => tsupport χ :=
  closure_minimal (fun _ hz i _ => subset_tsupport _
    (Finset.prod_ne_zero_iff.1 hz i (Finset.mem_univ i)))
    (isClosed_set_pi fun _ _ => isClosed_tsupport χ)

variable (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ)
include hχ

/-- **The values are coefficients** of the degree of the index. -/
theorem cutoffDerivative_mem (x : M) (c : Fin T.bundle.size) :
    T.cutoffDerivative χ k x c ∈ observableTerms T.bundle k univ (T.bundle.degree c) := by
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun a _ => ?_)
  by_cases h : T.bundle.degree a + T.bundle.degree c = 1
  swap
  · rw [T.pairing_eq_zero x a c h, mul_zero, mul_zero, zero_smul]
    exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ ?_
  have hB := T.isInsertion_bracket k
  obtain ⟨C, -, hC, hs⟩ := T.exists_compact_bracket (U := univ) k
  have hφ := contMDiff_prod_cutoff hχ k
  obtain ⟨h1, h2⟩ := (hB.isDistribution x a).mulFunctional_spec (hB.isCompact_distSupport x a) hφ
  refine ⟨h1, ⟨insert x C, subset_univ _, hC.insert x, h2.trans (inter_subset_left.trans (hs x a))⟩,
    IsSymmetric.mulFunctional (fun π t ht => ?_) hφ fun π z => Equiv.prod_comp π fun i => χ (z i),
    ?_⟩
  · simp [evalFunctional, onSmooth_apply _ ht.1, onSmooth_apply _ (ht.1.reindex π),
      T.bracket_reindex k π t ht.1]
  · rw [show T.bundle.degree c = 1 - T.bundle.degree a by omega]
    exact (hB.isOfDegree x a).mulFunctional hφ

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The values on smooth arrays. -/
theorem cutoffDerivative_apply (x : M) (c : Fin T.bundle.size) {u : Kernel T.bundle k}
    (hu : IsSmoothKernel u) :
    T.cutoffDerivative χ k x c u = -((-1 : ℝ) ^ T.bundle.degree c * χ x *
      ∑ a, T.pairing x a c * T.bracket k ((fun z : Fin k → M => ∏ i, χ (z i)) • u) x a) := by
  simp only [cutoffDerivative, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mulFunctional_apply hu, evalFunctional, onSmooth_apply _ (hu.mul_fun (contMDiff_prod_cutoff hχ k)),
    Finset.mul_sum]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun a _ => by ring)

/-- **They form a smooth family** over the support of the cut-off. -/
theorem isSmoothFamily_cutoffDerivative (k : ℕ) :
    IsSmoothFamily (tsupport χ) (T.cutoffDerivative χ k) := by
  refine ⟨fun x c => (cutoffDerivative_mem hχ x c).1, fun c w hw => ?_, fun x c z hz => ?_,
    fun x hx c => ?_⟩
  · have h := (T.isInsertion_bracket k).contMDiff_apply 0 1 0
      (fun _ _ => (fun z : Fin k → M => ∏ i, χ (z i)) • w)
      ((hw.1.mul_fun (contMDiff_prod_cutoff hχ k)).comp contMDiff_snd)
    simp only [cutoffDerivative_apply hχ _ c hw.1]
    refine (contMDiff_const.mul hχ).mul (contMDiff_finsetSum fun a _ =>
      (T.contMDiff_pairing a c).mul ?_) |>.neg
    exact ((contMDiff_pi_space.1 h a).comp
      ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk
        (contMDiff_pow_iff.2 fun _ => contMDiff_id)))
  · by_contra hzC
    refine notMem_distSupport (isClosed_set_pi fun (_ : Fin k) _ =>
      isClosed_tsupport χ).isOpen_compl hzC (fun w hw hws => ?_) hz
    have h0 : (fun z : Fin k → M => ∏ i, χ (z i)) • w = 0 := funext fun y => funext fun α => by
      by_cases hy : y ∈ tsupport w
      · simp [image_eq_zero_of_notMem_tsupport fun h => hws hy (tsupport_prod_cutoff_subset k h)]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    have hB0 : T.bracket k 0 = 0 := by
      simpa using (T.isInsertion_bracket k).map_smul 0 (isSmoothKernel_zero (E := T.bundle) (k := k))
    rw [cutoffDerivative_apply hχ x c hw.1, h0, hB0]
    simp
  · simp [cutoffDerivative, image_eq_zero_of_notMem_tsupport hx]

variable (hχc : HasCompactSupport χ) [BorelSpace M]
include hχc

/-- The representing integral is a functional with support in the power of that of the cut-off. -/
theorem cutoffPairing_spec (k : ℕ) : IsDistribution (T.cutoffPairing χ (1 + k)) ∧
    distSupport (T.cutoffPairing χ (1 + k)) ⊆ univ.pi fun _ => tsupport χ := by
  have hμ := T.isSmoothPositiveDensity
  have hδ := isSmoothFamily_cutoffDerivative (T := T) hχ k
  have hC : IsCompact (tsupport χ) := hχc
  have hadm : ∀ x c {w : Kernel T.bundle k}, IsSmoothKernel w →
      IsAdmissible (T.cutoffDerivative χ k x c) w :=
    fun x c _ hw => (isAdmissible_iff (hδ.isCompact_distSupport hC x c)).2 hw
  have hint : ∀ {s : Kernel T.bundle (1 + k)}, IsSmoothKernel s → ∀ c,
      Integrable (fun x => T.cutoffDerivative χ k x c (sliceFirst x c s)) T.density := fun hs c => by
    simpa using hδ.integrable_apply hC hμ c _ (contMDiff_sliceFirst hs c)
      (continuous_const (y := (1 : ℝ)))
  rw [cutoffPairing_one_add]
  refine isDistribution_of_localised (isCompact_univ_pi fun _ => hC) (fun s t hs ht => ?_)
    (fun a s hs => ?_) (fun s hs => onSmooth_of_not _ hs) (fun φ hφ h1 s hs => ?_)
    (fun s hs => ?_) fun m σ hσ => ?_
  · rw [onSmooth_apply _ (hs.add ht), onSmooth_apply _ hs, onSmooth_apply _ ht,
      ← integral_add (integrable_finsetSum _ fun c _ => hint hs c)
        (integrable_finsetSum _ fun c _ => hint ht c)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => (hδ.isDistribution x c).map_add _ _
      (hadm x c (hs.sliceFirst x c)) (hadm x c (ht.sliceFirst x c))
  · rw [onSmooth_apply _ (hs.const_smul a), onSmooth_apply _ hs, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ =>
      (hδ.isDistribution x c).map_smul a _ (hadm x c (hs.sliceFirst x c))
  · rw [onSmooth_apply _ (hs.mul_fun hφ), onSmooth_apply _ hs]
    refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun c _ => ?_)
    by_cases hx : x ∈ tsupport χ
    · refine (hδ.isDistribution x c).apply_congr (hδ.isCompact_distSupport hC x c)
        ((hs.mul_fun hφ).sliceFirst x c) (hs.sliceFirst x c) fun z hz => ?_
      have hz' : Fin.append ![x] z ∈ univ.pi fun _ : Fin (1 + k) => tsupport χ := fun i _ =>
        Fin.addCases (motive := fun i => Fin.append ![x] z i ∈ tsupport χ)
          (fun j => by rw [Fin.append_left, Subsingleton.elim j 0]; simpa using hx)
          (fun j => by rw [Fin.append_right]; exact hδ.distSupport_subset x c hz j trivial) i
      have ht : Filter.Tendsto (fun w : Fin k → M => Fin.append ![x] w) (𝓝 z)
          (𝓝 (Fin.append ![x] z)) :=
        ((contMDiff_append (n := n)).continuous.comp
          (continuous_const.prodMk continuous_id)).tendsto z
      filter_upwards [ht.eventually (h1 _ hz')] with w hw
      funext β
      simp [BVTheory.sliceFirst, hw]
    · simp [hδ.eq_zero_of_notMem x hx c]
  · rw [onSmooth_apply _ hs.projectKernel, onSmooth_apply _ hs]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have e : ∀ c, sliceFirst x c (T.bundle.projectKernel s) =
        T.bundle.projectKernel (∑ d, T.bundle.proj x c d • sliceFirst x d s) := fun c => by
      funext z β
      simp only [BVTheory.sliceFirst, FieldBundle.projectKernel, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [← (Fin.appendEquiv 1 k).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun β' _ => ?_
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin T.bundle.size)) _ _ fun γ => ?_
      have hγ : γ = ![Equiv.funUnique (Fin 1) (Fin T.bundle.size) γ] := funext fun i => by
        rw [Subsingleton.elim i 0]; rfl
      simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_add, Fin.append_left,
        Fin.append_right, Fin.prod_univ_one, Matrix.cons_val_zero]
      conv_lhs => rw [hγ]
      simp only [Matrix.cons_val_zero]
      ring
    have e' : ∀ c, T.cutoffDerivative χ k x c (sliceFirst x c (T.bundle.projectKernel s)) =
        ∑ d, T.bundle.proj x c d * T.cutoffDerivative χ k x c (sliceFirst x d s) := fun c => by
      have hsum : IsSmoothKernel (∑ d, T.bundle.proj x c d • sliceFirst x d s) :=
        isSmoothKernel_sum _ fun d _ => (hs.sliceFirst x d).const_smul _
      rw [e, (hδ.isDistribution x c).apply_projectKernel _ (hadm x c hsum),
        (hδ.isDistribution x c).map_sum (hδ.isCompact_distSupport hC x c) _
          fun d _ => (hs.sliceFirst x d).const_smul _]
      exact Finset.sum_congr rfl fun d _ =>
        (hδ.isDistribution x c).map_smul _ _ (hadm x c (hs.sliceFirst x d))
    simp only [e']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [cutoffDerivative_apply hχ x _ (hs.sliceFirst x d), mul_neg, Finset.sum_neg_distrib,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
    have hWP : ∑ c, T.pairing x a c * T.bundle.proj x c d = T.pairing x a d := by
      have h : T.pairing x * T.bundle.proj x = T.pairing x := by
        conv_lhs => rw [← T.pairing_eq x]
        rw [mul_assoc, T.bundle.proj_mul_proj, T.pairing_eq]
      exact (Matrix.mul_apply ..).symm.trans (congrFun (congrFun h a) d)
    rw [← hWP, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcd : T.bundle.degree c = T.bundle.degree d
    · rw [hcd]
      ring
    · simp [T.bundle.proj_eq_zero x c d hcd]
  · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t => hσ.comp
      (contMDiff_const.prodMk contMDiff_id)
    simp only [onSmooth_apply _ (hσ' _)]
    have hx : ContMDiff (((𝓡 m).prod (powModel n 1)).prod (powModel n k))
        ((𝓡 m).prod (powModel n (1 + k))) ∞
        fun q : (EuclideanSpace ℝ (Fin m) × (Fin 1 → M)) × (Fin k → M) =>
          (q.1.1, Fin.append ![q.1.2 0] q.2) :=
      (contMDiff_fst.comp contMDiff_fst).prodMk (contMDiff_append.comp ((contMDiff_pow_iff.2
        fun r => ((contMDiff_pow_apply (0 : Fin 1)).comp
          (contMDiff_snd.comp contMDiff_fst)).congr fun q => by
            rw [Subsingleton.elim r 0]; rfl).prodMk contMDiff_snd))
    have hh : ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        fun q : EuclideanSpace ℝ (Fin m) × M =>
          ∑ c, T.cutoffDerivative χ k q.2 c (sliceFirst q.2 c (σ q.1)) :=
      contMDiff_finsetSum fun c _ => (hδ.contMDiff_apply_family hC c (j := 1) 0
        (fun t y => sliceFirst (y 0) c (σ t)) (contMDiff_pi_space.2 fun β =>
          (contMDiff_pi_space.1 hσ (Fin.append ![c] β)).comp hx)).comp
        (contMDiff_fst.prodMk (contMDiff_pow_iff.2 fun _ => contMDiff_snd))
    exact contDiff_integral_of_eq_zero hμ hC hh fun t x hx => by
      simp [hδ.eq_zero_of_notMem x hx]

omit hχc [BorelSpace M] in
/-- **On test arrays it is the pairing functional of the bracket on the cut-off array.** -/
theorem cutoffPairing_eq_pairingFunctional (k : ℕ) {v : Kernel T.bundle (1 + k)}
    (hv : IsSmoothKernel v) :
    T.cutoffPairing χ (1 + k) v = -pairingFunctional T.density T.pairing (T.bracket k)
      (reindex (flipPerm 1 k)
        (castKernel (Nat.add_comm 1 k) ((fun z : Fin (1 + k) → M => ∏ i, χ (z i)) • v))) := by
  rw [cutoffPairing_one_add, onSmooth_apply _ hv, pairingFunctional, ← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [cutoffDerivative_apply hχ x _ (hv.sliceFirst x _), Finset.sum_neg_distrib, neg_inj,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : T.bundle.degree a + T.bundle.degree b = 1
  swap
  · simp [T.pairing_eq_zero x a b hab]
  have hB := T.isInsertion_bracket k
  set X := reindex (flipPerm 1 k)
    (castKernel (Nat.add_comm 1 k) ((fun z : Fin (1 + k) → M => ∏ i, χ (z i)) • v))
  have hX : IsSmoothKernel (firstSlice (fun _ : Fin 1 => x) ![b] X) :=
    (((hv.mul_fun (contMDiff_prod_cutoff hχ (1 + k))).castKernel _).reindex _).firstSlice _ _
  have hu := (hv.sliceFirst x b).mul_fun (contMDiff_prod_cutoff hχ k)
  have hn : (fun _ : Fin (1 + 1) => x) ∘ Fin.natAdd 1 = fun _ : Fin 1 => x := rfl
  have hn' : Fin.append ![a] ![b] ∘ Fin.natAdd 1 = ![b] :=
    funext fun i => Fin.append_right ![a] ![b] i
  have h : evalFunctional (T.bracket k) x a (firstSlice (fun _ : Fin 1 => x) ![b] X) =
      ((-1 : ℝ) ^ T.bundle.degree b * χ x) * evalFunctional (T.bracket k) x a
        ((fun z : Fin k → M => ∏ i, χ (z i)) • sliceFirst x b v) := by
    rw [← (hB.isDistribution x a).map_smul _ _
      ((isAdmissible_iff (hB.isCompact_distSupport x a)).2 hu)]
    refine (hB.isOfDegree x a).apply_congr (hB.isDistribution x a) (hB.isCompact_distSupport x a)
      hX (hu.const_smul _) fun z α hα => ?_
    have hx1 : (fun _ : Fin 1 => x) = ![x] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    simp only [firstSlice, X, reindex_flipPerm_apply, hx1, Pi.smul_apply', Pi.smul_apply, smul_eq_mul,
      BVTheory.sliceFirst, Fin.prod_univ_add, Fin.prod_univ_one, Fin.append_left, Fin.append_right,
      Matrix.cons_val_zero]
    rw [show (-1 : ℝ) ^ (T.bundle.wordDegree α * T.bundle.wordDegree ![b]) =
        (-1 : ℝ) ^ T.bundle.degree b from neg_one_zpow_congr (by
      simp only [FieldBundle.wordDegree] at hα ⊢
      rw [Fin.sum_univ_one, Matrix.cons_val_zero,
        show ∑ i, T.bundle.degree (α i) = -T.bundle.degree b by omega]
      push_cast
      generalize (T.bundle.degree b : ZMod 2) = t
      revert t
      decide)]
    ring
  simp only [applyFirst_eq, hn, hn', Fin.append_left, Matrix.cons_val_zero]
  simp only [evalFunctional, onSmooth_apply _ hu, onSmooth_apply _ hX] at h
  rw [h]
  ring

/-- **The cut-off pairing is an observable of degree zero.** -/
theorem cutoffPairing_mem_of_subset {W : Set M} (hW : tsupport χ ⊆ W) :
    IsClassicalObservable W 0 (T.cutoffPairing χ) := by
  refine isClassicalObservable_of_coeff fun j => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact Submodule.zero_mem _
  obtain ⟨k, rfl⟩ : ∃ k, j = 1 + k := ⟨j - 1, by omega⟩
  obtain ⟨hd, hs⟩ := cutoffPairing_spec (T := T) hχ hχc k
  refine ⟨hd, ⟨_, hW, hχc, hs⟩, fun π v hv => ?_, fun v hv h0 => ?_⟩
  · rw [cutoffPairing_eq_pairingFunctional hχ k (hv.1.reindex π),
      cutoffPairing_eq_pairingFunctional hχ k hv.1,
      ← reindex_mul_fun fun z => Equiv.prod_comp π fun i => χ (z i)]
    set X := (fun z : Fin (1 + k) → M => ∏ i, χ (z i)) • v
    have hX : IsTestKernel (castKernel (Nat.add_comm 1 k) X) := by
      have hX' : IsTestKernel X := hv.1.isTestKernel_mul_fun (contMDiff_prod_cutoff hχ _)
        ((isCompact_univ_pi fun _ => hχc).of_isClosed_subset (isClosed_tsupport _)
          (tsupport_prod_cutoff_subset _))
      have hcast : ∀ {i j : ℕ} (h : i = j) {Y : Kernel T.bundle i}, IsTestKernel Y →
          IsTestKernel (castKernel h Y) := by
        rintro i j rfl Y hY
        exact hY
      exact hcast _ hX'
    refine congrArg Neg.neg ?_
    rw [← reindex_castKernel, reindex_reindex]
    exact ((T.isSymmetric_pairing k) _ _ hX).trans ((T.isSymmetric_pairing k) _ _ hX).symm
  · rw [cutoffPairing_one_add, onSmooth_apply _ hv.1]
    refine integral_eq_zero_of_ae (.of_forall fun x => Finset.sum_eq_zero fun c _ => ?_)
    obtain ⟨h1, h2, -, h4⟩ := cutoffDerivative_mem (T := T) (k := k) hχ x c
    refine h4.apply_eq_zero h1 h2.isCompact_distSupport (hv.1.sliceFirst x c) fun z β hβ =>
      h0 _ _ ?_
    simp only [FieldBundle.wordDegree, Fin.sum_univ_add, Fin.sum_univ_one, Fin.append_left,
      Fin.append_right, Matrix.cons_val_zero] at hβ ⊢
    omega

/-- In particular it is one on all of `M`. -/
theorem cutoffPairing_mem : IsClassicalObservable univ 0 (T.cutoffPairing χ) :=
  cutoffPairing_mem_of_subset hχ hχc (subset_univ _)

omit hχc [BorelSpace M] in
/-- The first derivative of the cut-off pairing. -/
theorem isFirstDerivative_cutoffPairing (k : ℕ) :
    IsFirstDerivative T.density (T.cutoffPairing χ (1 + k)) (T.cutoffDerivative χ k) :=
  ⟨fun x c => (cutoffDerivative_mem hχ x c).1,
    (isSmoothFamily_cutoffDerivative hχ k).contMDiff_apply, fun s hs => by
      rw [cutoffPairing_one_add, onSmooth_apply _ hs.1]⟩

omit hχc [BorelSpace M] in
/-- The cut-off pairing has smooth first derivatives. -/
theorem hasSmoothFirstDerivative_cutoffPairing :
    HasSmoothFirstDerivative T.density (T.cutoffPairing χ) :=
  fun k => ⟨_, isFirstDerivative_cutoffPairing hχ k⟩

/-- **Where the cut-off is one its Hamiltonian field is that of the brackets.** -/
theorem hamiltonianField_cutoffPairing {x : M} (hx : χ =ᶠ[𝓝 x] 1) {u : Kernel T.bundle k}
    (hu : IsSmoothKernel u) :
    T.hamiltonianField 0 (T.cutoffPairing χ) k u x = T.bracket k u x := by
  obtain ⟨hd, hs⟩ := cutoffPairing_spec (T := T) hχ hχc k
  have hδ := (isFirstDerivative_cutoffPairing (T := T) hχ k).firstDerivative_eq
    (show IsCompact (tsupport χ) from hχc) hs T.isSmoothPositiveDensity hd
  have hB := T.isInsertion_bracket k
  have hφ : ∀ a, T.bracket k ((fun z : Fin k → M => ∏ i, χ (z i)) • u) x a = T.bracket k u x a := fun a => by
    have h1 := hu.mul_fun (contMDiff_prod_cutoff hχ k)
    have h := (hB.isDistribution x a).apply_congr (hB.isCompact_distSupport x a) h1 hu fun z hz => by
      obtain ⟨C, hC0, -, hs'⟩ := T.exists_compact_bracket (U := (∅ : Set M)) k
      have hz' : ∀ i, z i = x := fun i => by
        rcases hs' x a hz i trivial with h | h
        · exact h
        · exact absurd (hC0 h) (notMem_empty _)
      have he : ∀ i, ∀ᶠ y in 𝓝 z, χ (y i) = 1 := fun i =>
        ((continuous_apply i).tendsto z).eventually (p := fun w => χ w = 1) (by rw [hz' i]; exact hx)
      filter_upwards [Filter.eventually_all.2 he] with y hy
      funext α
      simp [hy]
    simpa [evalFunctional, onSmooth_apply _ h1, onSmooth_apply _ hu] using h
  funext c'
  simp only [hamiltonianField, hδ, cutoffDerivative_apply hχ x _ hu, hφ, hx.self_of_nhds,
    Pi.one_apply, zero_mul, zpow_zero, one_mul, mul_one, mul_neg, Finset.sum_neg_distrib, neg_neg,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [← T.projectField_bracket k u hu]
  simp only [FieldBundle.projectField, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← T.coevaluation_pairing x c' a, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hW : T.pairing x c a = -T.pairing x a c := congrFun (congrFun (T.pairing_transpose x) a) c
  rw [T.coevaluation_swap x c c', hW]
  by_cases h : T.bundle.degree c' + T.bundle.degree c = 1
  · rw [show T.bundle.degree c = 1 + -T.bundle.degree c' by omega,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, zpow_neg, ← inv_zpow]
    norm_num
    ring
  · simp [T.coevaluation_eq_zero x
      (show T.bundle.degree c + T.bundle.degree c' ≠ 1 by omega)]

end LInfinityTheory

end BVTheory
