/-
Proper maps keep functionals smooth in a place.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.LocalParametrix
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.SlotMap
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.SlotTensor

/-!
# Maps and smoothness in one place

A functional that is smooth in one place stays so after composition with a proper map in another
place, and after composition with a map in that place which has a transpose: on products with a
function of that place the transpose moves to the smooth family of the derivative.

## Main results

* `BVTheory.IsSmoothAt.slotMap_of_ne`: maps in other places.
* `BVTheory.IsSmoothAt.slotMap_self`: maps in the same place.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ}

/-- The map with the function `f` in the component `c` and zero in the others. -/
def singleField (f : M → ℝ) (c : Fin E.size) : M → Fin E.size → ℝ :=
  fun z b => if b = c then f z else 0

/-- It is smooth. -/
theorem contMDiff_singleField {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (c : Fin E.size) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (singleField f c) :=
  contMDiff_pi_space.2 fun b => by
    by_cases h : b = c
    · simpa [singleField, h] using hf
    · simpa [singleField, h] using contMDiff_const

/-- Its support is that of the function. -/
theorem tsupport_singleField_subset (f : M → ℝ) (c : Fin E.size) :
    tsupport (singleField f c) ⊆ tsupport f :=
  closure_mono fun z hz => fun h0 => hz (funext fun b => by simp [singleField, h0])

/-- The degrees before one of the other places. -/
theorem sum_lt_otherPlaces (i : Fin (1 + k)) (l : Fin k) (g : Fin (1 + k) → ℤ) :
    ∑ j ∈ Finset.univ.filter (· < otherPlaces i l), g j =
      (∑ l' ∈ Finset.univ.filter (· < l), g (otherPlaces i l')) +
        if i < otherPlaces i l then g i else 0 := by
  rw [Finset.sum_filter, Finset.sum_filter, sum_otherPlaces i, add_comm]
  simp only [(strictMono_otherPlaces i).lt_iff_lt]

/-- The degrees before the given place. -/
theorem sum_lt_self (i : Fin (1 + k)) (g : Fin (1 + k) → ℤ) :
    ∑ j ∈ Finset.univ.filter (· < i), g j =
      ∑ l ∈ Finset.univ.filter (fun l => otherPlaces i l < i), g (otherPlaces i l) := by
  rw [Finset.sum_filter, Finset.sum_filter, sum_otherPlaces i, if_neg (lt_irrefl i), zero_add]

/-- The sign of an operator of degree `d` in the `i`-th place as a function of the degrees of the
other letters. -/
def placeSign (d : ℤ) (i : Fin (1 + k)) (e : Fin k → ℤ) : ℝ :=
  (-1 : ℝ) ^ (d * ∑ l ∈ Finset.univ.filter (fun l => otherPlaces i l < i), e l)

namespace IsProperFieldMap

variable {A : FieldOp E}

/-- A product with a map applied in the place of the function. -/
theorem applyAt_slotTensor_self (hA : IsProperFieldMap A) (d : ℤ) (i : Fin (1 + k)) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (c : Fin E.size) (w : Kernel E k) :
    applyAt d A i (slotTensor i f c w) = ∑ a, slotTensor i (fun z => A (singleField f c) z a) a
      (scaleDegree (placeSign d i) w) := by
  funext y α
  have hfield : slotField i y α (slotTensor i f c w) =
      w (y ∘ otherPlaces i) (α ∘ otherPlaces i) • singleField f c := by
    funext z b
    simp only [slotField, slotTensor, update_self, singleField, Pi.smul_apply, smul_eq_mul,
      update_comp_eq_of_forall_ne _ _ (otherPlaces_ne i)]
    split_ifs <;> ring
  rw [applyAt_eq, hfield, hA.map_smul _ _ (contMDiff_singleField hf c)]
  simp only [Finset.sum_apply, slotTensor, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Pi.smul_apply, smul_eq_mul, scaleDegree, placeSign, sum_lt_self i fun j => E.degree (α j)]
  simp only [Function.comp_def]
  ring

/-- A product with a map applied in another place. -/
theorem applyAt_slotTensor_of_ne (hA : IsProperFieldMap A) (d : ℤ) (i : Fin (1 + k)) (l : Fin k)
    (f : M → ℝ) (c : Fin E.size) {w : Kernel E k} (hw : IsSmoothKernel w) :
    applyAt d A (otherPlaces i l) (slotTensor i f c w) = slotTensor i f c
      ((-1 : ℝ) ^ (d * if i < otherPlaces i l then E.degree c else 0) • applyAt d A l w) := by
  funext y α
  have hi : i ≠ otherPlaces i l := (otherPlaces_ne i l).symm
  by_cases h : α i = c
  · have hfield : slotField (otherPlaces i l) y α (slotTensor i f c w) =
        f (y i) • slotField l (y ∘ otherPlaces i) (α ∘ otherPlaces i) w := by
      funext z b
      simp [slotField, slotTensor, update_of_ne hi, h,
        update_comp_eq_of_injective _ (strictMono_otherPlaces i).injective]
    simp only [slotTensor, if_pos h, Pi.smul_apply, smul_eq_mul]
    rw [applyAt_eq, applyAt_eq, hfield, hA.map_smul _ _ (hw.contMDiff_slotField l _ _),
      sum_lt_otherPlaces, h, mul_add, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    ring
  · have hfield : slotField (otherPlaces i l) y α (slotTensor i f c w) = 0 := by
      funext z b
      simp [slotField, slotTensor, update_of_ne hi, h]
    simp [applyAt_eq, hfield, hA.map_zero, slotTensor, h]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- Functionals with support over a compact set go, in every place, to functionals with support
over one compact set. -/
theorem exists_slotMap_spec (hA : IsProperFieldMap A) {C : Set M} (hC : IsCompact C) :
    ∃ D, IsCompact D ∧ C ⊆ D ∧ ∀ {m : ℕ} (d : ℤ) (i : Fin m) {F : Functional E m},
      IsDistribution F → distSupport F ⊆ (univ.pi fun _ => C) →
        IsDistribution (slotMap d A i F) ∧
          distSupport (slotMap d A i F) ⊆ univ.pi fun _ => D := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨C₁, hC₁, hsub⟩ := exists_compact_superset hC
  obtain ⟨C', hC', hin⟩ := hA.exists_input C₁ hC₁
  exact ⟨C ∪ C', hC.union hC', subset_union_left, fun d i F hF hFC =>
    hA.slotMap_spec d i hF hC hC' hFC hsub hin⟩

end IsProperFieldMap

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  {i : Fin (1 + k)} {F : Functional E (1 + k)} {A B : FieldOp E}

omit [BorelSpace M] in
/-- **A map in another place keeps smoothness in a place.** -/
theorem IsSmoothAt.slotMap_of_ne (h : IsSmoothAt μ i F) (hA : IsProperFieldMap A) (d : ℤ)
    {j : Fin (1 + k)} (hj : j ≠ i) : IsSmoothAt μ i (slotMap d A j F) := by
  obtain ⟨l, rfl⟩ := exists_otherPlaces_eq hj
  obtain ⟨C, δ, hC, hδ, e⟩ := h
  obtain ⟨D, hD, hCD, hspec⟩ := hA.exists_slotMap_spec hC
  let r : Fin E.size → ℝ := fun c =>
    (-1 : ℝ) ^ (d * if i < otherPlaces i l then E.degree c else 0)
  have hs := fun x c => hspec d l (hδ.isDistribution x c) (hδ.distSupport_subset x c)
  have hsc := fun x c => (isCompact_univ_pi fun _ : Fin k => hD).of_isClosed_subset
    (isClosed_distSupport _) (hs x c).2
  refine ⟨D, fun x c => r c • slotMap d A l (δ x c), hD, ⟨fun x c => ?_, fun c w hw => ?_,
    fun x c => ?_, fun x hx c => ?_⟩, fun f c w hf hfc hw => ?_⟩
  · rw [← (hs x c).1.scaleFunctional_const (hsc x c)]
    exact ((hs x c).1.scaleFunctional_spec (hsc x c) _).1
  · simp only [Pi.smul_apply, smul_eq_mul, slotMap_apply _ A l _ hw.1]
    exact contMDiff_const.mul
      (hδ.contMDiff_apply_isSmoothKernel hC c (hA.isSmoothKernel_applyAt d l hw.1))
  · rw [← (hs x c).1.scaleFunctional_const (hsc x c)]
    exact ((hs x c).1.scaleFunctional_spec (hsc x c) _).2.trans (hs x c).2
  · funext w
    simp [slotMap, hδ.eq_zero_of_notMem x (fun h' => hx (hCD h')) c]
  · have hAw := hA.isSmoothKernel_applyAt d l hw
    rw [slotMap_apply _ A _ F (isSmoothKernel_slotTensor i hf c hw),
      hA.applyAt_slotTensor_of_ne d i l f c hw, e f c _ hf hfc (hAw.const_smul _)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Pi.smul_apply, slotMap_apply _ A l _ hw, smul_eq_mul, r]
    rw [(hδ.isDistribution x c).map_smul _ _
      ((isAdmissible_iff (hδ.isCompact_distSupport hC x c)).2 hAw)]

/-- **A map with a transpose keeps smoothness in its own place.** -/
theorem IsSmoothAt.slotMap_self (hμ : IsSmoothPositiveDensity n μ) (h : IsSmoothAt μ i F)
    (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) (hp : IsTransposePair μ A B)
    (d : ℤ) : IsSmoothAt μ i (slotMap d A i F) := by
  have := hμ.isLocallyFiniteMeasure
  obtain ⟨C, δ, hC, hδ, e⟩ := h
  obtain ⟨D, hD, hout⟩ := hp.right.exists_output C hC
  let S := fun w : Kernel E k => scaleDegree (placeSign d i) w
  let v : Kernel E k → M → Fin E.size → ℝ := fun w z a => δ z a (S w)
  have hv : ∀ {w}, IsSmoothKernel w → ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (v w) := fun hw =>
    contMDiff_pi_space.2 fun a => hδ.contMDiff_apply_isSmoothKernel hC a (hw.scaleDegree _)
  have hvsub : ∀ w, tsupport (v w) ⊆ C := fun w => closure_minimal (fun z hz => by
    by_contra hzC
    exact hz (funext fun a => by simp [v, hδ.eq_zero_of_notMem z hzC a])) hC.isClosed
  have hδc := hδ.isCompact_distSupport hC
  let δ' : M → Fin E.size → Functional E k := fun x c => onSmooth fun w => B (v w) x c
  have hδ' : ∀ x c, IsDistribution (δ' x c) ∧ distSupport (δ' x c) ⊆ univ.pi fun _ => C := by
    intro x c
    refine isDistribution_of_localised (isCompact_univ_pi fun _ : Fin k => hC)
      (fun s t hs ht => ?_) (fun a s hs => ?_) (fun s hs => onSmooth_of_not _ hs)
      (fun φ hφ h1 s hs => ?_) (fun s hs => ?_) fun m σ hσ => ?_
    · simp only [δ', onSmooth_apply _ hs, onSmooth_apply _ ht, onSmooth_apply _ (hs.add ht)]
      have e' : v (s + t) = v s + v t := funext fun z => funext fun a => by
        rw [Pi.add_apply, Pi.add_apply]
        simp only [v, S]
        rw [← (hδ.isDistribution z a).map_add _ _ ((isAdmissible_iff (hδc z a)).2 (hs.scaleDegree _))
          ((isAdmissible_iff (hδc z a)).2 (ht.scaleDegree _))]
        exact congrArg (δ z a) (funext fun y => funext fun α => mul_add _ _ _)
      rw [e', hp.right.map_add _ _ (hv hs) (hv ht)]
      rfl
    · simp only [δ', onSmooth_apply _ hs, onSmooth_apply _ (hs.const_smul a)]
      have e' : v (a • s) = a • v s := funext fun z => funext fun b => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
        simp only [v, S]
        rw [← (hδ.isDistribution z b).map_smul a _
          ((isAdmissible_iff (hδc z b)).2 (hs.scaleDegree _))]
        exact congrArg (δ z b) (funext fun y => funext fun α => mul_left_comm _ a _)
      rw [e', hp.right.map_smul _ _ (hv hs)]
      rfl
    · simp only [δ', onSmooth_apply _ hs, onSmooth_apply _ (hs.mul_fun hφ)]
      have e' : v (φ • s) = v s := funext fun z => funext fun b => by
        simp only [v, S, scaleDegree_mul_fun]
        exact (hδ.isDistribution z b).apply_mul_fun (hδc z b) hφ
          (fun y hy => h1 y (hδ.distSupport_subset z b hy)) (hs.scaleDegree _)
      rw [e']
    · simp only [δ', onSmooth_apply _ hs, onSmooth_apply _ hs.projectKernel]
      have e' : v (E.projectKernel s) = v s := funext fun z => funext fun b => by
        simp only [v, S, ← projectKernel_scaleDegree]
        exact (hδ.isDistribution z b).apply_projectKernel _
          ((isAdmissible_iff (hδc z b)).2 (hs.scaleDegree _))
      rw [e']
    · have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t =>
        hσ.comp (contMDiff_const.prodMk contMDiff_id)
      simp only [δ', onSmooth_apply _ (hσ' _)]
      have hv' : ContMDiff ((𝓡 m).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
          fun q : EuclideanSpace ℝ (Fin m) × M => v (σ q.1) q.2 :=
        contMDiff_pi_space.2 fun a => (hδ.contMDiff_apply_family hC a (j := 1) 0
          (fun t _ => S (σ t)) (contMDiff_pi_space.2 fun α => contMDiff_const.mul
            ((contMDiff_pi_space.1 hσ α).comp
              ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)))).comp
          (contMDiff_fst.prodMk (contMDiff_pow_iff.2 fun _ => contMDiff_snd))
      exact contMDiff_iff_contDiff.1 (contMDiff_pi_space.1 ((hp.right.contMDiff_family m
        (fun t => v (σ t)) hv').comp (contMDiff_id.prodMk contMDiff_const)) c)
  refine ⟨C ∪ D, δ', hC.union hD, ⟨fun x c => (hδ' x c).1, fun c w hw => ?_,
    fun x c => (hδ' x c).2.trans (pi_mono fun _ _ => subset_union_left), fun x hx c => ?_⟩,
    fun f c w hf hfc hw => ?_⟩
  · simp only [δ', onSmooth_apply _ hw.1]
    exact contMDiff_pi_space.1 (hp.right.contMDiff_apply (hv hw.1)) c
  · funext w
    by_cases hw : IsSmoothKernel w
    · simp [δ', onSmooth_apply _ hw, hout _ (hv hw) (hvsub w) x fun h' => hx (.inr h')]
    · simp [δ', onSmooth_of_not _ hw]
  · let g := singleField f c (E := E)
    have hg := contMDiff_singleField hf c (E := E)
    have hgc : HasCompactSupport g :=
      hfc.of_isClosed_subset (isClosed_tsupport _) (tsupport_singleField_subset f c)
    obtain ⟨D', hD', hout'⟩ := hp.left.exists_output _ hgc
    have hAg := hp.left.contMDiff_apply hg
    have hAgc : HasCompactSupport (A g) :=
      HasCompactSupport.intro hD' fun z hz => hout' g hg subset_rfl z hz
    have hAga : ∀ a, HasCompactSupport fun z => A g z a := fun a =>
      hAgc.comp_left (g := fun p : Fin E.size → ℝ => p a) rfl
    rw [slotMap_apply _ A i F (isSmoothKernel_slotTensor i hf c hw),
      hp.left.applyAt_slotTensor_self d i hf c w, hF.map_sum hFc _ fun a _ =>
        isSmoothKernel_slotTensor i (contMDiff_pi_space.1 hAg a) a (hw.scaleDegree _),
      Finset.sum_congr rfl fun a _ => e _ a _ (contMDiff_pi_space.1 hAg a) (hAga a)
        (hw.scaleDegree _), ← integral_finsetSum _ fun a _ => hδ.integrable_apply hC hμ a
          (fun _ => S w) ((hw.scaleDegree _).comp contMDiff_snd)
          (contMDiff_pi_space.1 hAg a).continuous]
    refine (hp.integral_eq g (v w) hg hgc (hv hw)
      (hC.of_isClosed_subset (isClosed_tsupport _) (hvsub w))).trans
      (integral_congr_ae (.of_forall fun x => ?_))
    simp [g, singleField, δ', onSmooth_apply _ hw]

end BVTheory
