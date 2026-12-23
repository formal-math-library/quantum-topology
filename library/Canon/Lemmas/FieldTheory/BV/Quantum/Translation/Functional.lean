/-
Translations of functionals with proper supports and of series.
-/
import Canon.FieldTheory.BV.Quantisation
import Canon.Lemmas.FieldTheory.BV.Translation.Invariant

/-!
# Translations of functionals and of series

Functionals on fields over `ℝⁿ` are translated by moving their arguments.  On a bundle with constant
projector this keeps distributions, symmetry, degrees and proper supports, and it moves supports.
Products, contractions with kernels and cross terms commute with translations.

## Main definitions

* `BVTheory.translateFunctional`: the translation of functionals.

## Main results

* `BVTheory.distSupport_translateFunctional`
* `BVTheory.IsDistribution.translateFunctional`
* `BVTheory.contract_translateFunctional`, `BVTheory.seriesCross_translateSeries`
-/

open scoped Manifold ContDiff Topology
open Set Finset

noncomputable section

namespace BVTheory

variable {n k l m : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}

/-- The translation of a functional by `x`, which moves its support by `x`. -/
def translateFunctional (x : EuclideanSpace ℝ (Fin n)) (F : Functional E k) : Functional E k :=
  fun s => F (shiftKernel x s)

theorem shiftKernel_shiftKernel (x y : EuclideanSpace ℝ (Fin n)) (s : Kernel E k) :
    shiftKernel x (shiftKernel y s) = shiftKernel (x + y) s := by
  funext z
  exact congrArg s (funext fun j => add_assoc _ _ _)

theorem shiftKernel_zero (s : Kernel E k) : shiftKernel 0 s = s := by
  funext z
  exact congrArg s (funext fun j => add_zero _)

theorem shiftKernel_neg_self (x : EuclideanSpace ℝ (Fin n)) (s : Kernel E k) :
    shiftKernel (-x) (shiftKernel x s) = s := by
  rw [shiftKernel_shiftKernel, neg_add_cancel, shiftKernel_zero]

theorem shiftKernel_self_neg (x : EuclideanSpace ℝ (Fin n)) (s : Kernel E k) :
    shiftKernel x (shiftKernel (-x) s) = s := by
  rw [shiftKernel_shiftKernel, add_neg_cancel, shiftKernel_zero]

theorem tsupport_shiftKernel (x : EuclideanSpace ℝ (Fin n)) (s : Kernel E k) :
    tsupport (shiftKernel x s) = (fun y j => y j + x) ⁻¹' tsupport s :=
  tsupport_comp_eq_preimage s (Homeomorph.addRight fun _ => x)

theorem IsTestKernel.shiftKernel {s : Kernel E k} (hs : IsTestKernel s)
    (x : EuclideanSpace ℝ (Fin n)) : IsTestKernel (shiftKernel x s) :=
  ⟨hs.1.shiftKernel x, hs.2.comp_homeomorph (Homeomorph.addRight fun _ => x)⟩

theorem isSmoothKernel_shiftKernel_iff {x : EuclideanSpace ℝ (Fin n)} {s : Kernel E k} :
    IsSmoothKernel (shiftKernel x s) ↔ IsSmoothKernel s :=
  ⟨fun h => shiftKernel_neg_self x s ▸ h.shiftKernel (-x), fun h => h.shiftKernel x⟩

theorem translateFunctional_translateFunctional (x y : EuclideanSpace ℝ (Fin n))
    (F : Functional E k) :
    translateFunctional x (translateFunctional y F) = translateFunctional (x + y) F :=
  funext fun s => congrArg F ((shiftKernel_shiftKernel y x s).trans (by rw [add_comm]))

theorem translateFunctional_zero (F : Functional E k) : translateFunctional 0 F = F :=
  funext fun s => congrArg F (shiftKernel_zero s)

/-- **The support of a translated functional.** -/
theorem distSupport_translateFunctional (x : EuclideanSpace ℝ (Fin n)) (F : Functional E k) :
    distSupport (translateFunctional x F) = (fun y j => y j - x) ⁻¹' distSupport F := by
  have key : ∀ (x : EuclideanSpace ℝ (Fin n)) (F : Functional E k),
      distSupport (translateFunctional x F) ⊆ (fun y j => y j - x) ⁻¹' distSupport F :=
    fun x F y hy W hW hyW => by
      obtain ⟨s, hs, hsW, h⟩ := hy ((fun y j => y j - x) ⁻¹' W) (hW.preimage (by fun_prop)) hyW
      refine ⟨shiftKernel x s, hs.shiftKernel x, ?_, h⟩
      rw [tsupport_shiftKernel]
      exact fun z hz => by simpa using hsW hz
  refine (key x F).antisymm fun y hy => ?_
  have h := key (-x) (translateFunctional x F) (a := fun j => y j - x)
    (by rw [translateFunctional_translateFunctional, neg_add_cancel, translateFunctional_zero]
        exact hy)
  simpa using h

theorem isAdmissible_translateFunctional {x : EuclideanSpace ℝ (Fin n)} {F : Functional E k}
    {s : Kernel E k} :
    IsAdmissible (translateFunctional x F) s ↔ IsAdmissible F (shiftKernel x s) := by
  refine and_congr isSmoothKernel_shiftKernel_iff.symm ?_
  rw [tsupport_shiftKernel, distSupport_translateFunctional,
    ← (Homeomorph.addRight fun _ : Fin k => x).isCompact_preimage]
  refine iff_of_eq (congrArg IsCompact (Set.ext fun y => ?_))
  refine and_congr Iff.rfl ?_
  show (fun j => y j + x - x) ∈ distSupport F ↔ _
  simp only [add_sub_cancel_right]

/-- **Translated functionals are functionals.** -/
theorem IsDistribution.translateFunctional (hE : ∀ x y, E.proj x = E.proj y)
    (x : EuclideanSpace ℝ (Fin n)) {F : Functional E k} (hF : IsDistribution F) :
    IsDistribution (translateFunctional x F) where
  map_add s t hs ht := hF.map_add _ _ (isAdmissible_translateFunctional.1 hs)
    (isAdmissible_translateFunctional.1 ht)
  map_smul c s hs := hF.map_smul c _ (isAdmissible_translateFunctional.1 hs)
  apply_of_not_isAdmissible _ hs :=
    hF.apply_of_not_isAdmissible _ fun h => hs (isAdmissible_translateFunctional.2 h)
  apply_of_disjoint s hs h := by
    refine hF.apply_of_disjoint _ (isAdmissible_translateFunctional.1 hs) ?_
    rw [tsupport_shiftKernel]
    rw [distSupport_translateFunctional] at h
    refine Set.disjoint_left.2 fun y hy hyF => Set.disjoint_left.1 h hy ?_
    simpa using hyF
  apply_projectKernel s hs := by
    have h := (isLocalArrayMap_shiftKernel (k := k) hE x).projectKernel s hs.1
    exact (congrArg F h).trans (hF.apply_projectKernel _ (isAdmissible_translateFunctional.1 hs))
  contDiff_family m σ hσ h := by
    refine hF.contDiff_family m (fun t => shiftKernel x (σ t))
      ((isLocalArrayMap_shiftKernel hE x).family m σ hσ) fun t₀ => ?_
    obtain ⟨V, hV, C, hC, h⟩ := h t₀
    refine ⟨V, hV, _, (Homeomorph.addRight fun _ : Fin k => x).isCompact_preimage.2 hC,
      fun t ht y hy => h t ht ⟨?_, ?_⟩⟩
    · have := hy.1
      rwa [tsupport_shiftKernel] at this
    · rw [distSupport_translateFunctional]
      simpa using hy.2

/-- Translations of functionals with compact support are those of observables. -/
theorem IsDistribution.translateFunctional_eq {O : Jet E} (hO : IsDistribution (O k))
    (x : EuclideanSpace ℝ (Fin n)) : BVTheory.translateFunctional x (O k) = translateJet x O k := by
  funext s
  by_cases hs : IsSmoothKernel s
  · exact (translateJet_apply x O hs).symm
  · rw [show translateJet x O k s = 0 from onSmooth_of_not (fun s => O k (shiftKernel x s)) hs]
    exact hO.apply_of_not_isAdmissible _ fun h => hs (isSmoothKernel_shiftKernel_iff.1 h.1)

theorem IsSymmetric.translateFunctional {F : Functional E k} (hF : IsSymmetric F)
    (x : EuclideanSpace ℝ (Fin n)) : IsSymmetric (translateFunctional x F) :=
  fun π _ hs => hF π _ (hs.shiftKernel x)

theorem IsOfDegree.translateFunctional {F : Functional E k} {d : ℤ} (hF : IsOfDegree F d)
    (x : EuclideanSpace ℝ (Fin n)) : IsOfDegree (translateFunctional x F) d :=
  fun _ hs h => hF _ (hs.shiftKernel x) fun _ α hα => h _ α hα

theorem HasProperSupport.translateFunctional {F : Functional E k} (hF : HasProperSupport F)
    (x : EuclideanSpace ℝ (Fin n)) : HasProperSupport (translateFunctional x F) := fun j C hC => by
  rw [distSupport_translateFunctional,
    ← (Homeomorph.addRight fun _ : Fin k => x).isCompact_preimage]
  have h := hF j _ ((Homeomorph.addRight x).isCompact_preimage.2 hC)
  refine (iff_of_eq (congrArg IsCompact (Set.ext fun y => ?_))).2 h
  simp

theorem HasCompactSupportIn.translateFunctional {F : Functional E k}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hF : HasCompactSupportIn F U)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasCompactSupportIn (translateFunctional x F) ((fun y => y - x) ⁻¹' U) := by
  obtain ⟨C, hCU, hC, h⟩ := hF
  refine ⟨(fun y => y - x) ⁻¹' C, preimage_mono hCU,
    (Homeomorph.subRight x).isCompact_preimage.2 hC, ?_⟩
  rw [distSupport_translateFunctional]
  exact fun y hy j _ => h hy j trivial

/-- **Contractions and translations.** -/
theorem contract_translateFunctional (x : EuclideanSpace ℝ (Fin n)) (P : Kernel E 2)
    (F : Functional E (2 + m)) :
    contract P (translateFunctional x F) = translateFunctional x (contract (shiftKernel x P) F) :=
  rfl

/-- **Tensor products and translations.** -/
theorem tensor_translateFunctional (x : EuclideanSpace ℝ (Fin n)) (F : Functional E k)
    (G : Functional E l) : tensor (translateFunctional x F) (translateFunctional x G) =
      translateFunctional x (tensor F G) := by
  funext s
  refine congrArg F (funext fun y => funext fun α => congrArg G (funext fun z => funext fun β =>
    congrArg ((-1 : ℝ) ^ (E.wordDegree α * E.wordDegree β) * ·) ?_))
  exact congrFun (congrArg s (funext fun i => (append_add_const y z x i).symm)) _

/-- **Cross terms and translations.** -/
theorem crossContract_translateFunctional (x : EuclideanSpace ℝ (Fin n)) (P : Kernel E 2)
    (F : Functional E (1 + k)) (G : Functional E (1 + l)) :
    crossContract P (translateFunctional x F) (translateFunctional x G) =
      translateFunctional x (crossContract (shiftKernel x P) F G) := by
  funext w
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun π _ => ?_)
  rw [tensor_translateFunctional]
  rfl

/-- The translation of a series. -/
def translateSeries (x : EuclideanSpace ℝ (Fin n)) (A : Series E) : Series E :=
  fun i k => translateFunctional x (A i k)

theorem seriesCross_translateSeries (x : EuclideanSpace ℝ (Fin n)) (P : Kernel E 2)
    (A B : Series E) (i : ℕ) : seriesCross P (translateSeries x A) (translateSeries x B) i m =
      translateFunctional x (seriesCross (shiftKernel x P) A B i m) := by
  funext w
  simp only [seriesCross, jetCross, Finset.sum_apply, castFunctional, translateSeries,
    translateFunctional, crossContract_translateFunctional]
  rfl

theorem hbarShift_contract_translateSeries (x : EuclideanSpace ℝ (Fin n)) (P : Kernel E 2)
    (A : Series E) (i : ℕ) : hbarShift (fun _ => contract P) (translateSeries x A) i m =
      translateFunctional x (hbarShift (fun _ => contract (shiftKernel x P)) A i m) := by
  cases i <;> rfl

theorem hbarShift_bvLaplacian_translateSeries (x : EuclideanSpace ℝ (Fin n)) (K : Kernel E 2)
    (A : Series E) (i : ℕ) : hbarShift (fun _ => bvLaplacian K) (translateSeries x A) i m =
      translateFunctional x (hbarShift (fun _ => bvLaplacian (shiftKernel x K)) A i m) := by
  cases i <;> rfl

theorem translateSeries_translateSeries (x y : EuclideanSpace ℝ (Fin n)) (A : Series E) :
    translateSeries x (translateSeries y A) = translateSeries (x + y) A :=
  funext fun _ => funext fun _ => translateFunctional_translateFunctional x y _

theorem translateSeries_zero (A : Series E) : translateSeries 0 A = A :=
  funext fun _ => funext fun _ => translateFunctional_zero _

theorem seriesMul_translateSeries (x : EuclideanSpace ℝ (Fin n)) (A B : Series E) :
    seriesMul (translateSeries x A) (translateSeries x B) = translateSeries x (seriesMul A B) := by
  funext i m w
  simp only [seriesMul, jetMul, shuffleProduct, Finset.sum_apply, castFunctional, translateSeries,
    translateFunctional, tensor_translateFunctional]
  rfl

end BVTheory
