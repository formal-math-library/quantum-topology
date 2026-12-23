/-
Values of operations on the dual basis.
-/
import Canon.Lemmas.BorderedKnot.Duality.Lifting
import Canon.Lemmas.BorderedKnot.Duality.Retraction

/-!
# Values of operations on the dual basis

The structure equation of a bimodule, read on an element of the dual basis, says that the
derivative of the value, the values on the elements whose derivative it is and the products of the
values on its splittings add up to zero.  A value comes from lists with the same weights and
degree.

## Main results

* `BorderedKnot.Duality.kappa_structure`: the equation.
* `BorderedKnot.Duality.of_coeff_kappa`: where a value comes from.
* `BorderedKnot.Duality.kappa_eq_op`: an element with one word.
* `BorderedKnot.Duality.exists_dualBasis`: elements without stuck points are in the dual basis.
-/

namespace BorderedKnot.Duality

open SliceAlgebra PureElement DAOperations DualBasis Coefficients

variable {m k m₂ k₂ : ℕ} {S S₂ : Finset ℕ} {X : DAOperations m₂ k₂ S₂ m k S}

/-- The structure equation on the dual basis. -/
theorem kappa_structure (hX : X.IsDABimodule) (x y : X.Gen) (ξ : DualBasis m k S) :
    differential (kappa (retraction m k S) X.op x ξ y) +
      Finsupp.linearCombination (ZMod 2) (fun η => kappa (retraction m k S) X.op x η y)
        (dual ξ) +
      matMul cut (kappa (retraction m k S) X.op) (kappa (retraction m k S) X.op) x ξ y = 0 := by
  have h1 : evalAt (boundary X.op + compose X.op X.op) x y (incl ξ) = 0 := by
    rw [structure_eq_family hX]
    simp [evalAt, Finsupp.linearCombination_apply]
  rw [evalAt_add] at h1
  have hμ : Finsupp.single ξ (1 : ZMod 2) ∈ dualSpace ξ.start ξ.stop ξ.weight := fun η hη => by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hη)
    exact η.isPiece_self
  have hsingle : ∀ {Y : Type _} (g : DualBasis m k S → Y →₀ ZMod 2),
      spread g (Finsupp.single ξ 1) = g ξ := fun g => by simp [spread]
  have h2 : evalAt (boundary X.op) x y (incl ξ) =
      differential (kappa (retraction m k S) X.op x ξ y) +
        Finsupp.linearCombination (ZMod 2) (fun η => kappa (retraction m k S) X.op x η y)
          (dual ξ) := by
    have e := (spread_barD_incl hμ).2
    rw [hsingle, hsingle] at e
    have hadd : ∀ v : List (PureElement m k S) →₀ ZMod 2, evalAt (boundary X.op) x y v =
        differential (evalAt X.op x y v) +
          evalAt X.op x y (spread (barD mulCoef diffCoef) v) := fun v => by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add u w hu hw =>
        rw [map_add, hu, hw, map_add, map_add, map_add, map_add]
        abel
      | single w r => simp [evalAt, boundary, spread, map_smul]
    rw [hadd, e]
    exact congrArg (_ + ·) (evalAt_spread X.op x y incl (dual ξ))
  rw [h2] at h1
  have h3 : evalAt (compose X.op X.op) x y (incl ξ) =
      matMul cut (kappa (retraction m k S) X.op) (kappa (retraction m k S) X.op) x ξ y :=
    congrFun₃ (kappa_compose (R := retraction m k S) splits_retraction X.op X.op) x ξ y
  rwa [h3] at h1

/-- A term of a value comes from a word of the element. -/
theorem of_coeff_kappa (hX : X.IsDABimodule) {x y : X.Gen} {ξ : DualBasis m k S}
    {b : PureElement m₂ k₂ S₂} (h : coeff (kappa (retraction m k S) X.op x ξ y) b ≠ 0) :
    ∃ w, IsWord ξ.start w ξ.stop ∧ coeff (wordMap w) ξ.elem ≠ 0 ∧ coeff (X.op x w y) b ≠ 0 ∧
      (∀ t, inputWeight w t = ξ.elem.totalWeight t) ∧
      b.maslov + X.maslov y = X.maslov x - ξ.elem.maslov - 1 := by
  change coeff (Finsupp.linearCombination (ZMod 2) (fun w => X.op x w y) (incl ξ)) b ≠ 0 at h
  rw [Finsupp.linearCombination_apply, Finsupp.sum, coeff_eq, map_sum,
    Finsupp.finsetSum_apply] at h
  obtain ⟨w, hw, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hne
  have hb : coeff (X.op x w y) b ≠ 0 := right_ne_zero_of_mul hne
  have hw' := Finsupp.mem_support_iff.1 hw
  rw [incl_apply] at hw'
  split_ifs at hw' with hword
  · have hdeg := wordDegree_of_coeff hw'
    have hmas := hX.maslov_op x w y b hb
    refine ⟨w, hword, hw', hb, data_of_coeff_wordMap hw', ?_⟩
    simp only [wordDegree] at hdeg
    omega
  · exact absurd rfl hw'

/-- The value on an element with one word. -/
theorem kappa_eq_op {x y : X.Gen} {ξ : DualBasis m k S} {w₀ : List (PureElement m k S)}
    (h : ∀ w, IsWord ξ.start w ξ.stop → coeff (wordMap w) ξ.elem ≠ 0 → w = w₀) :
    kappa (retraction m k S) X.op x ξ y = X.op x w₀ y := by
  have h2 : ∀ r : ZMod 2, r ≠ 0 → r = 1 := by decide
  have hincl : incl ξ = Finsupp.single w₀ 1 := by
    obtain ⟨w, hw, hc⟩ := ξ.realisable
    obtain rfl := h w hw hc
    refine Finsupp.ext fun v => ?_
    rw [incl_apply]
    by_cases hv : v = w
    · subst hv
      rw [if_pos hw, Finsupp.single_eq_same]
      exact h2 _ hc
    · rw [Finsupp.single_eq_of_ne hv]
      split_ifs with hv'
      · exact by_contra fun hne => hv (h v hv' hne)
      · rfl
  change Finsupp.linearCombination (ZMod 2) (fun w => X.op x w y) (incl ξ) = _
  rw [hincl, Finsupp.linearCombination_single, one_smul]

/-- A pure element without stuck points between complements is in the dual basis. -/
theorem exists_dualBasis {x y : IdemState m k} {p : DualElement m k S} (hl : p.left = x.compl)
    (hr : p.right = y.compl) (hns : ∀ t, ¬ IsStuck p t) :
    ∃ ξ : DualBasis m k S, ξ.start = x ∧ ξ.stop = y ∧ ξ.elem = p :=
  ⟨⟨x, y, p, hl, hr, exists_word_of_not_isStuck hl hr hns⟩, rfl, rfl, rfl⟩

/-- The products over the splittings, over a set that holds all the terms. -/
theorem matMul_eq_sum (f : X.Gen → DualBasis m k S → X.Gen → SliceAlgebra m₂ k₂ S₂) {x y : X.Gen}
    {ξ : DualBasis m k S} (s : Finset (DualBasis m k S × DualBasis m k S))
    (hcut : ∀ q ∈ s, cut ξ q ≠ 0)
    (h : ∀ q, cut ξ q ≠ 0 → ∀ z, f x q.1 z * f z q.2 y ≠ 0 → q ∈ s) :
    matMul cut f f x ξ y = ∑ q ∈ s, ∑ z, f x q.1 z * f z q.2 y := by
  have h2 : ∀ r : ZMod 2, r ≠ 0 → r = 1 := by decide
  rw [matMul, Finsupp.linearCombination_apply, Finsupp.sum]
  refine (Finset.sum_subset (s₁ := s) (fun q hq => Finsupp.mem_support_iff.2 (hcut q hq))
    fun q hq hq' => ?_).symm.trans (Finset.sum_congr rfl fun q hq => ?_)
  · by_contra hne
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (right_ne_zero_of_smul hne)
    exact hq' (h q (Finsupp.mem_support_iff.1 hq) z hz)
  · rw [h2 _ (hcut q hq), one_smul]

end BorderedKnot.Duality
