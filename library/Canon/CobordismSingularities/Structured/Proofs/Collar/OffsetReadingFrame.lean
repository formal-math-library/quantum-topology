import Canon.CobordismSingularities.Proofs.Excision.Product.ColourSplit
import Canon.CobordismSingularities.Proofs.Excision.Product.NormalDefect
import Canon.CobordismSingularities.Structured.Proofs.Excision.Walls
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart

/-!
# The components of a vector on the box of a frame

A frame of `n - k` independent vectors with heights in the first `N` coordinates combines the
components of the box from the direction `k` on injectively.  The components of the orthogonal
projection of a vector of the chart to the span of the frame vary continuously with the frame.

## Main definitions

* `CobordismSingularities.Collar.boxTail n k`: the components from the direction `k` on.
* `CobordismSingularities.Collar.boxMap N k v`: their combinations in the chart.
* `CobordismSingularities.Collar.boxCoeff N k v`: the components of the projection.

## Main results

* `boxCoeff_boxComb`, `boxCoeff_eq_zero`, `boxCoeff_normal`, `continuousAt_boxCoeff`.
-/

open Set Canon.Bordism
open CobordismSingularities.Product (dotForm dotForm_apply dotForm_self_pos normalPairing
  isInvertible_normalPairing isOpen_setOf_isInvertible_normalPairing)
open CobordismSingularities.Structured.Excision (boxComb boxCombₗ boxFrame)

noncomputable section

namespace CobordismSingularities.Collar

variable {n k N : ℕ}

/-- The components of the box from the direction `k` on. -/
def boxTail (n k : ℕ) : (Fin (n - k) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun d ↦
    if h : k ≤ (d : ℕ) then
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - k) ↦ ℝ) ⟨d - k, by omega⟩
    else 0

/-- There are none before `k`. -/
theorem boxTail_apply_of_lt (t : Fin (n - k) → ℝ) {d : Fin n} (hd : (d : ℕ) < k) :
    boxTail n k t d = 0 := by
  simp [boxTail, hd.not_ge]

/-- Components without those before `k` come from the tail. -/
theorem exists_boxTail_eq {b : Fin n → ℝ} (hb : ∀ d : Fin n, (d : ℕ) < k → b d = 0) :
    ∃ t, boxTail n k t = b := by
  refine ⟨fun q ↦ b ⟨q + k, by omega⟩, funext fun d ↦ ?_⟩
  by_cases h : k ≤ (d : ℕ)
  · simp [boxTail, h, show (d : ℕ) - k + k = d by omega]
  · simp [boxTail, h, hb d (not_le.1 h)]

/-- The combinations of the box of a frame in the chart. -/
def boxMap (N k : ℕ) (v : Fin n → Ambient n) :
    (Fin (n - k) → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap ((projLinear n N).toLinearMap.comp
    ((boxCombₗ (k + 1) v).comp (boxTail n k).toLinearMap))

/-- The combinations. -/
theorem boxMap_apply (v : Fin n → Ambient n) (t : Fin (n - k) → ℝ) :
    boxMap N k v t = projLinear n N (boxComb (k + 1) v (boxTail n k t)) :=
  rfl

/-- The components on the box of the orthogonal projection to the combinations. -/
def boxCoeff (N k : ℕ) (v : Fin n → Ambient n) :
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (boxTail n k).comp
    (((normalPairing (dotForm (Fin N) (Fin n)) (boxMap N k v)).comp (boxMap N k v)).inverse.comp
      (normalPairing (dotForm (Fin N) (Fin n)) (boxMap N k v)))

/-- They begin at `k`. -/
theorem boxCoeff_apply_of_lt (v : Fin n → Ambient n) (w : (Fin N → ℝ) × (Fin n → ℝ)) {d : Fin n}
    (hd : (d : ℕ) < k) : boxCoeff N k v w d = 0 :=
  boxTail_apply_of_lt _ hd

/-- The combinations are in the span of the frame. -/
theorem boxComb_mem_span (v : Fin n → Ambient n) (b : Fin n → ℝ) :
    boxComb (k + 1) v b ∈ Submodule.span ℝ (range v) := by
  refine Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ ?_
  simp only [boxFrame]
  split_ifs <;> first | exact Submodule.subset_span (mem_range_self _) | exact zero_mem _

variable {v : Fin n → Ambient n} (hk : k < n) (hzero : ∀ d : Fin n, n - k ≤ (d : ℕ) → v d = 0)
include hk hzero

/-- The span of the frame is that of the combinations. -/
theorem exists_boxComb_eq {W : Ambient n} (hW : W ∈ Submodule.span ℝ (range v)) :
    ∃ t, boxComb (k + 1) v (boxTail n k t) = W := by
  suffices hle : Submodule.span ℝ (range v) ≤
      LinearMap.range ((boxCombₗ (k + 1) v).comp (boxTail n k).toLinearMap) from hle hW
  refine Submodule.span_le.2 (range_subset_iff.2 fun d ↦ ?_)
  by_cases hd : n - k ≤ (d : ℕ)
  · rw [hzero d hd]
    exact zero_mem _
  · obtain ⟨d', hd'k, hd'⟩ : ∃ d' : Fin n, k ≤ (d' : ℕ) ∧ boxFrame (k + 1) v d' = v d := by
      by_cases h : (d : ℕ) = n - (k + 1)
      · exact ⟨⟨k, hk⟩, le_rfl, by simp [boxFrame, ← h]⟩
      · refine ⟨⟨d + (k + 1), by omega⟩, by simp only; omega, ?_⟩
        simp [boxFrame]
    obtain ⟨t, ht⟩ := exists_boxTail_eq (k := k) (b := Pi.single d' 1) fun e he ↦
      Pi.single_eq_of_ne (fun h ↦ by subst h; omega) _
    refine ⟨t, ?_⟩
    show boxComb (k + 1) v (boxTail n k t) = v d
    rw [ht, ← hd', boxComb, Finset.sum_eq_single d' (fun e _ he ↦ by simp [he]) (by simp)]
    simp

variable (hli : LinearIndependent ℝ fun d : Fin (n - k) ↦ v (d.castLE (Nat.sub_le n k)))
  (hN : ∀ (d : Fin n) q, N ≤ q → (v d).1 q = 0)
include hli hN

/-- **The combinations determine the components.** -/
theorem boxMap_injective : Function.Injective (boxMap N k v) := by
  set L := (boxCombₗ (k + 1) v).comp (boxTail n k).toLinearMap
  have hrange : LinearMap.range L =
      Submodule.span ℝ (range fun d : Fin (n - k) ↦ v (d.castLE (Nat.sub_le n k))) := by
    refine le_antisymm ?_ (Submodule.span_le.2 (range_subset_iff.2 fun d ↦ ?_))
    · rintro _ ⟨t, rfl⟩
      refine Submodule.span_le.2 (range_subset_iff.2 fun d ↦ ?_)
        (boxComb_mem_span (k := k) v (boxTail n k t))
      by_cases hd : n - k ≤ (d : ℕ)
      · rw [hzero d hd]
        exact zero_mem _
      · exact Submodule.subset_span ⟨⟨d, not_le.1 hd⟩, rfl⟩
    · obtain ⟨t, ht⟩ := exists_boxComb_eq hk hzero (Submodule.subset_span (mem_range_self _))
      exact ⟨t, ht⟩
  have hker : LinearMap.ker L = ⊥ := by
    have h := L.finrank_range_add_finrank_ker
    rw [hrange, finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun] at h
    exact Submodule.finrank_eq_zero.1 (by omega)
  intro t t' h
  refine LinearMap.ker_eq_bot.1 hker ?_
  have hincl : ∀ W ∈ Submodule.span ℝ (range v), inclLinear n N (projLinear n N W) = W :=
    fun W hW ↦ LinearMap.eqOn_span
      (f := ((inclLinear n N).comp (projLinear n N)).toLinearMap) (g := LinearMap.id) (s := range v)
      (fun W' hW' ↦ by
        obtain ⟨d, rfl⟩ := hW'
        exact Prod.ext (funext fun q ↦ by
          by_cases hq : q < N
          · simp [inclLinear, projLinear, hq]
          · simp [inclLinear, projLinear, hq, hN d q (not_lt.1 hq)]) rfl) hW
  show boxComb (k + 1) v (boxTail n k t) = boxComb (k + 1) v (boxTail n k t')
  exact (hincl _ (boxComb_mem_span v _)).symm.trans
    ((congrArg (inclLinear n N) h).trans (hincl _ (boxComb_mem_span v _)))

/-- The components of a combination. -/
theorem boxCoeff_boxComb {b : Fin n → ℝ} (hb : ∀ d : Fin n, (d : ℕ) < k → b d = 0) :
    boxCoeff N k v (projLinear n N (boxComb (k + 1) v b)) = b := by
  obtain ⟨t, rfl⟩ := exists_boxTail_eq hb
  obtain ⟨e, he⟩ := isInvertible_normalPairing (β := dotForm (Fin N) (Fin n))
    dotForm_self_pos (boxMap_injective hk hzero hli hN)
  rw [← boxMap_apply]
  simp only [boxCoeff, ContinuousLinearMap.comp_apply, ← he, ContinuousLinearMap.inverse_equiv]
  congr 1
  rw [show normalPairing (dotForm (Fin N) (Fin n)) (boxMap N k v) (boxMap N k v t) = e t from
    (DFunLike.congr_fun he t).symm]
  exact e.symm_apply_apply t

omit hk hzero hli hN in
/-- A normal vector has no components. -/
theorem boxCoeff_eq_zero {w : (Fin N → ℝ) × (Fin n → ℝ)}
    (hw : ∀ b : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < k → b d = 0) →
      dotForm (Fin N) (Fin n) w (projLinear n N (boxComb (k + 1) v b)) = 0) :
    boxCoeff N k v w = 0 := by
  have hp : normalPairing (dotForm (Fin N) (Fin n)) (boxMap N k v) w = 0 :=
    ContinuousLinearMap.ext fun t ↦ by
      show dotForm (Fin N) (Fin n) (boxMap N k v t) w = 0
      rw [← hw _ fun d hd ↦ boxTail_apply_of_lt t hd, boxMap_apply, dotForm_apply, dotForm_apply]
      simp only [mul_comm]
  simp [boxCoeff, hp]

/-- The rest after the projection is normal. -/
theorem boxCoeff_normal (w : (Fin N → ℝ) × (Fin n → ℝ)) {W : Ambient n}
    (hW : W ∈ Submodule.span ℝ (range v)) :
    dotForm (Fin N) (Fin n) (w - projLinear n N (boxComb (k + 1) v (boxCoeff N k v w)))
      (projLinear n N W) = 0 := by
  obtain ⟨t, rfl⟩ := exists_boxComb_eq hk hzero hW
  obtain ⟨e, he⟩ := isInvertible_normalPairing (β := dotForm (Fin N) (Fin n))
    dotForm_self_pos (boxMap_injective hk hzero hli hN)
  have h := Product.pairing_normalProj (h := ⟨e, he⟩) w
  have := DFunLike.congr_fun h t
  rw [dotForm_apply]
  refine Eq.trans ?_ this
  show _ = dotForm (Fin N) (Fin n) (boxMap N k v t) _
  rw [dotForm_apply]
  simp only [mul_comm]
  rfl

/-- **The components vary continuously with the frame.** -/
theorem continuousAt_boxCoeff : ContinuousAt (boxCoeff N k) v := by
  have hD : Continuous fun v : Fin n → Ambient n ↦ boxMap N k v := by
    refine continuous_clm_apply.2 fun t ↦ (projLinear n N).continuous.comp ?_
    show Continuous fun v : Fin n → Ambient n ↦ boxComb (k + 1) v (boxTail n k t)
    refine continuous_finsetSum _ fun d _ ↦ ?_
    have hfd : Continuous fun v : Fin n → Ambient n ↦ boxFrame (k + 1) v d := by
      simp only [boxFrame]
      split_ifs <;> fun_prop
    exact Continuous.smul (f := fun _ ↦ boxTail n k t d) continuous_const hfd
  have hp : Continuous fun D : (Fin (n - k) → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) ↦
      normalPairing (dotForm (Fin N) (Fin n)) D :=
    Continuous.clm_comp (g := fun D ↦ ((ContinuousLinearMap.compL ℝ (Fin (n - k) → ℝ)
        ((Fin N → ℝ) × (Fin n → ℝ)) ℝ).flip D))
      (f := fun _ ↦ (dotForm (Fin N) (Fin n)).flip)
      (ContinuousLinearMap.continuous _) continuous_const
  have hinv := isInvertible_normalPairing (β := dotForm (Fin N) (Fin n))
    dotForm_self_pos (boxMap_injective hk hzero hli hN)
  have hP : Continuous fun v : Fin n → Ambient n ↦
      normalPairing (dotForm (Fin N) (Fin n)) (boxMap N k v) := hp.comp hD
  have hG : Continuous fun v : Fin n → Ambient n ↦
      (normalPairing (dotForm (Fin N) (Fin n)) (boxMap N k v)).comp (boxMap N k v) :=
    hP.clm_comp hD
  have hI : ContinuousAt (fun v : Fin n → Ambient n ↦
      ((normalPairing (dotForm (Fin N) (Fin n)) (boxMap N k v)).comp (boxMap N k v)).inverse) v :=
    ContinuousAt.comp' (g := ContinuousLinearMap.inverse)
      (hinv.contDiffAt_map_inverse (n := 0)).continuousAt hG.continuousAt
  exact continuousAt_const.clm_comp (hI.clm_comp hP.continuousAt)

end CobordismSingularities.Collar
