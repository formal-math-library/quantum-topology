/-
The homotopy formula of a translation, up to the boundary of a convex set.
-/
import Canon.Lemmas.Analysis.ConvexPrimitive

/-!
# The homotopy formula of a translation

On a convex set `S` carried into itself by the translation by `u`, a form of positive degree
closed within `S` changes under the translation by the exterior derivative of its translation
primitive, the integral over `t` from `0` to `1` of the form at `x + t u` with `u` inserted in the
first place.

## Main results

* `ConvexPrimitive.contDiffOn_translationPrimitive`
* `ConvexPrimitive.extDerivWithin_translationPrimitive`
-/

open Set MeasureTheory Filter
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ConvexPrimitive

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The translation primitive of a form `β` of degree `k + 1` along the vector `w`. -/
def translationPrimitive (w : E) (β : E → E [⋀^Fin (k + 1)]→L[ℝ] V) (x : E) :
    E [⋀^Fin k]→L[ℝ] V :=
  ∫ t in (0 : ℝ)..1, (β (x + t • w)).curryLeft w

variable {w : E} {β : E → E [⋀^Fin (k + 1)]→L[ℝ] V}

/-- A convex set carried into itself by a translation contains the segments of the translation. -/
theorem add_smul_mem_of_translation (hS : Convex ℝ S) (hw : ∀ x ∈ S, x + w ∈ S) {x : E}
    (hx : x ∈ S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : x + t • w ∈ S :=
  hS.add_smul_mem hx (hw x hx) ht

/-- The integrand of the translation primitive of a smooth form is smooth. -/
theorem contDiffOn_translationIntegrand (hS : Convex ℝ S) (hw : ∀ x ∈ S, x + w ∈ S)
    (hβ : ContDiffOn ℝ ∞ β S) :
    ContDiffOn ℝ ∞ (fun y : E × ℝ => (β (y.1 + y.2 • w)).curryLeft w)
      (S ×ˢ Icc (0 : ℝ) 1) := by
  have hγ : ContDiff ℝ ∞ fun y : E × ℝ => y.1 + y.2 • w := by fun_prop
  refine ContDiffOn.clm_apply ?_ contDiffOn_const
  exact (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := V)
    (n := k)).toContinuousLinearMap.contDiff.comp_contDiffOn
      (hβ.comp hγ.contDiffOn fun y hy => add_smul_mem_of_translation hS hw hy.1 hy.2)

/-- The translation primitive of a smooth form is smooth. -/
theorem contDiffOn_translationPrimitive (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S)
    (hw : ∀ x ∈ S, x + w ∈ S) (hβ : ContDiffOn ℝ ∞ β S) :
    ContDiffOn ℝ ∞ (translationPrimitive w β) S :=
  contDiffOn_parametric_integral hS hu (contDiffOn_translationIntegrand hS hw hβ)

variable [CompleteSpace V]

/-- The value of the translation primitive on vectors is the integral of the values. -/
theorem translationPrimitive_apply (hS : Convex ℝ S) (hw : ∀ x ∈ S, x + w ∈ S)
    (hβ : ContDiffOn ℝ ∞ β S) {x : E} (hx : x ∈ S) (v : Fin k → E) :
    translationPrimitive w β x v = ∫ t in (0 : ℝ)..1, β (x + t • w) (Matrix.vecCons w v) := by
  have hint : IntervalIntegrable (fun t => (β (x + t • w)).curryLeft w) volume 0 1 :=
    ((contDiffOn_translationIntegrand hS hw hβ).continuousOn.comp
      (by fun_prop : Continuous fun t : ℝ => (x, t)).continuousOn
      fun t ht => ⟨hx, ht⟩).intervalIntegrable_of_Icc zero_le_one
  exact ((ContinuousAlternatingMap.apply ℝ E V v).intervalIntegral_comp_comm hint).symm

/-- **The homotopy formula of a translation.**  For a form closed within a convex set carried
into itself by the translation by `w`, the exterior derivative within the set of the translation
primitive is the difference of the translate and the form. -/
theorem extDerivWithin_translationPrimitive (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S)
    (hw : ∀ x ∈ S, x + w ∈ S) (hβ : ContDiffOn ℝ ∞ β S)
    (hc : ∀ x ∈ S, extDerivWithin β S x = 0) {x : E} (hx : x ∈ S) :
    extDerivWithin (translationPrimitive w β) S x = β (x + w) - β x := by
  set W : Set (E × ℝ) := S ×ˢ Icc (0 : ℝ) 1
  set f : E × ℝ → E [⋀^Fin k]→L[ℝ] V := fun y => (β (y.1 + y.2 • w)).curryLeft w
  have hfW : ContDiffOn ℝ ∞ f W := contDiffOn_translationIntegrand hS hw hβ
  have huW : UniqueDiffOn ℝ W := hu.prod (uniqueDiffOn_Icc zero_lt_one)
  set L : (E [⋀^Fin (k + 1)]→L[ℝ] V) →L[ℝ] E [⋀^Fin k]→L[ℝ] V :=
    (ContinuousLinearMap.apply ℝ (E [⋀^Fin k]→L[ℝ] V) w).comp
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := V)
        (n := k)).toContinuousLinearMap
  have hK := hasFDerivWithinAt_integral hS hu (hfW.of_le (by simp)) hx
  set F' : ℝ → E →L[ℝ] E [⋀^Fin k]→L[ℝ] V := fun t =>
    (fderivWithin ℝ f W (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hF'c : ContinuousOn F' (Icc 0 1) :=
    (((hfW.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderivWithin huW le_rfl).comp
      (by fun_prop : Continuous fun t : ℝ => (x, t)).continuousOn
      fun t ht => ⟨hx, ht⟩).clm_comp continuousOn_const
  set γ : ℝ → E := fun t => x + t • w
  have hγm : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht => add_smul_mem_of_translation hS hw hx ht
  -- the derivative of the integrand in the parameter
  have hF'v : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (h : E) (v : Fin k → E),
      F' t h v = fderivWithin ℝ β S (γ t) h (Matrix.vecCons w v) := by
    intro t ht h v
    have h1 : HasFDerivWithinAt (fun y : E => y + t • w) (ContinuousLinearMap.id ℝ E) S x :=
      ((hasFDerivAt_id x).add_const (t • w)).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun y : E => L (β (y + t • w)))
        (L.comp ((fderivWithin ℝ β S (γ t)).comp (ContinuousLinearMap.id ℝ E))) S x :=
      L.hasFDerivAt.comp_hasFDerivWithinAt x
        (((hβ.differentiableOn (by simp)) _ (hγm t ht)).hasFDerivWithinAt.comp x h1
          fun y hy => add_smul_mem_of_translation hS hw hy ht)
    have hd : HasFDerivWithinAt f (fderivWithin ℝ f W (x, t)) W (x, t) :=
      ((hfW.differentiableOn (by simp)) (x, t) ⟨hx, ht⟩).hasFDerivWithinAt
    have hd' : HasFDerivWithinAt (fun y : E => f (y, t)) (F' t) S x :=
      HasFDerivWithinAt.comp (g := f) x hd (hasFDerivAt_prodMk_left x t).hasFDerivWithinAt
        fun y hy => show (y, t) ∈ W from ⟨hy, ht⟩
    rw [(hu x hx).eq hd' h2]
    rfl
  ext v
  set Φ : ℝ → V := fun t => β (γ t) v with hΦ
  set Φ' : ℝ → V :=
    fun t => ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • F' t (v i) (Fin.removeNth i v) with hΦ'
  have hint : IntervalIntegrable F' volume 0 1 := hF'c.intervalIntegrable_of_Icc zero_le_one
  have hsm : ∀ i : Fin (k + 1), ContinuousOn
      (fun t => (-1 : ℤ) ^ (i : ℕ) • F' t (v i) (Fin.removeNth i v)) (Icc 0 1) := fun i =>
    (continuous_const_smul ((-1 : ℤ) ^ (i : ℕ))).comp_continuousOn
      ((ContinuousAlternatingMap.apply ℝ E V (Fin.removeNth i v)).continuous.comp_continuousOn
        (hF'c.clm_apply continuousOn_const))
  have hfd : fderivWithin ℝ (translationPrimitive w β) S x = ∫ t in (0 : ℝ)..1, F' t :=
    hK.fderivWithin (hu x hx)
  rw [extDerivWithin, hfd, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have hev : ∀ i : Fin (k + 1),
      (-1 : ℤ) ^ (i : ℕ) • (∫ t in (0 : ℝ)..1, F' t) (v i) (Fin.removeNth i v) =
        ∫ t in (0 : ℝ)..1, (-1 : ℤ) ^ (i : ℕ) • F' t (v i) (Fin.removeNth i v) := fun i => by
    have h := (((ContinuousAlternatingMap.apply ℝ E V (Fin.removeNth i v)).comp
      (ContinuousLinearMap.apply ℝ (E [⋀^Fin k]→L[ℝ] V) (v i))).intervalIntegral_comp_comm
        hint).symm
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousAlternatingMap.apply_apply] at h
    simp only [← Int.cast_smul_eq_zsmul ℝ, intervalIntegral.integral_smul, h]
  simp only [hev]
  rw [← intervalIntegral.integral_finsetSum fun (i : Fin (k + 1)) _ =>
    (hsm i).intervalIntegrable_of_Icc zero_le_one]
  show ∫ t in (0 : ℝ)..1, Φ' t = _
  have hΦ'c : ContinuousOn Φ' (Icc 0 1) := continuousOn_finsetSum _ fun i _ => hsm i
  have hΦc : ContinuousOn Φ (Icc 0 1) :=
    (ContinuousAlternatingMap.apply ℝ E V v).continuous.comp_continuousOn
      (hβ.continuousOn.comp (by fun_prop : Continuous γ).continuousOn hγm)
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ (Φ' t) t := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have h1 : HasDerivWithinAt γ w (Icc 0 1) t := by
      simpa [γ] using ((((hasDerivAt_id t).smul_const w).const_add x).hasDerivWithinAt)
    have h2 : HasDerivWithinAt Φ (fderivWithin ℝ β S (γ t) w v) (Icc 0 1) t :=
      (ContinuousAlternatingMap.apply ℝ E V v).hasFDerivAt.comp_hasDerivWithinAt t
        (((hβ.differentiableOn (by simp)) _ (hγm t ht')).hasFDerivWithinAt.comp_hasDerivWithinAt
          t h1 hγm)
    refine (h2.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).congr_deriv ?_
    have hc' := congrArg (fun η : E [⋀^Fin (k + 2)]→L[ℝ] V => η (Matrix.vecCons w v))
      (hc _ (hγm t ht'))
    simp only [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      Fin.sum_univ_succ (n := k + 1)] at hc'
    simp only [Matrix.cons_val_zero, Fin.val_zero, pow_zero, one_smul,
      Matrix.cons_val_succ, Fin.val_succ] at hc'
    have hrem : ∀ i : Fin (k + 1), Fin.removeNth i.succ (Matrix.vecCons w v) =
        Matrix.vecCons w (Fin.removeNth i v) := fun i => by
      funext j
      refine Fin.cases ?_ (fun l => ?_) j <;> simp [Fin.removeNth]
    have hzero : Fin.removeNth (0 : Fin (k + 2)) (Matrix.vecCons w v) = v := by
      simp [Fin.removeNth_zero]
    rw [hzero] at hc'
    simp only [hrem, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib] at hc'
    simp only [hΦ', hF'v t ht']
    exact add_neg_eq_zero.1 hc'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΦc hderiv
    (hΦ'c.intervalIntegrable_of_Icc zero_le_one)]
  simp [hΦ, γ]

end ConvexPrimitive
