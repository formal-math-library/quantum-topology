/-
The Poincaré lemma on convex sets, up to the boundary.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Canon.Lemmas.Analysis.ParametricIntegralOn

/-!
# Cone primitives on convex sets

On a convex set `S` with unique derivatives, which may contain points of its boundary, a smooth
form of positive degree whose exterior derivative within `S` vanishes is the exterior derivative
within `S` of its cone primitive about any point `p` of `S`.  When `p` lies on the kernel of a
linear functional, the cone primitive of a form which vanishes on the vectors of that kernel at
the points of that kernel does so too.

## Main results

* `ConvexPrimitive.extDerivWithin_conePrimitive`: the Poincaré lemma.
* `ConvexPrimitive.conePrimitive_eq_zero`: the relative condition is kept.
-/

open Set MeasureTheory Filter Metric
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ConvexPrimitive

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The cone primitive about `p` of a form `β` of degree `k + 1`: the integral over `t` from `0` to
`1` of `t ^ k` times the value of `β` at `p + t (x - p)` with `x - p` inserted in the first
place. -/
def conePrimitive (p : E) (β : E → E [⋀^Fin (k + 1)]→L[ℝ] V) (x : E) : E [⋀^Fin k]→L[ℝ] V :=
  ∫ t in (0 : ℝ)..1, t ^ k • (β (p + t • (x - p))).curryLeft (x - p)

variable {p : E} {β : E → E [⋀^Fin (k + 1)]→L[ℝ] V}

/-- The integrand of the cone primitive of a smooth form is smooth. -/
theorem contDiffOn_coneIntegrand (hS : Convex ℝ S) (hp : p ∈ S) (hβ : ContDiffOn ℝ ∞ β S) :
    ContDiffOn ℝ ∞ (fun y : E × ℝ => y.2 ^ k • (β (p + y.2 • (y.1 - p))).curryLeft (y.1 - p))
      (S ×ˢ Icc (0 : ℝ) 1) := by
  have hγ : ContDiff ℝ ∞ fun y : E × ℝ => p + y.2 • (y.1 - p) := by fun_prop
  refine ContDiffOn.smul (contDiff_snd.pow k).contDiffOn
    (ContDiffOn.clm_apply ?_ (contDiff_fst.sub contDiff_const).contDiffOn)
  exact (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := V)
    (n := k)).toContinuousLinearMap.contDiff.comp_contDiffOn
      (hβ.comp hγ.contDiffOn fun y hy => hS.add_smul_sub_mem hp hy.1 hy.2)

/-- The cone primitive of a smooth form is smooth. -/
theorem contDiffOn_conePrimitive (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S) (hp : p ∈ S)
    (hβ : ContDiffOn ℝ ∞ β S) : ContDiffOn ℝ ∞ (conePrimitive p β) S :=
  contDiffOn_parametric_integral hS hu (contDiffOn_coneIntegrand hS hp hβ)

variable [CompleteSpace V]

/-- **The Poincaré lemma up to the boundary.**  On a convex set, the cone primitive of a form of
positive degree which is closed within the set has the form as exterior derivative within the
set. -/
theorem extDerivWithin_conePrimitive (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S) (hp : p ∈ S)
    (hβ : ContDiffOn ℝ ∞ β S) (hc : ∀ x ∈ S, extDerivWithin β S x = 0) {x : E} (hx : x ∈ S) :
    extDerivWithin (conePrimitive p β) S x = β x := by
  set W : Set (E × ℝ) := S ×ˢ Icc (0 : ℝ) 1
  set f : E × ℝ → E [⋀^Fin k]→L[ℝ] V :=
    fun y => y.2 ^ k • (β (p + y.2 • (y.1 - p))).curryLeft (y.1 - p)
  have hfW : ContDiffOn ℝ ∞ f W := contDiffOn_coneIntegrand hS hp hβ
  have huW : UniqueDiffOn ℝ W := hu.prod (uniqueDiffOn_Icc zero_lt_one)
  set L : (E [⋀^Fin (k + 1)]→L[ℝ] V) →L[ℝ] E →L[ℝ] E [⋀^Fin k]→L[ℝ] V :=
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := V)
      (n := k)).toContinuousLinearMap with hL
  have hK := hasFDerivWithinAt_integral hS hu (hfW.of_le (by simp)) hx
  set F' : ℝ → E →L[ℝ] E [⋀^Fin k]→L[ℝ] V := fun t =>
    (fderivWithin ℝ f W (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hF'c : ContinuousOn F' (Icc 0 1) :=
    (((hfW.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderivWithin huW le_rfl).comp
      (by fun_prop : Continuous fun t : ℝ => (x, t)).continuousOn
      fun t ht => ⟨hx, ht⟩).clm_comp continuousOn_const
  set γ : ℝ → E := fun t => p + t • (x - p)
  -- the derivative of the integrand in the parameter
  have hF'v : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (h : E) (w : Fin k → E), F' t h w =
      t ^ k • β (γ t) (Matrix.vecCons h w) +
        t ^ (k + 1) • fderivWithin ℝ β S (γ t) h (Matrix.vecCons (x - p) w) := by
    intro t ht h w
    have h1 : HasFDerivWithinAt (fun y : E => p + t • (y - p))
        (t • ContinuousLinearMap.id ℝ E) S x :=
      ((((hasFDerivAt_id x).sub_const p).const_smul t).const_add p).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun y : E => L (β (p + t • (y - p))))
        (L.comp ((fderivWithin ℝ β S (γ t)).comp (t • ContinuousLinearMap.id ℝ E))) S x :=
      L.hasFDerivAt.comp_hasFDerivWithinAt x
        (((hβ.differentiableOn (by simp)) _
          (hS.add_smul_sub_mem hp hx ht)).hasFDerivWithinAt.comp x h1
          fun y hy => hS.add_smul_sub_mem hp hy ht)
    have hd := (h2.clm_apply ((hasFDerivAt_id x).sub_const p).hasFDerivWithinAt).const_smul (t ^ k)
    have hd' : HasFDerivWithinAt (fun y : E => f (y, t)) (F' t) S x :=
      ((hfW.differentiableOn (by simp)) (x, t) ⟨hx, ht⟩).hasFDerivWithinAt.comp x
        (hasFDerivAt_prodMk_left x t).hasFDerivWithinAt fun y hy => show (y, t) ∈ W from ⟨hy, ht⟩
    rw [(hu x hx).eq hd' hd]
    simp [hL, pow_succ, smul_smul, γ]
  ext v
  set Φ : ℝ → V := fun t => t ^ (k + 1) • β (γ t) v with hΦ
  set Φ' : ℝ → V :=
    fun t => ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • F' t (v i) (Fin.removeNth i v) with hΦ'
  have hint : IntervalIntegrable F' volume 0 1 := hF'c.intervalIntegrable_of_Icc zero_le_one
  have hcont : ∀ i : Fin (k + 1), ContinuousOn (fun t => F' t (v i) (Fin.removeNth i v))
      (Icc 0 1) := fun i =>
    (ContinuousAlternatingMap.apply ℝ E V (Fin.removeNth i v)).continuous.comp_continuousOn
      (hF'c.clm_apply continuousOn_const)
  have hsm : ∀ i : Fin (k + 1), ContinuousOn
      (fun t => (-1 : ℤ) ^ (i : ℕ) • F' t (v i) (Fin.removeNth i v)) (Icc 0 1) := fun i =>
    (continuous_const_smul ((-1 : ℤ) ^ (i : ℕ))).comp_continuousOn (hcont i)
  have hfd : fderivWithin ℝ (conePrimitive p β) S x = ∫ t in (0 : ℝ)..1, F' t :=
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
    ((continuous_pow (k + 1)).continuousOn).smul
      ((ContinuousAlternatingMap.apply ℝ E V v).continuous.comp_continuousOn
        (hβ.continuousOn.comp (by fun_prop : Continuous γ).continuousOn
          fun t ht => hS.add_smul_sub_mem hp hx ht))
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ (Φ' t) t := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hmem := hS.add_smul_sub_mem hp hx ht'
    have h1 : HasDerivWithinAt γ (x - p) (Icc 0 1) t := by
      simpa [γ] using ((((hasDerivAt_id t).smul_const (x - p)).const_add p).hasDerivWithinAt)
    have h2 : HasDerivWithinAt (fun s : ℝ => β (γ s) v)
        (fderivWithin ℝ β S (γ t) (x - p) v) (Icc 0 1) t :=
      (ContinuousAlternatingMap.apply ℝ E V v).hasFDerivAt.comp_hasDerivWithinAt t
        (((hβ.differentiableOn (by simp)) _ hmem).hasFDerivWithinAt.comp_hasDerivWithinAt t h1
          fun s hs => hS.add_smul_sub_mem hp hx hs)
    have h3 := ((hasDerivAt_pow (k + 1) t).hasDerivWithinAt.smul h2).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    refine h3.congr_deriv ?_
    have hc' := congrArg (fun η : E [⋀^Fin (k + 2)]→L[ℝ] V => η (Matrix.vecCons (x - p) v))
      (hc _ hmem)
    simp only [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      Fin.sum_univ_succ (n := k + 1)] at hc'
    simp only [Matrix.cons_val_zero, Fin.val_zero, pow_zero, one_smul,
      Matrix.cons_val_succ, Fin.val_succ] at hc'
    have hperm : ∀ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
        β (γ t) (Matrix.vecCons (v i) (Fin.removeNth i v)) = β (γ t) v := by
      intro i
      have := (β (γ t)).toAlternatingMap.map_insertNth i (v i) (Fin.removeNth i v)
      rw [Fin.insertNth_self_removeNth] at this
      simpa using this.symm
    have hrem : ∀ i : Fin (k + 1), Fin.removeNth i.succ (Matrix.vecCons (x - p) v) =
        Matrix.vecCons (x - p) (Fin.removeNth i v) := fun i => by
      funext j
      refine Fin.cases ?_ (fun l => ?_) j <;> simp [Fin.removeNth]
    have hzero : Fin.removeNth (0 : Fin (k + 2)) (Matrix.vecCons (x - p) v) = v := by
      simp [Fin.removeNth_zero]
    rw [hzero] at hc'
    simp only [hrem] at hc'
    simp only [hΦ', hF'v t ht', smul_add, smul_comm ((-1 : ℤ) ^ (_ : ℕ)) (t ^ k), hperm,
      smul_comm ((-1 : ℤ) ^ (_ : ℕ)) (t ^ (k + 1)), Finset.sum_add_distrib, ← Finset.smul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hneg : ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
        fderivWithin ℝ β S (γ t) (v i) (Matrix.vecCons (x - p) (Fin.removeNth i v)) =
          fderivWithin ℝ β S (γ t) (x - p) v := by
      simp only [pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib] at hc'
      exact (add_neg_eq_zero.1 hc').symm
    rw [hneg, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.add_sub_cancel,
      mul_comm ((k + 1 : ℕ) : ℝ) (t ^ k)]
    abel
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΦc hderiv
    (hΦ'c.intervalIntegrable_of_Icc zero_le_one)]
  simp [hΦ, γ]

/-- If the centre lies in the kernel of `ℓ` and the form vanishes on the vectors of the kernel at
the points of the kernel, then so does its cone primitive. -/
theorem conePrimitive_eq_zero (hS : Convex ℝ S) (hp : p ∈ S)
    (hβ : ContDiffOn ℝ ∞ β S) (ℓ : E →ₗ[ℝ] ℝ) (hpl : ℓ p = 0)
    (h0 : ∀ y ∈ S, ℓ y = 0 → ∀ w : Fin (k + 1) → E, (∀ i, ℓ (w i) = 0) → β y w = 0)
    {x : E} (hx : x ∈ S) (hxl : ℓ x = 0) {v : Fin k → E} (hv : ∀ i, ℓ (v i) = 0) :
    conePrimitive p β x v = 0 := by
  have hint : IntervalIntegrable
      (fun t => t ^ k • (β (p + t • (x - p))).curryLeft (x - p)) volume 0 1 :=
    ((contDiffOn_coneIntegrand hS hp hβ).continuousOn.comp
      (by fun_prop : Continuous fun t : ℝ => (x, t)).continuousOn
      fun t ht => ⟨hx, ht⟩).intervalIntegrable_of_Icc zero_le_one
  show ContinuousAlternatingMap.apply ℝ E V v
    (∫ t in (0 : ℝ)..1, t ^ k • (β (p + t • (x - p))).curryLeft (x - p)) = 0
  rw [← (ContinuousAlternatingMap.apply ℝ E V v).intervalIntegral_comp_comm hint]
  refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
  rw [uIcc_of_le zero_le_one] at ht
  show t ^ k • β (p + t • (x - p)) (Matrix.vecCons (x - p) v) = 0
  rw [h0 _ (hS.add_smul_sub_mem hp hx ht) (by simp [hpl, hxl]) _
    (Fin.cases (by simp [hpl, hxl]) fun i => by simpa using hv i), smul_zero]

end ConvexPrimitive
