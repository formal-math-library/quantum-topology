/-
The simplex of `ℝ ^ k` with vertices the origin and the coordinate unit vectors.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The affine simplex

The set of the points of `ℝ ^ k` with nonnegative coordinates of sum at most one is the simplex
with vertices the origin and the `k` coordinate unit vectors.  It is compact and convex with
nonempty interior, so that derivatives within it are well defined, and the map
`x ↦ (1 - ∑ xⱼ, x₁, …, x_k)` carries it onto the standard simplex of barycentric coordinates.
In dimension one it is the unit interval, and the fundamental theorem of calculus holds on it.

The set is written out in every statement, so that the lemmas apply to any definition that
unfolds to it.
-/

open MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace AffineSimplex

/-- The map `x ↦ (1 - ∑ xⱼ, x₁, …, x_k)` from `ℝ ^ k` to `ℝ ^ (k + 1)` is smooth. -/
theorem contDiff_cons (k : ℕ) :
    ContDiff ℝ ∞ fun x : Fin k → ℝ => (Fin.cons (1 - ∑ j, x j) x : Fin (k + 1) → ℝ) := by
  refine contDiff_pi.2 fun i => ?_
  induction i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero]
    exact contDiff_const.sub (ContDiff.sum fun j _ => contDiff_apply ℝ ℝ j)
  | succ j =>
    simp only [Fin.cons_succ]
    exact contDiff_apply ℝ ℝ j

/-- The set of the points of `ℝ ^ k` with nonnegative coordinates of sum at most one is closed. -/
theorem isClosed (k : ℕ) : IsClosed {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} := by
  have h1 : {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} =
      (⋂ j, {x : Fin k → ℝ | 0 ≤ x j}) ∩ {x | ∑ j, x j ≤ 1} := by
    ext x
    simp
  rw [h1]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)

/-- The set of the points of `ℝ ^ k` with nonnegative coordinates of sum at most one is compact. -/
theorem isCompact (k : ℕ) : IsCompact {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin k → ℝ)) (b := 1))
    (isClosed k) fun x hx => ⟨fun j => hx.1 j, fun j => ?_⟩
  calc x j ≤ ∑ i, x i := Finset.single_le_sum (fun i _ => hx.1 i) (Finset.mem_univ j)
    _ ≤ 1 := hx.2

/-- The set of the points of `ℝ ^ k` with nonnegative coordinates of sum at most one is convex. -/
theorem convex (k : ℕ) : Convex ℝ {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j => ?_, ?_⟩
  · have := hx.1 j
    have := hy.1 j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    calc a * ∑ j, x j + b * ∑ j, y j ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 := by rw [mul_one, mul_one, hab]

/-- The set of the points of `ℝ ^ k` with nonnegative coordinates of sum at most one has nonempty
interior. -/
theorem interior_nonempty (k : ℕ) :
    (interior {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}).Nonempty := by
  have hopen : IsOpen {x : Fin k → ℝ | (∀ j, 0 < x j) ∧ ∑ j, x j < 1} := by
    have h1 : {x : Fin k → ℝ | (∀ j, 0 < x j) ∧ ∑ j, x j < 1} =
        (⋂ j, {x : Fin k → ℝ | 0 < x j}) ∩ {x | ∑ j, x j < 1} := by
      ext x
      simp
    rw [h1]
    exact (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)).inter
      (isOpen_lt (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)
  have hsub : {x : Fin k → ℝ | (∀ j, 0 < x j) ∧ ∑ j, x j < 1} ⊆
      {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} :=
    fun x hx => ⟨fun j => (hx.1 j).le, hx.2.le⟩
  refine ⟨fun _ => 1 / (k + 1 : ℝ), interior_maximal hsub hopen ⟨fun j => by positivity, ?_⟩⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div, div_lt_one (by positivity)]
  linarith

/-- Derivatives within the affine simplex are unique at each of its points. -/
theorem uniqueMDiffWithinAt {k : ℕ} {x : Fin k → ℝ}
    (hx : x ∈ {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}) :
    UniqueMDiffWithinAt 𝓘(ℝ, Fin k → ℝ) {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} x :=
  uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
    (uniqueDiffOn_convex (convex k) (interior_nonempty k) x hx)

/-- The affine simplex of dimension one is the unit interval: an integral over it is an integral
over `[0, 1]`. -/
theorem setIntegral_fin_one (F : (Fin 1 → ℝ) → ℝ) :
    ∫ x in {x : Fin 1 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}, F x =
      ∫ t in (0 : ℝ)..1, F fun _ => t := by
  have hmp := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹'
      {x : Fin 1 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} = Icc (0 : ℝ) 1 := by
    ext t
    simp [MeasurableEquiv.funUnique, Fin.forall_fin_one]
  have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) F
    {x : Fin 1 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}
  rw [hpre] at h
  refine h.symm.trans ?_
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  rfl

/-- For `t` between `0` and `1` the point of `ℝ ^ 1` with coordinate `t` lies in the set of the
points with nonnegative coordinates of sum at most one. -/
theorem const_mem_of_mem_uIcc {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) :
    (fun _ => t) ∈ {x : Fin 1 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} := by
  rw [uIcc_of_le zero_le_one] at ht
  exact ⟨fun _ => ht.1, by simpa using ht.2⟩

/-- The fundamental theorem of calculus on the affine simplex of dimension one: the integral of
the derivative of a smooth function along the coordinate vector is the difference of its values
at the two vertices. -/
theorem setIntegral_fderiv_fin_one {G : (Fin 1 → ℝ) → ℝ} {V : Set (Fin 1 → ℝ)} (hV : IsOpen V)
    (hsub : {x : Fin 1 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} ⊆ V) (hG : ContDiffOn ℝ ∞ G V) :
    ∫ x in {x : Fin 1 → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}, fderiv ℝ G x (Pi.single 0 1) =
      G (fun _ => 1) - G fun _ => 0 := by
  rw [setIntegral_fin_one]
  have hc : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (fun _ => s : Fin 1 → ℝ)) (Pi.single 0 1) t := by
    intro t
    refine hasDerivAt_pi.2 fun i => ?_
    have : (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) i = 1 := by
      rw [Subsingleton.elim i 0, Pi.single_eq_same]
    rw [this]
    exact hasDerivAt_id t
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => G fun _ => t)
    (fun t ht => ?_) ?_
  · have hd : DifferentiableAt ℝ G (fun _ => t) :=
      (hG.differentiableOn (by simp)).differentiableAt
        (hV.mem_nhds (hsub (const_mem_of_mem_uIcc ht)))
    exact hd.hasFDerivAt.comp_hasDerivAt t (hc t)
  · refine ContinuousOn.intervalIntegrable ?_
    have h1 : ContinuousOn (fderiv ℝ G) V := hG.continuousOn_fderiv_of_isOpen hV (by simp)
    have h2 : ContinuousOn (fun t : ℝ => fderiv ℝ G fun _ => t) (uIcc (0 : ℝ) 1) :=
      h1.comp (continuous_pi fun _ => continuous_id).continuousOn
        fun t ht => hsub (const_mem_of_mem_uIcc ht)
    exact h2.clm_apply continuousOn_const

end AffineSimplex
