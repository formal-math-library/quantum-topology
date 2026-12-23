/-
Sard's theorem for smooth real functions on finite-dimensional spaces.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Sard's theorem for real functions

The critical values of a smooth real function on an open subset of a finite-dimensional real
normed space form a Lebesgue null set, so almost every level of the function is regular.

Mathlib has Sard's lemma for maps between spaces of the same dimension
(`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`).  The case of a real function
on a space of dimension `n` is proved here by induction on `n`:

* at the points where all derivatives of orders `1` to `n` vanish, the increments of the function
  are bounded by the power `n + 1` of the distance (`Sard.abs_sub_le_of_mem_flatSet`), so the
  function is locally Hölder of exponent `n + 1` on this set and its image has Hausdorff
  dimension at most `n / (n + 1) < 1` (`Sard.volume_image_flatSet_eq_zero`);
* a critical point where the derivatives of orders `1` to `k` vanish and the derivative of order
  `k + 1` does not lies on a regular level of a derivative of order `k`; this level is the image
  of a smooth map defined on an open subset of a space of dimension `n - 1`
  (`Sard.exists_parametrization`, from the inverse function theorem), and the point comes from a
  critical point of the composite, so the induction hypothesis applies
  (`Sard.exists_isOpen_volume_image_flatSet_inter_eq_zero`).

## Main results

* `Sard.volume_image_setOf_fderiv_eq_zero`: the critical values form a null set.
-/

open MeasureTheory Set Filter Topology Module
open scoped ContDiff NNReal

universe u

namespace Sard

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous linear functional on `E →L[ℝ] ℝ` that evaluates at `v` has norm at most
`‖v‖`. -/
theorem norm_apply_le (v : E) : ‖ContinuousLinearMap.apply ℝ ℝ v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun φ => by
    rw [ContinuousLinearMap.apply_apply, mul_comm]
    exact φ.le_opNorm v

/-- **Flatness estimate.**  Let `g` be a real function of class `C^k` on an open set `s`, let `K`
be a convex subset of `s` on which the `k`-th derivative is bounded by `M`, and let `x` be a
point of `K` at which `g` and its derivatives of order less than `k` vanish.  Then
`|g y| ≤ M ‖y - x‖ ^ k` on `K`. -/
theorem norm_le_of_iteratedFDeriv_eq_zero {s K : Set E} (hs : IsOpen s) (hK : Convex ℝ K)
    (hKs : K ⊆ s) (k : ℕ) {g : E → ℝ} (hg : ContDiffOn ℝ k g s) {M : ℝ}
    (hM : ∀ y ∈ K, ‖iteratedFDeriv ℝ k g y‖ ≤ M) {x : E} (hx : x ∈ K)
    (h0 : ∀ j < k, iteratedFDeriv ℝ j g x = 0) {y : E} (hy : y ∈ K) :
    ‖g y‖ ≤ M * ‖y - x‖ ^ k := by
  induction k generalizing g M y with
  | zero =>
    have := hM y hy
    rw [norm_iteratedFDeriv_zero] at this
    simpa using this
  | succ k ih =>
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
    have hgx : g x = 0 := by
      have h := h0 0 (Nat.succ_pos k)
      rw [← norm_eq_zero, ← norm_iteratedFDeriv_zero (𝕜 := ℝ), h, norm_zero]
    have hdg : ContDiffOn ℝ k (fderiv ℝ g) s := hg.fderiv_of_isOpen hs (by norm_cast)
    -- the derivative in a fixed direction is flat of order `k`
    have hbound : ∀ z ∈ K, ‖fderiv ℝ g z‖ ≤ M * ‖z - x‖ ^ k := by
      intro z hz
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have hv : ContDiffOn ℝ k (fun w => fderiv ℝ g w v) s :=
        (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn hdg
      have hcomp : ∀ w ∈ s, ∀ j : ℕ, j ≤ k → iteratedFDeriv ℝ j (fun w => fderiv ℝ g w v) w =
          (ContinuousLinearMap.apply ℝ ℝ v).compContinuousMultilinearMap
            (iteratedFDeriv ℝ j (fderiv ℝ g) w) := by
        intro w hw j hj
        exact (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left
          (hdg.contDiffAt (hs.mem_nhds hw)) (by exact_mod_cast hj)
      have h1 := ih (g := fun w => fderiv ℝ g w v) (M := M * ‖v‖) hv
        (fun w hw => by
          rw [hcomp w (hKs hw) k le_rfl]
          refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
          rw [norm_iteratedFDeriv_fderiv, mul_comm]
          exact mul_le_mul (hM w hw) (norm_apply_le v) (norm_nonneg _) hM0)
        (fun j hj => by
          rw [hcomp x (hKs hx) j hj.le]
          have : iteratedFDeriv ℝ j (fderiv ℝ g) x = 0 := by
            rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, h0 (j + 1) (by omega), norm_zero]
          rw [this]
          ext m
          simp)
        hz
      calc ‖fderiv ℝ g z v‖ ≤ M * ‖v‖ * ‖z - x‖ ^ k := h1
        _ = M * ‖z - x‖ ^ k * ‖v‖ := mul_right_comm _ _ _
    have hseg : segment ℝ x y ⊆ K := hK.segment_subset hx hy
    have key : ‖g y - g x‖ ≤ M * ‖y - x‖ ^ k * ‖y - x‖ := by
      refine (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := g) (f' := fderiv ℝ g) ?_ ?_ (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
      · intro z hz
        exact (((hg.differentiableOn (by norm_cast)).differentiableAt
          (hs.mem_nhds (hKs (hseg hz)))).hasFDerivAt).hasFDerivWithinAt
      · intro z hz
        refine (hbound z (hseg hz)).trans ?_
        gcongr
        exact norm_sub_le_of_mem_segment hz
    rw [hgx, sub_zero] at key
    calc ‖g y‖ ≤ M * ‖y - x‖ ^ k * ‖y - x‖ := key
      _ = M * ‖y - x‖ ^ (k + 1) := by ring

end Flat

section Hoelder

/-- A map that satisfies a Hölder estimate in terms of distances is Hölder. -/
theorem holderOnWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) : HolderOnWith C r f s := by
  intro x hx y hy
  have h1 : nndist (f x) (f y) ≤ C * nndist x y ^ (r : ℝ) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact h x hx y hy
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ r.coe_nonneg, ← ENNReal.coe_mul]
  exact ENNReal.coe_le_coe.2 h1

end Hoelder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The points of `U` at which the derivatives of `f` of all orders from `1` to `k` vanish. -/
def flatSet (f : E → ℝ) (U : Set E) (k : ℕ) : Set E :=
  {x | x ∈ U ∧ ∀ j, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j f x = 0}

/-- A finite order of differentiability is at most `∞`. -/
theorem natCast_le_infty (m : ℕ) : ((m : ℕ) : WithTop ℕ∞) ≤ ∞ := mod_cast le_top

/-- Near a point at which the derivatives of orders `1` to `n` vanish, the increments of `f` are
bounded by the power `n + 1` of the distance. -/
theorem abs_sub_le_of_mem_flatSet {U K : Set E} (hU : IsOpen U) (hK : Convex ℝ K) (hKU : K ⊆ U)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) {M : ℝ}
    (hM : ∀ y ∈ K, ‖iteratedFDeriv ℝ (n + 1) f y‖ ≤ M) {x y : E} (hx : x ∈ flatSet f U n)
    (hxK : x ∈ K) (hy : y ∈ K) : |f y - f x| ≤ M * ‖y - x‖ ^ (n + 1) := by
  have hg : ContDiffOn ℝ ((n + 1 : ℕ)) (fun z => f z - f x) U :=
    (hf.of_le (natCast_le_infty _)).sub contDiffOn_const
  have hiter : ∀ z ∈ U, ∀ j : ℕ, 1 ≤ j →
      iteratedFDeriv ℝ j (fun z => f z - f x) z = iteratedFDeriv ℝ j f z := by
    intro z hz j hj
    have h1 : ContDiffAt ℝ j f z := (hf.contDiffAt (hU.mem_nhds hz)).of_le (natCast_le_infty _)
    have h2 := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := j) (f := f) (g := fun _ => f x) h1
      contDiffAt_const
    rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero] at h2
    exact h2
  have h3 := norm_le_of_iteratedFDeriv_eq_zero hU hK hKU (n + 1) hg (M := M)
    (fun z hz => by rw [hiter z (hKU hz) (n + 1) (by omega)]; exact hM z hz) hxK
    (fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · rw [← norm_eq_zero, norm_iteratedFDeriv_zero]; simp
      · rw [hiter x hx.1 j hj1]; exact hx.2 j hj1 (by omega)) hy
  simpa [Real.norm_eq_abs] using h3

/-- The values of a smooth real function at the points where its derivatives of orders `1` to
`dim E` vanish form a null set. -/
theorem volume_image_flatSet_eq_zero [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' flatSet f U (finrank ℝ E)) = 0 := by
  set n := finrank ℝ E with hn
  have hloc : ∀ x ∈ flatSet f U n, ∃ C : ℝ≥0, ∃ t ∈ 𝓝[flatSet f U n] x,
      HolderOnWith C ((n : ℝ≥0) + 1) f t := by
    intro x hx
    obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx.1)
    have hcont : ContinuousOn (iteratedFDeriv ℝ (n + 1) f) (Metric.closedBall x ε) := fun z hz =>
      ((hf.contDiffAt (hU.mem_nhds (hεU hz))).iteratedFDeriv_right (m := 0)
        (by rw [zero_add]; exact natCast_le_infty (n + 1))).continuousAt.continuousWithinAt
    obtain ⟨M, hM⟩ := (isCompact_closedBall x ε).exists_bound_of_continuousOn hcont
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (Metric.mem_closedBall_self hε.le))
    refine ⟨M.toNNReal, flatSet f U n ∩ Metric.closedBall x ε,
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hε)),
      ?_⟩
    refine holderOnWith_of_dist_le fun y hy z hz => ?_
    have h1 := abs_sub_le_of_mem_flatSet hU (convex_closedBall x ε) hεU hf n hM hy.1 hy.2 hz.2
    rw [Real.dist_eq, abs_sub_comm, dist_comm, dist_eq_norm, Real.coe_toNNReal M hM0]
    convert h1 using 2
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  have h1 : dimH (f '' flatSet f U n) ≤ dimH (flatSet f U n) / ((n : ℝ≥0) + 1 : ℝ≥0) :=
    dimH_image_le_of_locally_holder_on (by positivity) hloc
  have h2 : dimH (flatSet f U n) ≤ n := by
    calc dimH (flatSet f U n) ≤ dimH (univ : Set E) := dimH_mono (subset_univ _)
      _ = n := Real.dimH_univ_eq_finrank E
  have h3 : dimH (f '' flatSet f U n) < ((1 : ℝ≥0) : ENNReal) := by
    refine h1.trans_lt ((ENNReal.div_le_div_right h2 _).trans_lt ?_)
    rw [ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl (by simp))]
    push_cast
    rw [one_mul]
    exact ENNReal.lt_add_right (by simp) one_ne_zero
  have h4 := hausdorffMeasure_of_dimH_lt h3
  rw [← hausdorffMeasure_real]
  simpa using h4

/-- **Local parametrisation of a regular level.**  Let `h` be a smooth real function on an open
subset `V` of a finite-dimensional space, with non-zero derivative `ℓ` at the point `x₀` of `V`.
Then the zeros of `h` near `x₀` are values of a smooth map `φ`, defined on an open subset `W` of
the kernel of `ℓ`, with values in `V`. -/
theorem exists_parametrization [FiniteDimensional ℝ E] {V : Set E} (hV : IsOpen V) {h : E → ℝ}
    (hh : ContDiffOn ℝ ∞ h V) {x₀ : E} (hx₀ : x₀ ∈ V) (hd : fderiv ℝ h x₀ ≠ 0) :
    ∃ (V' : Set E) (W : Set (LinearMap.ker (fderiv ℝ h x₀ : E →ₗ[ℝ] ℝ)))
      (φ : LinearMap.ker (fderiv ℝ h x₀ : E →ₗ[ℝ] ℝ) → E),
      IsOpen V' ∧ x₀ ∈ V' ∧ IsOpen W ∧ ContDiffOn ℝ ∞ φ W ∧ MapsTo φ W V ∧
        ∀ y ∈ V', h y = 0 → ∃ w ∈ W, φ w = y := by
  set ℓ : E →L[ℝ] ℝ := fderiv ℝ h x₀ with hℓ
  obtain ⟨v₀, hv₀⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra hcon
    exact hd (ContinuousLinearMap.ext fun v => by_contra fun hv => hcon ⟨v, hv⟩)
  set v₁ : E := (ℓ v₀)⁻¹ • v₀ with hv₁
  have hℓv₁ : ℓ v₁ = 1 := by simp [hv₁, hv₀]
  let E₁ := LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)
  let P : E →L[ℝ] E₁ := (ContinuousLinearMap.id ℝ E - ℓ.smulRight v₁).codRestrict E₁ (fun y => by
    simp [E₁, LinearMap.mem_ker, hℓv₁])
  have hP : ∀ y, (P y : E) = y - ℓ y • v₁ := fun y => rfl
  let Ψ : E → ℝ × E₁ := fun y => (h y, P y)
  let V₁ : Set E := {y | y ∈ V ∧ fderiv ℝ h y v₁ ≠ 0}
  have hV₁ : IsOpen V₁ := by
    have hc : ContinuousOn (fun y => fderiv ℝ h y v₁) V := fun y hy =>
      ((ContinuousLinearMap.apply ℝ ℝ v₁).continuous.continuousAt.comp
        ((hh.contDiffAt (hV.mem_nhds hy)).fderiv_right (m := 0)
          (by rw [zero_add]; exact mod_cast le_top)).continuousAt).continuousWithinAt
    exact hc.isOpen_inter_preimage hV isOpen_ne
  have hx₀V₁ : x₀ ∈ V₁ := ⟨hx₀, by rw [← hℓ, hℓv₁]; exact one_ne_zero⟩
  have hΨd : ∀ y ∈ V, HasFDerivAt Ψ ((fderiv ℝ h y).prod P) y := fun y hy =>
    (((hh.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt).prodMk
      P.hasFDerivAt
  have hinj : ∀ y ∈ V₁, Function.Injective ((fderiv ℝ h y).prod P) := by
    intro y hy
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : fderiv ℝ h y v = 0 := congrArg Prod.fst hv
    have h2 : P v = 0 := congrArg Prod.snd hv
    have h3 : v = ℓ v • v₁ := by
      have h4 := congrArg Subtype.val h2
      rw [hP] at h4
      exact sub_eq_zero.1 h4
    rw [h3, map_smul, smul_eq_mul] at h1
    have h4 : ℓ v = 0 := (mul_eq_zero.1 h1).resolve_right hy.2
    rw [h3, h4, zero_smul]
  have hdim : finrank ℝ E = finrank ℝ (ℝ × E₁) := by
    rw [Module.finrank_prod, Module.finrank_self, add_comm]
    refine (Module.Dual.finrank_ker_add_one_of_ne_zero (f := (ℓ : E →ₗ[ℝ] ℝ)) fun h0 => hd ?_).symm
    ext v
    exact congrArg (fun g : E →ₗ[ℝ] ℝ => g v) h0
  let A : ∀ y, y ∈ V₁ → (E ≃L[ℝ] ℝ × E₁) := fun y hy =>
    (LinearMap.linearEquivOfInjective ((fderiv ℝ h y).prod P : E →ₗ[ℝ] ℝ × E₁) (hinj y hy)
      hdim).toContinuousLinearEquiv
  have hA : ∀ y (hy : y ∈ V₁),
      ((A y hy : E ≃L[ℝ] ℝ × E₁) : E →L[ℝ] ℝ × E₁) = (fderiv ℝ h y).prod P := by
    intro y hy
    ext v <;> rfl
  have hΨc : ∀ y ∈ V, ContDiffAt ℝ ∞ Ψ y := fun y hy =>
    (hh.contDiffAt (hV.mem_nhds hy)).prodMk P.contDiff.contDiffAt
  have hΨ₀ : HasFDerivAt Ψ ((A x₀ hx₀V₁ : E ≃L[ℝ] ℝ × E₁) : E →L[ℝ] ℝ × E₁) x₀ := by
    rw [hA x₀ hx₀V₁]
    exact hΨd x₀ hx₀
  let Φ₀ := (hΨc x₀ hx₀).toOpenPartialHomeomorph Ψ hΨ₀ (by simp)
  let Φ := Φ₀.restrOpen V₁ hV₁
  have hΦcoe : (Φ : E → ℝ × E₁) = Ψ := rfl
  have hΦsrc : Φ.source ⊆ V₁ := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_subset_right
  have hx₀Φ : x₀ ∈ Φ.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨(hΨc x₀ hx₀).mem_toOpenPartialHomeomorph_source hΨ₀ (by simp), hx₀V₁⟩
  have hsymm : ∀ a ∈ Φ.target, ContDiffAt ℝ ∞ Φ.symm a := by
    intro a ha
    have hy : Φ.symm a ∈ V₁ := hΦsrc (Φ.map_target ha)
    refine Φ.contDiffAt_symm (f₀' := A _ hy) ha ?_ ?_
    · rw [hA _ hy, hΦcoe]
      exact hΨd _ hy.1
    · rw [hΦcoe]
      exact hΨc _ hy.1
  refine ⟨Φ.source, {w | ((0 : ℝ), w) ∈ Φ.target}, fun w => Φ.symm (0, w), Φ.open_source, hx₀Φ,
    ?_, ?_, ?_, ?_⟩
  · exact Φ.open_target.preimage (by fun_prop)
  · intro w hw
    exact ((hsymm _ hw).comp w (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · intro w hw
    exact (hΦsrc (Φ.map_target hw)).1
  · intro y hy hy0
    refine ⟨P y, ?_, ?_⟩
    · have h1 := Φ.map_source hy
      rw [hΦcoe] at h1
      simpa [Ψ, hy0] using h1
    · have h1 := Φ.left_inv hy
      rw [hΦcoe] at h1
      simpa [Ψ, hy0] using h1

/-- The derivative of order one of a function vanishes at a point exactly when its derivative
does. -/
theorem iteratedFDeriv_one_eq_zero_iff {f : E → ℝ} {x : E} :
    iteratedFDeriv ℝ 1 f x = 0 ↔ fderiv ℝ f x = 0 := by
  rw [← norm_eq_zero, norm_iteratedFDeriv_one, norm_eq_zero]

/-- **Induction step.**  Assume the theorem in all smaller dimensions.  Near a point of `U` at
which the derivatives of `f` of orders `1` to `k` vanish, with `1 ≤ k`, and the derivative of
order `k + 1` does not, the values of `f` at such points form a null set. -/
theorem exists_isOpen_volume_image_flatSet_inter_eq_zero {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (IH : ∀ (E' : Type u) [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'],
      finrank ℝ E' < finrank ℝ E → ∀ {W : Set E'}, IsOpen W → ∀ {g : E' → ℝ},
        ContDiffOn ℝ ∞ g W → volume (g '' {w | w ∈ W ∧ fderiv ℝ g w = 0}) = 0)
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) {k : ℕ} (hk : 1 ≤ k)
    {x₀ : E} (hx₀ : x₀ ∈ flatSet f U k) (hne : iteratedFDeriv ℝ (k + 1) f x₀ ≠ 0) :
    ∃ V' : Set E, IsOpen V' ∧ x₀ ∈ V' ∧ volume (f '' (flatSet f U k ∩ V')) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m : Fin (k + 1) → E, iteratedFDeriv ℝ (k + 1) f x₀ m ≠ 0 := by
    by_contra hcon
    exact hne (ContinuousMultilinearMap.ext fun m => by_contra fun hm => hcon ⟨m, hm⟩)
  -- the function `h` whose zero set contains the flat points
  let ev : (E [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ (Fin.tail m)
  let h : E → ℝ := fun y => iteratedFDeriv ℝ k f y (Fin.tail m)
  have hh : ContDiffOn ℝ ∞ h U := fun y hy =>
    (ev.contDiff.contDiffAt.comp y ((hf.contDiffAt (hU.mem_nhds hy)).iteratedFDeriv_right
      (m := ∞) (i := k) (by exact_mod_cast le_top))).contDiffWithinAt
  have hd : fderiv ℝ h x₀ ≠ 0 := by
    intro h0
    apply hm
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x₀ :=
      ((hf.contDiffAt (hU.mem_nhds hx₀.1)).iteratedFDeriv_right (m := 1) (i := k)
        (by exact mod_cast le_top)).differentiableAt (by simp)
    have h1 : fderiv ℝ h x₀ = ev.comp (fderiv ℝ (iteratedFDeriv ℝ k f) x₀) :=
      (ev.hasFDerivAt.comp x₀ hdiff.hasFDerivAt).fderiv
    rw [iteratedFDeriv_succ_apply_left]
    have h2 := congrArg (fun L : E →L[ℝ] ℝ => L (m 0)) h1
    simp only [h0] at h2
    exact h2.symm
  obtain ⟨V', W, φ, hV', hx₀V', hW, hφ, hφW, hzero⟩ := exists_parametrization hU hh hx₀.1 hd
  refine ⟨V', hV', hx₀V', ?_⟩
  have hg : ContDiffOn ℝ ∞ (f ∘ φ) W := hf.comp hφ hφW
  have hlt : finrank ℝ (LinearMap.ker (fderiv ℝ h x₀ : E →ₗ[ℝ] ℝ)) < finrank ℝ E := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero (f := (fderiv ℝ h x₀ : E →ₗ[ℝ] ℝ))
      fun h0 => hd (by ext v; exact congrArg (fun g : E →ₗ[ℝ] ℝ => g v) h0)
    omega
  refine measure_mono_null ?_ (IH _ hlt hW hg)
  rintro _ ⟨y, ⟨hy, hyV'⟩, rfl⟩
  have hhy : h y = 0 := by
    show iteratedFDeriv ℝ k f y (Fin.tail m) = 0
    rw [hy.2 k hk le_rfl]
    rfl
  obtain ⟨w, hw, rfl⟩ := hzero y hyV' hhy
  refine ⟨w, ⟨hw, ?_⟩, rfl⟩
  have hfy : fderiv ℝ f (φ w) = 0 := iteratedFDeriv_one_eq_zero_iff.1 (hy.2 1 le_rfl hk)
  have hdf : DifferentiableAt ℝ f (φ w) :=
    (hf.contDiffAt (hU.mem_nhds hy.1)).differentiableAt (by simp)
  have hdφ : DifferentiableAt ℝ φ w :=
    (hφ.contDiffAt (hW.mem_nhds hw)).differentiableAt (by simp)
  rw [fderiv_comp w hdf hdφ, hfy, ContinuousLinearMap.zero_comp]

/-- **Sard's theorem for real functions**, by induction on the dimension. -/
theorem volume_image_critical_eq_zero_aux (n : ℕ) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      finrank ℝ E = n → ∀ {U : Set E}, IsOpen U → ∀ {f : E → ℝ},
        ContDiffOn ℝ ∞ f U → volume (f '' {x | x ∈ U ∧ fderiv ℝ f x = 0}) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E _ _ _ hn U hU f hf
    have IH : ∀ (E' : Type u) [NormedAddCommGroup E'] [NormedSpace ℝ E']
        [FiniteDimensional ℝ E'], finrank ℝ E' < finrank ℝ E → ∀ {W : Set E'}, IsOpen W →
        ∀ {g : E' → ℝ}, ContDiffOn ℝ ∞ g W →
        volume (g '' {w | w ∈ W ∧ fderiv ℝ g w = 0}) = 0 := by
      intro E' _ _ _ hlt W hW g hg
      exact ih (finrank ℝ E') (hn ▸ hlt) E' rfl hW hg
    -- the strata
    let B : ℕ → Set E := fun k =>
      {x | x ∈ flatSet f U (k + 1) ∧ iteratedFDeriv ℝ (k + 2) f x ≠ 0}
    have hB : ∀ k, volume (f '' B k) = 0 := by
      intro k
      have hloc : ∀ x ∈ B k, ∃ u ∈ 𝓝[B k] x,
          OuterMeasure.comap f volume.toOuterMeasure u = 0 := by
        intro x hx
        obtain ⟨V', hV', hxV', h0⟩ := exists_isOpen_volume_image_flatSet_inter_eq_zero IH hU hf
          (Nat.succ_pos k) hx.1 hx.2
        refine ⟨B k ∩ V', inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (hV'.mem_nhds hxV')), ?_⟩
        rw [OuterMeasure.comap_apply]
        exact measure_mono_null (image_mono (inter_subset_inter_left _ fun y hy => hy.1)) h0
      have := measure_null_of_locally_null (μ := OuterMeasure.comap f volume.toOuterMeasure)
        (B k) hloc
      rwa [OuterMeasure.comap_apply] at this
    have hcover : {x | x ∈ U ∧ fderiv ℝ f x = 0} ⊆ flatSet f U (finrank ℝ E) ∪ ⋃ k, B k := by
      rintro x ⟨hxU, hx⟩
      by_cases hall : ∀ j, 1 ≤ j → j ≤ finrank ℝ E → iteratedFDeriv ℝ j f x = 0
      · exact Or.inl ⟨hxU, hall⟩
      · right
        push Not at hall
        classical
        have hex : ∃ j, 1 ≤ j ∧ iteratedFDeriv ℝ j f x ≠ 0 := by
          obtain ⟨j, hj1, -, hj⟩ := hall
          exact ⟨j, hj1, hj⟩
        obtain ⟨hj1, hj⟩ := Nat.find_spec hex
        have hmin : ∀ i, 1 ≤ i → i < Nat.find hex → iteratedFDeriv ℝ i f x = 0 := by
          intro i hi1 hi
          by_contra hne
          exact Nat.find_min hex hi ⟨hi1, hne⟩
        have hj2 : 2 ≤ Nat.find hex := by
          by_contra hlt
          have h1 : Nat.find hex = 1 := by omega
          rw [h1] at hj
          exact hj (iteratedFDeriv_one_eq_zero_iff.2 hx)
        refine mem_iUnion.2 ⟨Nat.find hex - 2, ⟨hxU, fun i hi1 hi => hmin i hi1 (by omega)⟩, ?_⟩
        have h2 : Nat.find hex - 2 + 2 = Nat.find hex := by omega
        rw [h2]
        exact hj
    refine measure_mono_null (image_mono hcover) ?_
    rw [image_union, image_iUnion]
    exact measure_union_null (volume_image_flatSet_eq_zero hU hf)
      (measure_iUnion_null hB)

/-- **Sard's theorem for real functions.**  The critical values of a smooth real function on an
open subset of a finite-dimensional real normed space form a Lebesgue null set. -/
theorem volume_image_setOf_fderiv_eq_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' {x | x ∈ U ∧ fderiv ℝ f x = 0}) = 0 :=
  volume_image_critical_eq_zero_aux (finrank ℝ E) E rfl hU hf

end Sard
