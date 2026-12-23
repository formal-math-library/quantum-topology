/-
Bounds for all derivatives at one point.
-/
import Canon.Lemmas.Analysis.DerivBound.Comp
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Bounds for all derivatives at a point

For numbers `B k` and a weight `w` the function `f` satisfies `DerivBoundAt B w f x` if it is smooth
at `x`, and its derivative of order `k` there is at most `B k * w`. In a family of functions the
numbers may be the same for all members and all points, and the weights may differ. The numbers for
products and compositions depend only on those of the factors.

## Main definitions

* `DerivBoundAt`: the bounds.

## Main results

* `DerivBoundAt.exists_bilinear`: products.
* `DerivBoundAt.exists_comp`: compositions.
-/

open Filter Finset Set
open scoped ContDiff Nat Topology

universe u

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- The function `f` is smooth at `x`, and its derivative of order `k` there is at most
`B k * w`. -/
structure DerivBoundAt (B : ℕ → ℝ) (w : ℝ) (f : E → F) (x : E) : Prop where
  contDiffAt : ContDiffAt ℝ ∞ f x
  norm_le (k : ℕ) : ‖iteratedFDeriv ℝ k f x‖ ≤ B k * w

/-- A smooth function has derivatives of finite order on an open set. -/
private theorem exists_isOpen_contDiffOn {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) :
    ∃ u, IsOpen u ∧ x ∈ u ∧ ContDiffOn ℝ k f u := by
  obtain ⟨u, hu, hx, h⟩ := ContDiffWithinAt.contDiffOn' (m := k) (s := univ)
    (WithTop.coe_le_coe.2 le_top) (by simp) hf.contDiffWithinAt
  exact ⟨u, hu, hx, by simpa using h⟩

namespace DerivBoundAt

variable {B B' : ℕ → ℝ} {w w' : ℝ} {f g : E → F} {x : E}

/-- A bound depends on the function near the point only. -/
theorem congr_eventuallyEq (h : DerivBoundAt B w f x) (hfg : g =ᶠ[𝓝 x] f) :
    DerivBoundAt B w g x where
  contDiffAt := h.contDiffAt.congr_of_eventuallyEq hfg
  norm_le k := by
    rw [(hfg.iteratedFDeriv ℝ k).eq_of_nhds]
    exact h.norm_le k

/-- A bound with a larger weight. -/
theorem mono_weight (h : DerivBoundAt B w f x) {c : ℝ} (hw : 0 < w) (hc : w ≤ c * w') :
    DerivBoundAt (fun k => B k * c) w' f x where
  contDiffAt := h.contDiffAt
  norm_le k := by
    have h1 : 0 ≤ B k := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h.norm_le k)) hw
    rw [mul_assoc]
    exact (h.norm_le k).trans (mul_le_mul_of_nonneg_left hc h1)

/-- A bound with larger numbers. -/
theorem mono (h : DerivBoundAt B w f x) (hB : ∀ k, B k ≤ B' k) (hw : 0 ≤ w) :
    DerivBoundAt B' w f x where
  contDiffAt := h.contDiffAt
  norm_le k := (h.norm_le k).trans (mul_le_mul_of_nonneg_right (hB k) hw)

/-- The bound of a constant function. -/
theorem const {c : F} {K : ℝ} (hc : ‖c‖ ≤ K) (x : E) :
    DerivBoundAt (fun _ => K) 1 (fun _ => c) x where
  contDiffAt := contDiffAt_const
  norm_le k := by
    rw [mul_one]
    rcases eq_or_ne k 0 with rfl | hk
    · rwa [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne hk, Pi.zero_apply, norm_zero]
      exact (norm_nonneg c).trans hc

/-- The bound of a sum. -/
theorem add (hf : DerivBoundAt B w f x) (hg : DerivBoundAt B' w g x) :
    DerivBoundAt (B + B') w (fun y => f y + g y) x where
  contDiffAt := hf.contDiffAt.add hg.contDiffAt
  norm_le k := by
    have hk : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
    rw [show (fun y => f y + g y) = f + g from rfl,
      iteratedFDeriv_add_apply (hf.contDiffAt.of_le hk) (hg.contDiffAt.of_le hk), Pi.add_apply,
      add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf.norm_le k) (hg.norm_le k))

/-- The bound of a linear image. -/
theorem clm (h : DerivBoundAt B w f x) (L : F →L[ℝ] G) :
    DerivBoundAt (fun k => ‖L‖ * B k) w (fun y => L (f y)) x where
  contDiffAt := L.contDiff.contDiffAt.comp x h.contDiffAt
  norm_le k := by
    rw [mul_assoc]
    exact (L.norm_iteratedFDeriv_comp_left h.contDiffAt (WithTop.coe_le_coe.2 le_top)).trans
      (mul_le_mul_of_nonneg_left (h.norm_le k) (norm_nonneg _))

/-- The bound of the derivative. -/
theorem fderiv (h : DerivBoundAt B w f x) : DerivBoundAt (fun k => B (k + 1)) w (fderiv ℝ f) x where
  contDiffAt := h.contDiffAt.fderiv_right (by simp)
  norm_le k := norm_iteratedFDeriv_fderiv.trans_le (h.norm_le (k + 1))

/-- The bound of the derivative in the direction of a short vector. -/
theorem fderiv_apply (h : DerivBoundAt B w f x) {v : E} (hv : ‖v‖ ≤ 1) :
    DerivBoundAt (fun k => B (k + 1)) w (fun y => _root_.fderiv ℝ f y v) x where
  contDiffAt := h.fderiv.contDiffAt.clm_apply contDiffAt_const
  norm_le k := (norm_iteratedFDeriv_clm_apply_const h.fderiv.contDiffAt
    (WithTop.coe_le_coe.2 le_top)).trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans
      (h.fderiv.norm_le k))

/-- The value of the derivative in the direction of a short vector. -/
theorem norm_fderiv_le (h : DerivBoundAt B w f x) {v : E} (hv : ‖v‖ ≤ 1) :
    ‖_root_.fderiv ℝ f x v‖ ≤ B 1 * w := by
  have h1 := (h.fderiv_apply hv).norm_le 0
  rwa [norm_iteratedFDeriv_zero] at h1

/-- A bound is kept by affine maps that do not increase distances. -/
theorem comp_affine {Φ : F → G} {c : F} {L : E →L[ℝ] F} (h : DerivBoundAt B w Φ (c + L x))
    (hL : ‖L‖ ≤ 1) : DerivBoundAt B w (fun y => Φ (c + L y)) x where
  contDiffAt := h.contDiffAt.comp x (contDiffAt_const.add L.contDiff.contDiffAt)
  norm_le k := by
    have h0 : ContDiffAt ℝ ∞ (fun y => Φ (c + y)) (L x) :=
      h.contDiffAt.comp (L x) (contDiffAt_const.add contDiffAt_id)
    obtain ⟨u, hu, hxu, h1⟩ := exists_isOpen_contDiffOn h0 k
    have hu' : IsOpen (L ⁻¹' u) := hu.preimage L.continuous
    have h2 := L.iteratedFDerivWithin_comp_right h1 hu.uniqueDiffOn hu'.uniqueDiffOn hxu
      (i := k) le_rfl
    rw [iteratedFDerivWithin_of_isOpen k hu' hxu, iteratedFDerivWithin_of_isOpen k hu hxu,
      iteratedFDeriv_comp_add_left] at h2
    refine (congrArg norm h2).trans_le
      ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (h.norm_le k)))
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hL

/-- The bound of a product. -/
theorem exists_bilinear (L : F →L[ℝ] G →L[ℝ] H) (B B' : ℕ → ℝ) : ∃ B'' : ℕ → ℝ,
    ∀ {w w' : ℝ} {f : E → F} {g : E → G} {x : E}, DerivBoundAt B w f x → DerivBoundAt B' w' g x →
      DerivBoundAt B'' (w * w') (fun y => L (f y) (g y)) x := by
  refine ⟨fun k => ‖L‖ * ∑ i ∈ range (k + 1), k.choose i * B i * B' (k - i),
    fun {w w' f g x} hf hg => ⟨?_, fun k => ?_⟩⟩
  · exact L.isBoundedBilinearMap.contDiff.contDiffAt.comp x (hf.contDiffAt.prodMk hg.contDiffAt)
  · obtain ⟨u, hu, hxu, h1⟩ := exists_isOpen_contDiffOn hf.contDiffAt k
    obtain ⟨v, hv, hxv, h2⟩ := exists_isOpen_contDiffOn hg.contDiffAt k
    have h3 := L.norm_iteratedFDerivWithin_le_of_bilinear (h1.mono inter_subset_left)
      (h2.mono inter_subset_right) (hu.inter hv).uniqueDiffOn (x := x) ⟨hxu, hxv⟩ le_rfl
    simp only [iteratedFDerivWithin_of_isOpen _ (hu.inter hv) (show x ∈ u ∩ v from ⟨hxu, hxv⟩)]
      at h3
    refine h3.trans ?_
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (norm_nonneg L)
    calc k.choose i * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖
        ≤ k.choose i * (B i * w) * (B' (k - i) * w') :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hf.norm_le i) (Nat.cast_nonneg _))
            (hg.norm_le _) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hf.norm_le i)))
      _ = k.choose i * B i * B' (k - i) * (w * w') := by ring

/-- The bound of a composition. Of the inner function only the derivative has to be bounded. -/
theorem exists_comp (B B' : ℕ → ℝ) : ∃ B'' : ℕ → ℝ, ∀ {w : ℝ} {Φ : F → G} {f : E → F} {x : E},
    DerivBoundAt B w Φ (f x) → ContDiffAt ℝ ∞ f x → DerivBoundAt B' 1 (_root_.fderiv ℝ f) x →
      0 ≤ w → DerivBoundAt B'' w (fun y => Φ (f y)) x := by
  refine ⟨fun k => k ! * (∑ i ∈ range (k + 1), |B i|) * (1 + ∑ i ∈ range (k + 1), |B' i|) ^ k,
    fun {w Φ f x} hΦ hf hf' hw => ⟨hΦ.contDiffAt.comp x hf, fun k => ?_⟩⟩
  obtain ⟨v, hv, hxv, h1⟩ := exists_isOpen_contDiffOn hΦ.contDiffAt k
  obtain ⟨u, hu, hxu, h2⟩ := exists_isOpen_contDiffOn hf k
  have hw' : IsOpen (u ∩ f ⁻¹' v) := h2.continuousOn.isOpen_inter_preimage hu hv
  have hx : x ∈ u ∩ f ⁻¹' v := ⟨hxu, hxv⟩
  have hle (C : ℕ → ℝ) {i : ℕ} (hi : i ≤ k) : |C i| ≤ ∑ i ∈ range (k + 1), |C i| :=
    Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_iff.2 hi))
  have h3 := norm_iteratedFDerivWithin_comp_le (n := k) (N := k) h1 (h2.mono inter_subset_left)
    le_rfl hv.uniqueDiffOn hw'.uniqueDiffOn (fun y hy => hy.2) hx
    (C := (∑ i ∈ range (k + 1), |B i|) * w) (D := 1 + ∑ i ∈ range (k + 1), |B' i|)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i hv hxv]
      exact (hΦ.norm_le i).trans
        (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hle B hi)) hw))
    (fun i hi hik => by
      rw [iteratedFDerivWithin_of_isOpen i hw' hx]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [← norm_iteratedFDeriv_fderiv]
      have h4 : ‖iteratedFDeriv ℝ j (_root_.fderiv ℝ f) x‖ ≤ 1 + ∑ i ∈ range (k + 1), |B' i| := by
        have h5 := hf'.norm_le j
        have h6 := (le_abs_self _).trans (hle B' (show j ≤ k by omega))
        linarith
      exact h4.trans (le_self_pow₀
        (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)) (by omega)))
  rw [iteratedFDerivWithin_of_isOpen k hw' hx] at h3
  exact h3.trans_eq (by ring)

/-- A smooth function of the second variable has bounded derivatives over a compact set. -/
theorem exists_comp_snd {E F G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G}
    (hf : ContDiff ℝ ∞ f) {K : Set F} (hK : IsCompact K) :
    ∃ B : ℕ → ℝ, ∀ x : E, ∀ y ∈ K, DerivBoundAt B 1 (fun p : E × F => f p.2) (x, y) := by
  have h1 (k : ℕ) : DerivBoundOn k (fun _ => 1) (fun p : E × F => f p.2) (univ ×ˢ K) :=
    DerivBoundOn.comp_snd isOpen_univ hf.contDiffOn hK (subset_univ _)
  choose B hB using fun k => (h1 k).exists_bound k le_rfl
  exact ⟨B, fun x y hy => ⟨(hf.comp contDiff_snd).contDiffAt, fun k => hB k (x, y)
    ⟨mem_univ _, hy⟩⟩⟩

end DerivBoundAt
