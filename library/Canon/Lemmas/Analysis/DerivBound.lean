/-
Weighted bounds for all derivatives up to a given order, and the rules to combine them.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Weighted bounds for derivatives

For a weight `w` and an order `N` we say that `f` satisfies `DerivBoundOn N w f S` if each of its
derivatives of order at most `N` is bounded on `S` by a multiple of `w`.  Such bounds pass to
sums, products and compositions; the main rule here is that `G (b + g) - G b` inherits the weight
of `g` when `G` has bounded derivatives on a convex set containing the arguments and `b` has
bounded derivatives of positive order.

## Main definitions

* `DerivBoundOn`: the bound.

## Main results

* `DerivBoundOn.bilinear`, `DerivBoundOn.comp`: products and compositions.
* `DerivBoundOn.of_invariant`: periodic functions have bounded derivatives.
* `DerivBoundOn.comp_add_sub_comp`: the rule for differences.
-/

open Set Filter
open scoped ContDiff Topology Nat

universe u

variable {E F G H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Each derivative of `f` of order at most `N` is bounded on `S` by a multiple of the weight
`w`. -/
structure DerivBoundOn (N : ℕ) (w : E → ℝ) (f : E → F) (S : Set E) : Prop where
  /-- The bound of each order. -/
  exists_bound : ∀ k ≤ N, ∃ C, ∀ x ∈ S, ‖iteratedFDeriv ℝ k f x‖ ≤ C * w x

namespace DerivBoundOn

variable {N : ℕ} {w w' : E → ℝ} {f g : E → F} {S T O : Set E}

/-- The bound, unfolded. -/
theorem iff_forall :
    DerivBoundOn N w f S ↔ ∀ k ≤ N, ∃ C, ∀ x ∈ S, ‖iteratedFDeriv ℝ k f x‖ ≤ C * w x :=
  ⟨exists_bound, fun h => ⟨h⟩⟩

/-- One nonnegative constant serves for all orders up to `N`. -/
theorem exists_le (hw : ∀ x ∈ S, 0 ≤ w x) (h : DerivBoundOn N w f S) :
    ∃ C, 0 ≤ C ∧ ∀ k ≤ N, ∀ x ∈ S, ‖iteratedFDeriv ℝ k f x‖ ≤ C * w x := by
  choose! C hC using h.exists_bound
  refine ⟨∑ k ∈ Finset.range (N + 1), |C k|, by positivity, fun k hk x hx => ?_⟩
  refine (hC k hk x hx).trans (mul_le_mul_of_nonneg_right ?_ (hw x hx))
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_iff.2 hk)))

theorem mono_set (h : DerivBoundOn N w f T) (hST : S ⊆ T) : DerivBoundOn N w f S := by
  refine ⟨fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := h.exists_bound k hk
  exact ⟨C, fun x hx => hC x (hST hx)⟩

theorem mono_order {M : ℕ} (h : DerivBoundOn N w f S) (hMN : M ≤ N) : DerivBoundOn M w f S :=
  ⟨fun k hk => h.exists_bound k (hk.trans hMN)⟩

/-- A bound passes to a weight at least as large up to a constant. -/
theorem mono_weight (hw : ∀ x ∈ S, 0 ≤ w x) (h : DerivBoundOn N w f S) {K : ℝ}
    (hK : ∀ x ∈ S, w x ≤ K * w' x) : DerivBoundOn N w' f S := by
  refine ⟨fun k hk => ?_⟩
  obtain ⟨C, hC0, hC⟩ := h.exists_le hw
  refine ⟨C * K, fun x hx => (hC k hk x hx).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK x hx) hC0

/-- A bound depends on the function near the points of the set only. -/
theorem congr_eventuallyEq (h : DerivBoundOn N w f S) (hfg : ∀ x ∈ S, g =ᶠ[𝓝 x] f) :
    DerivBoundOn N w g S := by
  refine ⟨fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := h.exists_bound k hk
  refine ⟨C, fun x hx => ?_⟩
  rw [((hfg x hx).iteratedFDeriv ℝ k).eq_of_nhds]
  exact hC x hx

/-- A constant function. -/
theorem const (c : F) (S : Set E) : DerivBoundOn N (fun _ => 1) (fun _ : E => c) S := by
  refine ⟨fun k _ => ?_⟩
  refine ⟨‖c‖, fun x _ => ?_⟩
  rcases eq_or_ne k 0 with rfl | hk
  · rw [norm_iteratedFDeriv_zero, mul_one]
  · rw [iteratedFDeriv_const_of_ne hk]
    simp

/-- The derivative of a continuous linear map is bounded in all orders. -/
theorem fderiv_clm (L : E →L[ℝ] F) (S : Set E) :
    DerivBoundOn N (fun _ => 1) (fderiv ℝ L) S := by
  rw [show fderiv ℝ L = fun _ => L from funext fun x => L.fderiv]
  exact const L S

/-- The zero function is bounded by every weight. -/
theorem zero (S : Set E) : DerivBoundOn N w (0 : E → F) S := ⟨fun k _ => ⟨0, fun x _ => by
  rw [show (0 : E → F) = fun _ => (0 : F) from rfl]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [iteratedFDeriv_const_of_ne hk]⟩⟩

/-- A bound of order zero. -/
theorem exists_norm_le (h : DerivBoundOn N w f S) : ∃ C, ∀ x ∈ S, ‖f x‖ ≤ C * w x := by
  obtain ⟨C, hC⟩ := h.exists_bound 0 (Nat.zero_le _)
  exact ⟨C, fun x hx => norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := f) (x := x) ▸ hC x hx⟩

/-- The derivative inherits the bound. -/
theorem fderiv (h : DerivBoundOn (N + 1) w f S) : DerivBoundOn N w (fderiv ℝ f) S := by
  refine ⟨fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := h.exists_bound (k + 1) (by omega)
  exact ⟨C, fun x hx => by rw [norm_iteratedFDeriv_fderiv]; exact hC x hx⟩

/-- A bound on the function and on its derivative is a bound of one order more. -/
theorem of_fderiv (h0 : ∃ C, ∀ x ∈ S, ‖f x‖ ≤ C * w x)
    (h : DerivBoundOn N w (_root_.fderiv ℝ f) S) : DerivBoundOn (N + 1) w f S := by
  refine ⟨fun k hk => ?_⟩
  rcases k with _ | k
  · obtain ⟨C, hC⟩ := h0
    exact ⟨C, fun x hx => by rw [norm_iteratedFDeriv_zero]; exact hC x hx⟩
  · obtain ⟨C, hC⟩ := h.exists_bound k (by omega)
    exact ⟨C, fun x hx => by rw [← norm_iteratedFDeriv_fderiv]; exact hC x hx⟩

/-- The order zero is the bound on the values. -/
theorem of_norm_le (h0 : ∃ C, ∀ x ∈ S, ‖f x‖ ≤ C * w x) : DerivBoundOn 0 w f S := by
  refine ⟨fun k hk => ?_⟩
  obtain rfl : k = 0 := Nat.le_zero.1 hk
  obtain ⟨C, hC⟩ := h0
  exact ⟨C, fun x hx => by rw [norm_iteratedFDeriv_zero]; exact hC x hx⟩

variable (hO : IsOpen O) (hSO : S ⊆ O)
include hO hSO

/-- A sum inherits a common bound. -/
theorem add (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O)
    (h : DerivBoundOn N w f S) (h' : DerivBoundOn N w g S) : DerivBoundOn N w (f + g) S := by
  refine ⟨fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := h.exists_bound k hk
  obtain ⟨D, hD⟩ := h'.exists_bound k hk
  refine ⟨C + D, fun x hx => ?_⟩
  have hx' := hO.mem_nhds (hSO hx)
  rw [iteratedFDeriv_add_apply ((hf.contDiffAt hx').of_le (mod_cast le_top))
    ((hg.contDiffAt hx').of_le (mod_cast le_top)), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC x hx) (hD x hx))

/-- A linear image inherits the bound. -/
theorem clm (L : F →L[ℝ] G) (hf : ContDiffOn ℝ ∞ f O) (h : DerivBoundOn N w f S) :
    DerivBoundOn N w (fun x => L (f x)) S := by
  refine ⟨fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := h.exists_bound k hk
  refine ⟨‖L‖ * C, fun x hx => ?_⟩
  refine (L.norm_iteratedFDeriv_comp_left (hf.contDiffAt (hO.mem_nhds (hSO hx)))
    (mod_cast le_top)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)

/-- A bilinear product is bounded by the product of the weights. -/
theorem bilinear (B : F →L[ℝ] G →L[ℝ] H) {g : E → G} (hf : ContDiffOn ℝ ∞ f O)
    (hg : ContDiffOn ℝ ∞ g O) (hw : ∀ x ∈ S, 0 ≤ w x) (hw' : ∀ x ∈ S, 0 ≤ w' x)
    (h : DerivBoundOn N w f S) (h' : DerivBoundOn N w' g S) :
    DerivBoundOn N (fun x => w x * w' x) (fun x => B (f x) (g x)) S := by
  obtain ⟨C, hC0, hC⟩ := h.exists_le hw
  obtain ⟨D, hD0, hD⟩ := h'.exists_le hw'
  refine ⟨fun k hk => ?_⟩
  refine ⟨‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (C * D), fun x hx => ?_⟩
  have hxO := hSO hx
  have hb := B.norm_iteratedFDerivWithin_le_of_bilinear hf hg hO.uniqueDiffOn hxO
    (show (k : ℕ∞ω) ≤ ∞ from mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen k hO hxO] at hb
  refine hb.trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [iteratedFDerivWithin_of_isOpen i hO hxO, iteratedFDerivWithin_of_isOpen (k - i) hO hxO]
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖
      ≤ (k.choose i : ℝ) * (C * w x) * (D * w' x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hC i (hik.trans hk) x hx) (Nat.cast_nonneg _))
          (hD _ ((Nat.sub_le k i).trans hk) x hx) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC0 (hw x hx)))
    _ = (k.choose i : ℝ) * (C * D) * (w x * w' x) := by ring

/-- A composition inherits the bound of the outer map if the inner one has bounded derivatives of
positive order. -/
theorem comp {V T : Set F} (hV : IsOpen V) (hTV : T ⊆ V) {Φ : F → G} {v : F → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ V) (hf : ContDiffOn ℝ ∞ f O) (hmap : MapsTo f O V)
    (hST : MapsTo f S T) (hv : ∀ y ∈ T, 0 ≤ v y) {K : ℝ} (hvw : ∀ x ∈ S, v (f x) ≤ K * w x)
    (hb : DerivBoundOn N v Φ T) (h : DerivBoundOn N (fun _ => 1) (_root_.fderiv ℝ f) S) :
    DerivBoundOn N w (fun x => Φ (f x)) S := by
  obtain ⟨C, hC0, hC⟩ := hb.exists_le hv
  obtain ⟨D, hD0, hD⟩ := h.exists_le fun _ _ => zero_le_one
  refine ⟨fun k hk => ?_⟩
  refine ⟨(k)! * C * (D + 1) ^ k * K, fun x hx => ?_⟩
  have hxO := hSO hx
  have hb' := norm_iteratedFDerivWithin_comp_le (n := k) hΦ hf (mod_cast le_top) hV.uniqueDiffOn
    hO.uniqueDiffOn hmap hxO (C := C * v (f x)) (D := D + 1) (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i hV (hTV (hST hx))]
      exact hC i (hi.trans hk) _ (hST hx)) (fun i hi hik => by
      rw [iteratedFDerivWithin_of_isOpen i hO hxO]
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [← norm_iteratedFDeriv_fderiv]
      refine ((hD j (by omega) x hx).trans ?_).trans (le_self_pow₀ (by linarith) (by omega))
      linarith)
  rw [iteratedFDerivWithin_of_isOpen k hO hxO] at hb'
  refine hb'.trans ?_
  calc ((k)! : ℝ) * (C * v (f x)) * (D + 1) ^ k
      = (k)! * C * (D + 1) ^ k * v (f x) := by ring
    _ ≤ (k)! * C * (D + 1) ^ k * (K * w x) :=
        mul_le_mul_of_nonneg_left (hvw x hx) (by positivity)
    _ = (k)! * C * (D + 1) ^ k * K * w x := by ring

omit hSO in
/-- The derivatives are bounded on a set covered by the translates of a compact set by vectors
that leave the function unchanged. -/
theorem of_invariant (hf : ContDiffOn ℝ ∞ f O) {K : Set E} (hK : IsCompact K) (hKO : K ⊆ O)
    (hcover : ∀ x ∈ S, ∃ τ, x - τ ∈ K ∧ ∀ y, f (y + τ) = f y) :
    DerivBoundOn N (fun _ => 1) f S := by
  refine ⟨fun k _ => ?_⟩
  have hcont : ContinuousOn (fun x => iteratedFDeriv ℝ k f x) K := fun x hx =>
    (((hf.contDiffAt (hO.mem_nhds (hKO hx))).iteratedFDeriv_right (m := 0)
      (by exact_mod_cast le_top)).continuousAt).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨C, fun x hx => ?_⟩
  obtain ⟨τ, hτ, hinv⟩ := hcover x hx
  rw [mul_one, show iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k f (x - τ) by
    conv_lhs => rw [← sub_add_cancel x τ, ← iteratedFDeriv_comp_add_right k τ (x - τ),
      show (fun y => f (y + τ)) = f from funext hinv]]
  exact hC _ hτ

omit hO hSO

/-- The derivatives are bounded on a compact set. -/
theorem of_isCompact {K : Set E} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hK : IsCompact K)
    (hKO : K ⊆ O) : DerivBoundOn N (fun _ => 1) f K :=
  of_invariant hO hf hK hKO fun x hx => ⟨0, by simpa using hx, fun y => by simp⟩

/-- A smooth function of compact support has bounded derivatives. -/
theorem of_hasCompactSupport (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (S : Set E) :
    DerivBoundOn N (fun _ => 1) f S := by
  refine ⟨fun k _ => ?_⟩
  obtain ⟨C, hC⟩ := (hc.iteratedFDeriv k).exists_bound_of_continuous
    (hf.continuous_iteratedFDeriv (mod_cast le_top))
  exact ⟨C, fun x _ => by simpa using hC x⟩

/-- Where a function vanishes nearby it satisfies every bound, so a bound on a set extends to all
points outside of it at which the function vanishes nearby. -/
theorem of_eventuallyEq_zero (hw : ∀ x ∈ T, 0 ≤ w x) (h : DerivBoundOn N w f S)
    (hz : ∀ x ∈ T, x ∉ S → f =ᶠ[𝓝 x] 0) : DerivBoundOn N w f T := by
  refine ⟨fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := h.exists_bound k hk
  refine ⟨max C 0, fun x hx => ?_⟩
  by_cases hxS : x ∈ S
  · exact (hC x hxS).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw x hx))
  · rw [((hz x hx hxS).iteratedFDeriv ℝ k).eq_of_nhds]
    have h0 : iteratedFDeriv ℝ k (0 : E → F) x = 0 := by
      rcases eq_or_ne k 0 with rfl | h
      · ext m; simp
      · rw [show (0 : E → F) = fun _ => (0 : F) from rfl, iteratedFDeriv_const_of_ne h]; rfl
    rw [h0, norm_zero]
    exact mul_nonneg (le_max_right _ _) (hw x hx)

/-- **Differences.**  If `Φ` has bounded derivatives on a convex set containing the values of `b`
and `b + g`, the derivatives of `b` of positive order are bounded, and those of `g` are bounded by
a weight at most one, then `Φ (b + g) - Φ b` has the bound of `g`. -/
theorem comp_add_sub_comp {b g : E → F} (hO : IsOpen O) (hSO : S ⊆ O) {V T : Set F}
    (hV : IsOpen V) (hTV : T ⊆ V) (hT : Convex ℝ T) (hb : ContDiffOn ℝ ∞ b O)
    (hg : ContDiffOn ℝ ∞ g O) (hbV : MapsTo b O V) (hbgV : MapsTo (b + g) O V)
    (hbT : MapsTo b S T) (hbgT : MapsTo (b + g) S T) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hw1 : ∀ x ∈ S, w x ≤ 1) {N : ℕ} (hdb : DerivBoundOn N (fun _ => 1) (_root_.fderiv ℝ b) S)
    (hgb : DerivBoundOn (N + 1) w g S) :
    ∀ (Φ : F → G), ContDiffOn ℝ ∞ Φ V → DerivBoundOn (N + 1) (fun _ => 1) Φ T →
      DerivBoundOn N w (fun x => Φ (b x + g x) - Φ (b x)) S := by
  induction N generalizing G with
  | zero =>
    intro Φ hΦ hΦb
    refine of_norm_le ?_
    obtain ⟨C, hC0, hC⟩ := hΦb.exists_le fun _ _ => zero_le_one
    obtain ⟨D, hD0, hD⟩ := hgb.exists_le hw
    refine ⟨C * D, fun x hx => ?_⟩
    have hmv := hT.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Φ)
      (fun y hy => (hΦ.differentiableOn (by simp)).differentiableAt (hV.mem_nhds (hTV hy)))
      (fun y hy => by
        have := hC 1 le_rfl y hy
        rwa [norm_iteratedFDeriv_one, mul_one] at this) (hbT hx) (hbgT hx)
    refine hmv.trans ?_
    rw [Pi.add_apply, add_sub_cancel_left, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    have := hD 0 (Nat.zero_le _) x hx
    rwa [norm_iteratedFDeriv_zero] at this
  | succ N ih =>
    intro Φ hΦ hΦb
    have h0 := ih (hdb.mono_order N.le_succ) (hgb.mono_order (by omega)) Φ hΦ
      (hΦb.mono_order (by omega))
    have hΦ' : ContDiffOn ℝ ∞ (_root_.fderiv ℝ Φ) V := hΦ.fderiv_of_isOpen hV (by simp)
    have h1 := ih (hdb.mono_order N.le_succ) (hgb.mono_order (by omega)) (_root_.fderiv ℝ Φ) hΦ'
      hΦb.fderiv
    have hdb' : ContDiffOn ℝ ∞ (_root_.fderiv ℝ b) O := hb.fderiv_of_isOpen hO (by simp)
    have hdg : ContDiffOn ℝ ∞ (_root_.fderiv ℝ g) O := hg.fderiv_of_isOpen hO (by simp)
    have hψ : ContDiffOn ℝ ∞ (fun x => _root_.fderiv ℝ Φ (b x)) O := hΦ'.comp hb hbV
    have hψ' : ContDiffOn ℝ ∞
        (fun x => _root_.fderiv ℝ Φ (b x + g x) - _root_.fderiv ℝ Φ (b x)) O :=
      (hΦ'.comp (hb.add hg) hbgV).sub hψ
    have hgd : DerivBoundOn N w (_root_.fderiv ℝ g) S := (hgb.mono_order (by omega)).fderiv
    let B : (F →L[ℝ] G) →L[ℝ] (E →L[ℝ] F) →L[ℝ] E →L[ℝ] G := ContinuousLinearMap.compL ℝ E F G
    have hsum : DerivBoundOn N (fun _ => 1) (_root_.fderiv ℝ b + _root_.fderiv ℝ g) S :=
      add hO hSO hdb' hdg (hdb.mono_order N.le_succ)
        (hgd.mono_weight hw (K := 1) fun x hx => by simpa using hw1 x hx)
    have hA := bilinear hO hSO B hψ' (hdb'.add hdg) hw (fun _ _ => zero_le_one) h1 hsum
    have hΦb' : DerivBoundOn N w (_root_.fderiv ℝ g) S := hgd
    have hB0 : DerivBoundOn N (fun _ => 1) (fun x => _root_.fderiv ℝ Φ (b x)) S :=
      comp hO hSO hV hTV hΦ' hb hbV hbT (fun _ _ => zero_le_one) (K := 1) (fun _ _ => by simp)
        (hΦb.fderiv.mono_order N.le_succ) (hdb.mono_order N.le_succ)
    have hB := bilinear hO hSO B hψ hdg (fun _ _ => zero_le_one) hw hB0 hΦb'
    have htot := add hO hSO
      (B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hψ'.prodMk (hdb'.add hdg)))
      (B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hψ.prodMk hdg))
      (hA.mono_weight (w' := w) (fun x hx => mul_nonneg (hw x hx) zero_le_one) (K := 1)
        fun x _ => le_of_eq (mul_comm _ _))
      (hB.mono_weight (w' := w) (fun x hx => mul_nonneg zero_le_one (hw x hx)) (K := 1)
        fun x _ => le_rfl)
    refine of_fderiv h0.exists_norm_le (htot.congr_eventuallyEq fun x hx => ?_)
    · filter_upwards [hO.mem_nhds (hSO hx)] with y hy
      have hd1 := ((hΦ.differentiableOn (by simp)).differentiableAt
        (hV.mem_nhds (hbgV hy))).hasFDerivAt
      have hd2 := ((hΦ.differentiableOn (by simp)).differentiableAt
        (hV.mem_nhds (hbV hy))).hasFDerivAt
      have hb1 := ((hb.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hy)).hasFDerivAt
      have hg1 := ((hg.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hy)).hasFDerivAt
      refine ((hd1.comp y (hb1.add hg1)).sub (hd2.comp y hb1)).fderiv.trans ?_
      simp only [B, Pi.add_apply, Function.comp_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_add]
      abel

end DerivBoundOn
