/-
An isotopy of the half space which follows a germ of the plane that is tangent to the identity.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.IsotopicRegular
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Germs of the plane tangent to the identity

A germ of a map of the plane that fixes the origin and is strictly differentiable there with
derivative the identity is the end of an isotopy of space that keeps all depths and is the
identity outside a small ball.  In an embedded piece of a half space this gives an isotopy with
small support that keeps the image of the plane and follows the germ on it.

## Main results

* `DefectTQFT.exists_germ_isotopy`: the isotopy of space.
* `DefectTQFT.exists_isotopy_germ_embedded`: the isotopy carried by an embedding.
-/

open Set Filter Function Topology Metric
open scoped unitInterval

noncomputable section

namespace DefectTQFT

/-- **A germ tangent to the identity is the end of a small isotopy of space.**  The isotopy keeps
the depths. -/
theorem exists_germ_isotopy {φ : ℝ × ℝ → ℝ × ℝ} (h0 : φ 0 = 0)
    (hd : HasStrictFDerivAt φ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0) {N : Set (ℝ × ℝ × ℝ)}
    (hN : N ∈ 𝓝 0) :
    ∃ (Ψ : I × (ℝ × ℝ × ℝ) ≃ₜ I × (ℝ × ℝ × ℝ)) (D : Set (ℝ × ℝ × ℝ)), IsCompact D ∧ D ⊆ N ∧
      (∀ q, (Ψ q).1 = q.1) ∧ (∀ p, Ψ (0, p) = (0, p)) ∧
      (∀ τ p, p ∉ D → Ψ (τ, p) = (τ, p)) ∧ (∀ q, (Ψ q).2.2.2 = q.2.2.2) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ τ : I, Ψ (τ, (z.1, z.2, 0)) =
        (τ, ((z + (τ : ℝ) • (φ z - z)).1, (z + (τ : ℝ) • (φ z - z)).2, 0)) := by
  set d : ℝ × ℝ → ℝ × ℝ := fun z => φ z - z
  have hd' : HasStrictFDerivAt d (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) 0 := by
    simpa [d] using hd.fun_sub (hasStrictFDerivAt_id (𝕜 := ℝ) (0 : ℝ × ℝ))
  obtain ⟨U, hU, hlip⟩ := hd'.exists_lipschitzOnWith_of_nnnorm_lt (K := (1 / 8 : NNReal)) (by simp)
  obtain ⟨e₁, he₁, hball₁⟩ := nhds_basis_closedBall.mem_iff.1 hU
  obtain ⟨e₂, he₂, hball₂⟩ := nhds_basis_closedBall.mem_iff.1 hN
  set r : ℝ := min e₁ e₂ / 2
  have hr : 0 < r := by positivity
  have hr₁ : 2 * r ≤ e₁ := by simp only [r]; linarith [min_le_left e₁ e₂]
  have hr₂ : 2 * r ≤ e₂ := by simp only [r]; linarith [min_le_right e₁ e₂]
  -- the cut off
  set κ : ℝ × ℝ × ℝ → ℝ := fun p => max 0 (min 1 (2 - ‖p‖ / r))
  have hκ0 : ∀ p, 2 * r ≤ ‖p‖ → κ p = 0 := fun p hp => by
    have : 2 ≤ ‖p‖ / r := (le_div_iff₀ hr).2 hp
    simp only [κ]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hκ1 : ∀ p, ‖p‖ ≤ r → κ p = 1 := fun p hp => by
    have : ‖p‖ / r ≤ 1 := (div_le_one hr).2 hp
    simp only [κ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hκb : ∀ p, 0 ≤ κ p ∧ κ p ≤ 1 := fun p =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hκl : ∀ p q, |κ p - κ q| ≤ ‖p - q‖ / r := fun p q => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    refine max_le (by positivity) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero]
    refine max_le (by positivity) ?_
    rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hr, abs_sub_comm]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le p q) hr.le
  -- the displacement
  set S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    (κ p * (d (p.1, p.2.1)).1, κ p * (d (p.1, p.2.1)).2, 0)
  have hz : ∀ p : ℝ × ℝ × ℝ, ‖((p.1, p.2.1) : ℝ × ℝ)‖ ≤ ‖p‖ := fun p => by
    simp only [Prod.norm_def]
    exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  have hin : ∀ p : ℝ × ℝ × ℝ, ‖p‖ ≤ 2 * r → ((p.1, p.2.1) : ℝ × ℝ) ∈ U := fun p hp =>
    hball₁ (mem_closedBall_zero_iff.2 ((hz p).trans (hp.trans hr₁)))
  have hdl : ∀ p q : ℝ × ℝ × ℝ, ‖p‖ ≤ 2 * r → ‖q‖ ≤ 2 * r →
      ‖d (p.1, p.2.1) - d (q.1, q.2.1)‖ ≤ 1 / 8 * ‖p - q‖ := fun p q hp hq => by
    have h := hlip.norm_sub_le (hin p hp) (hin q hq)
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_left (hz (p - q)) (by norm_num))
  have hdb : ∀ p : ℝ × ℝ × ℝ, ‖p‖ ≤ 2 * r → ‖d (p.1, p.2.1)‖ ≤ r / 4 := fun p hp => by
    have hd0 : d (0, 0) = 0 := by simp [d, Prod.mk_zero_zero, h0]
    have h := hdl p 0 hp (by simp; positivity)
    rw [show ((0 : ℝ × ℝ × ℝ).1, (0 : ℝ × ℝ × ℝ).2.1) = ((0 : ℝ), (0 : ℝ)) from rfl, hd0,
      sub_zero, sub_zero] at h
    linarith
  have hSn : ∀ (a : ℝ) (z : ℝ × ℝ), ‖((a * z.1, a * z.2, 0) : ℝ × ℝ × ℝ)‖ = |a| * ‖z‖ :=
    fun a z => by
      simp [Prod.norm_def, Real.norm_eq_abs, mul_max_of_nonneg _ _ (abs_nonneg a),
        mul_nonneg (abs_nonneg a) (abs_nonneg z.2)]
  have hSb : ∀ p, ‖S p‖ ≤ r / 4 := fun p => by
    rw [hSn, abs_of_nonneg (hκb p).1]
    rcases le_or_gt ‖p‖ (2 * r) with hp | hp
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hκb p).2).trans (hdb p hp)
    · rw [hκ0 p hp.le, zero_mul]
      positivity
  have hSl : ∀ p q, ‖S p - S q‖ ≤ ‖p - q‖ / 2 := by
    suffices key : ∀ p q, ‖p‖ ≤ 2 * r → ‖S p - S q‖ ≤ ‖p - q‖ / 2 by
      intro p q
      rcases le_or_gt ‖p‖ (2 * r) with hp | hp
      · exact key p q hp
      rcases le_or_gt ‖q‖ (2 * r) with hq | hq
      · rw [norm_sub_rev, norm_sub_rev p]
        exact key q p hq
      · have : S p - S q = 0 := by simp [S, hκ0 p hp.le, hκ0 q hq.le]
        rw [this, norm_zero]
        positivity
    intro p q hp
    have hdec : S p - S q = ((κ p - κ q) * (d (p.1, p.2.1)).1, (κ p - κ q) * (d (p.1, p.2.1)).2,
        (0 : ℝ)) + (κ q * (d (p.1, p.2.1) - d (q.1, q.2.1)).1,
          κ q * (d (p.1, p.2.1) - d (q.1, q.2.1)).2, (0 : ℝ)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [S] <;> ring
    rw [hdec]
    refine (norm_add_le _ _).trans ?_
    rw [hSn, hSn, abs_of_nonneg (hκb q).1]
    have h₁ : |κ p - κ q| * ‖d (p.1, p.2.1)‖ ≤ ‖p - q‖ / 4 := by
      refine (mul_le_mul (hκl p q) (hdb p hp) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      field_simp
    have h₂ : κ q * ‖d (p.1, p.2.1) - d (q.1, q.2.1)‖ ≤ ‖p - q‖ / 8 := by
      rcases le_or_gt ‖q‖ (2 * r) with hq | hq
      · exact (mul_le_of_le_one_left (norm_nonneg _) (hκb q).2).trans
          ((hdl p q hp hq).trans_eq (by ring))
      · rw [hκ0 q hq.le, zero_mul]
        positivity
    linarith [norm_nonneg (p - q)]
  have hSc : Continuous S := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun p q => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact (hSl p q).trans (half_le_self (norm_nonneg _))
  -- the isotopy
  set F : I × (ℝ × ℝ × ℝ) → I × (ℝ × ℝ × ℝ) := fun q => (q.1, q.2 + (q.1 : ℝ) • S q.2)
  have hFc : Continuous F := by fun_prop
  have hanti : AntilipschitzWith (2 + r.toNNReal) F :=
    AntilipschitzWith.of_le_mul_dist fun a b => by
      obtain ⟨τ, p⟩ := a
      obtain ⟨τ', q⟩ := b
      have h₁ : dist τ τ' ≤ dist (F (τ, p)) (F (τ', q)) := by
        rw [Prod.dist_eq]
        exact le_max_left _ _
      have h₂ : ‖(p + (τ : ℝ) • S p) - (q + (τ' : ℝ) • S q)‖ ≤ dist (F (τ, p)) (F (τ', q)) := by
        rw [← dist_eq_norm, Prod.dist_eq]
        exact le_max_right _ _
      have h₃ : ‖(τ : ℝ) • S p - (τ' : ℝ) • S q‖ ≤ ‖p - q‖ / 2 + r / 4 * dist τ τ' := by
        rw [show (τ : ℝ) • S p - (τ' : ℝ) • S q =
          (τ : ℝ) • (S p - S q) + ((τ : ℝ) - τ') • S q by module]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg τ.2.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) τ.2.2).trans (hSl p q)
        · rw [norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hSb q) (norm_nonneg _)
      have h₄ : ‖p - q‖ ≤ ‖(p + (τ : ℝ) • S p) - (q + (τ' : ℝ) • S q)‖ +
          ‖(τ : ℝ) • S p - (τ' : ℝ) • S q‖ := by
        refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
        congr 1
        abel
      have h₅ : 0 ≤ dist (F (τ, p)) (F (τ', q)) := dist_nonneg
      have h₆ : (0 : ℝ) ≤ dist τ τ' := dist_nonneg
      push_cast [Real.coe_toNNReal r hr.le]
      rw [Prod.dist_eq, max_le_iff, dist_eq_norm (E := ℝ × ℝ × ℝ)]
      constructor <;> nlinarith
  have hsurj : Surjective F := fun ⟨τ, y⟩ => by
    have hc : ContractingWith (1 / 2) fun p => y - (τ : ℝ) • S p := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, ← smul_sub, norm_smul,
        norm_sub_rev (S q), Real.norm_eq_abs, abs_of_nonneg τ.2.1]
      push_cast
      linarith [(mul_le_of_le_one_left (norm_nonneg _) τ.2.2).trans (hSl p q)]
    have hp := hc.fixedPoint_isFixedPt
    set p := ContractingWith.fixedPoint _ hc
    exact ⟨(τ, p), Prod.ext rfl (eq_sub_iff_add_eq.1 hp.eq.symm)⟩
  let e := Equiv.ofBijective F ⟨hanti.injective, hsurj⟩
  refine ⟨⟨e, hFc, (hanti.to_rightInverse e.right_inv).continuous⟩, closedBall 0 (2 * r),
    isCompact_closedBall _ _, (closedBall_subset_closedBall hr₂).trans hball₂, fun _ => rfl,
    fun p => ?_, fun τ p hp => ?_, fun q => ?_, ?_⟩
  · show F (0, p) = (0, p)
    simp [F]
  · show F (τ, p) = (τ, p)
    have : κ p = 0 := hκ0 p (le_of_lt (not_le.1 fun h => hp (mem_closedBall_zero_iff.2 h)))
    simp [F, S, this]
  · show (q.2 + (q.1 : ℝ) • S q.2).2.2 = q.2.2.2
    simp [S]
  · filter_upwards [closedBall_mem_nhds (0 : ℝ × ℝ) hr] with z hz τ
    show F (τ, (z.1, z.2, 0)) = _
    have hz' : ‖((z.1, z.2, 0) : ℝ × ℝ × ℝ)‖ ≤ r := by
      simpa [Prod.norm_def] using mem_closedBall_zero_iff.1 hz
    simp [F, S, hκ1 _ hz', d]

/-- **The isotopy in an embedded piece of a half space.**  It is the identity outside `O`, keeps
the image of the plane and follows the line from the identity to the germ on it. -/
theorem exists_isotopy_germ_embedded {M : Type*} [TopologicalSpace M] [T2Space M]
    {j : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (hN0 : (0 : ℝ × ℝ × ℝ) ∈ N)
    (hj : IsOpenEmbedding fun p : {p : ℝ × ℝ × ℝ // p ∈ N ∧ 0 ≤ p.2.2} => j p)
    {φ : ℝ × ℝ → ℝ × ℝ} (h0 : φ 0 = 0)
    (hd : HasStrictFDerivAt φ (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0) {O : Set M}
    (hO : O ∈ 𝓝 (j 0)) :
    ∃ G : I × M ≃ₜ I × M, (∀ q, (G q).1 = q.1) ∧ (∀ x, G (0, x) = (0, x)) ∧
      (∀ τ x, x ∉ O → G (τ, x) = (τ, x)) ∧
      (∀ τ, ∀ x ∈ j '' (N ∩ {p | p.2.2 = 0}), (G (τ, x)).2 ∈ j '' (N ∩ {p | p.2.2 = 0}) ∧
        (G.symm (τ, x)).2 ∈ j '' (N ∩ {p | p.2.2 = 0})) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 0, ∀ τ : I, G (τ, j (z.1, z.2, 0)) =
        (τ, j ((z + (τ : ℝ) • (φ z - z)).1, (z + (τ : ℝ) • (φ z - z)).2, 0)) := by
  set H : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.2.2}
  have hH : IsClosed H := isClosed_le continuous_const (by fun_prop)
  let X := {p : ℝ × ℝ × ℝ // p ∈ N ∧ 0 ≤ p.2.2}
  let z₀ : X := ⟨0, hN0, le_rfl⟩
  obtain ⟨P, hP, hP0, hPO⟩ : ∃ P : Set (ℝ × ℝ × ℝ), IsOpen P ∧ (0 : ℝ × ℝ × ℝ) ∈ P ∧
      Subtype.val ⁻¹' P ⊆ (fun p : X => j p) ⁻¹' O := by
    have h : (fun p : X => j p) ⁻¹' O ∈ 𝓝 z₀ := hj.continuous.continuousAt.preimage_mem_nhds hO
    rw [nhds_subtype_eq_comap, mem_comap] at h
    obtain ⟨u, hu, hsub⟩ := h
    obtain ⟨P, hPu, hP, hP0⟩ := _root_.mem_nhds_iff.1 hu
    exact ⟨P, hP, hP0, (preimage_mono hPu).trans hsub⟩
  obtain ⟨Ψ, D, hD, hDN, hΨ1, hΨ0, hΨout, hΨs, hΨev⟩ := exists_germ_isotopy h0 hd
    (inter_mem (hN.mem_nhds hN0) (hP.mem_nhds hP0))
  have hiff : ∀ q : I × (ℝ × ℝ × ℝ), (q.2 ∈ N ∧ 0 ≤ q.2.2.2) ↔
      ((Ψ q).2 ∈ N ∧ 0 ≤ (Ψ q).2.2.2) := fun ⟨τ, p⟩ => by
    rw [hΨs]
    refine and_congr_left' ?_
    by_cases hp : p ∈ D
    · refine iff_of_true (hDN hp).1 ?_
      by_contra h
      have e := hΨout (Ψ (τ, p)).1 (Ψ (τ, p)).2 fun hd => h (hDN hd).1
      rw [Prod.mk.eta] at e
      exact h (by rw [Ψ.injective e]; exact (hDN hp).1)
    · rw [hΨout τ p hp]
  let e : I × X ≃ₜ {q : I × (ℝ × ℝ × ℝ) // q.2 ∈ N ∧ 0 ≤ q.2.2.2} :=
    { toFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      invFun := fun q => (q.1.1, ⟨q.1.2, q.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) _
      continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _) }
  let R : I × X ≃ₜ I × X := (e.trans (Ψ.subtype hiff)).trans e.symm
  have hR : ∀ (τ : I) (p : X),
      ((R (τ, p)).1, ((R (τ, p)).2 : ℝ × ℝ × ℝ)) = Ψ (τ, (p : ℝ × ℝ × ℝ)) :=
    fun τ p => rfl
  set D' : Set X := {x | (x : ℝ × ℝ × ℝ) ∈ D}
  have hD'c : IsCompact D' := by
    have : D' = Subtype.val ⁻¹' (D ∩ H) := ext fun x => ⟨fun h => ⟨h, x.2.2⟩, fun h => h.1⟩
    rw [this]
    exact IsInducing.subtypeVal.isCompact_preimage' (hD.inter_right hH)
      fun p hp => ⟨⟨p, (hDN hp.1).1, hp.2⟩, rfl⟩
  obtain ⟨G, hGj, hGout⟩ := Canon.exists_homeomorph_extend (IsOpenEmbedding.id.prodMap hj) R
    (isCompact_univ.prod hD'c) fun q hq => by
      have h := (hR q.1 q.2).trans (hΨout _ _ fun h => hq ⟨trivial, h⟩)
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      exact Prod.ext h₁ (Subtype.ext h₂)
  have hin : ∀ (τ : I) (x : X), G (τ, j x) = (τ, j (Ψ (τ, (x : ℝ × ℝ × ℝ))).2) := fun τ x => by
    refine (hGj (τ, x)).trans ?_
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hR τ x)
    exact Prod.ext (h₁.trans (hΨ1 _)) (congrArg j h₂)
  have hout : ∀ (τ : I) (y : M), y ∉ (fun x : X => j x) '' D' → G (τ, y) = (τ, y) :=
    fun τ y hy => hGout _ (by
      rintro ⟨⟨τ', x⟩, ⟨-, hx⟩, h⟩
      exact hy ⟨x, hx, congrArg Prod.snd h⟩)
  have hfst : ∀ q, (G q).1 = q.1 := fun ⟨τ, y⟩ => by
    by_cases hy : y ∈ (fun x : X => j x) '' D'
    · obtain ⟨x, -, rfl⟩ := hy
      rw [hin]
    · rw [hout τ y hy]
  refine ⟨G, hfst, fun y => ?_, fun τ y hy => ?_, fun τ y hy => ?_, ?_⟩
  · by_cases hy : y ∈ (fun x : X => j x) '' D'
    · obtain ⟨x, -, rfl⟩ := hy
      rw [hin, hΨ0]
    · exact hout 0 y hy
  · refine hout τ y ?_
    rintro ⟨x, hx, rfl⟩
    exact hy (hPO (show x ∈ Subtype.val ⁻¹' P from (hDN hx).2))
  · obtain ⟨p, ⟨hpN, hp⟩, rfl⟩ := hy
    have hx : p ∈ N ∧ 0 ≤ p.2.2 := ⟨hpN, (show p.2.2 = 0 from hp).ge⟩
    refine ⟨⟨(Ψ (τ, p)).2, ⟨((hiff (τ, p)).1 hx).1, (hΨs _).trans hp⟩,
      (congrArg Prod.snd (hin τ ⟨p, hx⟩)).symm⟩, ?_⟩
    have h₁ : (Ψ.symm (τ, p)).1 = τ := by
      rw [← hΨ1 (Ψ.symm (τ, p)), Ψ.apply_symm_apply]
    have h₂ : (Ψ.symm (τ, p)).2.2.2 = p.2.2 := by
      rw [← hΨs (Ψ.symm (τ, p)), Ψ.apply_symm_apply]
    have hx' : (Ψ.symm (τ, p)).2 ∈ N ∧ 0 ≤ (Ψ.symm (τ, p)).2.2.2 :=
      (hiff _).2 (by rw [Ψ.apply_symm_apply]; exact hx)
    refine ⟨(Ψ.symm (τ, p)).2, ⟨hx'.1, h₂.trans hp⟩, ?_⟩
    have : G (τ, j (Ψ.symm (τ, p)).2) = (τ, j p) := by
      refine (hin τ ⟨_, hx'⟩).trans (Prod.ext rfl (congrArg j ?_))
      show (Ψ (τ, (Ψ.symm (τ, p)).2)).2 = p
      rw [show (τ, (Ψ.symm (τ, p)).2) = Ψ.symm (τ, p) from Prod.ext h₁.symm rfl,
        Ψ.apply_symm_apply]
    rw [← this, G.symm_apply_apply]
  · have hc : ContinuousAt (fun z : ℝ × ℝ => ((z.1, z.2, 0) : ℝ × ℝ × ℝ)) 0 := by fun_prop
    filter_upwards [hΨev, hc.preimage_mem_nhds (hN.mem_nhds hN0)] with z hz hzN τ
    have key := hin τ ⟨(z.1, z.2, 0), hzN, le_rfl⟩
    rwa [hz τ] at key

end DefectTQFT
