/-
Limits that are graphs of functions with several values have branches.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.BranchDiscs
import Canon.Lemmas.EmbeddedContact.ManyValued.VerticalBump
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxCoordinates
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Positivity

/-!
# Branches of graphs

A limit of curves which is, in some coordinates, the graph of a holomorphic function with several
values is near each of its points a union of finitely many holomorphic discs, and small discs across
one of them have the number of values on it.

## Main results

* `EmbeddedContact.IsGraphBox.hasBranches`: this statement.
-/

open scoped Manifold ContDiff
open Complex Metric Set Filter Topology FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Φ : ℂ × ℂ → ℝ × M} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
  {p : ℂ × ℂ}

/-- Limits lie in the graph. -/
theorem IsGraphBox.exists_eq_of_mem_limitSet [IsManifold (𝓡 3) ∞ M] {Z : ℕ → Set (ℝ × M)}
    {c : ℕ → (ℂ → ℝ × M) → ℤ} {R : ℝ} {N : ℕ} {y : ℂ → Fin N → ℂ} (h : IsGraphBox X Z c R Φ J y)
    (hp : p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R) (hq : Φ p ∈ limitSet Z) : ∃ i, y p.1 i = p.2 := by
  by_contra h0
  push Not at h0
  obtain ⟨K, g, a, b, y', hy, -⟩ := h.exists_isManyValued
  have hV : IsOpen (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R) := isOpen_ball.prod isOpen_ball
  obtain ⟨η, hη, hη0⟩ : ∃ η > 0, ∀ i, 3 * η < ‖y p.1 i - p.2‖ := by
    have h1 (i : Fin N) : ∀ᶠ η in 𝓝[>] (0 : ℝ), 3 * η < ‖y p.1 i - p.2‖ := by
      have h2 : Tendsto (fun η : ℝ => 3 * η) (𝓝 0) (𝓝 (3 * 0)) := tendsto_id.const_mul 3
      exact nhdsWithin_le_nhds (h2.eventually_lt_const (by simpa [sub_eq_zero] using h0 i))
    exact (eventually_mem_nhdsWithin.and (eventually_all.2 h1)).exists
  obtain ⟨r, hr, -, hr'⟩ := exists_forall_exists_norm_sub_lt isOpen_ball hy.continuousOn hp.1 hη
  have h1 : ∀ᶠ q in 𝓝 p, q ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R ∧ q.1 ∈ closedBall p.1 r ∧
      ‖q.2 - p.2‖ < η :=
    (hV.eventually_mem hp).and (((continuous_fst.tendsto p).eventually
      (closedBall_mem_nhds p.1 hr)).and ((continuous_snd.tendsto p).eventually
        (mem_of_superset (ball_mem_nhds p.2 hη) fun z hz => mem_ball_iff_norm.1 hz)))
  have h2 := hq _ (h.isBox.map_nhds hV hp ▸ image_mem_map h1)
  obtain ⟨n, ⟨-, ⟨q, ⟨hqV, hq1, hq2⟩, rfl⟩, hqZ⟩, h3⟩ :=
    (h2.and_eventually (h.exists_norm_sub_lt η hη)).exists
  obtain ⟨i, hi⟩ := h3 q hqV hqZ
  obtain ⟨j, hj⟩ := hr' q.1 hq1 i
  have h4 : y p.1 j - p.2 = -(y q.1 i - y p.1 j) + -(q.2 - y q.1 i) + (q.2 - p.2) := by ring
  have h5 := norm_add_le (-(y q.1 i - y p.1 j) + -(q.2 - y q.1 i)) (q.2 - p.2)
  have h6 := norm_add_le (-(y q.1 i - y p.1 j)) (-(q.2 - y q.1 i))
  rw [norm_neg, norm_neg] at h6
  rw [← h4] at h5
  linarith [hη0 j]

/-- A smooth map of the plane to a vertical disc. -/
theorem exists_contDiff_vertical_zero {R : ℝ} {x z : ℂ} (hz : ‖z‖ < R) : ∃ G : ℂ → ℂ × ℂ,
    ContDiff ℝ ∞ G ∧ (∀ w, (G w).1 = x ∧ ‖(G w).2‖ < R) ∧ ∀ᶠ w in 𝓝 0, G w = (x, z + w) := by
  obtain ⟨g, hg, hg2, hg1⟩ := exists_contDiff_eventuallyEq_id (isOpen_ball (x := (0 : ℂ)) (ε := 2))
    (closedBall_subset_ball one_lt_two)
  have hr : 0 < (R - ‖z‖) / 2 := by linarith
  set r := (R - ‖z‖) / 2 with hr'
  refine ⟨fun w => (x, z + r • g (r⁻¹ • w)), contDiff_const.prodMk (contDiff_const.add
    ((hg.comp (contDiff_id.const_smul _)).const_smul _)), fun w => ⟨rfl, ?_⟩, ?_⟩
  · have h1 := mem_ball_zero_iff.1 (hg2 (r⁻¹ • w))
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    have h2 := mul_lt_mul_of_pos_left h1 hr
    linarith
  · have h1 : Tendsto (fun w : ℂ => r⁻¹ • w) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).const_smul r⁻¹
    filter_upwards [h1.eventually (hg1 0 (by simp))] with w hw
    simp only [hw, id, smul_inv_smul₀ hr.ne']

/-- Vertical vectors are not in other complex lines. -/
theorem vertical_ne_smul_add_smul {T : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hT : ∀ u, T (T u) = -u)
    (hv : T (0, 1) = (0, I)) {u : ℂ × ℂ} (hu : u.1 ≠ 0) (r s : ℝ) : (0, 1) ≠ r • u + s • T u := by
  intro h6
  have h7 := congrArg T h6
  rw [hv, map_add, map_smul, map_smul, hT] at h7
  have h8 := congrArg Prod.fst h6
  have h9 := congrArg Prod.fst h7
  simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_neg] at h8 h9
  have h10 : (r ^ 2 + s ^ 2) • u.1 = 0 := by
    have h11 : (r ^ 2 + s ^ 2) • u.1 = r • (r • u.1 + s • (T u).1) -
        s • (r • (T u).1 + s • -u.1) := by
      module
    rw [h11, ← h8, ← h9, smul_zero, smul_zero, sub_zero]
  have h11 := (smul_eq_zero.1 h10).resolve_right hu
  have hr : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg s]
  have hs : s = 0 := by nlinarith [sq_nonneg r, sq_nonneg s]
  simp [hr, hs] at h6

/-- **Branches of graphs**: a limit that is the graph of a holomorphic function with several values
is near each point a union of holomorphic discs. -/
theorem IsGraphBox.hasBranches [IsManifold (𝓡 3) ∞ M] {Z : ℕ → Set (ℝ × M)}
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {c : ℕ → (ℂ → ℝ × M) → ℤ} {R : ℝ} {N : ℕ} {y : ℂ → Fin N → ℂ} (hX : IsTamedStructure α X)
    (h : IsGraphBox X Z c R Φ J y) (hp : p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R) :
    HasBranches α X Z c (Φ p) := by
  have hV : IsOpen (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R) := isOpen_ball.prod isOpen_ball
  have hsub : ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R :=
    prod_mono_right (ball_subset_ball h.one_lt.le)
  obtain ⟨K, g, a, b, y', hy, hab⟩ := h.exists_isManyValued
  obtain ⟨K₀, hK₀⟩ := h.exists_isNearlyStandard
  obtain ⟨l, F, k, hF, hinj, hcov⟩ := hy.exists_discs (h.isBox.contDiffOn.mono hsub)
    (K₀ := K₀) ⟨fun q hq => hK₀.apply_apply q (hsub hq),
      fun q hq => hK₀.norm_sub_smul_le q (hsub hq),
      fun q q' hq hq' => hK₀.norm_sub_le q q' (hsub hq) (hsub hq')⟩
    (fun q hq => h.apply_vertical q (hsub hq)) hab h.norm_lt_one (mem_ball_zero_iff.1 hp.1) p.2
  have hFV (j : Fin l) : MapsTo (F j) (ball 0 1) (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R) :=
    fun ζ hζ => hsub ((hF j).2.2.2 ζ hζ).1
  refine ⟨l, fun j => Φ ∘ F j, k, fun j => ⟨(hF j).1, congrArg Φ (hF j).2.1,
    h.isBox.isHolomorphicMap hV hK₀.apply_apply isOpen_ball (hF j).2.2.1 (hFV j)
      fun ζ hζ => ((hF j).2.2.2 ζ hζ).2.1⟩, fun q hq q' hq' hqq => hinj hq hq'
        (h.isBox.injOn (hFV _ hq.1) (hFV _ hq'.1) hqq), fun U hU => ?_, fun j ζ hζ => ?_⟩
  · rw [← h.isBox.map_nhds hV hp, eventually_map]
    filter_upwards [hcov U hU, hV.eventually_mem hp] with q hq hqV hqZ
    obtain ⟨j, ζ, hζ, hj⟩ := hq (h.exists_eq_of_mem_limitSet hqV hqZ)
    exact ⟨j, ζ, hζ, congrArg Φ hj⟩
  · obtain ⟨hζV, hI, hζ0⟩ := (hF j).2.2.2 ζ hζ.1
    obtain ⟨h1, h2, h3⟩ := hζ0 hζ.2
    refine ⟨fun h4 => h1 (congrArg Prod.fst (h.isBox.injOn (hsub hζV) hp h4)), ?_⟩
    obtain ⟨G, hG, hGR, hG0⟩ := exists_contDiff_vertical_zero (R := R) (x := (F j ζ).1)
      (mem_ball_zero_iff.1 (hsub hζV).2)
    have hGV (w : ℂ) : G w ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R :=
      ⟨(hGR w).1 ▸ hζV.1, mem_ball_zero_iff.2 (hGR w).2⟩
    refine ⟨Φ ∘ G, contMDiffOn_univ.1 (h.isBox.contMDiffOn.comp hG.contMDiff.contMDiffOn
      fun w _ => hGV w), ?_, ?_, ?_⟩
    · rw [Function.comp_apply, hG0.self_of_nhds, add_zero]
      rfl
    · have hG1 : G 0 = F j ζ := by rw [hG0.self_of_nhds, add_zero]
      have hG2 (w : ℂ) : fderiv ℝ G 0 w = (0, w) := by
        have h4 : HasFDerivAt (fun w => ((F j ζ).1, (F j ζ).2 + w)) (ContinuousLinearMap.inr ℝ ℂ ℂ)
            0 := (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id _).const_add _)
        rw [EventuallyEq.fderiv_eq hG0, h4.fderiv]
        rfl
      have hd1 := curveDeriv_planeMap_comp hV h.isBox.contMDiffOn (hsub hζV)
        (((hF j).2.2.1.contDiffAt (isOpen_ball.mem_nhds hζ.1)).differentiableAt (by simp))
      have hd2 := curveDeriv_planeMap_comp hV h.isBox.contMDiffOn (hGV 0)
        (hG.differentiable (by simp)).differentiableAt
      set A := boxDeriv Φ (F j ζ) with hA
      set u := fderiv ℝ (F j) ζ 1 with hu
      have hA0 : Function.Injective A := h.isBox.injective_boxDeriv _ (hsub hζV)
      have hAJ (w : ℂ × ℂ) : A (J (F j ζ) w) = X (Φ (F j ζ)).2 (A w) :=
        h.isBox.boxDeriv_apply _ (hsub hζV) w
      have h5 : 0 < volume α (Φ (F j ζ)).2
          ![A u, X (Φ (F j ζ)).2 (A u), A (0, 1), X (Φ (F j ζ)).2 (A (0, 1))] := by
        refine hX.volume_pos _ (fun h5 => h2 ?_) fun r s h5 => ?_
        · rw [hA0 (h5.trans (map_zero A).symm)]
          rfl
        · refine vertical_ne_smul_add_smul (hK₀.apply_apply _ (hsub hζV))
            (by rw [h.apply_vertical _ (hsub hζV), mul_one]) h2 r s (hA0 (h5.trans ?_))
          rw [map_add, map_smul, map_smul, hAJ]
      have h6 : intersectionSign α (Φ ∘ F j) (Φ ∘ G) ζ 0 = SignType.sign (volume α (Φ (F j ζ)).2
          ![A u, X (Φ (F j ζ)).2 (A u), A (0, 1), X (Φ (F j ζ)).2 (A (0, 1))]) := by
        have e1 : pairDeriv (Φ ∘ F j) ζ 1 = A u := congrArg (fun B => B 1) hd1
        have e2 : pairDeriv (Φ ∘ F j) ζ I = X (Φ (F j ζ)).2 (A u) :=
          (congrArg (fun B => B I) hd1).trans ((congrArg A hI).trans (hAJ u))
        have e3 (w : ℂ) : pairDeriv (Φ ∘ G) 0 w = A (0, w) := by
          refine (congrArg (fun B => B w) hd2).trans
            ((congrArg (boxDeriv Φ (G 0)) (hG2 w)).trans ?_)
          rw [hG1]
        have e4 : A (0, I) = X (Φ (F j ζ)).2 (A (0, 1)) := by
          rw [← hAJ, h.apply_vertical _ (hsub hζV), mul_one]
        rw [intersectionSign, e1, e2, e3, e3, e4]
        rfl
      rw [h6, sign_pos h5]
      rfl
    · have h4 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ i, y (F j ζ).1 i ≠ (F j ζ).2 →
          s < ‖y (F j ζ).1 i - (F j ζ).2‖ := by
        refine eventually_all.2 fun i => ?_
        by_cases hi : y (F j ζ).1 i = (F j ζ).2
        · exact .of_forall fun s hs => (hs hi).elim
        · exact nhdsWithin_le_nhds ((eventually_lt_nhds (norm_pos_iff.2 (sub_ne_zero.2 hi))).mono
            fun s hs _ => hs)
      obtain ⟨δ, hδ, hδG⟩ := Metric.eventually_nhds_iff_ball.1 hG0
      have h5 : 0 < R - ‖(F j ζ).2‖ := sub_pos.2 (mem_ball_zero_iff.1 (hsub hζV).2)
      filter_upwards [h4, eventually_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hδ),
        nhdsWithin_le_nhds (eventually_lt_nhds h5)] with s h6 hs h7 h8
      have hs0 : 0 < s := hs
      have h9 := h.eventually_eq (F j ζ).1 (F j ζ).2 s (mem_ball_zero_iff.1 hζV.1) hs0 (by linarith)
        (fun i hi => ?_) (fun w => Φ (G (s * w))) ?_ fun w hw => ?_
      · refine h9.mono fun n hn => hn.trans ?_
        rw [← h3]
        refine congrArg _ (Nat.card_congr
          (Equiv.subtypeEquivRight fun i => ⟨fun hi => ?_, fun hi => ?_⟩))
        · by_contra h10
          exact hi.not_gt (h6 i h10)
        · rwa [hi, sub_self, norm_zero]
      · by_cases h10 : y (F j ζ).1 i = (F j ζ).2
        · rw [h10, sub_self, norm_zero] at hi
          exact hs0.ne hi
        · exact (h6 i h10).ne' hi
      · exact contMDiffOn_univ.1 (h.isBox.contMDiffOn.comp (hG.comp (contDiff_const.mul
          contDiff_id)).contMDiff.contMDiffOn fun w _ => hGV _)
      · refine congrArg Φ (hδG _ (mem_ball_zero_iff.2 ?_))
        rw [norm_mul, Complex.norm_of_nonneg hs0.le]
        nlinarith [mem_closedBall_zero_iff.1 hw]

end EmbeddedContact
