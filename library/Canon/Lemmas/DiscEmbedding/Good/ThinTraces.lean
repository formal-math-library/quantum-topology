/-
Neighbourhoods of the rims of plumbed discs which cut the discs in thin collars.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StageSet
import Canon.Lemmas.Manifold.ImplantOn
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Thin traces of plumbed discs

Plumbed discs whose rims lie in a compact set `K`, and whose open discs miss `K` and a closed set
`G`, have an open neighbourhood of `K` which meets each thickened disc, off `G`, exactly in a
collar of the rim: the compact inner parts of the thickened discs are removed from a given
neighbourhood and thin open strips about the rims are put back.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_radial_nbhd`: the neighbourhood.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

namespace PlumbedDiscs

/-- A thickened disc is continuous on its domain. -/
theorem continuousAt_toFun (D : PlumbedDiscs J M ι) (i : ι) {z : ℂ × ℂ}
    (hz : z ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius) : ContinuousAt (D.toFun i) z :=
  (D.contMDiffOn i).continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds hz)

/-- An open condition met along the closed collar of a disc is met on thin blocks about it. -/
theorem eventually_forall_collar_mem (D : PlumbedDiscs J M ι) (i : ι) {a : ℝ} (ha : a ≤ 1)
    {O : Set M}    (hO : IsOpen O) (hmem : ∀ x : ℂ, a ≤ ‖x‖ → ‖x‖ ≤ 1 → D.toFun i (x, 0) ∈ O) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x v : ℂ, a ≤ ‖x‖ → ‖x‖ ≤ 1 + t → ‖v‖ ≤ t → D.toFun i (x, v) ∈ O := by
  set P := (closedBall (0 : ℂ) 1 \ ball 0 a) ×ˢ ({0} : Set ℂ)
  have hP : IsCompact P :=
    ((isCompact_closedBall _ _).diff isOpen_ball).prod isCompact_singleton
  set Ω := (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius) ∩ D.toFun i ⁻¹' O
  have hΩ : IsOpen Ω :=
    (D.contMDiffOn i).continuousOn.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball) hO
  have hPΩ : P ⊆ Ω := by
    rintro ⟨x, v⟩ ⟨hx, rfl : v = 0⟩
    exact ⟨⟨closedBall_subset_ball (by norm_num) hx.1, mem_ball_self D.radius_pos⟩,
      hmem x (not_lt.1 (mt mem_ball_zero_iff.2 hx.2)) (mem_closedBall_zero_iff.1 hx.1)⟩
  obtain ⟨δ, hδ, hsub⟩ := hP.exists_cthickening_subset_open hΩ hPΩ
  filter_upwards [eventually_lt_nhds hδ] with t ht x v hxa hx hv
  suffices h : ∃ y : ℂ, a ≤ ‖y‖ ∧ ‖y‖ ≤ 1 ∧ dist x y ≤ δ by
    obtain ⟨y, hya, hy1, hxy⟩ := h
    refine (hsub (mem_cthickening_of_dist_le ((x, v) : ℂ × ℂ) (y, 0) δ P
      ⟨⟨mem_closedBall_zero_iff.2 hy1, fun h => ?_⟩, rfl⟩ ?_)).2
    · linarith [mem_ball_zero_iff.1 h]
    · rw [Prod.dist_eq, dist_zero_right]
      exact max_le hxy (hv.trans ht.le)
  by_cases hx1 : ‖x‖ ≤ 1
  · exact ⟨x, hxa, hx1, by rw [dist_self]; exact hδ.le⟩
  refine ⟨(‖x‖⁻¹ : ℝ) • x, ?_, ?_, ?_⟩ <;>
    have hx0 : 0 < ‖x‖ := lt_trans one_pos (not_le.1 hx1)
  · rwa [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  · rw [dist_eq_norm, show x - (‖x‖⁻¹ : ℝ) • x = (1 - ‖x‖⁻¹ : ℝ) • x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_nonneg
        (sub_nonneg.2 (inv_le_one_of_one_le₀ (not_le.1 hx1).le)), sub_mul, one_mul,
      inv_mul_cancel₀ hx0.ne']
    linarith

variable [CompleteSpace EM] [IsManifold J ∞ M] [T2Space M] [Finite ι]

/-- **A neighbourhood with thin traces.**  Besides the neighbourhood `U` of `K` there is an open set
`S ⊆ U` of strips about the rims such that every set between them meets each thickened disc, off
`G`, exactly in the collar. -/
theorem exists_radial_nbhd (D : PlumbedDiscs J M ι) {K G V₀ : Set M} (hK : IsCompact K)
    (hG : IsClosed G) (hrim : ∀ i, ∀ x : ℂ, ‖x‖ = 1 → D.toFun i (x, 0) ∈ K)
    (hrimG : ∀ i, ∀ x : ℂ, ‖x‖ = 1 → D.toFun i (x, 0) ∉ G)
    (hopen : ∀ i, ∀ x : ℂ, ‖x‖ < 1 → D.toFun i (x, 0) ∉ K ∪ G) (hV₀ : IsOpen V₀)
    (hKV : K \ G ⊆ V₀) :
    ∃ (δ ε : ℝ) (U S : Set M), 0 < δ ∧ δ < D.radius ∧ δ ≤ ε ∧ ε < 1 ∧
      (∀ pq ∈ D.pairs, ‖pq.1.2‖ + D.radius ≤ 1 - ε ∧ ‖pq.2.2‖ + D.radius ≤ 1 - ε) ∧
      IsOpen U ∧ K \ G ⊆ U ∧ U ⊆ V₀ ∧ IsOpen S ∧ S ⊆ U ∧
      (∀ i, ∀ x : ℂ, 1 - ε < ‖x‖ → ‖x‖ ≤ 1 → D.toFun i (x, 0) ∈ S \ G) ∧
      ∀ W, S ⊆ W → W ⊆ U → ∀ i v, ‖v‖ < δ →
        {x : ℂ | ‖x‖ < 1 ∧ D.toFun i (x, v) ∈ W \ G} = {x | 1 - ε < ‖x‖ ∧ ‖x‖ < 1} ∧
        IsPreconnected {x : ℂ | ‖x‖ < 1 ∧ D.toFun i (x, v) ∈ W \ G} := by
  classical
  have hmem : ∀ {x v : ℂ} {a : ℝ}, a < D.radius → ‖x‖ < 2 → ‖v‖ ≤ a →
      ((x, v) : ℂ × ℂ) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius := fun ha hx hv =>
    ⟨mem_ball_zero_iff.2 hx, mem_ball_zero_iff.2 (hv.trans_lt ha)⟩
  -- the width of the collars
  have hcollar : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x : ℂ, 1 - t ≤ ‖x‖ → ‖x‖ ≤ 1 →
      D.toFun i (x, 0) ∈ V₀ := fun i => by
    set Ω := (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius) ∩ D.toFun i ⁻¹' V₀
    have hΩ : IsOpen Ω :=
      (D.contMDiffOn i).continuousOn.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball) hV₀
    set C := {x : ℂ | ‖x‖ ≤ 1 ∧ ((x, 0) : ℂ × ℂ) ∉ Ω}
    have hC : IsCompact C := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter
        (hΩ.isClosed_compl.preimage (continuous_id.prodMk continuous_const)))
      fun x hx => mem_closedBall_zero_iff.2 hx.1
    obtain ⟨t₀, ht₀, hCt⟩ : ∃ t₀ > (0 : ℝ), ∀ x ∈ C, ‖x‖ + t₀ ≤ 1 := by
      rcases C.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, by simp [he]⟩
      · obtain ⟨y, hy, hmax⟩ := hC.exists_isMaxOn hne continuous_norm.continuousOn
        refine ⟨1 - ‖y‖, sub_pos.2 (hy.1.lt_of_ne fun h => hy.2 ⟨hmem (a := 0) D.radius_pos
          (by linarith [hy.1]) (by simp), hKV ⟨hrim i y h, hrimG i y h⟩⟩), fun x hx => ?_⟩
        linarith [show ‖x‖ ≤ ‖y‖ from hmax hx]
    filter_upwards [eventually_lt_nhds ht₀] with t ht x hx hx1
    by_contra hn
    linarith [hCt x ⟨hx1, fun h => hn h.2⟩]
  have hpairs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ pq ∈ D.pairs,
      ‖pq.1.2‖ + D.radius < 1 - t ∧ ‖pq.2.2‖ + D.radius < 1 - t := by
    refine (eventually_all_finset D.pairs).2 fun pq hpq => ?_
    filter_upwards [eventually_lt_nhds (sub_pos.2 (D.norm_pairs pq hpq).1),
      eventually_lt_nhds (sub_pos.2 (D.norm_pairs pq hpq).2)] with t h1 h2
    constructor <;> linarith
  obtain ⟨ε, hε, hεV, hεp, hε1⟩ := ((eventually_all.2 hcollar).and
    (hpairs.and (eventually_lt_nhds one_pos))).exists_gt
  -- the inner parts miss the compact set
  obtain ⟨η, hη, hηK, hηr⟩ : ∃ η > (0 : ℝ),
      (∀ i (x v : ℂ), ‖x‖ ≤ 1 - ε → ‖v‖ ≤ η → D.toFun i (x, v) ∉ K) ∧ η < D.radius := by
    have h : ∀ i, ∀ᶠ v in 𝓝 (0 : ℂ), ∀ x ∈ closedBall (0 : ℂ) (1 - ε), D.toFun i (x, v) ∉ K :=
      fun i => (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun x hx => by
        have hx1 : ‖x‖ < 1 := (mem_closedBall_zero_iff.1 hx).trans_lt (by linarith)
        have hcon : ContinuousAt (fun z : ℂ × ℂ => D.toFun i (z.2, z.1)) ((0 : ℂ), x) :=
          (D.continuousAt_toFun i (hmem (a := 0) D.radius_pos (by linarith)
            (by simp : ‖(0 : ℂ)‖ ≤ 0))).comp_of_eq continuous_swap.continuousAt rfl
        exact hcon.preimage_mem_nhds
          (hK.isClosed.isOpen_compl.mem_nhds fun h => hopen i x hx1 (Or.inl h))
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 h)
    exact ⟨min r D.radius / 2, half_pos (lt_min hr D.radius_pos), fun i x v hx hv =>
      hr' v (mem_ball_zero_iff.2 (by linarith [min_le_left r D.radius])) i x
        (mem_closedBall_zero_iff.2 hx), by linarith [min_le_right r D.radius, D.radius_pos]⟩
  have hC₀ : IsCompact (⋃ i, D.toFun i '' (closedBall (0 : ℂ) (1 - ε) ×ˢ closedBall (0 : ℂ) η)) :=
    isCompact_iUnion fun i => ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _)).image_of_continuousOn fun z hz =>
        (D.continuousAt_toFun i (hmem hηr
          (by linarith [mem_closedBall_zero_iff.1 hz.1])
          (mem_closedBall_zero_iff.1 hz.2))).continuousWithinAt
  -- the thickness of the strips
  have hstrip : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ),
      (∀ x v : ℂ, 1 - ε ≤ ‖x‖ → ‖x‖ ≤ 1 + t → ‖v‖ ≤ t → D.toFun i (x, v) ∈ V₀ \ G) ∧
      ∀ x v : ℂ, 1 ≤ ‖x‖ → ‖x‖ ≤ 1 + t → ‖v‖ ≤ t →
        D.toFun i (x, v) ∉
          ⋃ j, D.toFun j '' (closedBall (0 : ℂ) (1 - ε) ×ˢ closedBall (0 : ℂ) η) :=
    fun i => (D.eventually_forall_collar_mem i (by linarith) (hV₀.sdiff hG)
        fun x hx hx1 => ⟨hεV i x hx hx1, by
      rcases hx1.lt_or_eq with h | h
      exacts [fun hg => hopen i x h (Or.inr hg), hrimG i x h]⟩).and
    (D.eventually_forall_collar_mem i le_rfl hC₀.isClosed.isOpen_compl fun x hx hx1 hmemC => by
      obtain ⟨j, ⟨y, w⟩, ⟨hy, hw⟩, he⟩ := mem_iUnion.1 hmemC
      exact hηK j y w (mem_closedBall_zero_iff.1 hy) (mem_closedBall_zero_iff.1 hw)
        (he ▸ hrim i x (le_antisymm hx1 hx)))
  obtain ⟨δ, hδ, hδs, hδη, hδε⟩ := ((eventually_all.2 hstrip).and
    ((eventually_lt_nhds hη).and (eventually_lt_nhds hε))).exists_gt
  set B : Set (ℂ × ℂ) := {x : ℂ | 1 - ε < ‖x‖ ∧ ‖x‖ < 1 + δ} ×ˢ ball (0 : ℂ) δ
  have hBo : IsOpen B := ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).prod isOpen_ball
  set S := ⋃ i, D.toFun i '' B
  have hSo : IsOpen S := isOpen_iUnion fun i =>
    Manifold.isOpen_image_of_isLocalDiffeomorphAt hBo fun z hz =>
    D.isLocalDiffeomorphAt_toFun i (hmem (hδη.trans hηr) (by linarith [hz.1.2])
      (mem_ball_zero_iff.1 hz.2).le)
  set C := ⋃ i, D.toFun i '' (closedBall (0 : ℂ) (1 - ε) ×ˢ closedBall (0 : ℂ) δ)
  have hC : IsCompact C := isCompact_iUnion fun i => ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).image_of_continuousOn fun z hz =>
      (D.continuousAt_toFun i (hmem (hδη.trans hηr) (by linarith [mem_closedBall_zero_iff.1 hz.1])
        (mem_closedBall_zero_iff.1 hz.2))).continuousWithinAt
  have hCK : ∀ p ∈ C, p ∉ K := fun p hp => by
    obtain ⟨i, ⟨x, v⟩, ⟨hx, hv⟩, rfl⟩ := mem_iUnion.1 hp
    exact hηK i x v (mem_closedBall_zero_iff.1 hx)
      ((mem_closedBall_zero_iff.1 hv).trans hδη.le)
  have hSsub : ∀ p ∈ S, p ∈ V₀ ∧ p ∉ G := fun p hp => by
    obtain ⟨i, ⟨x, v⟩, ⟨hx, hv⟩, rfl⟩ := mem_iUnion.1 hp
    exact (hδs i).1 x v hx.1.le hx.2.le (mem_ball_zero_iff.1 hv).le
  refine ⟨δ, ε, (V₀ \ C) ∪ S, S, hδ, hδη.trans hηr, hδε.le, hε1,
    fun pq hpq => ⟨(hεp pq hpq).1.le, (hεp pq hpq).2.le⟩,
    (hV₀.sdiff hC.isClosed).union hSo, fun p hp => Or.inl ⟨hKV hp, fun h => hCK p h hp.1⟩,
    union_subset sdiff_subset fun p hp => (hSsub p hp).1, hSo, subset_union_right,
    fun i x hx hx1 => ?_, fun W hSW hWU i v hv => ?_⟩
  · have hS : D.toFun i (x, 0) ∈ S :=
      mem_iUnion.2 ⟨i, (x, 0), ⟨⟨hx, by linarith⟩, mem_ball_self hδ⟩, rfl⟩
    exact ⟨hS, (hSsub _ hS).2⟩
  have heq : {x : ℂ | ‖x‖ < 1 ∧ D.toFun i (x, v) ∈ W \ G} = {x | 1 - ε < ‖x‖ ∧ ‖x‖ < 1} := by
    ext x
    refine ⟨fun ⟨hx1, hxW, _⟩ => ⟨?_, hx1⟩, fun ⟨hxε, hx1⟩ => ?_⟩
    · by_contra hle
      have hxC : D.toFun i (x, v) ∈ C := mem_iUnion.2 ⟨i, (x, v),
        ⟨mem_closedBall_zero_iff.2 (not_lt.1 hle), mem_closedBall_zero_iff.2 hv.le⟩, rfl⟩
      obtain ⟨j, ⟨y, w⟩, ⟨⟨hy, hy'⟩, hw⟩, he⟩ := mem_iUnion.1
        ((hWU hxW).resolve_left fun h => h.2 hxC)
      by_cases hy1 : ‖y‖ ≤ 1
      · rcases D.eq_imp i j x (mem_closedBall_zero_iff.2 hx1.le) y
          (mem_closedBall_zero_iff.2 hy1) v w (hv.trans (hδη.trans hηr))
          ((mem_ball_zero_iff.1 hw).trans (hδη.trans hηr)) he.symm with
          ⟨-, rfl, -⟩ | ⟨pq, hpq, ⟨-, -, -, hyq⟩ | ⟨-, -, -, hyq⟩⟩
        · exact hle hy
        · linarith [norm_le_insert' y pq.2.2, (hεp pq hpq).2]
        · linarith [norm_le_insert' y pq.1.2, (hεp pq hpq).1]
      · refine (hδs j).2 y w (not_le.1 hy1).le hy'.le (mem_ball_zero_iff.1 hw).le
          (mem_iUnion.2 ⟨i, (x, v), ⟨mem_closedBall_zero_iff.2 (not_lt.1 hle),
            mem_closedBall_zero_iff.2 (hv.le.trans hδη.le)⟩, he.symm⟩)
    · have hS : D.toFun i (x, v) ∈ S :=
        mem_iUnion.2 ⟨i, (x, v), ⟨⟨hxε, by linarith⟩, mem_ball_zero_iff.2 hv⟩, rfl⟩
      exact ⟨hx1, hSW hS, (hSsub _ hS).2⟩
  refine ⟨heq, heq ▸ ?_⟩
  have hpolar : {x : ℂ | 1 - ε < ‖x‖ ∧ ‖x‖ < 1} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ''
        (Ioo (1 - ε) 1 ×ˢ univ) := by
    ext x
    constructor
    · intro hx
      exact ⟨(‖x‖, x.arg), ⟨hx, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I x⟩
    · rintro ⟨⟨r, a⟩, ⟨hr, -⟩, rfl⟩
      show 1 - ε < ‖_‖ ∧ ‖_‖ < 1
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hr.1] : (0 : ℝ) ≤ r)]
      exact hr
  rw [hpolar]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

end PlumbedDiscs

end DiscEmbedding
