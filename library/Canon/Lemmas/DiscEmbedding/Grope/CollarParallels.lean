/-
The parallels of a collar die by the parallels of the sockets above it.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StoreyParallels

/-!
# The parallels of a collar

Push a tubed stage in the imaginary fibre direction. It leaves the stages and any closed set which
meets them only in the base and on the sockets, in real fibres, and it bounds a parallel of the
collar. So this parallel dies off both as soon as the parallels of the sockets for the second
children do.

## Main results

* `DiscEmbedding.TubedDiscs.eventually_isNullIn_collar`: the parallels of a collar die.
* `DiscEmbedding.TubedDiscs.exists_collar_stage`: the stages near a collar.
* `DiscEmbedding.TubedDiscs.exists_mem_stage_diff_rim`: the points of a collar off its circle.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M]

/-- **The parallels of a collar die.** `W` meets the stages only in the base and on the sockets,
and is in real fibre coordinates along these and along the collar; the small parallels of the
sockets for the second children die off it and the stages. Then so do those of the collar. -/
theorem TubedDiscs.eventually_isNullIn_collar {ι : Type*} [Finite ι] (T : TubedDiscs J M ι)
    {X W : Set M} (hX : T.StagesAttachedTo X)
    (hoff : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X)
    {k : ι} {C : ℂ × ℂ → M} (hcol : T.HasCollar k C) (hW : IsClosed W)
    (hWs : W ∩ (⋃ j, T.stage j) ⊆
      X ∪ ⋃ (s : Bool) (q), range fun t : ℝ => T.socket s q ((t : ℂ), 0))
    (hWC : MeetsInRealFibres C W) (hWsock : ∀ s q, MeetsInRealFibres (T.socket s q) W)
    (hlines : ∀ q, ∀ᶠ η : ℝ in 𝓝[≠] 0, IsNullIn (J.interior M \ (W ∪ ⋃ j, T.stage j))
      (T.socket false q) 0 1 ((η : ℂ) * I)) :
    ∀ᶠ η : ℝ in 𝓝[≠] 0,
      IsNullIn (J.interior M \ (W ∪ ⋃ j, T.stage j)) C 0 1 ((η : ℂ) * I) := by
  have hstage : ∀ {q}, q ∈ T.pairs → ∀ {y}, y ∈ T.tube q ∪ T.punctured q → y ∈ ⋃ j, T.stage j :=
    fun hq y hy => mem_iUnion.2 ⟨_, T.mem_stage_iff.2 (Or.inr ⟨_, hq, rfl, hy⟩)⟩
  have hkeptPts : ∀ x ∈ T.kept k, T.toFun k (x, 0) ∈ ⋃ j, T.stage j := fun x hx =>
    mem_iUnion.2 ⟨k, T.mem_stage_iff.2 (Or.inl ⟨x, hx, rfl⟩)⟩
  obtain ⟨δ, hδ, hnull⟩ := hcol.isNullIn_core
  have hkept := T.eventually_pushed_disc_notMem hcol (T.isCompact_kept k)
    (T.kept_subset_closedBall k) hW (fun x hx hm => by
      obtain h | h := hWs ⟨hm, hkeptPts x hx⟩
      · exact (hX k x hx).1 h
      · obtain ⟨s, h⟩ := mem_iUnion.1 h
        obtain ⟨q, hq⟩ := mem_iUnion.1 h
        obtain ⟨z, hz, he⟩ := (T.core_socket_subset s q hq).1
        exact absurd he.symm (T.kept_ne_punctured q.2 hx hz)) hWC
  have hsock : ∀ (q : {pq // pq ∈ T.pairs}) {y}, y ∈ T.tube q.1 ∪ T.punctured q.1 → y ∈ W →
      ∃ s, y ∈ range fun t : ℝ => T.socket s q ((t : ℂ), 0) := fun q y hy hm => by
    obtain h | h := hWs ⟨hm, hstage q.2 hy⟩
    · exact absurd h (disjoint_left.1 (hoff _ q.2) hy)
    · obtain ⟨s, h⟩ := mem_iUnion.1 h
      obtain ⟨q', hq'⟩ := mem_iUnion.1 h
      obtain rfl : q' = q := Subtype.ext (T.eq_of_mem_tube_or_punctured q'.2 q.2
        (Or.inr (T.core_socket_subset s q' hq').1) hy)
      exact ⟨s, hq'⟩
  have htube : ∀ᶠ η : ℝ in 𝓝 0, ∀ q ∈ T.pairs, ∀ a ∈ T.tubeDomain,
      T.toFun q.1.1 (q.1.2 + a.1, (a.2 : ℂ) + (η : ℂ) * I) ∉ W := by
    refine (eventually_all_finset T.pairs).2 fun q hq => ?_
    refine eventually_forall_notMem (φ := fun p : (ℂ × ℝ) × ℝ =>
        (q.1.2 + p.1.1, (p.1.2 : ℂ) + (p.2 : ℂ) * I))
      ((isCompact_sphere 0 _).prod isCompact_Icc) (isOpen_ball.prod isOpen_ball)
      (T.continuousOn_toFun _) (by fun_prop)
      (fun a ha => T.mk_mem_domain (PlumbedDiscs.add_mem_closedBall_fst hq
        ((mem_sphere_zero_iff_norm.1 ha.1).trans_lt T.tubeRadius_lt_radius))
        (by simpa using T.norm_ofReal_lt_radius ha.2)) hW fun a ha hm => ?_
    have hy : T.tubePoint q a ∈ T.tube q := ⟨a, ha, rfl⟩
    simp only [ofReal_zero, zero_mul, add_zero] at hm
    obtain ⟨s, t, ht⟩ := hsock ⟨q, hq⟩ (Or.inl hy) hm
    exact T.socket_notMem_tube s ⟨q, hq⟩ t (by simpa [← ht] using hy)
  have hpunct : ∀ᶠ η : ℝ in 𝓝[≠] 0, ∀ q : {pq // pq ∈ T.pairs}, ∀ z ∈ puncturedPlane T.tubeRadius,
      T.torus q.1 (z, (η : ℂ) * I) ∉ W := eventually_all.2 fun q =>
    T.eventually_pushed_punctured_notMem q hW fun z hz hm =>
      let ⟨s, hs⟩ := hsock q (Or.inr ⟨z, hz, rfl⟩) hm
      ⟨s, hs, hWsock s q⟩
  have ht : Tendsto (fun η : ℝ => -η) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun η hη => by simpa using hη)
  have hsmall : ∀ᶠ η : ℝ in 𝓝 0, |η| < δ ∧ |η| < T.tubeRadius ∧ |η| < T.radius - T.height :=
    (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually ((gt_mem_nhds hδ).and
      ((gt_mem_nhds T.tubeRadius_pos.1).and (gt_mem_nhds (sub_pos.2 T.height_pos.2))))
  filter_upwards [T.eventually_pushed_notMem, hkept, nhdsWithin_le_nhds htube, hpunct,
    eventually_all.2 fun q => ht.eventually (hlines q), nhdsWithin_le_nhds hsmall]
    with η hS hk htub hpun hlin hηs
  set Y : Set M := J.interior M \ (W ∪ ⋃ j, T.stage j)
  have hmemY : ∀ {y : M}, y ∈ J.interior M → y ∉ W → y ∉ ⋃ j, T.stage j → y ∈ Y :=
    fun hi h1 h2 => ⟨hi, fun h => h.elim h1 h2⟩
  have hηr : ‖(η : ℂ) * I‖ < T.radius := by
    rw [norm_ofReal_mul_I]; exact hηs.2.1.trans T.tubeRadius_lt_radius
  obtain ⟨g, hg⟩ := T.exists_disc_pushed k (Y := Y) (η := η) hηs.2.1.le
    (fun x hx => hmemY (T.mem_interior k _ (T.mk_mem_domain (T.kept_subset_closedBall k hx) hηr))
      (hk x hx) (hS.1 k x hx))
    (fun q hq _ a t ht ha => by
      have hin : ‖(t : ℂ) + (η : ℂ) * I‖ < T.radius := by
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_ofReal_mul_I, norm_real, Real.norm_of_nonneg ht.1]
        linarith [ht.2, hηs.2.2]
      exact hmemY (T.mem_interior _ _ (T.mk_mem_domain (PlumbedDiscs.add_mem_closedBall_fst hq
        (ha.trans_lt T.tubeRadius_lt_radius)) hin))
        (htub q hq (a, t) ⟨mem_sphere_zero_iff_norm.2 ha, ht⟩) ((hS.2 q hq).1 a t ht ha))
    (fun q hq _ z hz => hmemY ((T.isTube_torus q hq).mem_interior _) (hpun ⟨q, hq⟩ z hz)
      ((hS.2 q hq).2 z hz))
    (fun q hq _ => by
      obtain ⟨γ, hγ, hnullγ⟩ := hlin ⟨q, hq⟩
      refine ⟨γ, fun s => ?_, hnullγ⟩
      have hl : (1 + I : ℂ) ∈ gaussLattice := mem_gaussLattice.2 ⟨⟨1, by simp⟩, 1, by simp⟩
      rw [← (T.isTube_torus q hq).apply_add hl]
      refine (hγ s).trans ?_
      rw [T.socket_apply]
      simp [-neg_add_rev]
      congr 2
      ring)
    (by rw [norm_ofReal_mul_I]; exact hηs.2.2)
  exact hnull η hηs.1 g hg

/-- Near the circle of a collar the stages are the collar. -/
theorem TubedDiscs.exists_collar_stage [CompleteSpace EM] [IsManifold J ∞ M] {ι : Type*} [Finite ι]
    (T : TubedDiscs J M ι) {X : Set M} (hX : T.StagesAttachedTo X)
    (hoff : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X)
    {k : ι} {C : ℂ × ℂ → M} (hC : IsTube J circlePeriods C) (hcol : T.HasCollar k C) :
    ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ →
      (C (z, w) ∈ ⋃ j, T.stage j ↔ z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re) := by
  obtain ⟨δ, hδ, hout⟩ := hC.exists_circle_mem (U := (⋃ q ∈ T.pairs, T.tube q ∪ T.punctured q)ᶜ)
    (isClosed_biUnion_finset fun q hq =>
      ((T.isCompact_tube hq).union (T.isCompact_punctured hq)).isClosed).isOpen_compl fun t hm => by
      obtain ⟨q, hq, hy⟩ := mem_iUnion₂.1 hm
      have hk : C ((t : ℂ), 0) ∈ T.rim k := hcol.rim_eq.superset ⟨t, rfl⟩
      rw [← T.stage_inter_eq_rim hX hoff k] at hk
      exact disjoint_left.1 (hoff q hq) hy hk.2
  obtain ⟨δ₁, hδ₁, hdisc⟩ := T.exists_collar hC hcol
  obtain ⟨δ', hδ', hc⟩ := hcol
  have hpos : 0 < min (min δ δ₁) (min δ' (min (1 / 2) (T.radius - T.tubeRadius))) :=
    lt_min (lt_min hδ hδ₁) (lt_min hδ' (lt_min (by norm_num) (sub_pos.2 T.tubeRadius_lt_radius)))
  refine ⟨_, hpos, fun z w hz hw => ⟨fun hm => ?_, fun ⟨hz0, hw0, hwre⟩ => ?_⟩⟩
  · refine hdisc z w (hz.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (hw.trans_le ((min_le_left _ _).trans (min_le_right _ _))) ?_
    obtain ⟨j, y, hy, he⟩ | ⟨q, hq, hy⟩ := T.mem_iUnion_stage_iff.1 hm
    · exact mem_iUnion.2 ⟨j, y, T.kept_subset_closedBall j hy, he⟩
    · exact absurd (mem_iUnion₂.2 ⟨q, hq, hy⟩) (hout z w
        (hz.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        (hw.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
  · simp only [lt_min_iff] at hw
    have hwr : w.re ≤ ‖w‖ := Complex.re_le_norm w
    have e := hc z.re w.re 0 (by rw [abs_of_nonneg hwre]; linarith) (by simpa using hδ')
    have e1 : (⟨z.re, (0 : ℂ).re⟩ : ℂ) = z := Complex.ext (by simp) (by simp [hz0])
    have e2 : (⟨w.re, (0 : ℂ).im⟩ : ℂ) = w := Complex.ext (by simp) (by simp [hw0])
    rw [e1, e2] at e
    rw [← e]
    refine mem_iUnion.2 ⟨k, T.mem_stage_iff.2 (Or.inl ⟨_, ⟨?_, ?_⟩, rfl⟩)⟩
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · intro q hq _
      have h1 := norm_le_norm_add_norm_sub'
        (((1 - w.re : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * z.re : ℝ) * I)) q.1.2
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)] at h1
      linarith [(T.norm_pairs q hq).1]

omit [T2Space M] in
/-- The points of a collar near its circle are points of the stage off the rim. -/
theorem TubedDiscs.exists_mem_stage_diff_rim {ι : Type*} (T : TubedDiscs J M ι) {X : Set M}
    (hX : T.StagesAttachedTo X) (hoff : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X)
    {k : ι} {C : ℂ × ℂ → M} (hcol : T.HasCollar k C) :
    ∃ δ > (0 : ℝ), ∀ x ρ : ℝ, 0 < ρ → ρ < δ → C ((x : ℂ), (ρ : ℂ)) ∈ T.stage k \ T.rim k ∧
      ∃ u ∈ T.kept k, T.toFun k (u, 0) = C ((x : ℂ), (ρ : ℂ)) := by
  obtain ⟨δ, hδ, hc⟩ := hcol
  refine ⟨min δ (min (1 / 2) (T.radius - T.tubeRadius)),
    lt_min hδ (lt_min (by norm_num) (sub_pos.2 T.tubeRadius_lt_radius)), fun x ρ hρ hρδ => ?_⟩
  simp only [lt_min_iff] at hρδ
  set u : ℂ := ((1 - ρ : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * x : ℝ) * I)
  have hu : C ((x : ℂ), (ρ : ℂ)) = T.toFun k (u, 0) := by
    rw [hc x ρ 0 (by rw [abs_of_pos hρ]; exact hρδ.1) (by simpa using hδ)]
    rfl
  have hun : ‖u‖ = 1 - ρ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg]
    linarith
  have huk : u ∈ T.kept k := ⟨by linarith, fun q hq _ => by
    linarith [norm_le_norm_add_norm_sub' u q.1.2, (T.norm_pairs q hq).1]⟩
  refine ⟨⟨hu ▸ T.mem_stage_iff.2 (Or.inl ⟨u, huk, rfl⟩), fun hr => ?_⟩, u, huk, hu.symm⟩
  rw [← T.stage_inter_eq_rim hX hoff k, hu] at hr
  linarith [(hX k u huk).1 hr.2]

end DiscEmbedding
