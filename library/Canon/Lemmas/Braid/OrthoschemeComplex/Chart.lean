/-
Balls of the orthoscheme complex of the braid group from the cone of noncrossing partitions.
-/
import Canon.Lemmas.Braid.DualSimplesPartition
import Canon.Lemmas.Braid.OrthoschemeComplex.ChartMetric
import Canon.Lemmas.Braid.OrthoschemeComplex.StarChart
import Canon.Lemmas.Combinatorics.NoncrossingRank
import Canon.Lemmas.Geometry.OrthoschemeCone.StarMetric

/-!
# Balls from the cone of noncrossing partitions

Near a point with a weight at `1` the map to the cone of the interval below `δ` and its inverse do
not increase distances. So when this cone is geodesic and has the midpoint inequality, every
point of the complex has a ball with this inequality.

## Main results

* `Braid.DualChart.exists_isCATZeroSet_ball`: balls about all points from the cone.
* `Braid.OrthoschemeComplex.forall_isCATZeroSet_ball_of_noncrossing`: the same for the cone of
  noncrossing partitions.
-/

open Set Geometry Metric

namespace Braid.DualChart

open Geometry.OrthoschemeComplex (coord coordDist)

attribute [local instance] OrthoschemeComplex.metricSpace

variable {n : ℕ} {P : Type*} [PartialOrder P] [Fintype P] (G : DualChart n P)

/-- The weight left at `1` is `3`-Lipschitz. -/
theorem abs_center_sub_le (q q' : G.Cone) : |G.center q - G.center q'| ≤ 3 * dist q q' := by
  have h₁ := abs_max_sub_max_le_abs (∑ c, q.weight c) (∑ c, q'.weight c) (0 : ℝ)
  have h₂ := abs_max_sub_max_le_abs (-q.weight G.top) (-q'.weight G.top) (0 : ℝ)
  have h₃ := (OrthoschemeCone.abs_tail_sub_tail_le G.rank_le q q' le_rfl).trans
    (OrthoschemeCone.norm_vec_sub_le_dist q q')
  rw [← OrthoschemeCone.sum_weight_eq_tail G.strictMono_rank,
    ← OrthoschemeCone.sum_weight_eq_tail G.strictMono_rank] at h₃
  have h₄ := OrthoschemeCone.abs_weight_sub_le_dist G.strictMono_rank G.rank_le q q' G.top
  rw [show -q.weight G.top - -q'.weight G.top = -(q.weight G.top - q'.weight G.top) by ring,
    abs_neg] at h₂
  have e₁ := abs_le.1 (h₁.trans h₃)
  have e₂ := abs_le.1 (h₂.trans h₄)
  simp only [center]
  rw [abs_le]
  constructor <;> linarith

/-- The barycentric coordinates of the point next to `1` vary continuously. -/
theorem continuous_pointWeight (v : BraidGroup n) :
    Continuous fun q : G.Cone => G.pointWeight q v := by
  classical
  have hw : ∀ c, Continuous fun q : G.Cone => q.weight c :=
    OrthoschemeCone.continuous_weight G.strictMono_rank G.rank_le
  have hup : ∀ c, Continuous fun q : G.Cone => OrthoschemeCone.upSum c q.weight := fun c =>
    continuous_finsetSum _ fun z _ => by split_ifs <;> [exact hw z; exact continuous_const]
  have hhigh : ∀ c, Continuous fun q : G.Cone => G.highPart q c := fun c =>
    ((hup c).max continuous_const).sub (((hup c).sub (hw c)).max continuous_const)
  have hlow : ∀ c, Continuous fun q : G.Cone => G.lowPart q c := fun c => by
    refine ((((hup c).sub (hw c)).neg.max continuous_const).sub
      ((hup c).neg.max continuous_const) |>.add ?_).add ?_ <;> split_ifs
    exacts [(continuous_finsetSum _ fun z _ => hw z).neg.max continuous_const, continuous_const,
      (hw _).neg.max continuous_const, continuous_const]
  have hcen : Continuous G.center :=
    (continuous_const.sub ((continuous_finsetSum _ fun z _ => hw z).max continuous_const)).sub
      ((hw _).neg.max continuous_const)
  simp only [pointWeight, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  refine ((continuous_finsetSum _ fun c _ => ?_).add (continuous_finsetSum _ fun c _ => ?_)).add
    ?_ <;> split_ifs
  exacts [hhigh c, continuous_const, hlow c, continuous_const, hcen, continuous_const]

/-- Where a geodesic of the cone stays near enough to the origin, the point next to `1` moves no
faster. -/
theorem dist_fromCone_le {η : ℝ → G.Cone} {D : ℝ}
    (hη : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, dist (η u) (η w) = D * |u - w|) (hD : 0 ≤ D)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < G.center (η s)) :
    dist (G.fromCone (η 0)) (G.fromCone (η 1)) ≤ D := by
  classical
  have hηc : ContinuousOn η (Icc 0 1) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨D, hD⟩) fun u hu w hw => by
      rw [hη u hu w hw, Real.dist_eq]; rfl).continuousOn
  set star := Finset.univ.image G.high ∪ Finset.univ.image G.low
  set A : Finset (BraidGroup n) → Set ℝ :=
    fun t => {s | s ∈ Icc (0 : ℝ) 1 ∧ ∀ v ∉ t, G.pointWeight (η s) v = 0}
  have := dist_le_of_finite_closed_cover (γ := fun s => G.fromCone (η s)) (v := D)
    (star.powerset.filter fun t => t ∈ (dualComplex n).faces) A ?_ ?_ zero_le_one ?_
  · simpa using this
  · intro t _
    have : A t = Icc 0 1 ∩ ⋂ v ∈ (t : Set (BraidGroup n))ᶜ,
        Icc 0 1 ∩ (fun s => G.pointWeight (η s) v) ⁻¹' {0} := by
      ext s
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, Finset.mem_coe,
        mem_preimage, mem_singleton_iff]
      exact ⟨fun h => ⟨h.1, fun v hv => ⟨h.1, h.2 v hv⟩⟩, fun h => ⟨h.1, fun v hv => (h.2 v hv).2⟩⟩
    rw [this]
    exact isClosed_Icc.inter (isClosed_biInter fun v _ =>
      ((G.continuous_pointWeight v).comp_continuousOn hηc).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton)
  · intro t ht u hu s hs hus
    have hsub : ∀ s ∈ A t, (G.fromCone (η s)).weight.support ⊆ t := fun s hs v hv => by
      rw [G.weight_fromCone (hpos s hs.1), Finsupp.mem_support_iff] at hv
      exact by_contra fun h => hv (hs.2 v h)
    have ht' := (Finset.mem_filter.1 ht).2
    have e := G.norm_vec_toCone_sub (G.one_mem_fromCone (hpos u hu.1))
      (G.one_mem_fromCone (hpos s hs.1)) ht' (hsub u hu) (hsub s hs)
    rw [G.toCone_fromCone (hpos u hu.1), G.toCone_fromCone (hpos s hs.1)] at e
    have h₁ : dist (G.fromCone (η u)) (G.fromCone (η s)) ≤
        coordDist (G.fromCone (η u)) (G.fromCone (η s)) :=
      (edist_le_ofReal (Real.sqrt_nonneg _)).1
        (Geometry.OrthoschemeComplex.edist_le_coordDist ht' (hsub u hu) (hsub s hs))
    refine h₁.trans (e ▸ ?_)
    refine (OrthoschemeCone.norm_vec_sub_le_dist _ _).trans_eq ?_
    rw [hη u hu.1 s hs.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hus)]
  · intro s hs
    refine ⟨(G.fromCone (η s)).weight.support, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_,
      (G.fromCone (η s)).support_mem⟩, hs, fun v hv => ?_⟩
    · intro v hv
      obtain ⟨c, rfl | rfl⟩ := G.exists_eq_high_or_low (G.fromCone (η s)).support_mem
        (G.one_mem_fromCone (hpos s hs)) hv <;> simp [star]
    · rw [← G.weight_fromCone (hpos s hs)]
      exact Finsupp.notMem_support_iff.1 hv

/-- **If the cone of the interval below `δ` is geodesic and CAT(0), every point of the complex
has a CAT(0) ball.** -/
theorem exists_isCATZeroSet_ball (hG : HasGeodesics G.Cone)
    (hC : IsCATZeroSet (univ : Set G.Cone)) (p : OrthoschemeComplex n) :
    ∃ r > 0, IsCATZeroSet (ball p r) := by
  refine OrthoschemeComplex.forall_isCATZeroSet_ball_of_pos (fun x hx => ?_) p
  set R := x.weight 1 / 20 with hR
  have hR0 : 0 < R := by positivity
  have hmem : ∀ q, dist x q ≤ R → (1 : BraidGroup n) ∈ q.weight.support := fun q hq => by
    refine Geometry.OrthoschemeComplex.mem_support_of_edist_lt
      (fun _ => OrthoschemeComplex.injOn_dualRank) (p := x) ?_
    show edist x q < _
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  have hx1 : (1 : BraidGroup n) ∈ x.weight.support := hmem x (by rw [dist_self]; exact hR0.le)
  have hcen : ∀ q, dist (G.toCone x) q ≤ 3 * R → 0 < G.center q := fun q hq => by
    have := abs_le.1 (G.abs_center_sub_le (G.toCone x) q)
    rw [G.center_toCone hx1] at this
    linarith
  refine OrthoschemeComplex.exists_isCATZeroSet_ball_of_chart hC (φ := G.toCone)
    (ψ := G.fromCone) hR0 (fun q q' hq hq' ⟨t, ht, hqt, hqt'⟩ => ?_) (fun y hy z hz => ?_)
    (fun q hq => G.fromCone_toCone (hmem q (mem_ball'.1 hq).le))
    fun y hy => G.toCone_fromCone (hcen y (by linarith [mem_ball'.1 hy]))
  · rw [OrthoschemeCone.dist_eq_of_joined (G.joined_toCone (hmem q hq) (hmem q' hq') ht hqt hqt'),
      G.norm_vec_toCone_sub (hmem q hq) (hmem q' hq') ht hqt hqt']
  · obtain ⟨η, hη0, hη1, hη⟩ := hG y z
    rw [← hη0, ← hη1]
    refine (G.dist_fromCone_le hη dist_nonneg fun s hs => hcen _ ?_).trans_eq ?_
    · have h₁ := hη 0 ⟨le_rfl, zero_le_one⟩ s hs
      rw [hη0, zero_sub, abs_neg, abs_of_nonneg hs.1] at h₁
      nlinarith [dist_triangle (G.toCone x) y (η s), dist_triangle_left y z (G.toCone x),
        mem_ball'.1 hy, mem_ball'.1 hz, hs.2, dist_nonneg (x := y) (y := z)]
    · rw [hη0, hη1]

end Braid.DualChart

namespace Braid.OrthoschemeComplex

attribute [local instance] metricSpace

/-- **Every point of the complex has a CAT(0) ball when the cone of noncrossing partitions is
geodesic and CAT(0).** -/
theorem forall_isCATZeroSet_ball_of_noncrossing {n : ℕ} (hn : 0 < n)
    [Fintype (NoncrossingPartition n)]
    (hG : HasGeodesics (OrthoschemeCone (n - 1) NoncrossingPartition.rank
      (NoncrossingPartition.discrete n) (NoncrossingPartition.indiscrete n)))
    (hC : IsCATZeroSet (univ : Set (OrthoschemeCone (n - 1) NoncrossingPartition.rank
      (NoncrossingPartition.discrete n) (NoncrossingPartition.indiscrete n))))
    (p : OrthoschemeComplex n) : ∃ r > 0, IsCATZeroSet (ball p r) := by
  obtain ⟨e, he, hrank⟩ := DualSimples.exists_equiv_noncrossingPartition hn
  set G : DualChart n (NoncrossingPartition n) :=
    ⟨NoncrossingPartition.rank, e, he, fun s => by
      have := hrank s
      have := (e s).rank_add_card
      omega⟩ with hGdef
  have hb : NoncrossingPartition.discrete n = G.bot :=
    le_antisymm (NoncrossingPartition.discrete_le _) (G.bot_le _)
  have ht : NoncrossingPartition.indiscrete n = G.top :=
    le_antisymm (G.le_top _) (NoncrossingPartition.le_indiscrete _)
  rw [hb, ht] at hG hC
  exact G.exists_isCATZeroSet_ball hG hC p

end Braid.OrthoschemeComplex
