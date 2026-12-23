/-
The tubes of the root of a capped body in its coordinates.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.Cores

/-!
# The tubes of the root in the coordinates of the root

When the tubes of a stage are narrowed the stage leaves out the old tubes but for their two ends.
A small coordinate of the root of a capped body meets an old tube only with real fibre coordinate,
over one of these ends; so what avoids the root by imaginary pushes avoids its old tubes as well.

## Main results

* `DiscEmbedding.TubedDiscs.stage_subset_narrow_union_tube`: a stage in the narrowed one and its
  tubes.
* `DiscEmbedding.TubedDiscs.eq_zero_or_height_of_mem_narrow`: the two ends.
* `DiscEmbedding.CappedBody.Radii.eventually_tube`: small coordinates at the tubes.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι) {r₀ : ℝ} (hr : r₀ ∈ Ioo 0 T.tubeRadius)

/-- A stage lies in the narrowed one and the tubes. -/
theorem stage_subset_narrow_union_tube (i : ι) :
    T.stage i ⊆ (T.narrow hr).stage i ∪ ⋃ pq ∈ T.pairs, T.tube pq := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ | ⟨pq, h, hi, hy' | ⟨z, hz, rfl⟩⟩ := T.mem_stage_iff.1 hy
  · exact Or.inl ((T.narrow hr).mem_stage_iff.2 (Or.inl
      ⟨x, ⟨hx.1, fun pq h hi => hr.2.le.trans (hx.2 pq h hi)⟩, rfl⟩))
  · exact Or.inr (mem_iUnion₂.2 ⟨pq, h, hy'⟩)
  · exact Or.inl ((T.narrow hr).torus_mem_stage h hi fun l hl => hr.2.le.trans (hz l hl))

/-- A narrowed stage meets an old tube only at its two ends. -/
theorem eq_zero_or_height_of_mem_narrow {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) {i : ι} {a : ℂ}
    {t : ℝ} (ha : ‖a‖ = T.tubeRadius) (ht : t ∈ Icc 0 T.height)
    (hy : T.toFun pq.1.1 (pq.1.2 + a, (t : ℂ)) ∈ (T.narrow hr).stage i) :
    t = 0 ∨ t = T.height := by
  have hτ := T.tubeRadius_lt_radius
  obtain ⟨x, hx, he⟩ | ⟨pq', h', -, ⟨⟨a', t'⟩, ⟨ha', ht'⟩, he⟩ | ⟨z, -, he⟩⟩ :=
    (T.narrow hr).mem_stage_iff.1 hy
  · left
    by_contra h0
    refine PlumbedDiscs.box_notMem_support h (ha.trans_lt hτ) (T.norm_ofReal_lt_radius ht) ?_
      (ofReal_ne_zero.2 h0) (mem_iUnion.2 ⟨i, x, (T.narrow hr).kept_subset_closedBall i hx, he⟩)
    rw [← norm_pos_iff, ha]
    exact T.tubeRadius_pos.1
  · have ha'' : ‖a'‖ = r₀ := mem_sphere_zero_iff_norm.1 ha'
    have ha''' : ‖a'‖ < T.radius := ha''.trans_lt (hr.2.trans hτ)
    by_cases hpq : pq' = pq
    · subst hpq
      have := (PlumbedDiscs.injOn_box h (x₁ := (pq'.1.2 + a', (t' : ℂ)))
        (x₂ := (pq'.1.2 + a, (t : ℂ)))
        (mk_mem_prod (by simpa using ha''') (by simpa using T.norm_ofReal_lt_radius ht'))
        (mk_mem_prod (by simpa using ha.trans_lt hτ) (by simpa using T.norm_ofReal_lt_radius ht))
        he)
      rw [add_left_cancel (Prod.ext_iff.1 this).1, ha] at ha''
      exact absurd ha'' hr.2.ne'
    · exact absurd he (PlumbedDiscs.box_ne_box h' h hpq ha''' (T.norm_ofReal_lt_radius ht')
        (ha.trans_lt hτ) (T.norm_ofReal_lt_radius ht))
  · exact Or.inr (T.torus_mem_tube pq' h' pq h z a t ht ha.le he).2.1

end TubedDiscs

namespace CappedBody.Radii

variable [T2Space M] {κ : Type} [Finite κ] {B : CappedBody J M κ} (R : B.Radii)

/-- **Small coordinates of the root meet an old tube only with real fibre**, over a point of it. -/
theorem eventually_tube : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u : R.RootSpace × ℂ, squareNorm u.2 < δ →
    ∀ pq ∈ B.root.pairs, R.rootMap u ∈ B.root.tube pq →
      u.2.im = 0 ∧ R.rootMap (u.1, 0) ∈ B.root.tube pq := by
  obtain ⟨a, hsm, hinj⟩ := (R.eventually_isSmall.and R.eventually_injective).exists
  set T := B.root
  set b := a / 2 with hbdef
  have hb : 0 < b := half_pos hsm.pos
  have hbound : b ≤ T.normalBound R.root := by linarith [hsm.le_root, hsm.pos, hbdef]
  set Mid : Set M := ⋃ pq ∈ T.pairs, T.tubePoint pq '' (sphere 0 T.tubeRadius ×ˢ Icc b (T.height - b))
  have hMid : IsClosed Mid := (T.pairs.finite_toSet.isCompact_biUnion fun pq hpq =>
    ((isCompact_sphere _ _).prod isCompact_Icc).image_of_continuousOn
      ((T.continuousOn_tubePoint hpq).mono (prod_mono le_rfl fun t ht =>
        ⟨hb.le.trans ht.1, ht.2.trans (sub_le_self _ hb.le)⟩))).isClosed
  have : CompactSpace R.RootSpace := by
    have := fun i => isCompact_iff_compactSpace.1 (R.rootDiscs.isCompact_stage i)
    infer_instance
  filter_upwards [Ioo_mem_nhdsGT hb, eventually_mem_of_zero hMid one_pos
    (continuous_rootMap (R := R)).continuousOn isOpen_empty fun y hy => by
      rw [rootMap_zero (R := R)] at hy
      obtain ⟨pq, hpq, ⟨c, t⟩, ⟨hc, ht⟩, he⟩ := mem_iUnion₂.1 hy
      rcases T.eq_zero_or_height_of_mem_narrow R.root_mem hpq (i := y.1)
        (mem_sphere_zero_iff_norm.1 hc) ⟨hb.le.trans ht.1, ht.2.trans (sub_le_self _ hb.le)⟩
        (show T.tubePoint pq (c, t) ∈ _ from he ▸ y.2.2) with h | h
      · linarith [ht.1, show t = 0 from h]
      · linarith [ht.2, show t = T.height from h]] with δ hδ hmid u hu pq hpq hy
  obtain ⟨⟨c, t⟩, ⟨hc, ht⟩, he⟩ := hy
  have hcn : ‖c‖ = T.tubeRadius := mem_sphere_zero_iff_norm.1 hc
  have hend : t < b ∨ T.height - b < t := by
    by_contra h
    simp only [not_or, not_lt] at h
    exact hmid u hu (mem_iUnion₂.2 ⟨pq, hpq, ⟨(c, t), ⟨hc, h⟩, he⟩⟩)
  have key : ∀ (y : ↥((T.narrow R.root_mem).stage pq.1.1)) (s : ℝ), |s| ≤ b →
      T.stageNormal R.root_mem pq.1.1 (y, (s : ℂ)) = R.rootMap u → (y : M) ∈ T.tube pq →
        u.2.im = 0 ∧ R.rootMap (u.1, 0) ∈ T.tube pq := by
    intro y s hs hys hyt
    have heq : u = (⟨pq.1.1, y⟩, -(s : ℂ)) := hinj.1 u _ (hu.trans (hδ.2.trans (half_lt_self hsm.pos)))
      (by
        rw [squareNorm_neg]
        refine lt_of_le_of_lt ?_ (half_lt_self hsm.pos)
        simpa [squareNorm] using hs)
      (by simpa [rootMap] using hys.symm)
    subst heq
    exact ⟨by simp, by rw [rootMap_zero (R := R)]; exact hyt⟩
  rcases hend with hlt | hlt
  · have hx : pq.1.2 + c ∈ (T.narrow R.root_mem).kept pq.1.1 := by
      have hk := T.foot_mem_kept hpq hcn
      exact ⟨hk.1, fun q hq hi => R.root_mem.2.le.trans (hk.2 q hq hi)⟩
    have hp : T.toFun pq.1.1 (pq.1.2 + c, 0) ∈ (T.narrow R.root_mem).stage pq.1.1 :=
      (T.narrow R.root_mem).mem_stage_iff.2 (Or.inl ⟨_, hx, rfl⟩)
    refine key ⟨_, hp⟩ t (by rw [abs_of_nonneg ht.1]; exact hlt.le) ?_
      ⟨(c, 0), ⟨hc, le_rfl, T.height_pos.1.le⟩, by simp⟩
    rw [T.stageNormal_kept R.root_mem hx (T.foot_mem_kept hpq hcn).2
      (by simpa [squareNorm, abs_of_nonneg ht.1, T.normalBound_pos R.root_mem |>.le]
        using hlt.le.trans hbound) hp]
    exact he
  · have hl : ∀ l ∈ gaussLattice, T.tubeRadius ≤ ‖c - l‖ := T.mem_puncturedPlane_of_norm hcn
    have hp : T.torus pq (c, 0) ∈ (T.narrow R.root_mem).stage pq.1.1 :=
      (T.narrow R.root_mem).torus_mem_stage hpq rfl fun l h' => R.root_mem.2.le.trans (hl l h')
    have hs : |T.height - t| ≤ b := by rw [abs_of_nonneg (by linarith [ht.2])]; linarith
    refine key ⟨_, hp⟩ (T.height - t) hs ?_ ?_
    · rw [T.stageNormal_torus R.root_mem hpq rfl hl (by
        simpa [squareNorm, T.normalBound_pos R.root_mem |>.le] using hs.trans hbound) hp,
        T.torus_eq pq hpq c _ hcn.le ?_]
      · rw [← he]
        congr 2
        refine Complex.ext ?_ ?_ <;> simp [negRe_re, negRe_im]
      · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        rw [negRe_re, negRe_im, abs_neg, ofReal_re, ofReal_im, abs_zero, add_zero]
        linarith [hbound, (T.normalBound_le (r₀ := R.root)).2.1, R.root_mem.2,
          T.normalBound_pos R.root_mem]
    · refine ⟨(c, T.height), ⟨hc, T.height_pos.1.le, le_rfl⟩, ?_⟩
      show _ = T.torus pq (c, 0)
      rw [T.torus_eq pq hpq c 0 hcn.le (by simpa using T.tubeRadius_pos.1.le), add_zero]

end CappedBody.Radii

end DiscEmbedding

end
