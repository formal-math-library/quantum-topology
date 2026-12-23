/-
The two sides cut off by a disc along a parallel of a reducing curve.
-/
import Canon.Bridge.Proofs.Waldhausen.ParallelSphere

/-!
# The two pieces of the other side of a summand

Cutting the other side of a summand along the disc of the parallel leaves two pieces: one with
the sphere as its edge, which holds the middle of the cut and the rest of the cut side, and one
inside `h ≤ 0`.  In particular the two ends of the reducing disc lie in different components of
the cut side.

## Main definitions

* `WaldhausenSphere.ReducingCut.ParallelSplit D`: the functions of the two pieces.

## Main results

* `WaldhausenSphere.ReducingCut.ParallelDisc.exists_parallelSplit`.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [PreconnectedSpace N]

/-- Off a component of a compact side with connected outside the manifold is connected. -/
theorem isPreconnected_compl_component {k : N → ℝ} (hk : IsCompactSide k) {b : N} (hb : k b < 0)
    (hout : IsPreconnected {x | k x < 0}) (x : N) :
    IsPreconnected (connectedComponentIn {y | 0 ≤ k y} x)ᶜ := by
  set X := {y | 0 ≤ k y}
  set P := connectedComponentIn X x
  have hPX : P ⊆ X := connectedComponentIn_subset _ _
  refine isPreconnected_of_forall b fun y hy => ?_
  have hsub : {z | k z < 0} ⊆ Pᶜ := fun z (hz : k z < 0) hzP => hz.not_ge (hPX hzP)
  by_cases hy0 : k y < 0
  · exact ⟨_, hsub, hb, hy0, hout⟩
  push Not at hy0
  obtain ⟨z, hz, hz0⟩ := hk.exists_zero_mem_component (fun h => hb.not_ge (h.ge (mem_univ b))) hy0
  have hdisj : connectedComponentIn X y ⊆ Pᶜ := fun w hw hwP => hy (by
    rw [show P = connectedComponentIn X w from connectedComponentIn_eq hwP,
      ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hy0)
  refine ⟨insert z {w | k w < 0} ∪ connectedComponentIn X y,
    union_subset (insert_subset (hdisj hz) hsub) hdisj, .inl (.inr hb),
    .inr (mem_connectedComponentIn hy0), IsPreconnected.union z (mem_insert _ _) hz
      (hout.subset_closure (subset_insert _ _)
        (insert_subset (hk.zero_mem_closure_neg hz0) subset_closure))
      isPreconnected_connectedComponentIn⟩

namespace ReducingCut

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}
  {R : ReducingCut h} {f : N → ℝ}

/-- The two pieces of the other side of a summand cut along the disc of the parallel. -/
structure ParallelSplit (D : R.ParallelDisc f) where
  /-- The function of the piece with the sphere as its edge. -/
  ball : N → ℝ
  /-- The function of the piece in the other side of the splitting. -/
  rest : N → ℝ
  isCompactSide_ball : IsCompactSide ball
  isCompactSide_rest : IsCompactSide rest
  nonneg_iff : ∀ x, 0 ≤ D.cut x ↔ 0 ≤ ball x ∨ 0 ≤ rest x
  pos_iff : ∀ x, 0 < D.cut x ↔ 0 < ball x ∨ 0 < rest x
  disjoint : ∀ x, 0 ≤ ball x → rest x < 0
  isPreconnected_pos_ball : IsPreconnected {x | 0 < ball x}
  isPreconnected_pos_rest : IsPreconnected {x | 0 < rest x}
  isPreconnected_neg_ball : IsPreconnected {x | ball x < 0}
  sphere : Nonempty ({x | ball x = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  nonpos_of_rest : ∀ x, 0 ≤ rest x → h x ≤ 0
  neg_of_rest : ∀ x, 0 < rest x → h x < 0
  rest_eq_zero : ∀ x, f x = 0 → x ∉ R.cap R.far → rest x = 0

/-- Off the cut cylinder and the rest of the cut side, the nonnegative side of the splitting is
in that of the summand. -/
theorem IsSummand.nonneg_of_notMem (hs : R.IsSummand f) {x : N} (hh : 0 ≤ h x)
    (hc : x ∉ R.cylinder) (hq : x ∈ R.side ∨ R.cut x < 0) :
    0 ≤ f x ∧ (f x = 0 → h x = 0) := by
  have hoff : x ∉ R.chart '' slab R.τ := by
    rintro ⟨p, hp, rfl⟩
    exact hc ⟨p, ⟨mem_closedBall_zero_iff.2
      ((R.isMeridianChart.nonneg_iff (R.isHandleCut.slab_subset hp)).1 hh), hp.2⟩, rfl⟩
  have hcut : 0 ≤ R.cut x := by
    rcases hh.lt_or_eq with hlt | heq
    · exact ((R.isHandleCut.pos_iff x hoff).2 hlt).le
    · exact ((R.isHandleCut.eq_zero_iff x hoff).2 heq.symm).ge
  exact ⟨hs.nonneg_eq.ge (hq.resolve_right hcut.not_gt),
    fun h0 => (R.isHandleCut.eq_zero_iff x hoff).1 (hs.zeros_eq.le h0).2⟩

namespace ParallelDisc

variable (D : R.ParallelDisc f)

/-- Off the chart of the parallel disc the cut has the signs of the other side of the summand. -/
theorem signs_of_notMem {x : N} (hx : x ∉ D.chart.target) :
    (0 ≤ D.cut x ↔ f x ≤ 0) ∧ (0 < D.cut x ↔ f x < 0) ∧ (D.cut x = 0 ↔ f x = 0) := by
  have hx' : x ∉ D.chart '' slab D.width := fun ⟨p, hp, hpx⟩ =>
    hx (hpx ▸ D.chart.map_source (D.isHandleCut.slab_subset hp))
  have h1 := D.isHandleCut.pos_iff x hx'
  have h2 := D.isHandleCut.eq_zero_iff x hx'
  rw [neg_pos] at h1
  rw [neg_eq_zero] at h2
  refine ⟨?_, h1, h2⟩
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h1, eq_comm, h2]

/-- Where the model is not positive in the cut cylinder, the summand is not positive. -/
theorem cylinder_spec (hs : R.IsSummand f) {p : ℂ × ℝ} (h₁ : ‖p.1‖ ≤ 1) (h₂ : |p.2| ≤ R.τ)
    (hm : handleModel R.τ p ≤ 0) : f (R.chart p) ≤ 0 ∧ 0 ≤ D.cut (R.chart p) := by
  have hf : f (R.chart p) ≤ 0 := not_lt.1 fun h0 => hm.not_gt
    ((R.isHandleCut.pos_iff_chart p (R.mem_source (h₁.trans (by linarith [R.T_pos]))
      (h₂.trans R.lt.le))).1 (hs.pos_subset h0).1)
  exact ⟨hf, (D.signs_of_notMem (disjoint_right.1 D.disjoint_cylinder
    ⟨p, ⟨mem_closedBall_zero_iff.2 h₁, abs_le.1 h₂⟩, rfl⟩)).1.2 hf⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [SimplyConnectedSpace N]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SimplyConnectedSpace N] in
/-- The cut along the parallel disc is a compact side. -/
theorem isCompactSide : IsCompactSide D.cut :=
  ⟨D.isHandleCut.contMDiff, D.isHandleCut.regular,
    (isClosed_le continuous_const D.isHandleCut.contMDiff.continuous).isCompact⟩

omit [SimplyConnectedSpace N] in
/-- The open side of a summand is connected. -/
theorem isPreconnected_pos_summand (hs : R.IsSummand f) : IsPreconnected {x | 0 < f x} :=
  isPreconnected_pos hs.isCompactSide.contMDiff hs.isCompactSide.regular
    (hs.nonneg_eq ▸ isPreconnected_connectedComponentIn)

/-- The components of the two ends, and the split of the cut side along the parallel disc. -/
theorem exists_parallelSplit (hf : IsFreeSplitting h) (hs : R.IsSummand f) :
    Disjoint R.side R.flip.side ∧ Nonempty (ParallelSplit D) := by
  classical
  have hτ := R.τ_pos
  have hT := R.T_pos
  have hk := D.isCompactSide
  have hsrc : ∀ {t : ℝ}, |t| ≤ R.T → (((0 : ℂ), t) : ℂ × ℝ) ∈ R.chart.source := fun ht =>
    R.mem_source (by simp; linarith) ht
  have hout : IsPreconnected {x | D.cut x < 0} := by
    refine D.isHandleCut.isPreconnected_neg D.isMeridianChart (b := R.chart (0, R.T)) ?_
      (by simpa using isPreconnected_pos_summand hs)
    simpa using (hs.pos_eq.ge
      (show R.chart (0, R.T) ∈ R.side ∩ _ from ⟨mem_connectedComponentIn R.top_pos.le, R.top_pos⟩))
  have hb : ∃ b, D.cut b < 0 := ⟨_, (by
    refine lt_of_not_ge fun h0 => (handleModel_neg (τ := D.width) (0 : ℂ)).not_ge ?_
    have hp : ((0 : ℂ), (0 : ℝ)) ∈ D.chart.source :=
      D.isMeridianChart.disc_subset ⟨mem_closedBall_zero_iff.2 (by simp), rfl⟩
    rcases h0.lt_or_eq with hlt | heq
    · exact ((D.isHandleCut.pos_iff_chart _ hp).1 hlt).le
    · exact ((D.isHandleCut.eq_zero_iff_chart _ hp).1 heq.symm).ge :
      D.cut (D.chart ((0 : ℂ), (0 : ℝ))) < 0)⟩
  obtain ⟨b, hb⟩ := hb
  have hne : {x | 0 ≤ D.cut x} ≠ univ := fun he => hb.not_ge (he.ge (mem_univ b))
  have := hk.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨σ, hσ, hσ0, hσle, hσu⟩ := R.exists_centre
  obtain ⟨P, hPz, hPc, hrest, hsph, hPcap⟩ := D.exists_sphere hs
  -- the component of the middle
  set K := {x | 0 ≤ D.cut x}
  set S := connectedComponentIn K (R.chart ((0 : ℂ), (0 : ℝ)))
  have h0K : R.chart ((0 : ℂ), (0 : ℝ)) ∈ K :=
    (D.cylinder_spec hs (by simp) (by simp [hτ.le]) (handleModel_neg _).le).2
  have haxis : ∀ s, |s| ≤ σ → R.chart ((0 : ℂ), s) ∈ S := by
    have hpre : IsPreconnected ((fun s : ℝ => R.chart ((0 : ℂ), s)) '' Icc (-σ) σ) :=
      isPreconnected_Icc.image _ (R.chart.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun s hs' =>
          hsrc ((abs_le.2 hs').trans (hσ.2.trans R.lt).le))
    intro s hs'
    refine hpre.subset_connectedComponentIn ⟨0, by simp [hσ.1.le], rfl⟩ ?_ ⟨s, abs_le.1 hs', rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (D.cylinder_spec hs (by simp) ((abs_le.2 ht).trans hσ.2.le) (hσle t (abs_le.2 ht))).2
  have hedge : IsConnected (S ∩ {x | D.cut x = 0}) := hk.isConnected_edge_component hne hout h0K
  have hoff : ∀ s, |s| ≤ R.τ → R.chart ((0 : ℂ), s) ∉ D.chart '' slab D.width :=
    fun s hs' ⟨p, hp, hpx⟩ => disjoint_right.1 D.disjoint_cylinder
      ⟨_, ⟨mem_closedBall_zero_iff.2 (by simp), abs_le.1 hs'⟩, rfl⟩
      (hpx ▸ D.chart.map_source (D.isHandleCut.slab_subset hp))
  have hx₀ : R.chart ((0 : ℂ), σ) ∈ P := by
    have hcap : R.chart ((0 : ℂ), σ) ∈ R.cap R.mid :=
      ⟨(0, σ), ⟨hσ.1, hσ.2.trans R.τ_lt_mid, hσ0⟩, rfl⟩
    exact (hPcap _ (hoff σ (by rw [abs_of_pos hσ.1]; exact hσ.2.le))
      (R.cap_subset hs (R.mid_lt_far.trans R.far_lt).le hcap)).2 hcap
  have hSP : S ∩ {x | D.cut x = 0} = P := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · set E : Set {x // D.cut x = 0} := Subtype.val ⁻¹' S
      have hE : Subtype.val '' E = S ∩ {x | D.cut x = 0} := Set.ext fun z =>
        ⟨fun ⟨z', hz', e⟩ => e ▸ ⟨hz', z'.2⟩, fun hz => ⟨⟨z, hz.2⟩, hz.1, rfl⟩⟩
      exact (IsInducing.subtypeVal.isPreconnected_image.1
        (hE ▸ hedge.isPreconnected)).subset_isClopen hPc
          ⟨⟨_, hPz hx₀⟩, haxis σ (abs_of_pos hσ.1).le, hx₀⟩ (show (⟨x, hx.2⟩ : {x // D.cut x = 0})
            ∈ E
            from hx.1)
    · obtain ⟨e⟩ := hsph
      have hPpre : IsPreconnected P := by
        have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
          Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0
            zero_le_one)
        have : ConnectedSpace P := e.symm.surjective.connectedSpace e.symm.continuous
        exact isPreconnected_iff_preconnectedSpace.2 inferInstance
      intro x hx
      refine ⟨?_, hPz hx⟩
      rw [show S = connectedComponentIn K (R.chart ((0 : ℂ), σ)) from
        connectedComponentIn_eq (haxis σ (abs_of_pos hσ.1).le)]
      exact hPpre.subset_connectedComponentIn hx₀ (fun y hy => (hPz hy).ge) hx
  -- the lower zero of the axis is not in the side
  set low := R.chart ((0 : ℂ), -σ)
  have hlow : low ∈ R.flip.side := by
    have := R.flip.mem_side (p := ((0 : ℂ), σ)) hσ.1 (hσ.2.trans R.lt).le hσ0.ge
    rwa [flip_chart] at this
  have hdisj : Disjoint R.side R.flip.side := by
    refine disjoint_left.2 fun x hx hx' => ?_
    have hlow' : low ∈ R.side := by
      rw [side, connectedComponentIn_eq hx]
      change x ∈ connectedComponentIn {y | 0 ≤ R.cut y} _ at hx'
      rw [← connectedComponentIn_eq hx']
      exact hlow
    have hσabs : |-σ| ≤ R.τ := by rw [abs_neg, abs_of_pos hσ.1]; exact hσ.2.le
    have hm : handleModel R.τ ((0 : ℂ), -σ) = 0 := (handleModel_neg_snd R.τ (0, σ)).trans hσ0
    have hf0 : f low = 0 := hs.eq_zero hlow'
      ((R.isHandleCut.eq_zero_iff_chart _ (hsrc (hσabs.trans R.lt.le))).2 hm)
    have hlowP : low ∈ P := hSP.le ⟨haxis _ (by rw [abs_neg, abs_of_pos hσ.1]),
      (D.signs_of_notMem (disjoint_right.1 D.disjoint_cylinder
        ⟨_, ⟨mem_closedBall_zero_iff.2 (by simp), abs_le.1 hσabs⟩, rfl⟩)).2.2.2 hf0⟩
    obtain ⟨w, hw, hwe⟩ := (hPcap _ (hoff _ hσabs) hf0).1 hlowP
    have := congrArg Prod.snd (R.chart.injOn (R.mem_source_of_eq_zero (by
      rw [abs_of_pos hw.1]
      linarith [hw.2.1, R.mid_lt_far, R.far_lt]) hw.2.2) (hsrc (hσabs.trans R.lt.le)) hwe)
    simp only at this
    linarith [hw.1, hσ.1]
  refine ⟨hdisj, ?_⟩
  -- points of the nonnegative side of the splitting lie in the component of the middle
  have hQ : {x | 0 ≤ R.cut x} \ R.side = R.flip.side := Subset.antisymm
    (fun x hx => (R.eq_side_or hf hx.1).resolve_left hx.2)
    fun x hx => ⟨R.flip.side_subset hx, disjoint_right.1 hdisj hx⟩
  have hQS : R.flip.side ⊆ S := by
    rw [show S = connectedComponentIn K low from
      connectedComponentIn_eq (haxis _ (by rw [abs_neg, abs_of_pos hσ.1]))]
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hlow fun x hx => ?_
    have hxQ := hQ.ge hx
    exact (D.signs_of_notMem (disjoint_right.1 D.disjoint_rest hxQ)).1.2
      (not_lt.1 fun h0 => hxQ.2 (hs.pos_eq.le h0).1)
  have hcyl : ∀ x ∈ R.cylinder, f x ≤ 0 → x ∈ S := by
    rintro _ ⟨⟨w, t⟩, hp, rfl⟩ hfx
    have hw : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hp.1
    have ht : |t| ≤ R.τ := abs_le.2 hp.2
    have hwt : (w, t) ∈ R.chart.source := R.mem_source (hw.trans (by linarith)) (ht.trans R.lt.le)
    by_cases hm : handleModel R.τ (w, t) ≤ 0
    · have hv : ∀ s : unitInterval, ‖w‖ ≤ 1 ∧ |(s : ℝ) * t| ≤ R.τ ∧
          handleModel R.τ (w, (s : ℝ) * t) ≤ 0 := fun s => by
        have h1 : |(s : ℝ) * t| ≤ |t| := by
          rw [abs_mul, abs_of_nonneg s.2.1]
          exact mul_le_of_le_one_left (abs_nonneg _) s.2.2
        exact ⟨hw, h1.trans ht, (handleModel_le_handleModel (p := (w, (s : ℝ) * t)) (q := (w, t))
          le_rfl h1).trans hm⟩
      have hr : ∀ r : unitInterval, ‖(r : ℝ) • w‖ ≤ 1 := fun r => by
        rw [norm_smul, Real.norm_of_nonneg r.2.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) r.2.2).trans hw
      set A := range (fun s : unitInterval => R.chart (w, (s : ℝ) * t)) ∪
        range fun r : unitInterval => R.chart ((r : ℝ) • w, 0)
      have hA : IsPreconnected A := IsPreconnected.union (R.chart (w, 0))
        ⟨0, by simp⟩ ⟨1, by simp⟩
        (isPreconnected_range (R.chart.continuousOn.comp_continuous (by fun_prop) fun s =>
          R.mem_source ((hv s).1.trans (by linarith)) ((hv s).2.1.trans R.lt.le)))
        (isPreconnected_range (R.chart.continuousOn.comp_continuous (by fun_prop) fun r =>
          R.mem_source ((hr r).trans (by linarith)) (by simp [hT.le])))
      refine hA.subset_connectedComponentIn (.inr ⟨0, by simp⟩) ?_ (.inl ⟨1, by simp⟩)
      rintro _ (⟨s, rfl⟩ | ⟨r, rfl⟩)
      · exact (D.cylinder_spec hs (hv s).1 (hv s).2.1 (hv s).2.2).2
      · exact (D.cylinder_spec hs (hr r) (by simp [hτ.le]) (handleModel_neg _).le).2
    · rw [not_le] at hm
      have hc : 0 < R.cut (R.chart (w, t)) := (R.isHandleCut.pos_iff_chart _ hwt).2 hm
      have ht0 : t ≠ 0 := by rintro rfl; exact hm.not_gt (handleModel_neg w)
      rcases ht0.lt_or_gt with hneg | hpos
      · refine hQS ?_
        have h1 := R.flip.mem_side (p := (w, -t)) (neg_pos.2 hneg)
          (show -t ≤ R.T by linarith [abs_le.1 ht, R.lt])
          ((handleModel_neg_snd R.τ (w, t)).ge.trans' hm.le)
        rwa [flip_chart, show ((w, -t).1, -(w, -t).2) = (w, t) by simp] at h1
      · have := hs.pos_eq.ge
          (show R.chart (w, t) ∈ R.side ∩ {y | 0 < R.cut y} from
            ⟨R.mem_side hpos (le_of_abs_le (ht.trans R.lt.le)) hm.le, hc⟩)
        exact absurd hfx (not_le.2 this)
  have hin : ∀ x, 0 ≤ D.cut x → 0 < h x ∨ 0 < D.cut x ∧ 0 ≤ h x → x ∈ S := fun x hx hor => by
    have hfx : f x ≤ 0 := neg_nonneg.1 (D.isHandleCut.nonneg_of_nonneg D.isMeridianChart hx)
    by_cases hc : x ∈ R.cylinder
    · exact hcyl x hc hfx
    by_cases hq : x ∈ R.side ∨ R.cut x < 0
    · exfalso
      have hh : 0 ≤ h x := hor.elim le_of_lt And.right
      obtain ⟨h1, h2⟩ := hs.nonneg_of_notMem hh hc hq
      have h0 : f x = 0 := le_antisymm hfx h1
      rcases hor with hpos | ⟨hpos, -⟩
      · exact hpos.ne' (h2 h0)
      · have := D.isHandleCut.pos_of_pos D.isMeridianChart hpos
        simp [h0] at this
    · push Not at hq
      exact hQS (hQ.le ⟨hq.2, hq.1⟩)
  -- the far point and its component
  set y := R.chart ((1 : ℂ), R.T)
  have hyf : f y = 0 := (R.eq_zero_of_rim hs (p := ((1 : ℂ), R.T)) norm_one R.lt.le le_rfl).1
  have hfar : ∀ x, f x = 0 → x ∉ R.cap R.far → D.cut x = 0 ∧ x ∉ S := fun x hfx hcap => by
    have hxt : x ∉ D.chart.target := fun ht => hcap (D.subset_cap ⟨ht, hfx⟩)
    have h0 := (D.signs_of_notMem hxt).2.2.2 hfx
    refine ⟨h0, fun hxS => hcap ?_⟩
    obtain ⟨w, hw, rfl⟩ := (hPcap x (fun ⟨p, hp, hpx⟩ =>
      hxt (hpx ▸ D.chart.map_source (D.isHandleCut.slab_subset hp))) hfx).1 (hSP.le ⟨hxS, h0⟩)
    exact ⟨w, ⟨hw.1, hw.2.1.trans R.mid_lt_far, hw.2.2⟩, rfl⟩
  obtain ⟨hy0, hyS⟩ := hfar y hyf fun ⟨w, hw, hwe⟩ => by
    have := congrArg Prod.snd (R.chart.injOn (R.mem_source_of_eq_zero (by
      rw [abs_of_pos hw.1]
      linarith [hw.2.1, R.far_lt]) hw.2.2) (R.mem_source (by simp [hT.le])
        (abs_of_pos hT).le) hwe)
    simp only at this
    linarith [hw.2.1, R.far_lt]
  set Z := connectedComponentIn K y
  have hKsplit : ∀ x ∈ K, x ∈ S ∨ x ∈ Z := fun x hx => by
    rw [or_iff_not_imp_left]
    intro hxS
    obtain ⟨z, hz, hz0⟩ := hk.exists_zero_mem_component hne hx
    have hzP : z ∉ P := fun hzP => hxS (by
      rw [show S = connectedComponentIn K z from connectedComponentIn_eq (hSP.ge hzP).1,
        ← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn hx)
    have hzZ : z ∈ Z := (hrest.subset_connectedComponentIn
      ⟨hy0, fun h => hyS (hSP.ge h).1⟩ fun w hw => (show D.cut w = 0 from hw.1).ge) ⟨hz0, hzP⟩
    rw [show Z = connectedComponentIn K z from connectedComponentIn_eq hzZ,
      ← connectedComponentIn_eq hz]
    exact mem_connectedComponentIn hx
  have hSZ : ∀ x ∈ S, x ∉ Z := fun x hx hxZ => hyS (by
    rw [show S = connectedComponentIn K x from connectedComponentIn_eq hx,
      ← connectedComponentIn_eq hxZ]
    exact mem_connectedComponentIn hy0.ge)
  obtain ⟨g, hg, -, hg1, hg2, hg3⟩ := hk.exists_component_eqOn h0K
  obtain ⟨u, hu, -, hu1, hu2, hu3⟩ := hk.exists_component_eqOn hy0.ge
  refine ⟨⟨g, u, hg, hu, fun x => ?_, fun x => ?_, fun x hx => ?_,
    isPreconnected_pos hg.contMDiff hg.regular (hg1 ▸ isPreconnected_connectedComponentIn),
    isPreconnected_pos hu.contMDiff hu.regular (hu1 ▸ isPreconnected_connectedComponentIn),
    ?_, ?_, fun x hx => ?_, fun x hx => ?_, fun x hfx hcap => ?_⟩⟩
  · exact ⟨fun hx => (hKsplit x hx).imp (fun h => hg1.ge h) fun h => hu1.ge h, fun h =>
      h.elim (fun h => connectedComponentIn_subset K _ (hg1.le h))
        fun h => connectedComponentIn_subset K _ (hu1.le h)⟩
  · exact ⟨fun hx => (hKsplit x (le_of_lt hx)).imp (fun h => hg2.ge ⟨h, hx⟩)
      fun h => hu2.ge ⟨h, hx⟩, fun h => h.elim (fun h => (hg2.le h).2) fun h => (hu2.le h).2⟩
  · exact not_le.1 fun h0 => hSZ x (hg1.le hx) (hu1.le h0)
  · rw [show {x | g x < 0} = Sᶜ from
      Set.ext fun x => show g x < 0 ↔ x ∉ S from
        not_le.symm.trans (not_congr (Set.ext_iff.1 hg1 x))]
    exact isPreconnected_compl_component hk hb hout _
  · rw [hg3, hSP]
    exact hsph
  · exact not_lt.1 fun hh => hSZ x (hin x (connectedComponentIn_subset K _ (hu1.le hx))
      (.inl hh)) (hu1.le hx)
  · exact not_le.1 fun hh => hSZ x (hin x (le_of_lt (hu2.le hx).2) (.inr ⟨(hu2.le hx).2, hh⟩))
      (hu2.le hx).1
  · obtain ⟨h0, hxS⟩ := hfar x hfx hcap
    exact hu3.ge ⟨(hKsplit x h0.ge).resolve_left hxS, h0⟩

end ParallelDisc

end ReducingCut

end WaldhausenSphere
