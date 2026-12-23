/-
Where two networks that agree near the frontier of a region cross it.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Agree
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Join

/-!
# Crossings of two networks that agree near a frontier

Two networks agree on an open set around the frontier of an open region `O`, where they are flat,
and each ribbon is outside `O` during one interval.  Then a ribbon of one that crosses the frontier
does so along one ribbon of the other, which crosses it in the same direction.

## Main definitions

* `DefectTQFT.FRS.Network.outsideTimes N O r`, `DefectTQFT.FRS.Network.IsSpliceable`.

## Main results

* `DefectTQFT.FRS.Network.exists_entry`, `DefectTQFT.FRS.Network.exists_exit`.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The times at which the ribbon is outside the region. -/
def outsideTimes (N : Network X) (O : Set X.carrier) (r : Fin N.graph.ribbons) : Set ℝ :=
  {s ∈ Icc (0 : ℝ) 1 | (N.strand r s).1 ∉ O}

/-- The network is fit to be cut along the frontier of `O`, near which it lies flat in `U`: no
coupon meets the frontier, no ribbon ends there, and each is outside `O` during one proper
interval at most. -/
structure IsSpliceable (N : Network X) (O U : Set X.carrier) : Prop where
  coupon : ∀ c, N.plaque c '' RibbonGraphB.unitSquare ⊆ O ∨
    Disjoint (N.plaque c '' RibbonGraphB.unitSquare) (closure O)
  ends : ∀ r, (N.strand r 0).1 ∉ frontier O ∧ (N.strand r 1).1 ∉ frontier O
  interval : ∀ r, OrdConnected (N.outsideTimes O r)
  nontrivial : ∀ r, (N.outsideTimes O r).Nonempty → (N.outsideTimes O r).Nontrivial
  band : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ U →
    (N.strand r s).2 = 0 ∧ N.framing r s = (0, 1)

variable {h : X.carrier → ℝ} {O U : Set X.carrier} {N N' : Network X}

theorem isFramedCurve (N : Network X) (r : Fin N.graph.ribbons) :
    IsFramedCurve (N.strand r) (N.framing r) :=
  ⟨N.strand_contMDiffOn r, N.framing_continuousOn r, N.framing_independent r⟩

theorem injOn_strand (N : Network X) (r : Fin N.graph.ribbons) :
    InjOn (N.strand r) (Icc 0 1) :=
  fun s hs s' hs' e => (N.strand_injective r r s hs s' hs' e).2

/-- The ribbon that crosses the frontier is outside during an interval. -/
theorem IsSpliceable.exists_outsideTimes_eq (hN : N.IsSpliceable O U) (hO : IsOpen O)
    {r : Fin N.graph.ribbons} (hne : (N.outsideTimes O r).Nonempty) :
    ∃ α β, 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧ N.outsideTimes O r = Icc α β := by
  have hc : IsCompact (N.outsideTimes O r) := by
    have hcont : ContinuousOn (fun s => (N.strand r s).1) (Icc 0 1) :=
      continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn
    exact isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc hO.isClosed_compl) fun s hs => hs.1
  obtain ⟨x, hx, y, hy, hxy⟩ := hN.nontrivial r hne
  have hlo := hc.sInf_mem hne
  have hhi := hc.sSup_mem hne
  refine ⟨_, _, hlo.1.1, lt_of_le_of_ne (csInf_le_csSup hne hc.bddBelow hc.bddAbove) fun e =>
    hxy ?_, hhi.1.2, Subset.antisymm (fun s hs => ⟨csInf_le hc.bddBelow hs, le_csSup hc.bddAbove hs⟩)
      fun s hs => (hN.interval r).out hlo hhi hs⟩
  have := fun z (hz : z ∈ N.outsideTimes O r) =>
    le_antisymm (e ▸ le_csSup hc.bddAbove hz) (csInf_le hc.bddBelow hz)
  rw [this x hx, this y hy]

/-- Where the ribbon comes out of the region it passes the frontier. -/
theorem outsideTimes_start_mem_frontier (hO : IsOpen O) {r : Fin N.graph.ribbons} {α β : ℝ}
    (heq : N.outsideTimes O r = Icc α β) (hαβ : α ≤ β) (h0 : 0 < α) :
    (N.strand r α).1 ∈ frontier O := by
  have hα : α ∈ N.outsideTimes O r := heq ▸ left_mem_Icc.2 hαβ
  have hcont : ContinuousWithinAt (fun s => (N.strand r s).1) (Ico 0 α) α :=
    ((continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn) α hα.1).mono
      (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hα.1.2))
  rw [hO.frontier_eq]
  refine ⟨hcont.mem_closure (by rw [closure_Ico h0.ne]; exact ⟨h0.le, le_rfl⟩)
    fun s hs => ?_, hα.2⟩
  by_contra hsO
  have hm : s ∈ N.outsideTimes O r := ⟨⟨hs.1, hs.2.le.trans hα.1.2⟩, hsO⟩
  rw [heq] at hm
  exact (not_le.2 hs.2) hm.1

/-- Where the ribbon goes back into the region it passes the frontier. -/
theorem outsideTimes_end_mem_frontier (hO : IsOpen O) {r : Fin N.graph.ribbons} {α β : ℝ}
    (heq : N.outsideTimes O r = Icc α β) (hαβ : α ≤ β) (h1 : β < 1) :
    (N.strand r β).1 ∈ frontier O := by
  have hβ : β ∈ N.outsideTimes O r := heq ▸ right_mem_Icc.2 hαβ
  have hcont : ContinuousWithinAt (fun s => (N.strand r s).1) (Ioc β 1) β :=
    ((continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn) β hβ.1).mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hβ.1.1))
  rw [hO.frontier_eq]
  refine ⟨hcont.mem_closure (by rw [closure_Ioc h1.ne]; exact ⟨le_rfl, h1.le⟩)
    fun s hs => ?_, hβ.2⟩
  by_contra hsO
  have hm : s ∈ N.outsideTimes O r := ⟨⟨hβ.1.1.trans hs.1.le, hs.2⟩, hsO⟩
  rw [heq] at hm
  exact (not_le.2 hs.1) hm.2

/-- Over `U` the points of one network are points of the other, in the same direction. -/
theorem IsSpliceable.exists_sameAt (hN : N.IsSpliceable O U) (hN' : N'.IsSpliceable O U)
    (hpos : ∀ x ∈ U, 0 < h x) (hagree : AgreeOn h N N' U) (r : Fin N.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hsU : (N.strand r s).1 ∈ U) :
    ∃ ρ, ∃ t ∈ Icc (0 : ℝ) 1, SameAt (N.strand r) (N.framing r) s (N'.strand ρ) (N'.framing ρ) t ∧
      N'.colouring.ribbon ρ = N.colouring.ribbon r := by
  obtain ⟨h0, hfr⟩ := hN.band r s hs hsU
  have hz : (⟨N.strand r s, (1 : ℝ) • curveVelocity (N.strand r) s,
      (1 : ℝ) • N.framing r s + (0 : ℝ) • curveVelocity (N.strand r) s, N.colouring.ribbon r⟩ :
        Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈ N.strandFigure h :=
    ⟨r, s, hs, by rw [h0]; simpa using hpos _ hsU, 1, one_pos, 1, one_pos, 0, rfl⟩
  obtain ⟨ρ, t, ht, -, a, ha, b, hb, c, e⟩ := ((Set.ext_iff.1 hagree.1 _).1 ⟨hz, hsU⟩).1
  obtain ⟨ep, erest⟩ := Sigma.mk.inj_iff.1 e
  have erest' := eq_of_heq erest
  simp only [one_smul, zero_smul, add_zero] at erest'
  exact ⟨ρ, t, ht, ⟨ep, hfr.trans (hN'.band ρ t ht (ep ▸ hsU)).2.symm, a, ha,
    congrArg Prod.fst erest'⟩, (congrArg (fun z => z.2.2) erest').symm⟩

/-- Near a common point the time of one ribbon along the other increases continuously. -/
theorem IsSpliceable.exists_overlap (hN : N.IsSpliceable O U) (hN' : N'.IsSpliceable O U)
    (hU : IsOpen U) (hpos : ∀ x ∈ U, 0 < h x) (hagree : AgreeOn h N N' U)
    {ρ : Fin N.graph.ribbons} {r : Fin N'.graph.ribbons} {u w : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) (hp : N.strand ρ u = N'.strand r w)
    (hpU : (N.strand ρ u).1 ∈ U) :
    ∃ (η : ℝ) (ψ : ℝ → ℝ), 0 < η ∧ Icc (u - η) (u + η) ⊆ Ioo 0 1 ∧ ψ u = w ∧
      ContinuousOn ψ (Icc (u - η) (u + η)) ∧ StrictMonoOn ψ (Icc (u - η) (u + η)) ∧
      ∀ v ∈ Icc (u - η) (u + η), ψ v ∈ Ioo (0 : ℝ) 1 ∧
        SameAt (N.strand ρ) (N.framing ρ) v (N'.strand r) (N'.framing r) (ψ v) := by
  classical
  have hcl : ∀ r', IsClosed (N'.strand r' '' Icc 0 1) := fun r' =>
    (isCompact_Icc.image_of_continuousOn (N'.strand_contMDiffOn r').continuousOn).isClosed
  set bad : Set (X.carrier × ℝ) :=
    (⋃ r' ∈ ({r}ᶜ : Set (Fin N'.graph.ribbons)), N'.strand r' '' Icc 0 1) ∪
      N'.strand r '' {0, 1} with hbad
  have hbadc : IsClosed bad :=
    ((Set.toFinite _).isClosed_biUnion fun r' _ => hcl r').union
      ((Set.toFinite _).image _).isClosed
  have hnbad : N.strand ρ u ∉ bad := by
    rw [hp, hbad]
    rintro (h | h)
    · obtain ⟨r', hr', t, ht, e⟩ := mem_iUnion₂.1 h
      exact hr' (N'.strand_injective r' r t ht w (Ioo_subset_Icc_self hw) e).1
    · obtain ⟨t, ht, e⟩ := h
      rcases ht with rfl | rfl
      · exact hw.1.ne (N'.injOn_strand r (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hw) e)
      · exact hw.2.ne' (N'.injOn_strand r (right_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hw) e)
  have hcont : ContinuousAt (N.strand ρ) u :=
    (N.strand_contMDiffOn ρ).continuousOn.continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hev : ∀ᶠ v in 𝓝 u, v ∈ Ioo (0 : ℝ) 1 ∧ N.strand ρ v ∉ bad ∧ (N.strand ρ v).1 ∈ U := by
    filter_upwards [isOpen_Ioo.mem_nhds hu,
      hcont.preimage_mem_nhds (hbadc.isOpen_compl.mem_nhds hnbad),
      (continuous_fst.continuousAt.comp hcont).preimage_mem_nhds (hU.mem_nhds hpU)]
      with v h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨η, hη, hηsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  rw [Real.closedBall_eq_Icc] at hηsub
  have hov : ∀ v ∈ Icc (u - η) (u + η), ∃ t ∈ Ioo (0 : ℝ) 1,
      SameAt (N.strand ρ) (N.framing ρ) v (N'.strand r) (N'.framing r) t := by
    intro v hv
    obtain ⟨hv01, hvbad, hvU⟩ := hηsub hv
    obtain ⟨r', t, ht, hsame, -⟩ :=
      hN.exists_sameAt hN' hpos hagree ρ (Ioo_subset_Icc_self hv01) hvU
    have hr : r' = r := by
      by_contra hne
      exact hvbad (Or.inl (mem_biUnion (show r' ∈ ({r}ᶜ : Set _) from hne)
        ⟨t, ht, hsame.1.symm⟩))
    subst hr
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun e => hvbad (Or.inr ⟨t, Or.inl e.symm, hsame.1.symm⟩),
      lt_of_le_of_ne ht.2 fun e => hvbad (Or.inr ⟨t, Or.inr e, hsame.1.symm⟩)⟩, hsame⟩
  obtain ⟨ψ, hψc, hψm, hψeq, -⟩ := exists_time (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
    (N.strand_contMDiffOn ρ) (N'.strand_contMDiffOn r) (N'.injOn_strand r)
    (fun t ht => (N'.isFramedCurve r).velocity_ne_zero ht)
    (a := u - η) (b := u + η) (hηsub (left_mem_Icc.2 (by linarith))).1.1.le (by linarith)
    (hηsub (right_mem_Icc.2 (by linarith))).1.2.le fun v hv => by
      obtain ⟨t, ht, e, -, hx⟩ := hov v hv
      exact ⟨t, ht, e.symm, hx⟩
  refine ⟨η, ψ, hη, fun v hv => (hηsub hv).1, N'.injOn_strand r
    (Ioo_subset_Icc_self (hψeq u ⟨by linarith, by linarith⟩).1) (Ioo_subset_Icc_self hw)
    ((hψeq u ⟨by linarith, by linarith⟩).2.trans hp), hψc, hψm, fun v hv => ⟨(hψeq v hv).1, ?_⟩⟩
  obtain ⟨t, ht, hsame⟩ := hov v hv
  rwa [N'.injOn_strand r (Ioo_subset_Icc_self (hψeq v hv).1) (Ioo_subset_Icc_self ht)
    ((hψeq v hv).2.trans hsame.1)]

/-- **Entry.** A ribbon that comes out of the region does so along one ribbon of the other
network, which comes out there. -/
theorem exists_entry (hN : N.IsSpliceable O U) (hN' : N'.IsSpliceable O U) (hO : IsOpen O)
    (hU : IsOpen U) (hOU : frontier O ⊆ U) (hpos : ∀ x ∈ U, 0 < h x)
    (hagree : AgreeOn h N N' U) {r : Fin N'.graph.ribbons} {α β : ℝ} (hαβ : α < β)
    (heq : N'.outsideTimes O r = Icc α β) (h0 : 0 < α) :
    ∃ (ρ : Fin N.graph.ribbons) (u v η : ℝ) (ψ : ℝ → ℝ),
      N.colouring.ribbon ρ = N'.colouring.ribbon r ∧ N.outsideTimes O ρ = Icc u v ∧
      0 < u ∧ 0 < η ∧ u + η ≤ v ∧ ψ u = α ∧ ψ (u + η) ≤ β ∧
      ContinuousOn ψ (Icc u (u + η)) ∧ StrictMonoOn ψ (Icc u (u + η)) ∧
      ∀ s ∈ Icc u (u + η), ψ s ∈ Ioo (0 : ℝ) 1 ∧
        SameAt (N.strand ρ) (N.framing ρ) s (N'.strand r) (N'.framing r) (ψ s) := by
  have hα : α ∈ N'.outsideTimes O r := heq ▸ left_mem_Icc.2 hαβ.le
  have hfront := outsideTimes_start_mem_frontier hO heq hαβ.le h0
  have hβ1 : β ≤ 1 := (heq.symm ▸ right_mem_Icc.2 hαβ.le : β ∈ N'.outsideTimes O r).1.2
  obtain ⟨ρ, u, hu, hsame, hcol⟩ :=
    hN'.exists_sameAt hN hpos hagree.symm r hα.1 (hOU hfront)
  have hp : N.strand ρ u = N'.strand r α := hsame.1.symm
  have hu' : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hu.1 fun e => (hN.ends ρ).1 (by rw [e, hp]; exact hfront),
      lt_of_le_of_ne hu.2 fun e => (hN.ends ρ).2 (by rw [← e, hp]; exact hfront)⟩
  obtain ⟨η, ψ, hη, hηI, hψu, hψc, hψm, hψs⟩ := hN.exists_overlap hN' hU hpos hagree hu'
    ⟨h0, hαβ.trans_le hβ1⟩ hp (by rw [hp]; exact hOU hfront)
  have huT : u ∈ N.outsideTimes O ρ := ⟨hu, by rw [hp]; exact hα.2⟩
  obtain ⟨u', v, hu'0, huv, hv1, hT⟩ := hN.exists_outsideTimes_eq hO ⟨u, huT⟩
  have hlo : ∀ s ∈ Ico (u - η) u, (N.strand ρ s).1 ∈ O := fun s hs => by
    have hs' : s ∈ Icc (u - η) (u + η) := ⟨hs.1, by linarith [hs.2]⟩
    by_contra hsO
    rw [(hψs s hs').2.1] at hsO
    have : ψ s ∈ Icc α β := heq ▸ ⟨Ioo_subset_Icc_self (hψs s hs').1, hsO⟩
    exact (not_le.2 (hψu ▸ hψm hs' ⟨by linarith, by linarith⟩ hs.2)) this.1
  have huu' : u' = u := by
    have hu'le : u' ≤ u := (hT ▸ huT : u ∈ Icc u' v).1
    by_contra hne
    have hlt : u' < u := lt_of_le_of_ne hu'le hne
    have hm : max u' (u - η) ∈ N.outsideTimes O ρ := hT ▸
      ⟨le_max_left _ _, max_le (hu'le.trans (hT ▸ huT : u ∈ Icc u' v).2)
        (by linarith [(hT ▸ huT : u ∈ Icc u' v).2])⟩
    exact hm.2 (hlo _ ⟨le_max_right _ _, max_lt hlt (by linarith)⟩)
  subst huu'
  have hψat : ∀ᶠ s in 𝓝 u', s ∈ Icc (u' - η) (u' + η) ∧ ψ s < β ∧ s < v := by
    filter_upwards [Icc_mem_nhds (by linarith : u' - η < u') (by linarith : u' < u' + η),
      (hψc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).preimage_mem_nhds
        (Iio_mem_nhds (hψu.symm ▸ hαβ)), Iio_mem_nhds huv] with s h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨η', hη', hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hψat
  rw [Real.closedBall_eq_Icc] at hsub
  have hI : Icc u' (u' + η') ⊆ Icc (u' - η) (u' + η) := fun s hs =>
    (hsub ⟨by linarith [hs.1], hs.2⟩).1
  exact ⟨ρ, u', v, η', ψ, hcol, hT, hu'.1, hη', (hsub ⟨by linarith, le_rfl⟩).2.2.le, hψu,
    (hsub ⟨by linarith, le_rfl⟩).2.1.le, hψc.mono hI, hψm.mono hI, fun s hs => hψs s (hI hs)⟩

/-- **Exit.** A ribbon that goes back into the region does so along one ribbon of the other
network, which goes back there. -/
theorem exists_exit (hN : N.IsSpliceable O U) (hN' : N'.IsSpliceable O U) (hO : IsOpen O)
    (hU : IsOpen U) (hOU : frontier O ⊆ U) (hpos : ∀ x ∈ U, 0 < h x)
    (hagree : AgreeOn h N N' U) {r : Fin N'.graph.ribbons} {α β : ℝ} (hαβ : α < β)
    (heq : N'.outsideTimes O r = Icc α β) (h1 : β < 1) :
    ∃ (ρ : Fin N.graph.ribbons) (u v η : ℝ) (ψ : ℝ → ℝ),
      N.colouring.ribbon ρ = N'.colouring.ribbon r ∧ N.outsideTimes O ρ = Icc u v ∧
      v < 1 ∧ 0 < η ∧ u ≤ v - η ∧ ψ v = β ∧ α ≤ ψ (v - η) ∧
      ContinuousOn ψ (Icc (v - η) v) ∧ StrictMonoOn ψ (Icc (v - η) v) ∧
      ∀ s ∈ Icc (v - η) v, ψ s ∈ Ioo (0 : ℝ) 1 ∧
        SameAt (N.strand ρ) (N.framing ρ) s (N'.strand r) (N'.framing r) (ψ s) := by
  have hβ : β ∈ N'.outsideTimes O r := heq ▸ right_mem_Icc.2 hαβ.le
  have hfront := outsideTimes_end_mem_frontier hO heq hαβ.le h1
  have hα0 : 0 ≤ α := (heq.symm ▸ left_mem_Icc.2 hαβ.le : α ∈ N'.outsideTimes O r).1.1
  obtain ⟨ρ, u, hu, hsame, hcol⟩ :=
    hN'.exists_sameAt hN hpos hagree.symm r hβ.1 (hOU hfront)
  have hp : N.strand ρ u = N'.strand r β := hsame.1.symm
  have hu' : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hu.1 fun e => (hN.ends ρ).1 (by rw [e, hp]; exact hfront),
      lt_of_le_of_ne hu.2 fun e => (hN.ends ρ).2 (by rw [← e, hp]; exact hfront)⟩
  obtain ⟨η, ψ, hη, hηI, hψu, hψc, hψm, hψs⟩ := hN.exists_overlap hN' hU hpos hagree hu'
    ⟨hα0.trans_lt hαβ, h1⟩ hp (by rw [hp]; exact hOU hfront)
  have huT : u ∈ N.outsideTimes O ρ := ⟨hu, by rw [hp]; exact hβ.2⟩
  obtain ⟨u₀, v, hu₀0, huv, hv1, hT⟩ := hN.exists_outsideTimes_eq hO ⟨u, huT⟩
  have hhi : ∀ s ∈ Ioc u (u + η), (N.strand ρ s).1 ∈ O := fun s hs => by
    have hs' : s ∈ Icc (u - η) (u + η) := ⟨by linarith [hs.1], hs.2⟩
    by_contra hsO
    rw [(hψs s hs').2.1] at hsO
    have : ψ s ∈ Icc α β := heq ▸ ⟨Ioo_subset_Icc_self (hψs s hs').1, hsO⟩
    exact (not_le.2 (hψu ▸ hψm ⟨by linarith, by linarith⟩ hs' hs.1)) this.2
  have huv' : v = u := by
    have hle : u ≤ v := (hT ▸ huT : u ∈ Icc u₀ v).2
    by_contra hne
    have hlt : u < v := lt_of_le_of_ne hle (Ne.symm hne)
    have hm : min v (u + η) ∈ N.outsideTimes O ρ := hT ▸
      ⟨le_min ((hT ▸ huT : u ∈ Icc u₀ v).1.trans hle)
        (by linarith [(hT ▸ huT : u ∈ Icc u₀ v).1]), min_le_left _ _⟩
    exact hm.2 (hhi _ ⟨lt_min hlt (by linarith), min_le_right _ _⟩)
  subst huv'
  have hψat : ∀ᶠ s in 𝓝 v, s ∈ Icc (v - η) (v + η) ∧ α < ψ s ∧ u₀ < s := by
    filter_upwards [Icc_mem_nhds (by linarith : v - η < v) (by linarith : v < v + η),
      (hψc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).preimage_mem_nhds
        (Ioi_mem_nhds (hψu.symm ▸ hαβ)), Ioi_mem_nhds huv] with s h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨η', hη', hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hψat
  rw [Real.closedBall_eq_Icc] at hsub
  have hI : Icc (v - η') v ⊆ Icc (v - η) (v + η) := fun s hs =>
    (hsub ⟨hs.1, by linarith [hs.2]⟩).1
  exact ⟨ρ, u₀, v, η', ψ, hcol, hT, hu'.2, hη', (hsub ⟨le_rfl, by linarith⟩).2.2.le, hψu,
    (hsub ⟨le_rfl, by linarith⟩).2.1.le, hψc.mono hI, hψm.mono hI, fun s hs => hψs s (hI hs)⟩

end DefectTQFT.FRS.Network

end
