import Canon.CobordismProgram.Noncompact.Proofs.Positive.BoxMoves
import Canon.CobordismProgram.Noncompact.Proofs.Positive.Labels
import Canon.CobordismProgram.Noncompact.Proofs.Positive.LineChart
import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.Step

/-!
# Adapted labels on sheets where the second vector is positive

In a sheet box of the first set of a line chart a small shift with a change of the label on the
first vector gives adapted labels, as the second vector stays positive and killed by the label.
The shift fixes the boundary, keeps the surfaces rising and keeps the line chart.  One box after
the other, this leaves critical points without adapted labels in the second set only.

## Main results

* `CobordismProgram.Noncompact.exists_lineCovered_step`: one box fewer.
* `CobordismProgram.Noncompact.exists_sheetStage`: no box is left.
-/

open CategoryTheory Set Filter Metric Canon Canon.Bordism
open CobordismLow
open CobordismLow.DimensionTwo (dirDeriv lieIter_eventuallyEq)
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Generic (atParam Move IsChartBound)
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Noncompact

/-- Exchanging the two coordinates exchanges the second derivatives along them. -/
theorem dirDeriv_dirDeriv_swap {P : Type} [TopologicalSpace P] {H : (ℝ × ℝ) × P → ℝ}
    (hH : IsSmoothAlongFibres H univ) (q : (ℝ × ℝ) × P) :
    dirDeriv (dirDeriv (fun q : (ℝ × ℝ) × P ↦ H (q.1.swap, q.2)) (1, 0)) (1, 0) q =
      dirDeriv (dirDeriv H (0, 1)) (0, 1) (q.1.swap, q.2) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have key : ∀ {G : (ℝ × ℝ) × P → ℝ}, IsSmoothAlongFibres G univ →
      dirDeriv (fun q : (ℝ × ℝ) × P ↦ G (q.1.swap, q.2)) (1, 0) =
        fun q ↦ dirDeriv G (0, 1) (q.1.swap, q.2) := fun {G} hG ↦ funext fun q ↦ by
    have hd : HasFDerivAt (fun e : ℝ × ℝ ↦ G (e.swap, q.2))
        ((fibreDeriv G (q.1.swap, q.2)).comp L) q.1 :=
      HasFDerivAt.comp (g := fun e ↦ G (e, q.2)) q.1
        (hG.hasFDerivAt (q := (q.1.swap, q.2)) trivial) L.hasFDerivAt
    exact (DFunLike.congr_fun hd.fderiv (1, 0)).trans rfl
  rw [key hH, key (DimensionTwo.isSmoothAlongFibres_dirDeriv isOpen_univ hH _)]

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x y : StructuredFamily (fieldStructure labelType) m k b}
  {W W' : Set (Coords N × TopologicalSimplex b.len)}
  {f f' : Coords N × TopologicalSimplex b.len → Fin 2 → Coords N}

/-- Where a move does nothing near a point, the second orbit derivative is the same. -/
theorem orbitSecond_eq_of_eventuallyEq {F : Move 2 N (TopologicalSimplex b.len)}
    (hM : IsMovedExtension F x W f y W' f') {q : Coords N × TopologicalSimplex b.len} (hq : q ∈ W)
    (h0 : ∀ᶠ e in 𝓝 q.1, F.change (e, q.2) = 0) :
    orbitSecond f' (F.chartMap q, q.2) = orbitSecond f q := by
  rw [← (lieIter_lastTimeCoord f q).2.1, ← (lieIter_lastTimeCoord f' (F.chartMap q, q.2)).2.1,
    ← hM.lieIter_eq q hq 2]
  exact (lieIter_eventuallyEq (V := fun p ↦ f p 1) (f := fun p ↦ (F.chartMap p).2 1)
    (g := lastTimeCoord) (h0.mono fun e he ↦ by simp [Move.chartMap, he, lastTimeCoord])
      2).eq_of_nhds

/-- The labels are adapted at a critical point at which they are framed and kill the second
vector, which is positive. -/
theorem isCriticalIn_isLabelled_of_second (hN : IsChartBound x.family N)
    (hf : IsFrameExtension x W f) {q : Coords N × TopologicalSimplex b.len}
    (hx : inclPoint N q ∈ x.family.total) (hq : q ∈ criticalSet x N → q ∈ W)
    (hl : (value x ⟨_, hx⟩).2.2 = 0) (hpos : 0 < orbitSecond f q)
    (h : IsCriticalIn CriticalData.IsFramed x ⟨_, hx⟩) : IsCriticalIn IsLabelled x ⟨_, hx⟩ := by
  intro c hc hcrit
  have hzero := (Slices.fderiv_lastTime_eq_zero_iff hc).1 hcrit
  have hfr := h c hc hcrit
  have hvv := hf.hessVV_eq hN (hq ⟨hx, hzero⟩) hx hzero hc (value x ⟨_, hx⟩).2
  rw [criticalData_eq_ofJet hc.contDiffAt_snd] at hfr hvv ⊢
  exact isLabelled_of_isFramed (chartJet_fst_symm hc.contDiffAt_snd _) (hvv ▸ hpos) hl hfr

/-- Adapted labels are framed. -/
theorem isCriticalIn_isFramed_of_isLabelled {p : x.family.total}
    (h : IsCriticalIn IsLabelled x p) : IsCriticalIn CriticalData.IsFramed x p := by
  intro c hc hcrit
  have hl := h c hc hcrit
  rw [criticalData_eq_ofJet hc.contDiffAt_snd] at hl ⊢
  rcases isBirthData_of_isLabelled (chartJet_fst_symm hc.contDiffAt_snd _) hl with h' | h' | h'
  exacts [.inl h', .inr (.inl h'), .inr (.inr (.inr (.inl h')))]

/-- **One box fewer.** A small shift in the first box leaves a line chart covered by one box
fewer, by a deformation which fixes the boundary and keeps the surfaces rising. -/
theorem exists_lineCovered_step {onlyFst : Prop} {j : ℕ} (hx : IsRising x.family)
    (h : IsLineCovered x N onlyFst (j + 1)) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y),
      G.FixesOver {s | ∃ l, s l = 0} ∧ G.KeepsOver (fun z ↦ IsRising z.family) univ ∧
        IsLineCovered y N onlyFst j := by
  classical
  obtain ⟨W, f, A, O, slope, slope', hA, hO, B, hB, hBA, hcov⟩ := h
  have hN := hA.chartBound
  have hf := hA.extension
  let B₀ := B 0
  have hr := B₀.radius_pos
  -- the part with adapted labels
  let C₁ := criticalSet x N \ (O ∪ ⋃ i, (B i).core)
  have hC₁ : IsCompact C₁ := (isCompact_criticalSet hN).diff
    (hA.isOpen_snd.union (isOpen_iUnion fun i ↦ (B i).isOpen_core))
  obtain ⟨S, hS, hCS, hSI⟩ := exists_compact_between hC₁ isOpen_labelledInterior
    fun q ⟨hq, hq'⟩ ↦ by
      have h := hcov hq
      rw [union_assoc] at h
      exact h.resolve_right hq'
  have hSl : ∀ q ∈ S, ∀ h : inclPoint N q ∈ x.family.total,
      IsCriticalIn IsLabelled x ⟨_, h⟩ := fun q hq h ↦ (hSI hq).self_of_nhds h
  -- the part left to the first box
  let Rest : Set (Coords N × TopologicalSimplex b.len) :=
    interior S ∪ O ∪ ⋃ i : Fin j, (B i.succ).core
  have hRest : IsOpen Rest := (isOpen_interior.union hA.isOpen_snd).union
    (isOpen_iUnion fun i ↦ (B i.succ).isOpen_core)
  let C₀ := criticalSet x N \ Rest
  have hC₀ : IsCompact C₀ := (isCompact_criticalSet hN).diff hRest
  have hC₀B : C₀ ⊆ B₀.core := fun q ⟨hq, hq'⟩ ↦ by
    by_cases h : q ∈ O ∪ ⋃ i, (B i).core
    · simp only [Rest, mem_union, mem_iUnion, Fin.exists_fin_succ] at h hq'
      tauto
    · exact absurd (Or.inl (Or.inl (hCS ⟨hq, h⟩))) hq'
  obtain ⟨K, P₁, L, hK, hP₁, hL, hKP, hPC, hCL, hLO⟩ := B₀.exists_compact_nhd hC₀ hC₀B
  have hPB : P₁ ⊆ B₀.params := (hPC.trans interior_subset).trans B₀.coreParams_subset
  -- the plane coordinates
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * B₀.radius / 3 := ⟨_, rfl⟩
  have hrR : B₀.radius / 2 < R := by linarith
  have hRr : R < B₀.radius := by linarith
  have hsub : closedBall (0 : ℝ × ℝ) R ×ˢ P₁ ⊆ ball 0 B₀.radius ×ˢ B₀.params :=
    prod_mono (closedBall_subset_ball hRr) hPB
  have hsquare : ∀ q ∈ B₀.square R P₁, q ∈ A := by
    rintro _ ⟨q, hq, rfl⟩
    exact hBA 0 q (hsub hq)
  have hpos : ∀ q ∈ closedBall (0 : ℝ × ℝ) R ×ˢ P₁, 0 < orbitSecond f (B₀.chart q, q.2) :=
    fun q hq ↦ (hA.second _ (hBA 0 q (hsub hq)) (B₀.mem_total q (hsub hq))).2
  -- the bounds
  obtain ⟨μ, hμ, hμle⟩ := ((isCompact_closedBall (0 : ℝ × ℝ) R).prod hP₁).exists_forall_le'
    (a := (0 : ℝ)) (f := fun q ↦ orbitSecond f (B₀.chart q, q.2))
    ((hf.continuousOn_orbitSecond.2.comp (B₀.isSmoothAlongFibres_chart.continuousOn.prodMk
      continuousOn_snd) fun q hq ↦ B₀.domain_subset (B₀.mem_domain q hq)).mono hsub) hpos
  obtain ⟨εm, hεm, hmove⟩ := exists_risingBoxMove hN hf hx
    (U := W ∩ (Rest ∪ interior L)) (hf.1.inter (hRest.union isOpen_interior))
    (fun q hq ↦ ⟨hA.criticalSet_subset hq,
      if h : q ∈ Rest then Or.inl h else Or.inr (hCL ⟨hq, h⟩)⟩)
    B₀.toOrbitBox hRr hP₁ hPB (fun s hs ↦ hB 0 s (hPB hs)) hpos
  choose η hη hmoved using fun i : Fin j ↦ (B i.succ).exists_moved hf
  obtain ⟨ε, ⟨⟨hεη, hεle⟩, hεμ⟩, hε⟩ := ((((eventually_all.2 fun i ↦ eventually_lt_nhds (hη i)).and
    (eventually_lt_nhds hεm)).and (eventually_lt_nhds hμ)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  -- the shift on the box
  obtain ⟨α, β, H, c, hα, hαβ, hH, hc, hzero, hbound, hnew⟩ :=
    B₀.exists_planeShift hN hf hS
      (fun q _ hq h ↦ isCriticalIn_isFramed_of_isLabelled (hSl q hq h))
      hrR (by linarith : R < 3 * B₀.radius / 4) hK hP₁ hKP hPC hε
  let sw : (ℝ × ℝ) × TopologicalSimplex b.len → (ℝ × ℝ) × TopologicalSimplex b.len :=
    fun q ↦ (q.1.swap, q.2)
  have hswR : ∀ q, sw q ∈ closedBall (0 : ℝ × ℝ) R ×ˢ P₁ ↔ q ∈ closedBall (0 : ℝ × ℝ) R ×ˢ P₁ :=
    fun q ↦ by simp [sw, Prod.norm_def, max_comm]
  obtain ⟨hh, hhb⟩ := isSmoothAlongFibres_swap_bound hH fun q ↦ ⟨(hbound q).1, (hbound q).2.1⟩
  have hsw : MapsTo sw (ball 0 B₀.radius ×ˢ B₀.params) (ball 0 B₀.radius ×ˢ B₀.params) :=
    fun q hq ↦ B₀.swap_mem hq
  obtain ⟨y, G, F, W', f', hG, hGr, hM, hcrit, hch, hlab, hoff⟩ := hmove _ hh
    (fun q hq ↦ (hzero _ (mt (hswR q).1 hq)).1)
    (fun q ↦ ⟨(hhb q).1.trans hεle.le, (hhb q).2.trans hεle.le, by
      rw [dirDeriv_dirDeriv_swap hH]
      exact (hbound _).2.2.trans hεle.le⟩)
    (fun q ↦ (α (sw q) * c (sw q), 0))
    (((hα.comp (by fun_prop) hsw).mul (hc.comp_continuousOn (by fun_prop))).prodMk
      continuousOn_const)
    (fun q hq ↦ by simp [(hzero _ (mt (hswR q).1 hq)).2])
  obtain ⟨B₁, hB₁r, hB₁P, -, hB₁, -⟩ := hM.exists_orbitBox B₀.toOrbitBox
  -- what happens to the orbits and to the labels
  have hsmall : ∀ p ∈ W, inclPoint N p ∈ x.family.total →
      |(f' (F.chartMap p, p.2) 1).2 1 - (f p 1).2 1| ≤ ε ∧
        |orbitSecond f' (F.chartMap p, p.2) - orbitSecond f p| ≤ ε := fun p hpW hp ↦
    OrbitBox.abs_moved_sub_le hM hf hB₁ hB₁r hB₁P hH hch hRr hPB (fun p hp hpx ↦ (hoff p hp hpx).1)
      hε.le (fun q ↦ ⟨(hbound q).2.1, (hbound q).2.2⟩) hpW hp
  have hlab₂ : ∀ p, ∀ (h : inclPoint N p ∈ x.family.total)
      (h' : inclPoint N (F.chartMap p, p.2) ∈ y.family.total),
      (value y ⟨_, h'⟩).2.2 = (value x ⟨_, h⟩).2.2 := fun p h h' ↦ by
    by_cases hp : p ∈ B₀.square R P₁
    · obtain ⟨q, hq, rfl⟩ := hp
      rw [hlab q (hsub hq) h h']
      simp
    · rw [(hoff p hp h).2 h h']
  have hsecond : ∀ p ∈ A, ∀ (h : inclPoint N p ∈ x.family.total)
      (h' : inclPoint N (F.chartMap p, p.2) ∈ y.family.total),
      (value y ⟨_, h'⟩).2.2 = 0 ∧ 0 < orbitSecond f' (F.chartMap p, p.2) := fun p hpA h h' ↦ by
    refine ⟨(hlab₂ p h h').trans (hA.second p hpA h).1, ?_⟩
    by_cases hp : p ∈ B₀.square R P₁
    · have h₁ := (abs_le.1 (hsmall p (hA.fst_subset hpA) h).2).1
      obtain ⟨q, hq, rfl⟩ := hp
      linarith [hμle q hq]
    · rw [orbitSecond_eq_of_eventuallyEq hM (hA.fst_subset hpA) (hoff p hp h).1]
      exact (hA.second p hpA h).2
  let e : Coords N × TopologicalSimplex b.len → Coords N × TopologicalSimplex b.len :=
    fun q ↦ (F.chartMap q, q.2)
  have heopen : IsOpenMap e := F.isOpenMap_chartMap_prod
  have hW' : ∀ q, e q ∈ criticalSet y N → q ∈ W := fun q hq ↦ by
    obtain ⟨q₂, ⟨hqW, -⟩, he⟩ := hcrit hq
    exact F.injective_chartMap_prod he ▸ hqW
  -- the functions marking the vector go along
  let old : Coords N × TopologicalSimplex b.len → Coords N × TopologicalSimplex b.len :=
    fun q ↦ (F.oldChart q, q.2)
  have hold : ∀ q, old (e q) = q := fun q ↦
    F.injective_chartMap_prod (Prod.ext (F.chartMap_oldChart (e q)) rfl)
  have hsmooth : ∀ {g : Coords N × TopologicalSimplex b.len → ℝ}, IsSmoothAlongFibres g univ →
      IsSmoothAlongFibres (fun q ↦ g (old q)) univ := fun {g} hg ↦ by
    have : Nonempty (TopologicalSimplex b.len) := ⟨stdSimplex.vertex 0⟩
    obtain ⟨-, ht, -, hsm⟩ := F.exists_chartHomeo.choose_spec
    exact hg.comp (ht ▸ hsm) isOpen_univ isOpen_univ fun _ _ ↦ trivial
  have hmark : ∀ q, markedVector (fun q ↦ slope (old q)) (fun q ↦ slope' (old q)) (e q) =
      markedVector slope slope' q := fun q ↦ by
    simp only [markedVector, hold]
  choose B' hB'r hB'P hB'C hB'chart hB'core using fun i ↦ hmoved i hM
    (fun p hpW hp ↦ ⟨(hsmall p hpW hp).1.trans_lt (hεη i), (hsmall p hpW hp).2.trans_lt (hεη i)⟩)
    hlab₂
  have hchart : IsLineChart y W' f' (e '' A) (e '' O) (fun q ↦ slope (old q))
      (fun q ↦ slope' (old q)) := by
    refine ⟨hM.chartBound, hM.extension, fun q' hq' ↦ ?_, heopen _ hA.isOpen_fst, ?_,
      heopen _ hA.isOpen_snd, hsmooth hA.smooth_slope, hsmooth hA.smooth_slope', ?_, ?_, ?_⟩
    · obtain ⟨q, ⟨hqW, -⟩, rfl⟩ := hcrit hq'
      exact (hM.mem_open q).2 hqW
    · rintro _ ⟨q, hq, rfl⟩
      exact (hM.mem_open q).2 (hA.fst_subset hq)
    · rintro _ ⟨q, hq, rfl⟩ h'
      exact hsecond q hq ((hM.mem_total q).1 h') h'
    · rintro _ ⟨q, hq, rfl⟩ h'
      have h := (hM.mem_total q).1 h'
      rw [hmark]
      by_cases hp : q ∈ B₀.square R P₁
      · have hqA := hsquare q hp
        have hov := hA.overlap q ⟨hqA, hq⟩
        have hw : markedVector slope slope' q = slope' q • (0, 1) := by
          simp [markedVector, hov]
        refine ⟨?_, fun c hc hcr ↦ ?_⟩
        · obtain ⟨q₁, hq₁, rfl⟩ := hp
          rw [hlab q₁ (hsub hq₁) h h']
          have := (hA.marked _ hq h).1
          simp only [labelValue, hw, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one,
            zero_add, Prod.snd_add, add_zero] at this ⊢
          exact this
        · have hz := (Slices.fderiv_lastTime_eq_zero_iff hc).1 hcr
          have hvv := hM.extension.hessVV_eq hM.chartBound ((hM.mem_open q).2
            (hW' q ⟨h', hz⟩)) h' hz hc (value y ⟨_, h'⟩).2
          have hs : slope' q ≠ 0 := fun h0 ↦ by simp [h0] at hov
          have := mul_pos (mul_self_pos.2 hs) ((hsecond q hqA h h').2.trans_eq hvv.symm)
          rw [criticalData_eq_ofJet hc.contDiffAt_snd] at this ⊢
          simp only [hw, CriticalData.hessVV, ofJet, map_smul, smul_apply, smul_eq_mul] at this ⊢
          linarith
      · obtain ⟨h0, hl⟩ := hoff q hp h
        refine ⟨by rw [hl h h']; exact (hA.marked q hq h).1, fun c hc hcr ↦ ?_⟩
        have hqW := hW' q ⟨h', (Slices.fderiv_lastTime_eq_zero_iff hc).1 hcr⟩
        revert c
        have he := chartMap_eq_of_eventuallyEq h0
        simp only [e, he] at h' ⊢
        exact hM.isCriticalIn_of_eventuallyEq hf hqW h0 hl (hA.marked q hq h).2
    · rintro q' ⟨⟨q, hq, rfl⟩, ⟨q₂, hq₂, he⟩⟩
      obtain rfl : q₂ = q := F.injective_chartMap_prod he
      simpa only [hold] using hA.overlap q₂ ⟨hq, hq₂⟩
  -- the labels become adapted near the old part and the part left to the first box
  have hgood : ∀ q ∈ S ∪ L, ∀ h' : inclPoint N (e q) ∈ y.family.total,
      IsCriticalIn IsLabelled y ⟨_, h'⟩ := fun q hqSL h' ↦ by
    have h := (hM.mem_total q).1 h'
    by_cases hp : q ∈ B₀.square R P₁
    · have hqA := hsquare q hp
      refine isCriticalIn_isLabelled_of_second hM.chartBound hM.extension h'
        (fun hcr ↦ (hM.mem_open q).2 (hW' q hcr)) (hsecond q hqA h h').1 (hsecond q hqA h h').2 ?_
      obtain ⟨q₁, hq₁, rfl⟩ := hp
      have hq₀R : sw q₁ ∈ closedBall (0 : ℝ × ℝ) R ×ˢ P₁ := (hswR q₁).2 hq₁
      refine OrbitBox.isCriticalIn_isFramed_moved hM hB₁r hB₁P hB₁ hch (hsub hq₀R)
        (hαβ _ (hsub hq₀R)).1 (hαβ _ (hsub hq₀R)).2 (c := c (sw q₁)) (fun hx hy ↦ ?_)
        (hnew _ ?_) h'
      · exact hlab q₁ (hsub hq₁) hx hy
      · rcases hqSL with hS' | hL'
        · exact Or.inl ⟨hq₀R, hS'⟩
        · obtain ⟨⟨-, hball⟩, hpK⟩ := hLO _ hL'
          rw [B₀.coord_chart q₁ (hsub hq₁)] at hball
          refine Or.inr ⟨?_, interior_subset hpK⟩
          simpa [sw, Prod.norm_def, max_comm] using ball_subset_closedBall hball
    · have hS' : q ∈ S := hqSL.resolve_right fun hL' ↦ hp (by
        obtain ⟨⟨hdom, hball⟩, hpK⟩ := hLO _ hL'
        exact ⟨(B₀.coord q, q.2), ⟨closedBall_subset_closedBall hrR.le
          (ball_subset_closedBall hball), interior_subset (hKP (interior_subset hpK))⟩,
          Prod.ext (B₀.chart_coord q hdom h).2.2 rfl⟩)
      obtain ⟨h0, hl⟩ := hoff q hp h
      intro c hc hcr
      have hqW := hW' q ⟨h', (Slices.fderiv_lastTime_eq_zero_iff hc).1 hcr⟩
      revert c
      have he := chartMap_eq_of_eventuallyEq h0
      simp only [e, he] at h' ⊢
      exact hM.isCriticalIn_of_eventuallyEq hf hqW h0 hl (hSl q hS' h)
  have hinner : ∀ q ∈ interior S ∪ interior L, e q ∈ labelledInterior y N := fun q hq ↦ by
    filter_upwards [(heopen _ (isOpen_interior.union isOpen_interior)).mem_nhds
      (mem_image_of_mem e hq)] with p ⟨r, hr', he⟩
    subst he
    exact hgood r (hr'.imp (fun h ↦ interior_subset h) fun h ↦ interior_subset h)
  refine ⟨y, G, hG, hGr, W', f', e '' A, e '' O, _, _, hchart, fun h ↦ by simp [hO h], B',
    fun i p hp ↦ hB _ p (hB'P i ▸ hp), fun i q hq ↦ ?_, fun q' hq' ↦ ?_⟩
  · rw [hB'r i, hB'P i] at hq
    rw [hB'chart i]
    exact mem_image_of_mem e (hBA i.succ q hq)
  · obtain ⟨q, ⟨-, ((hqS | hqO) | hqB) | hqL⟩, rfl⟩ := hcrit hq'
    · exact Or.inl (Or.inl (hinner q (Or.inl hqS)))
    · exact Or.inl (Or.inr (mem_image_of_mem e hqO))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hqB
      exact Or.inr (mem_iUnion.2 ⟨i, (hB'core i q).2 hi⟩)
    · exact Or.inl (Or.inl (hinner q (Or.inr hqL)))

/-- **The stage.** A deformation which fixes the boundary and keeps the surfaces rising leaves no
box of a line covered family. -/
theorem exists_sheetStage {onlyFst : Prop} :
    ∀ (j : ℕ) (x : StructuredFamily (fieldStructure labelType) m k b), IsRising x.family →
      IsLineCovered x N onlyFst j →
      ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y),
        G.FixesOver {s | ∃ l, s l = 0} ∧ G.KeepsOver (fun z ↦ IsRising z.family) univ ∧
          IsLineCovered y N onlyFst 0 := by
  intro j
  induction j with
  | zero =>
    intro x hx h
    obtain ⟨G, hG⟩ := Tower.exists_deformation_refl x
    exact ⟨x, G, fun s _ ↦ hG s trivial,
      hG.keepsOver fun s _ ↦ (isRising_iff_atParam x).1 hx s, h⟩
  | succ j ih =>
    intro x hx h
    obtain ⟨y, G, hG, hGr, hy⟩ := exists_lineCovered_step hx h
    have hy' : IsRising y.family := (isRising_iff_atParam y).2 fun s ↦ by
      have h' := hGr s trivial 1
      rwa [G.member_one] at h'
    obtain ⟨z, H, hH, hHr, hz⟩ := ih y hy' hy
    obtain ⟨K, hK⟩ := Tower.exists_concatenation G H
    exact ⟨z, K, fun s hs Q hQ ↦ hK Q {s} (hG s hs Q hQ) (hH s hs Q (hG.atParam_eq hs ▸ hQ)),
      hK _ _ hGr hHr, hz⟩

end CobordismProgram.Noncompact
