import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalSet
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.BoxMove
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.Unchanged
import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.BoxShift
import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.Moved
import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.MovedTime
import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.Reading

/-!
# The step on one sheet box

When the framed part and the cores of `n + 1` sheet boxes cover the critical set, a small shift
along the sheet of the first box, with a change of the label on the first vector, gives a
deformation fixing the boundary after which a framed part and `n` sheet boxes cover it.

## Main results

* `CobordismLow.DimensionTwo.Framed.SheetBox.exists_planeShift`: the shift in plane coordinates.
* `CobordismLow.DimensionTwo.Framed.OrbitBox.isCriticalIn_isFramed_moved`: moved framed points.
* `CobordismLow.DimensionTwo.Framed.exists_sheetBox_step`.
-/

open CategoryTheory Set Filter Metric Canon.Bordism
open CobordismLow.Generic (Move IsChartBound)
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b}
  {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}

/-- **The shift in plane coordinates.** For each bound there are coefficients of the frame and a
shift along the sheet with a change of the label, supported in a square over a compact set of
parameters and within the bound, after which the jets are framed over a smaller square and over
the points which lie in a compact set where the critical points are framed. -/
theorem SheetBox.exists_planeShift (B : SheetBox x W f) (hN : IsChartBound x.family N)
    (hf : IsFrameExtension x W f) {S : Set (Coords N × Canon.TopologicalSimplex b.len)}
    (hS : IsCompact S)
    (hSf : ∀ q ∈ criticalSet x N, q ∈ S → ∀ h : inclPoint N q ∈ x.family.total,
      IsCriticalIn CriticalData.IsFramed x ⟨inclPoint N q, h⟩)
    {R : ℝ} (hrR : B.radius / 2 < R) (hR : R < 3 * B.radius / 4)
    {K P₁ : Set (Canon.TopologicalSimplex b.len)} (hK : IsCompact K) (hP₁ : IsCompact P₁)
    (hKP : K ⊆ interior P₁) (hPC : P₁ ⊆ interior B.coreParams) {ε : ℝ} (hε : 0 < ε) :
    ∃ α β H c : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → ℝ,
      ContinuousOn α (ball 0 B.radius ×ˢ B.params) ∧
      (∀ q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params, α q ≠ 0 ∧
        fibreDeriv B.planeChart q (α q, β q) = f (B.planeChart q, q.2) 0) ∧
      IsSmoothAlongFibres H univ ∧ Continuous c ∧
      (∀ q ∉ closedBall (0 : ℝ × ℝ) R ×ˢ P₁, H q = 0 ∧ c q = 0) ∧
      (∀ q, |H q| ≤ ε ∧ ‖fibreDeriv H q‖ ≤ ε ∧
        |dirDeriv (dirDeriv H (0, 1)) (0, 1) q| ≤ ε) ∧
      ∀ q ∈ closedBall (0 : ℝ × ℝ) R ×ˢ P₁ ∩ (fun q ↦ (B.planeChart q, q.2)) ⁻¹' S ∪
          closedBall 0 (B.radius / 2) ×ˢ K,
        fibreDeriv (B.time + H) q = 0 →
          (ofJet (planeJet (B.time + H) 0 (B.planeLabel α β q + (c q, 0)) q)).IsFramed := by
  have hr := B.radius_pos
  obtain ⟨α, β, hα, hβ, hαβ⟩ := B.exists_frameCoefficients hN hf
  have hsub : closedBall (0 : ℝ × ℝ) R ×ˢ P₁ ⊆ ball 0 B.radius ×ˢ B.params :=
    prod_mono (closedBall_subset_ball (by linarith))
      ((hPC.trans interior_subset).trans B.coreParams_subset)
  obtain ⟨H, c, hH, hc, hzero, hbound, hnew⟩ := exists_sheetBoxShift
    (ρ := 3 * B.radius / 4) (r := B.radius / 2) (R := R) (by linarith) hrR hR
    isOpen_interior (B.isFoldFamily_time hf) (fun X hX p hp ↦ B.abs_foldPoint_lt hf hX hp)
    ((B.continuousOn_planeLabel hα hβ fun q hq ↦ (hαβ q hq).1).mono B.inside_subset)
    (fun hs q hq ↦ by
      have hq' := B.inside_subset hq
      rw [B.planeLabel_eq (B.planeChart_mem_total hq')]
      refine B.label_ne_zero hs (q.1.swap, q.2) ⟨?_, interior_subset hq.2⟩
        (B.planeChart_mem_total hq')
      have h := hq.1
      simp only [mem_ball_zero_iff, mem_closedBall_zero_iff, Prod.norm_def, Prod.fst_swap,
        Prod.snd_swap] at h ⊢
      rw [max_comm]
      exact h.le)
    hK hP₁ hKP hPC
    (((isCompact_closedBall _ _).prod hP₁).of_isClosed_subset
      ((B.continuousOn_planePoint.mono hsub).preimage_isClosed_of_isClosed
        (isClosed_closedBall.prod hP₁.isClosed) hS.isClosed) inter_subset_left) inter_subset_left
    (fun q hq h0 slope ↦ (B.isCriticalIn_isFramed_iff hN hf (hsub hq.1) (hαβ q (hsub hq.1)).1
      (hαβ q (hsub hq.1)).2 slope).1
        (hSf _ ((B.mem_criticalSet_iff hN hf (hsub hq.1)).2 h0) hq.2 _) h0)
    hε
  exact ⟨α, β, H, c, hα, hαβ, hH, hc, hzero, hbound, fun q hq h0 ↦ hnew q hq h0 0⟩

/-- A point of a moved box is framed when the jet of the last time plus the function added, with
the label changed on the first coordinate vector, is framed. -/
theorem OrbitBox.isCriticalIn_isFramed_moved
    {y : StructuredFamily (fieldStructure labelType) m k b}
    {W' : Set (Coords N × Canon.TopologicalSimplex b.len)}
    {f' : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}
    {F : Move 2 N (Canon.TopologicalSimplex b.len)}
    {H : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → ℝ}
    {B : OrbitBox x W f} {B' : OrbitBox y W' f'} (hM : IsMovedExtension F x W f y W' f')
    (hr : B'.radius = B.radius) (hP : B'.params = B.params)
    (hB' : ∀ q, B'.chart q = F.chartMap (B.chart q, q.2))
    (hch : ∀ q ∈ ball 0 B.radius ×ˢ B.params,
      F.change (B.chart q, q.2) = (0, Pi.single 1 (H (q.1.swap, q.2))))
    {α β : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → ℝ}
    {q : (ℝ × ℝ) × Canon.TopologicalSimplex b.len}
    (hq : q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) (hα : α q ≠ 0)
    (hαβ : fibreDeriv B.planeChart q (α q, β q) = f (B.planeChart q, q.2) 0) {c : ℝ}
    (hlab : ∀ hx hy, (value y ⟨inclPoint N (F.chartMap (B.planeChart q, q.2), q.2), hy⟩).2 =
      (value x ⟨inclPoint N (B.planeChart q, q.2), hx⟩).2 + (α q * c, 0))
    (h : fibreDeriv (B.time + H) q = 0 →
      (ofJet (planeJet (B.time + H) 0 (B.planeLabel α β q + (c, 0)) q)).IsFramed)
    (hy : inclPoint N (F.chartMap (B.planeChart q, q.2), q.2) ∈ y.family.total) :
    IsCriticalIn CriticalData.IsFramed y
      ⟨inclPoint N (F.chartMap (B.planeChart q, q.2), q.2), hy⟩ := by
  simp only [← OrbitBox.planeChart_moved hB' q] at hlab hy ⊢
  have hq' : q ∈ ball (0 : ℝ × ℝ) B'.radius ×ˢ B'.params := by
    rw [hr, hP]
    exact hq
  refine (B'.isCriticalIn_isFramed_iff hM.chartBound hM.extension hq' hα
    (OrbitBox.fibreDeriv_planeChart_moved hB' hM hq hαβ) 0).2 fun h0 ↦ ?_
  obtain ⟨hd, hj⟩ := planeJet_congr (isOpen_ball.prod B.isOpen_params)
    (fun z hz ↦ OrbitBox.time_moved hB' hch hz : EqOn B'.time (B.time + H) _) hq 0
    (B'.planeLabel α β q)
  have hlab₀ : B'.planeLabel α β q = B.planeLabel α β q + (c, 0) := by
    have hx := B.planeChart_mem_total hq
    rw [B'.planeLabel_eq hy, B.planeLabel_eq hx, hlab hx hy]
    refine Prod.ext ?_ (by simp)
    simp only [Prod.fst_add, Prod.snd_add, add_zero]
    field_simp
    ring
  rw [hj, hlab₀]
  exact h (hd ▸ h0)

/-- A compact part of the core of a sheet box lies in the interior of a compact set inside the
inner square over the interior of a compact set of core parameters, with room around it. -/
theorem SheetBox.exists_compact_nhd (B : SheetBox x W f)
    {C : Set (Coords N × Canon.TopologicalSimplex b.len)} (hC : IsCompact C) (hCB : C ⊆ B.core) :
    ∃ (K P₁ : Set (Canon.TopologicalSimplex b.len))
      (L : Set (Coords N × Canon.TopologicalSimplex b.len)),
      IsCompact K ∧ IsCompact P₁ ∧ IsCompact L ∧ K ⊆ interior P₁ ∧
      P₁ ⊆ interior B.coreParams ∧ C ⊆ interior L ∧
      ∀ q ∈ L, (q ∈ B.domain ∧ B.coord q ∈ ball 0 (B.radius / 2)) ∧ q.2 ∈ interior K := by
  obtain ⟨K, hK, hCK, hKC⟩ := exists_compact_between (hC.image continuous_snd) isOpen_interior
    (image_subset_iff.2 fun q hq ↦ (hCB hq).2 : Prod.snd '' C ⊆ interior B.coreParams)
  obtain ⟨P₁, hP₁, hKP, hPC⟩ := exists_compact_between hK isOpen_interior hKC
  obtain ⟨L, hL, hCL, hLO⟩ := exists_compact_between hC
    ((B.isSmoothAlongFibres_coord.continuousOn.isOpen_inter_preimage
      B.isOpen_domain isOpen_ball).inter (isOpen_interior.preimage continuous_snd))
    fun q hq ↦ ⟨(hCB hq).1, hCK (mem_image_of_mem _ hq)⟩
  exact ⟨K, P₁, L, hK, hP₁, hL, hKP, hPC, hCL, fun q hq ↦ hLO hq⟩

/-- **The step.** One sheet box fewer is left after a deformation fixing the boundary. -/
theorem exists_sheetBox_step (hN : IsChartBound x.family N) (hf : IsFrameExtension x W f)
    (hW : criticalSet x N ⊆ W) {S : Set (Coords N × Canon.TopologicalSimplex b.len)}
    (hS : IsCompact S)
    (hSf : ∀ q ∈ criticalSet x N, q ∈ S → ∀ h : inclPoint N q ∈ x.family.total,
      IsCriticalIn CriticalData.IsFramed x ⟨inclPoint N q, h⟩)
    {n : ℕ} (B : Fin (n + 1) → SheetBox x W f) (hB : ∀ i, ∀ p ∈ (B i).params, ∀ j, p j ≠ 0)
    (hcov : criticalSet x N ⊆ interior S ∪ ⋃ i, (B i).core) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y)
      (W' : Set (Coords N × Canon.TopologicalSimplex b.len))
      (f' : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N)
      (S' : Set (Coords N × Canon.TopologicalSimplex b.len)) (B' : Fin n → SheetBox y W' f'),
      G.FixesOver {s | ∃ j, s j = 0} ∧ IsChartBound y.family N ∧ IsFrameExtension y W' f' ∧
      criticalSet y N ⊆ W' ∧ IsCompact S' ∧
      (∀ q ∈ criticalSet y N, q ∈ S' → ∀ h : inclPoint N q ∈ y.family.total,
        IsCriticalIn CriticalData.IsFramed y ⟨inclPoint N q, h⟩) ∧
      (∀ i, ∀ p ∈ (B' i).params, ∀ j, p j ≠ 0) ∧
      criticalSet y N ⊆ interior S' ∪ ⋃ i, (B' i).core := by
  classical
  let B₀ := B 0
  have hr := B₀.radius_pos
  let Rest : Set (Coords N × Canon.TopologicalSimplex b.len) :=
    interior S ∪ ⋃ i : Fin n, (B i.succ).core
  have hRest : IsOpen Rest := isOpen_interior.union (isOpen_iUnion fun i ↦ (B i.succ).isOpen_core)
  -- the part left to the first box
  let C₀ := criticalSet x N \ Rest
  have hC₀ : IsCompact C₀ := (isCompact_criticalSet hN).diff hRest
  have hC₀B : C₀ ⊆ B₀.core := fun q ⟨hq, hq'⟩ ↦ by
    have h := hcov hq
    simp only [Rest, mem_union, mem_iUnion, Fin.exists_fin_succ] at h hq'
    exact h.elim (fun h ↦ absurd (Or.inl h) hq') (Or.resolve_right · fun h ↦ hq' (Or.inr h))
  obtain ⟨K, P₁, L, hK, hP₁, hL, hKP, hPC, hCL, hLO⟩ := B₀.exists_compact_nhd hC₀ hC₀B
  have hPB : P₁ ⊆ B₀.params := (hPC.trans interior_subset).trans B₀.coreParams_subset
  -- the plane coordinates
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * B₀.radius / 3 := ⟨_, rfl⟩
  have hrR : B₀.radius / 2 < R := by linarith
  have hRr : R < B₀.radius := by linarith
  have hsub : closedBall (0 : ℝ × ℝ) R ×ˢ P₁ ⊆ ball 0 B₀.radius ×ˢ B₀.params :=
    prod_mono (closedBall_subset_ball hRr) hPB
  -- the bounds
  obtain ⟨εm, hεm, hmove⟩ := B₀.exists_boxMove hN hf
    (U := W ∩ (Rest ∪ interior L)) (hf.1.inter (hRest.union isOpen_interior))
    (fun q hq ↦ ⟨hW hq, if h : q ∈ Rest then Or.inl h else Or.inr (hCL ⟨hq, h⟩)⟩)
    hRr hP₁ hPB fun s hs ↦ hB 0 s (hPB hs)
  choose η hη hmoved using fun i : Fin n ↦ (B i.succ).exists_moved hf
  obtain ⟨ε, ⟨hεη, hεle⟩, hε⟩ := (((eventually_all.2 fun i ↦ eventually_lt_nhds (hη i)).and
    (eventually_lt_nhds hεm)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  -- the shift on the box
  obtain ⟨α, β, H, c, hα, hαβ, hH, hc, hzero, hbound, hnew⟩ :=
    B₀.exists_planeShift hN hf hS hSf hrR (by linarith : R < 3 * B₀.radius / 4) hK hP₁ hKP hPC hε
  let sw : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → (ℝ × ℝ) × Canon.TopologicalSimplex b.len :=
    fun q ↦ (q.1.swap, q.2)
  have hswR : ∀ q, sw q ∈ closedBall (0 : ℝ × ℝ) R ×ˢ P₁ ↔ q ∈ closedBall (0 : ℝ × ℝ) R ×ˢ P₁ :=
    fun q ↦ by simp [sw, Prod.norm_def, max_comm]
  obtain ⟨hh, hhb⟩ := isSmoothAlongFibres_swap_bound hH fun q ↦ ⟨(hbound q).1, (hbound q).2.1⟩
  have hsw : MapsTo sw (ball 0 B₀.radius ×ˢ B₀.params) (ball 0 B₀.radius ×ˢ B₀.params) :=
    fun q hq ↦ B₀.swap_mem hq
  obtain ⟨y, G, F, W', f', hG, hM, hcrit, hch, hlab, hoff⟩ := hmove _ hh
    (fun q hq ↦ (hzero _ (mt (hswR q).1 hq)).1)
    (fun q ↦ ⟨(hhb q).1.trans hεle.le, (hhb q).2.trans hεle.le⟩)
    (fun q ↦ (α (sw q) * c (sw q), 0))
    (((hα.comp (by fun_prop) hsw).mul (hc.comp_continuousOn (by fun_prop))).prodMk
      continuousOn_const)
    (fun q hq ↦ by simp [(hzero _ (mt (hswR q).1 hq)).2])
  obtain ⟨B₁, hB₁r, hB₁P, -, hB₁, -⟩ := hM.exists_orbitBox B₀.toOrbitBox
  -- the other boxes move along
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
  choose B' hB'r hB'P hB'C hB'chart hB'core using fun i ↦ hmoved i hM
    (fun p hpW hp ↦ ⟨(hsmall p hpW hp).1.trans_lt (hεη i), (hsmall p hpW hp).2.trans_lt (hεη i)⟩)
    hlab₂
  -- the moved framed part
  let e : Coords N × Canon.TopologicalSimplex b.len → Coords N × Canon.TopologicalSimplex b.len :=
    fun q ↦ (F.chartMap q, q.2)
  have heopen : IsOpenMap e := F.isOpenMap_chartMap_prod
  refine ⟨y, G, W', f', e '' (S ∪ L), B', hG, hM.chartBound, hM.extension, fun q' hq' ↦ ?_,
    (hS.union hL).image F.continuous_chartMap_prod, fun q' hq' hqS h ↦ ?_,
    fun i p hp ↦ hB _ p (hB'P i ▸ hp),
    fun q' hq' ↦ ?_⟩
  · obtain ⟨q, ⟨hqW, -⟩, rfl⟩ := hcrit hq'
    exact (hM.mem_open q).2 hqW
  · obtain ⟨q, hqSL, rfl⟩ := hqS
    obtain ⟨q₂, ⟨hqW, -⟩, heq⟩ := hcrit hq'
    obtain rfl : q₂ = q := F.injective_chartMap_prod heq
    have hx : inclPoint N q₂ ∈ x.family.total := (hM.mem_total q₂).1 h
    by_cases hsq : q₂ ∈ B₀.square R P₁
    · obtain ⟨q₁, hq₁, rfl⟩ := hsq
      have hq₀R : sw q₁ ∈ closedBall (0 : ℝ × ℝ) R ×ˢ P₁ := (hswR q₁).2 hq₁
      refine OrbitBox.isCriticalIn_isFramed_moved hM hB₁r hB₁P hB₁ hch (hsub hq₀R)
        (hαβ _ (hsub hq₀R)).1 (hαβ _ (hsub hq₀R)).2 (c := c (sw q₁)) (fun hx hy ↦ ?_)
        (hnew _ ?_) h
      · exact hlab q₁ (hsub hq₁) hx hy
      · rcases hqSL with hS' | hL'
        · exact Or.inl ⟨hq₀R, hS'⟩
        · obtain ⟨⟨-, hball⟩, hpK⟩ := hLO _ hL'
          rw [B₀.coord_chart q₁ (hsub hq₁)] at hball
          refine Or.inr ⟨?_, interior_subset hpK⟩
          simpa [sw, Prod.norm_def, max_comm] using ball_subset_closedBall hball
    · have hS' : q₂ ∈ S := hqSL.resolve_right fun hL' ↦ hsq (by
        obtain ⟨⟨hdom, hball⟩, hpK⟩ := hLO _ hL'
        refine ⟨(B₀.coord q₂, q₂.2), ⟨closedBall_subset_closedBall hrR.le
          (ball_subset_closedBall hball), interior_subset (hKP (interior_subset hpK))⟩, ?_⟩
        exact Prod.ext (B₀.chart_coord q₂ hdom hx).2.2 rfl)
      obtain ⟨h0, hl⟩ := hoff q₂ hsq hx
      have he := chartMap_eq_of_eventuallyEq h0
      simp only [e, he] at hq' ⊢
      exact hM.isCriticalIn_of_eventuallyEq hf hqW h0 hl
        (hSf q₂ ((hM.mem_criticalSet_iff_of_eventuallyEq hf hqW h0 hl).1 hq') hS' hx)
  · obtain ⟨q, ⟨-, (hqS | hqB) | hqL⟩, rfl⟩ := hcrit hq'
    · exact Or.inl ((heopen _ isOpen_interior).subset_interior_iff.2
        (image_mono (interior_subset.trans subset_union_left)) (mem_image_of_mem e hqS))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hqB
      exact Or.inr (mem_iUnion.2 ⟨i, (hB'core i q).2 hi⟩)
    · exact Or.inl ((heopen _ isOpen_interior).subset_interior_iff.2
        (image_mono (interior_subset.trans subset_union_right)) (mem_image_of_mem e hqL))

end CobordismLow.DimensionTwo.Framed
