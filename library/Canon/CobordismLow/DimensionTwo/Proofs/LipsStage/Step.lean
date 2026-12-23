import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalCoords
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalSet
import Canon.CobordismLow.DimensionTwo.Proofs.LipsStage.BoxReading
import Canon.CobordismLow.DimensionTwo.Proofs.LipsStage.Covered
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.BoxStep
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.Unchanged

/-!
# One box at the lips

In a family valid along orbits a small change of the last time in one box, zero over the boundary
of the simplex, makes all births positive in the core of the box, keeps them positive where they
were and keeps validity along orbits; so one box less is needed to cover the critical points.

## Main results

* `CobordismLow.DimensionTwo.Framed.exists_lipsBoxStep`: one box less.
-/

open CategoryTheory Opposite Set Metric Filter Canon.Bordism
open CobordismLow.Generic (Move IsChartBound)
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b}
  {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}

/-- The mixed derivatives of order at most one bound a function and its derivative. -/
theorem norm_fibreDeriv_le_of_mixedPartial {P : Type} {h : (ℝ × ℝ) × P → ℝ} {ε : ℝ}
    (hsmall : ∀ (q : (ℝ × ℝ) × P) i j, i ≤ 1 → j ≤ 3 →
      |mixedPartial i j (fun e ↦ h (e, q.2)) q.1| ≤ ε / 2) (q : (ℝ × ℝ) × P) :
    |h q| ≤ ε ∧ ‖fibreDeriv h q‖ ≤ ε := by
  refine ⟨?_, (norm_le_planeVector _).trans ?_⟩
  · have h₀ : |h q| ≤ ε / 2 := hsmall q 0 0 zero_le_one (by omega)
    linarith [abs_nonneg (h q)]
  · rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h₁ : |fibreDeriv h q (planeVector true)| ≤ ε / 2 := hsmall q 0 1 zero_le_one (by omega)
    have h₂ : |fibreDeriv h q (planeVector false)| ≤ ε / 2 := hsmall q 1 0 le_rfl (by omega)
    linarith

/-- Away from finitely many open sets which, with the points of positive birth, cover the critical
points of an orbit-valid family, positive births fill a compact set. -/
theorem exists_isCompact_hasPositiveBirthAt {ι : Type*} (hN : IsChartBound x.family N)
    {C : ι → Set (Coords N × Canon.TopologicalSimplex b.len)} (hC : ∀ i, IsOpen (C i))
    (hcov : ∀ q ∈ criticalSet x N, HasPositiveBirthAt x q ∨ ∃ i, q ∈ C i) :
    ∃ S : Set (Coords N × Canon.TopologicalSimplex b.len), IsCompact S ∧
      (∀ q ∈ S, HasPositiveBirthAt x q) ∧ criticalSet x N ⊆ interior S ∪ ⋃ i, C i := by
  classical
  have hK : criticalSet x N \ ⋃ i, C i ⊆ interior {q | HasPositiveBirthAt x q} := fun q hq ↦
    mem_interior_iff_mem_nhds.2 (eventually_forall_isCriticalIn isOpenCondition_hasPositiveBirth
      hq.1.1 (((hcov q hq.1).resolve_right fun ⟨i, hi⟩ ↦ hq.2 (mem_iUnion.2 ⟨i, hi⟩)) hq.1.1))
  obtain ⟨S, hS, hKS, hSG⟩ :=
    exists_compact_between ((isCompact_criticalSet hN).diff (isOpen_iUnion hC)) isOpen_interior hK
  refine ⟨S, hS, fun q hq ↦ interior_subset (s := {q | HasPositiveBirthAt x q}) (hSG hq),
    fun q hq ↦ ?_⟩
  by_cases h : q ∈ ⋃ i, C i
  exacts [.inr h, .inl (hKS ⟨hq, h⟩)]

/-- The points of a square of a box are read by the plane chart at the swapped coordinates. -/
theorem OrbitBox.exists_planeChart_of_mem_square (B : OrbitBox x W f) {R : ℝ}
    {P₁ : Set (Canon.TopologicalSimplex b.len)} {q : Coords N × Canon.TopologicalSimplex b.len}
    (hq : q ∈ B.square R P₁) :
    ∃ z ∈ closedBall (0 : ℝ × ℝ) R ×ˢ P₁, q = (B.planeChart z, z.2) := by
  obtain ⟨w, hw, rfl⟩ := hq
  exact ⟨(w.1.swap, w.2), ⟨by simpa [Prod.norm_def, max_comm] using hw.1, hw.2⟩,
    by simp [OrbitBox.planeChart]⟩

/-- In a box of an orbit-valid family there is an arbitrarily small function, supported in a
smaller square over a compact set of parameters, which added to the time makes the births in the
core positive and keeps those in a compact set positive. -/
theorem OrbitBox.exists_lipsBoxFunction (B : OrbitBox x W f) (hfe : IsFrameExtension x W f)
    (hN : IsChartBound x.family N) (hbd : ∀ s ∈ B.params, ∀ i, s i ≠ 0)
    (hvalid : ∀ q ∈ criticalSet x N, ∀ h : inclPoint N q ∈ x.family.total,
      IsGoodJet 0 (orbitSecond f q) (orbitThird f q) (value x ⟨inclPoint N q, h⟩).2.2)
    {P₁ : Set (Canon.TopologicalSimplex b.len)} (hP₁ : IsCompact P₁)
    (hKP : B.coreParams ⊆ interior P₁) (hP₁B : P₁ ⊆ B.params)
    {S : Set (Coords N × Canon.TopologicalSimplex b.len)} (hS : IsCompact S)
    (hSG : ∀ q ∈ S, HasPositiveBirthAt x q) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → ℝ,
      IsSmoothAlongFibres
        (fun q : (ℝ × ℝ) × Canon.TopologicalSimplex b.len ↦ h (q.1.swap, q.2)) univ ∧
      (∀ q ∉ closedBall (0 : ℝ × ℝ) (3 * B.radius / 4) ×ˢ P₁, h (q.1.swap, q.2) = 0) ∧
      (∀ q : (ℝ × ℝ) × Canon.TopologicalSimplex b.len, |h (q.1.swap, q.2)| ≤ ε ∧ ‖fibreDeriv
        (fun q : (ℝ × ℝ) × Canon.TopologicalSimplex b.len ↦ h (q.1.swap, q.2)) q‖ ≤ ε) ∧
      (∀ q ∈ closedBall (0 : ℝ × ℝ) (3 * B.radius / 4) ×ˢ P₁,
        fderiv ℝ (fun e ↦ B.time (e, q.2) + h (e, q.2)) q.1 = 0 →
          IsGoodJet 0 (mixedPartial 0 2 (fun e ↦ B.time (e, q.2) + h (e, q.2)) q.1)
            (mixedPartial 0 3 (fun e ↦ B.time (e, q.2) + h (e, q.2)) q.1)
            (B.label (q.1.swap, q.2))) ∧
      ∀ q ∈ closedBall (0 : ℝ × ℝ) (3 * B.radius / 4) ×ˢ P₁,
        (B.planeChart q, q.2) ∈ S ∨
          q ∈ closedBall (0 : ℝ × ℝ) (B.radius / 2) ×ˢ B.coreParams →
        IsLipsValid (fun e ↦ B.time (e, q.2) + h (e, q.2)) q.1 := by
  have hρ := B.radius_pos
  have hRρ : 3 * B.radius / 4 < B.radius := by linarith
  have hsub : closedBall (0 : ℝ × ℝ) (3 * B.radius / 4) ×ˢ P₁ ⊆ ball 0 B.radius ×ˢ B.params :=
    prod_mono (closedBall_subset_ball hRρ) hP₁B
  have hc : ContinuousOn (fun q ↦ (B.planeChart q, q.2))
      (closedBall (0 : ℝ × ℝ) (3 * B.radius / 4) ×ˢ P₁) :=
    (B.isSmoothAlongFibres_planeChart.continuousOn.prodMk continuousOn_snd).mono hsub
  have hV : IsCompact ((closedBall (0 : ℝ × ℝ) (3 * B.radius / 4) ×ˢ P₁) ∩
      (fun q ↦ (B.planeChart q, q.2)) ⁻¹' S) :=
    ((isCompact_closedBall _ _).prod hP₁).of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed (isClosed_closedBall.prod hP₁.isClosed) hS.isClosed)
      inter_subset_left
  obtain ⟨h, Z, hh, -, hZ, hh0, hhsmall, hgood, hlips⟩ :=
    exists_lipsBoxShift (U := B.params) B.isOpen_params hbd
    B.isSmoothAlongFibres_time (g := fun q ↦ B.label (q.1.swap, q.2))
    (B.continuousOn_label.comp ((continuous_swap.comp continuous_fst).prodMk
      continuous_snd).continuousOn fun q hq ↦ B.swap_mem hq)
    (r := B.radius / 2) (by linarith) hRρ B.isCompact_coreParams hP₁ hKP hP₁B hV
    inter_subset_left (fun q hq ↦
      (B.isLipsValid_time_iff hfe hN (hsub hq.1) (B.planeChart_mem_total (hsub hq.1))).2
        (hSG _ hq.2 _))
    (fun q hq ↦ (B.isOrbitGood_time_iff hfe hN (hsub hq) _).2 fun hqc ↦ by
      have := hvalid _ hqc hqc.1
      rwa [OrbitBox.label, dif_pos (B.swap_mem (hsub hq))]) (half_pos hε)
  obtain ⟨hh's, hh'⟩ := isSmoothAlongFibres_swap_bound hh
    (norm_fibreDeriv_le_of_mixedPartial hhsmall)
  refine ⟨h, hh's, fun q hq ↦ hh0 _ fun hqZ ↦ hq ⟨?_, interior_subset (hZ hqZ).2⟩, hh', hgood,
    fun q hq hqV ↦ hlips q (hqV.imp (fun h ↦ ⟨hq, h⟩) id)⟩
  simpa [Prod.norm_def, max_comm] using ball_subset_closedBall (hZ hqZ).1

/-- **One box less.** A family covered by `j + 1` boxes deforms, fixing the boundary of the
simplex, to one covered by `j`. -/
theorem exists_lipsBoxStep {j : ℕ} (hx : IsLipsCovered x N (j + 1)) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y),
      G.FixesOver {s | ∃ i, s i = 0} ∧ IsLipsCovered y N j := by
  classical
  obtain ⟨hN, W, f, hf, B, hB, hcov⟩ := hx
  obtain ⟨hfe, hW, hvalid⟩ := hf
  -- the points which need no box, and a compact set around them
  obtain ⟨S, hS, hSG, hcritS⟩ :=
    exists_isCompact_hasPositiveBirthAt hN (fun i ↦ (B i).isOpen_core) hcov
  let U := (interior S ∪ ⋃ i, (B i).core) ∩ W
  have hcrit : criticalSet x N ⊆ U := fun q hq ↦ ⟨hcritS hq, hW hq⟩
  -- the box
  set B₀ := B (Fin.last j)
  have hρ := B₀.radius_pos
  obtain ⟨P₁, hP₁, hKP, hP₁B⟩ :=
    exists_compact_between B₀.isCompact_coreParams B₀.isOpen_params B₀.coreParams_subset
  obtain ⟨ε, hε, hmove⟩ := B₀.exists_boxMove hN hfe
    ((isOpen_interior.union (isOpen_iUnion fun i ↦ (B i).isOpen_core)).inter hfe.1) hcrit
    (R := 3 * B₀.radius / 4) (by linarith) hP₁ hP₁B fun s hs ↦ hB _ s (hP₁B hs)
  set R := 3 * B₀.radius / 4 with hR
  have hRρ : R < B₀.radius := by linarith
  have hsub : closedBall (0 : ℝ × ℝ) R ×ˢ P₁ ⊆ ball 0 B₀.radius ×ˢ B₀.params :=
    prod_mono (closedBall_subset_ball hRρ) hP₁B
  obtain ⟨h, hh's, hh'0, hh', hgood, hlips⟩ := B₀.exists_lipsBoxFunction hfe hN (hB _)
    (fun q hq ↦ hvalid q hq trivial) hP₁ hKP hP₁B hS hSG hε
  obtain ⟨y, G, F, W', f', hG, hM, hcrit', hbox, hlab, hoff⟩ :=
    hmove (fun q ↦ h (q.1.swap, q.2)) hh's hh'0 hh' (fun _ ↦ 0) continuousOn_const fun _ _ ↦ rfl
  choose B' hB'ρ hB'P hB'K hB'c hB'core using fun i ↦ hM.exists_orbitBox (B i)
  set B₁ := B' (Fin.last j)
  -- in the box the time has gained the function
  have hdom : ∀ q, q ∈ ball (0 : ℝ × ℝ) B₀.radius ×ˢ B₀.params →
      q ∈ ball (0 : ℝ × ℝ) B₁.radius ×ˢ B₁.params := fun q hq ↦ by rwa [hB'ρ, hB'P]
  have hchart : ∀ q, B₁.planeChart q = F.chartMap (B₀.planeChart q, q.2) := fun q ↦ hB'c _ _
  have htime : ∀ q ∈ ball (0 : ℝ × ℝ) B₀.radius ×ˢ B₀.params,
      B₁.time q = B₀.time q + h q := fun q hq ↦ by
    show (B₁.planeChart q).2 1 = _
    rw [hchart]
    show (B₀.planeChart q + F.change (B₀.chart (q.1.swap, q.2), q.2)).2 1 = _
    rw [hbox _ (B₀.swap_mem hq)]
    simp [OrbitBox.time]
  have hev : ∀ q ∈ ball (0 : ℝ × ℝ) B₀.radius ×ˢ B₀.params,
      (fun e ↦ B₀.time (e, q.2) + h (e, q.2)) =ᶠ[𝓝 q.1] fun e ↦ B₁.time (e, q.2) :=
    fun q hq ↦ by
    filter_upwards [isOpen_ball.mem_nhds hq.1] with e he using (htime (e, q.2) ⟨he, hq.2⟩).symm
  -- the critical points of the moved family
  have key : ∀ q' ∈ criticalSet y N, q' ∈ W' ∧
      (∀ hy : inclPoint N q' ∈ y.family.total,
        IsGoodJet 0 (orbitSecond f' q') (orbitThird f' q') (value y ⟨_, hy⟩).2.2) ∧
      (HasPositiveBirthAt y q' ∨ ∃ i : Fin j, q' ∈ (B' i.castSucc).core) := by
    intro q' hq'
    obtain ⟨q, ⟨hqU, hqW⟩, rfl⟩ := hcrit' hq'
    have hqx : inclPoint N q ∈ x.family.total := (hM.mem_total q).1 hq'.1
    refine ⟨(hM.mem_open q).2 hqW, ?_⟩
    by_cases hsq : q ∈ B₀.square R P₁
    · obtain ⟨z, hz, rfl⟩ := B₀.exists_planeChart_of_mem_square hsq
      have hz₀ := hsub hz
      have hz₁ := hdom z hz₀
      simp only at hq' ⊢
      rw [← hchart z] at hq' ⊢
      have hd := (hev z hz₀).fderiv_eq (𝕜 := ℝ)
      have h0 := (B₁.mem_criticalSet_iff hM.chartBound hM.extension hz₁).1 hq'
      refine ⟨fun hy ↦ ?_, ?_⟩
      · obtain ⟨-, e₂, e₃⟩ := B₁.mixedPartial_time hM.extension hz₁ (hev z hz₀)
        have hg := hgood z hz (hd.trans h0)
        rw [e₂, e₃, OrbitBox.label, dif_pos (B₀.swap_mem hz₀)] at hg
        have hl := hlab (z.1.swap, z.2) (B₀.swap_mem hz₀) hqx
          (by rw [← hB'c]; exact hy)
        rw [add_zero] at hl
        have he : (value y ⟨_, hy⟩).2.2 = (value x ⟨_, hqx⟩).2.2 := Eq.trans
          (congrArg (fun p ↦ (value y p).2.2)
            (Subtype.ext (congrArg (fun e ↦ inclPoint N (e, z.2)) (hchart z))))
          (congrArg Prod.snd hl)
        exact he ▸ hg
      · by_cases hzV : (B₀.planeChart z, z.2) ∈ S ∨
            z ∈ closedBall (0 : ℝ × ℝ) (B₀.radius / 2) ×ˢ B₀.coreParams
        · exact .inl fun hy ↦ (B₁.isLipsValid_time_iff hM.extension hM.chartBound hz₁ hy).1
            ((hlips z hz hzV).congr (hev z hz₀).symm)
        · rcases hqU with hS' | hcore
          · exact absurd (.inl (interior_subset (s := S) hS')) hzV
          · obtain ⟨i, hi⟩ := mem_iUnion.1 hcore
            rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
            · refine .inr ⟨i, ?_⟩
              rw [hchart z]
              exact (hB'core _ _).2 hi
            · refine absurd (.inr ⟨?_, interior_subset hi.2⟩) hzV
              have h₁ : B₀.coord (B₀.planeChart z, z.2) ∈ ball (0 : ℝ × ℝ) (B₀.radius / 2) :=
                hi.1.2
              rw [show B₀.coord (B₀.planeChart z, z.2) = z.1.swap from
                B₀.coord_chart _ (B₀.swap_mem hz₀)] at h₁
              simpa [Prod.norm_def, max_comm] using (ball_subset_closedBall h₁)
    · obtain ⟨h0, hlab'⟩ := hoff q hsq hqx
      have he := chartMap_eq_of_eventuallyEq h0
      simp only at hq' ⊢
      rw [he] at hq' ⊢
      have hqc := (hM.mem_criticalSet_iff_of_eventuallyEq hfe hqW h0 hlab').1 hq'
      refine ⟨fun hy ↦ ?_, ?_⟩
      · have hv := hM.isOrbitValidAt_of_eventuallyEq hqW hqx h0
          (fun hy' ↦ congrArg Prod.snd (hlab' hqx hy'))
          ((hfe.isOrbitValidAt_iff hqc hqW).2 (hvalid q hqc trivial))
        rw [he] at hv
        exact (hM.extension.isOrbitValidAt_iff hq' (he ▸ (hM.mem_open q).2 hqW)).1 hv hy
      · rcases hqU with hS' | hcore
        · exact .inl fun hy ↦ hM.isCriticalIn_of_eventuallyEq hfe hqW h0 hlab'
            (hSG q (interior_subset hS') hqx)
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hcore
          rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
          · exact .inr ⟨i, he ▸ (hB'core _ _).2 hi⟩
          · obtain ⟨-, -, h₃⟩ := B₀.chart_coord q hi.1.1 hqx
            refine absurd ⟨(B₀.coord q, q.2), ⟨?_, interior_subset (hKP (interior_subset hi.2))⟩,
              Prod.ext h₃ rfl⟩ hsq
            exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hi.1.2)
  exact ⟨y, G, hG, hM.chartBound, W', f',
    ⟨hM.extension, fun q hq ↦ (key q hq).1, fun q hq _ ↦ (key q hq).2.1⟩,
    fun i ↦ B' i.castSucc, fun i p hp ↦ hB i.castSucc p (hB'P i.castSucc ▸ hp),
    fun q hq ↦ (key q hq).2.2⟩

end CobordismLow.DimensionTwo.Framed
