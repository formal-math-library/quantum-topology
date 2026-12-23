import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.BoxJets
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.BoxMove
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.BoxShift

/-!
# Validity along orbits in a box

When the derivatives of the last time along the second vector do not all vanish on a closed square
of a box, the engine gives a small change of the last time and of the labels in the box after
which the smaller square over the marked parameters is valid along orbits, and a compact set of
valid points stays valid.

## Main results

* `CobordismLow.DimensionTwo.Framed.OrbitBox.exists_boxStep`.
-/

open CategoryTheory Opposite Set Metric Filter Canon Canon.Bordism
open CobordismLow.Generic (Move IsChartBound)
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x y : StructuredFamily (fieldStructure labelType) m k b}
  {W W' : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f f' : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}
  {F : Move 2 N (Canon.TopologicalSimplex b.len)}

/-- The label on the second vector in the coordinates of a box. -/
def OrbitBox.label (B : OrbitBox x W f) (q : (ℝ × ℝ) × Canon.TopologicalSimplex b.len) : ℝ :=
  open Classical in if h : q ∈ ball 0 B.radius ×ˢ B.params then
    (value x ⟨inclPoint N (B.chart q, q.2), B.mem_total q h⟩).2.2
  else 0

/-- The label in the coordinates of a box is continuous. -/
theorem OrbitBox.continuousOn_label (B : OrbitBox x W f) :
    ContinuousOn B.label (ball 0 B.radius ×ˢ B.params) := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  refine Continuous.congr ?_ fun q : ↥(ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) ↦ (dif_pos q.2).symm
  have hc : Continuous fun q : ↥(ball (0 : ℝ × ℝ) B.radius ×ˢ B.params) ↦
      ((B.chart q.1, q.1.2) : Coords N × Canon.TopologicalSimplex b.len) :=
    (B.isSmoothAlongFibres_chart.continuousOn.comp_continuous continuous_subtype_val
      fun q ↦ q.2).prodMk (continuous_snd.comp continuous_subtype_val)
  exact (((x.str : TangentField labelType x.family.total).continuous_value.comp
    (((continuous_inclPoint N).comp hc).subtype_mk fun q ↦ B.mem_total q.1 q.2)).snd.snd)

/-- After a move adding a function of the coordinates to the last time in a box, the time component
of the second vector gains its derivative along the lines. -/
theorem IsMovedExtension.velocity_eq (hM : IsMovedExtension F x W f y W' f') (B : OrbitBox x W f)
    {h : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → ℝ} (hh : IsSmoothAlongFibres h univ)
    (hon : ∀ q ∈ ball 0 B.radius ×ˢ B.params, F.change (B.chart q, q.2) = (0, Pi.single 1 (h q)))
    (B' : OrbitBox y W' f') (hchart : ∀ q, B'.chart q = F.chartMap (B.chart q, q.2))
    {q : (ℝ × ℝ) × Canon.TopologicalSimplex b.len} (hq : q ∈ ball 0 B.radius ×ˢ B.params) :
    B'.velocity q = B.velocity q + fibreDeriv h q (1, 0) := by
  let L : ℝ →L[ℝ] Coords N := (ContinuousLinearMap.inr ℝ (Fin N → ℝ) (Fin 2 → ℝ)).comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 1)
  let p : Coords N × Canon.TopologicalSimplex b.len := (B.chart q, q.2)
  have hd : fibreDeriv F.change p (f p 1) = L (fibreDeriv h q (1, 0)) := by
    have h₁ := (F.isSmoothAlongFibres.hasFDerivAt (q := p) trivial).comp q.1
      (B.isSmoothAlongFibres_chart.hasFDerivAt hq)
    have h₂ : HasFDerivAt (fun e ↦ F.change (B.chart (e, q.2), q.2))
        (L.comp (fibreDeriv h q)) q.1 := by
      refine (L.hasFDerivAt.comp q.1 (hh.hasFDerivAt trivial)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.eventually_mem hq.1] with e he
      exact hon (e, q.2) ⟨he, hq.2⟩
    have e := DFunLike.congr_fun (h₁.unique h₂) (1, 0)
    rw [ContinuousLinearMap.comp_apply, B.fibreDeriv_chart q hq] at e
    exact e
  show (f' (B'.chart q, q.2) 1).2 1 = (f p 1).2 1 + _
  rw [hchart, hM.field_eq p (B.domain_subset (B.mem_domain q hq)),
    show fibreDeriv F.chartMap p = _ from (F.hasFDerivAt_chartMap p).fderiv]
  simp [hd, L]

/-- **Validity in a box.** -/
theorem OrbitBox.exists_boxStep (hN : IsChartBound x.family N) (hf : IsFrameExtension x W f)
    {S : Set (Coords N × Canon.TopologicalSimplex b.len)} (hS : IsCompact S) (hSW : S ⊆ W)
    (hSx : ∀ q ∈ S, inclPoint N q ∈ x.family.total) (hSv : ∀ q ∈ S, IsOrbitValidAt x f q)
    {U : Set (Coords N × Canon.TopologicalSimplex b.len)} (hU : IsOpen U)
    (hcrit : criticalSet x N ⊆ U) (B : OrbitBox x W f) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hR : R < B.radius) {P₁ : Set (Canon.TopologicalSimplex b.len)} (hP₁ : IsCompact P₁)
    (hKP : B.coreParams ⊆ interior P₁) (hP₁B : P₁ ⊆ B.params) (hbd : ∀ s ∈ P₁, ∀ j, s j ≠ 0)
    {d : ℕ} (hord : ∀ q ∈ B.square R P₁,
      ∃ i ≤ d, lieIter (fun p ↦ f p 1) lastTimeCoord (i + 1) q ≠ 0) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y)
      (F : Move 2 N (Canon.TopologicalSimplex b.len))
      (W' : Set (Coords N × Canon.TopologicalSimplex b.len))
      (f' : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N),
      G.FixesOver {s | ∃ j, s j = 0} ∧ IsMovedExtension F x W f y W' f' ∧
      criticalSet y N ⊆ (fun q ↦ (F.chartMap q, q.2)) '' U ∧
      ∀ q ∈ S ∪ B.square r B.coreParams, IsOrbitValidAt y f' (F.chartMap q, q.2) := by
  have hsub : closedBall (0 : ℝ × ℝ) R ×ˢ P₁ ⊆ ball 0 B.radius ×ˢ B.params :=
    prod_mono (closedBall_subset_ball hR) hP₁B
  let ch : (ℝ × ℝ) × Canon.TopologicalSimplex b.len →
      Coords N × Canon.TopologicalSimplex b.len := fun q ↦ (B.chart q, q.2)
  let V := closedBall (0 : ℝ × ℝ) R ×ˢ P₁ ∩ ch ⁻¹' S
  have hV : IsCompact V :=
    ((isCompact_closedBall _ _).prod hP₁).of_isClosed_subset
      (((B.isSmoothAlongFibres_chart.continuousOn.mono hsub).prodMk
        continuousOn_snd).preimage_isClosed_of_isClosed
          ((isClosed_closedBall).prod hP₁.isClosed) hS.isClosed) inter_subset_left
  have hiff : ∀ q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params,
      IsValidPoint B.velocity B.label q ↔ IsOrbitValidAt x f (ch q) := fun q hq ↦
    B.isValidPoint_velocity_iff hf hq (dif_pos hq)
  obtain ⟨ε, hε, hmove⟩ := B.exists_boxMove hN hf hU hcrit hR hP₁ hP₁B hbd
  obtain ⟨h, g', Z, hh, hg', -, hZsub, hZ, hhε, hvalid⟩ :=
    exists_boxShift B.isOpen_params (B.isSmoothAlongFibres_velocity hf) B.continuousOn_label hr hrR
      hR B.isCompact_coreParams hP₁ hKP hP₁B hV inter_subset_left
      (fun q hq ↦ (hiff q (hsub hq.1)).2 (hSv _ hq.2))
      (fun u hu p hp ↦ B.volume_velocity_zeros hf hR hP₁B hord hu hp) hε
  have hZ' : ∀ q ∉ closedBall (0 : ℝ × ℝ) R ×ˢ P₁, q ∉ Z := fun q hq hqZ ↦
    hq (prod_mono ball_subset_closedBall interior_subset (hZsub hqZ))
  obtain ⟨y, G, F, W', f', hG, hM, hcrit', hon, hlab, hoff⟩ :=
    hmove h hh (fun q hq ↦ (hZ q (hZ' q hq)).1) hhε (fun q ↦ (0, g' q - B.label q))
      (continuousOn_const.prodMk (hg'.sub B.continuousOn_label))
      fun q hq ↦ by simp [(hZ q (hZ' q hq)).2]
  refine ⟨y, G, F, W', f', hG, hM, hcrit', fun p hp ↦ ?_⟩
  obtain ⟨B', hrad, hpar, -, hchart, -⟩ := hM.exists_orbitBox B
  -- at the points of the box
  have hbox : ∀ q ∈ V ∪ closedBall 0 r ×ˢ B.coreParams,
      IsOrbitValidAt y f' (F.chartMap (ch q), q.2) := fun q hq ↦ by
    have hq' : q ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params := hq.elim (fun h ↦ hsub h.1) fun h ↦
      ⟨closedBall_subset_ball (hrR.trans hR) h.1, B.coreParams_subset h.2⟩
    have hq₂ : q ∈ ball (0 : ℝ × ℝ) B'.radius ×ˢ B'.params := by rwa [hrad, hpar]
    have hv : ∀ hy, g' q = (value y ⟨inclPoint N (F.chartMap (ch q), q.2), hy⟩).2.2 := fun hy ↦ by
      have e := congrArg Prod.snd (hlab q hq' (B.mem_total q hq') hy)
      rw [e]
      show g' q = _ + (g' q - B.label q)
      rw [OrbitBox.label, dif_pos hq']
      exact (add_sub_cancel _ _).symm
    have hmem : inclPoint N (F.chartMap (ch q), q.2) ∈ y.family.total :=
      (hM.mem_total (ch q)).2 (B.mem_total q hq')
    have hfun : IsValidPoint B'.velocity g' q := by
      refine IsValidAt.congr (hvalid q hq) ?_ rfl
      have hc : Continuous fun u : ℝ ↦ ((u, q.1.2) : ℝ × ℝ) := by fun_prop
      filter_upwards [hc.continuousAt.eventually (isOpen_ball.eventually_mem
        (show ((q.1.1, q.1.2) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) B.radius from hq'.1))] with u hu
      exact hM.velocity_eq B hh hon B' hchart (q := ((u, q.1.2), q.2)) ⟨hu, hq'.2⟩
    have e := (B'.isValidPoint_velocity_iff hM.extension hq₂ (g := g') (by
      have hmem' := B'.mem_total q hq₂
      rw [hv hmem]
      simp only [hchart q]
      rfl)).1 hfun
    rwa [hchart] at e
  by_cases hsq : p ∈ B.square R P₁
  · obtain ⟨q, hq, rfl⟩ := hsq
    refine hbox q (hp.elim (fun h ↦ .inl ⟨hq, h⟩) ?_)
    rintro ⟨q₀, hq₀, e⟩
    have he : q₀ = q := by
      have h₀ : q₀ ∈ ball (0 : ℝ × ℝ) B.radius ×ˢ B.params :=
        ⟨closedBall_subset_ball (hrR.trans hR) hq₀.1, B.coreParams_subset hq₀.2⟩
      refine Prod.ext ?_ (congrArg Prod.snd e :)
      rw [← B.coord_chart q₀ h₀, ← B.coord_chart q (hsub hq)]
      exact congrArg B.coord e
    exact .inr (he ▸ hq₀)
  · have hpS : p ∈ S := hp.resolve_right fun hp' ↦ hsq (image_mono
      (Set.prod_mono (closedBall_subset_closedBall hrR.le) (hKP.trans interior_subset)) hp')
    obtain ⟨h₀, hl⟩ := hoff p hsq (hSx p hpS)
    exact hM.isOrbitValidAt_of_eventuallyEq (hSW hpS) (hSx p hpS) h₀
      (fun hy ↦ congrArg Prod.snd (hl (hSx p hpS) hy)) (hSv p hpS)

end CobordismLow.DimensionTwo.Framed
