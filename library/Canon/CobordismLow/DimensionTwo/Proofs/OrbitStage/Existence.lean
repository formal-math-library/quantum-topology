import Canon.CobordismLow.DimensionTwo.Proofs.Framed.FlowBox
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.OrbitBox

/-!
# Existence of boxes of orbits

At every point of the members in the domain of an extension of the frame there is a box of orbits
of the second vector, over parameters in a given neighbourhood: the flow box around a local
section of the members, with coordinates extended to the ambient space.

## Main results

* `CobordismLow.DimensionTwo.Framed.exists_orbitBox`: a box around a point.
-/

open CategoryTheory Simplicial Opposite Set Filter Metric Canon.Bordism
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

/-- A map given along a set of parameters by one smooth along fibres, over an open set inside it,
is smooth along fibres there. -/
theorem isSmoothAlongFibres_of_restrict {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] {P₀ : Set P}
    {f : E × P → F} {g : E × P₀ → F} (hfg : ∀ (e : E) (p : P₀), f (e, p) = g (e, p))
    {U : Set (E × P₀)} (hg : IsSmoothAlongFibres g U) {V : Set (E × P)}
    (hV : ∀ q ∈ V, ∃ h : q.2 ∈ P₀, (q.1, (⟨q.2, h⟩ : P₀)) ∈ U) :
    IsSmoothAlongFibres f V := by
  have hslice : ∀ q ∈ V, ∀ h : q.2 ∈ P₀, (fun e => f (e, q.2)) = fun e => g (e, ⟨q.2, h⟩) :=
    fun q _ h => funext fun e => hfg e ⟨q.2, h⟩
  refine ⟨fun q hq => ?_, fun i => continuousOn_iff_continuous_domRestrict.2 ?_⟩
  · obtain ⟨h, hU⟩ := hV q hq
    rw [hslice q hq h]
    exact hg.1 (q.1, ⟨q.2, h⟩) hU
  · let ι : V → E × P₀ := fun q => (q.1.1, ⟨q.1.2, (hV q.1 q.2).1⟩)
    have hι : Continuous ι := by fun_prop
    have hιU : ∀ q, ι q ∈ U := fun q => (hV q.1 q.2).2
    exact ((hg.2 i).comp_continuous hι hιU).congr fun q =>
      congrArg (fun φ => iteratedFDeriv ℝ i φ q.1.1) (hslice q.1 q.2 (hV q.1 q.2).1).symm

/-- A chart of sets over parameters has coordinates on all of the ambient space with a mark: on a
smaller ball they are its coordinates with mark one, and a point of the set with coordinates in
that ball and mark over a half lies in the chart there. -/
theorem exists_markedCoord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Type} [MetricSpace P] [CompactSpace P] {d : ℕ}
    {S : Set (E × P)} {ρ : ℝ} (hρ : 0 < ρ) {ψ : (Fin d → ℝ) × P → E}
    (hψ : IsSmoothAlongFibres ψ (ball 0 ρ ×ˢ univ))
    (hmem : ∀ q ∈ ball 0 ρ ×ˢ univ, (ψ q, q.2) ∈ S)
    (hinj : InjOn (fun q => (ψ q, q.2)) (ball 0 ρ ×ˢ univ))
    (himm : ∀ p, Function.Injective (fibreDeriv ψ (0, p)))
    (hcov : ∀ ε > 0, ∃ V : Set (E × P), IsOpen V ∧ (∀ p, (ψ (0, p), p) ∈ V) ∧
      ∀ y ∈ V, y ∈ S → ∃ z ∈ ball (0 : Fin d → ℝ) ε, ψ (z, y.2) = y.1) :
    ∃ rad, 0 < rad ∧ rad < ρ ∧ ∃ g : E × P → (Fin d → ℝ) × ℝ, IsSmoothAlongFibres g univ ∧
      (∀ q ∈ ball 0 rad ×ˢ univ, g (ψ q, q.2) = (q.1, 1)) ∧
      ∀ y ∈ S, 1 / 2 < (g y).2 → ‖(g y).1‖ < rad →
        ∃ u ∈ ball (0 : Fin d → ℝ) rad, ψ (u, y.2) = y.1 := by
  obtain ⟨R, hR, hRρ, hext⟩ := Generic.exists_chartExtension hρ hψ hmem hinj himm hcov
  let bump : ContDiffBump (0 : Fin d → ℝ) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  obtain ⟨g, hg, -, hgψ, hg0⟩ := hext (fun z : (Fin d → ℝ) × P => (bump z.1 • z.1, bump z.1))
    (IsSmoothAlongFibres.of_contDiff ((bump.contDiff.smul contDiff_id).prodMk bump.contDiff))
    fun z hz => by
      have : bump z.1 = 0 := bump.zero_of_le_dist (by rw [dist_zero_right]; exact hz.le)
      simp [this]
  refine ⟨R / 4, by positivity, by linarith, g, hg, fun q hq => ?_, fun y hyS hy₂ hy₁ => ?_⟩
  · have hq₁ := mem_ball_zero_iff.1 hq.1
    rw [hgψ q ⟨mem_ball_zero_iff.2 (by linarith), trivial⟩]
    have h1 : bump q.1 = 1 := bump.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]
      show ‖q.1‖ ≤ R / 2
      linarith)
    simp [h1]
  · obtain ⟨u, hu, hue⟩ : ∃ u ∈ ball (0 : Fin d → ℝ) ρ, ψ (u, y.2) = y.1 := by
      by_contra! h
      rw [hg0 y hyS h] at hy₂
      norm_num at hy₂
    refine ⟨u, ?_, hue⟩
    have e : g y = (bump u • u, bump u) := by
      rw [show y = (ψ (u, y.2), y.2) from Prod.ext hue.symm rfl, hgψ (u, y.2) ⟨hu, trivial⟩]
    rw [e] at hy₁ hy₂
    simp only at hy₁ hy₂
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg bump.nonneg] at hy₁
    have h1 : bump u = 1 := by
      refine bump.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
      show ‖u‖ ≤ R / 2
      nlinarith [norm_nonneg u]
    rw [h1, one_mul] at hy₁
    exact mem_ball_zero_iff.2 hy₁

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b}
  {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}

/-- The square as pairs of coordinates, the orbits along the last one. -/
def boxCoords : (ℝ × ℝ) ≃L[ℝ] Fin 2 → ℝ :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm

/-- The coordinates of a box exchange the two variables. -/
theorem boxCoords_apply (v : ℝ × ℝ) : boxCoords v = ![v.2, v.1] := rfl

/-- The coordinates of a square have the same norm. -/
theorem norm_boxCoords (v : ℝ × ℝ) : ‖boxCoords v‖ = ‖v‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_)
    (norm_prod_le_iff.2 ⟨?_, ?_⟩)
  · rw [boxCoords_apply]
    fin_cases i
    exacts [norm_snd_le v, norm_fst_le v]
  · simpa [boxCoords_apply] using norm_le_pi_norm (boxCoords v) 1
  · simpa [boxCoords_apply] using norm_le_pi_norm (boxCoords v) 0

/-- In the coordinates of a box the orbits run along the last coordinate of a chart. -/
theorem fderiv_comp_boxCoords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : (Fin 2 → ℝ) → E} {χ : ℝ × ℝ → E} {v : ℝ × ℝ} {L : (Fin 2 → ℝ) →L[ℝ] E}
    (hd : HasFDerivAt ψ L (boxCoords v)) (he : ∀ w, χ w = ψ (boxCoords w)) :
    fderiv ℝ χ v (1, 0) = L (Pi.single 1 1) := by
  have h := (HasFDerivAt.comp (g := ψ) v hd
    (boxCoords : (ℝ × ℝ) →L[ℝ] Fin 2 → ℝ).hasFDerivAt).congr_of_eventuallyEq (f₁ := χ)
      (Eventually.of_forall he)
  rw [h.fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  show boxCoords (1, 0) = _
  rw [boxCoords_apply]
  ext i
  fin_cases i <;> simp

/-- The flow box around a family of points of the members, in square coordinates, with its
coordinates extended over the ambient space with a mark, over parameters in the domain of the
family. -/
theorem exists_squareChart (hN : Generic.IsChartBound x.family N) (hf : IsFrameExtension x W f)
    {P₀ params : Set (Canon.TopologicalSimplex b.len)} (hP₀ : IsClosed P₀) (c : C(P₀, Coords N))
    (hc : ∀ p : P₀, (c p, (p : Canon.TopologicalSimplex b.len)) ∈
      {y | inclPoint N y ∈ x.family.total} ∩ W)
    (hsub : params ⊆ P₀) :
    ∃ (rad : ℝ) (chart : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → Coords N)
      (ext : Coords N × Canon.TopologicalSimplex b.len → (Fin 2 → ℝ) × ℝ), 0 < rad ∧
      IsSmoothAlongFibres chart (ball 0 rad ×ˢ params) ∧
      IsSmoothAlongFibres ext {y | y.2 ∈ params} ∧
      (∀ z ∈ ball (0 : ℝ × ℝ) rad ×ˢ params, ext (chart z, z.2) = (boxCoords z.1, 1) ∧
        (chart z, z.2) ∈ W ∧ inclPoint N (chart z, z.2) ∈ x.family.total ∧
        fibreDeriv chart z (1, 0) = f (chart z, z.2) 1) ∧
      (∀ y, y.2 ∈ params → inclPoint N y ∈ x.family.total → 1 / 2 < (ext y).2 →
        ‖(ext y).1‖ < rad → boxCoords.symm (ext y).1 ∈ ball (0 : ℝ × ℝ) rad ∧
          chart (boxCoords.symm (ext y).1, y.2) = y.1) ∧
      ∀ p : P₀, chart (0, (p : Canon.TopologicalSimplex b.len)) = c p := by
  obtain ⟨ρ, ψ, hρ, hψ, hψ0, hψW, hψS, hψinj, hψimm, hψd, -, hψcov⟩ :=
    exists_flowBox hN hf hP₀ c (fun p => (hc p).2) fun p => (hc p).1
  have : CompactSpace P₀ := isCompact_iff_compactSpace.1 hP₀.isCompact
  -- coordinates on the ambient space, with a mark of the box
  let S : Set (Coords N × P₀) :=
    {y | inclPoint N (y.1, (y.2 : Canon.TopologicalSimplex b.len)) ∈ x.family.total}
  obtain ⟨rad, hrad, hradρ, g, hg, hgψ, hgS⟩ := exists_markedCoord (S := S) hρ hψ hψS hψinj
    (fun p => hψimm (0, p) ⟨mem_ball_self hρ, trivial⟩) hψcov
  classical
  let ext : Coords N × Canon.TopologicalSimplex b.len → (Fin 2 → ℝ) × ℝ := fun y =>
    if h : y.2 ∈ P₀ then g (y.1, ⟨y.2, h⟩) else 0
  let chart : (ℝ × ℝ) × Canon.TopologicalSimplex b.len → Coords N := fun z =>
    if h : z.2 ∈ P₀ then ψ (boxCoords z.1, ⟨z.2, h⟩) else 0
  have hball : ∀ {v : ℝ × ℝ}, v ∈ ball (0 : ℝ × ℝ) rad → boxCoords v ∈ ball (0 : Fin 2 → ℝ) rad :=
    fun {v} hv => by rwa [mem_ball_zero_iff, norm_boxCoords, ← mem_ball_zero_iff]
  have hball' := fun {v : ℝ × ℝ} hv => ball_subset_ball hradρ.le (hball (v := v) hv)
  refine ⟨rad, chart, ext, hrad, ?_,
    isSmoothAlongFibres_of_restrict (fun e p => dif_pos p.2) hg fun y hy => ⟨hsub hy, trivial⟩,
    fun z hz => ?_, ?_, fun p => ?_⟩
  · exact isSmoothAlongFibres_of_restrict (fun e p => dif_pos p.2)
      (hψ.comp_right (isOpen_ball.prod isOpen_univ) (boxCoords : (ℝ × ℝ) →L[ℝ] Fin 2 → ℝ))
      fun z hz => ⟨hsub hz.2, hball' hz.1, trivial⟩
  · obtain ⟨v, s⟩ := z
    have hs : s ∈ P₀ := hsub hz.2
    have hz₁ : (boxCoords v, (⟨s, hs⟩ : P₀)) ∈ ball (0 : Fin 2 → ℝ) ρ ×ˢ univ :=
      ⟨hball' hz.1, trivial⟩
    refine ⟨?_, ?_, ?_, (fderiv_comp_boxCoords (χ := fun w => chart (w, s))
      (hψ.hasFDerivAt (q := (boxCoords v, (⟨s, hs⟩ : P₀))) hz₁) fun w => dif_pos hs).trans ?_⟩
    all_goals simp only [chart, ext, dif_pos hs]
    exacts [hgψ (boxCoords v, ⟨s, hs⟩) ⟨hball hz.1, trivial⟩, hψW _ hz₁, hψS _ hz₁, hψd _ hz₁]
  · rintro ⟨e, s⟩ hs htot hmark hnorm
    have hs₀ : s ∈ P₀ := hsub hs
    simp only [ext, dif_pos hs₀] at hmark hnorm ⊢
    obtain ⟨u, hu, hue⟩ := hgS (e, ⟨s, hs₀⟩) htot hmark hnorm
    simp only at hue
    rw [← hue, hgψ (u, ⟨s, hs₀⟩) ⟨hu, trivial⟩]
    refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
    · rw [← norm_boxCoords, ContinuousLinearEquiv.apply_symm_apply]
      exact mem_ball_zero_iff.1 hu
    · simp only [chart, dif_pos hs₀, ContinuousLinearEquiv.apply_symm_apply]
  · simp only [chart, dif_pos p.2, map_zero, Subtype.coe_eta, hψ0]

/-- **Boxes of orbits exist** around each point of the members in the domain of an extension of
the frame, over parameters in a given neighbourhood. -/
theorem exists_orbitBox (hN : Generic.IsChartBound x.family N) (hf : IsFrameExtension x W f)
    {q : Coords N × Canon.TopologicalSimplex b.len} (hq : inclPoint N q ∈ x.family.total)
    (hqW : q ∈ W) {U : Set (Canon.TopologicalSimplex b.len)} (hU : IsOpen U) (hqU : q.2 ∈ U) :
    ∃ B : OrbitBox x W f, B.params ⊆ U ∧ q ∈ B.core := by
  obtain ⟨P₀, c, hP₀, hP₀q, hcq, hcS⟩ :=
    exists_pointFamily hN.total (q := q) hq hf.1 hqW
  have hparams : IsOpen (interior P₀ ∩ U) := isOpen_interior.inter hU
  have hq' : q.2 ∈ interior P₀ ∩ U := ⟨mem_interior_iff_mem_nhds.2 hP₀q, hqU⟩
  obtain ⟨core, hcore, hcoresub, hcorec⟩ := local_compact_nhds (hparams.mem_nhds hq')
  obtain ⟨rad, chart, ext, hrad, hchart, hext, hbox, hback, hzero⟩ :=
    exists_squareChart hN hf (params := interior P₀ ∩ U) hP₀ c hcS
      fun s hs => interior_subset hs.1
  let D : Set (Coords N × Canon.TopologicalSimplex b.len) :=
    ({y | y.2 ∈ interior P₀ ∩ U} ∩ ext ⁻¹' {w | 1 / 2 < w.2 ∧ ‖w.1‖ < rad}) ∩ W
  have hD : IsOpen D := (hext.continuousOn.isOpen_inter_preimage (hparams.preimage continuous_snd)
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_fst.norm continuous_const))).inter hf.1
  have hmem : ∀ z ∈ ball (0 : ℝ × ℝ) rad ×ˢ (interior P₀ ∩ U),
      (chart z, z.2) ∈ D ∧ boxCoords.symm (ext (chart z, z.2)).1 = z.1 := fun z hz => by
    refine ⟨⟨⟨hz.2, ?_⟩, (hbox z hz).2.1⟩, ?_⟩
    · simp only [mem_preimage, mem_ofPred_eq, (hbox z hz).1, norm_boxCoords]
      exact ⟨by norm_num, mem_ball_zero_iff.1 hz.1⟩
    · rw [(hbox z hz).1, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨{
    radius := rad
    radius_pos := hrad
    params := interior P₀ ∩ U
    isOpen_params := hparams
    coreParams := core
    isCompact_coreParams := hcorec
    coreParams_subset := hcoresub
    chart := chart
    domain := D
    isOpen_domain := hD
    coord := fun y => boxCoords.symm (ext y).1
    isSmoothAlongFibres_chart := hchart
    isSmoothAlongFibres_coord := ((hext.comp_left
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)).comp_left
        (boxCoords.symm : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ)).mono fun y hy => hy.1.1
    mem_domain := fun z hz => (hmem z hz).1
    mem_total := fun z hz => (hbox z hz).2.2.1
    coord_chart := fun z hz => (hmem z hz).2
    chart_coord := fun y hy htot =>
      ⟨(hback y hy.1.1 htot hy.1.2.1 hy.1.2.2).1, hy.1.1,
        (hback y hy.1.1 htot hy.1.2.1 hy.1.2.2).2⟩
    domain_subset := fun y hy => hy.2
    fibreDeriv_chart := fun z hz => (hbox z hz).2.2.2 }, inter_subset_right, ?_⟩
  have h0 : ((0 : ℝ × ℝ), q.2) ∈ ball (0 : ℝ × ℝ) rad ×ˢ (interior P₀ ∩ U) :=
    ⟨mem_ball_self hrad, hq'⟩
  have hqe : (chart ((0 : ℝ × ℝ), q.2), q.2) = q :=
    Prod.ext ((hzero ⟨q.2, mem_of_mem_nhds hP₀q⟩).trans (hcq _)) rfl
  refine ⟨⟨hqe ▸ (hmem _ h0).1, ?_⟩, mem_interior_iff_mem_nhds.2 hcore⟩
  show boxCoords.symm (ext q).1 ∈ ball 0 (rad / 2)
  rw [← (congrArg (fun y => boxCoords.symm (ext y).1) hqe : _ = boxCoords.symm (ext q).1),
    (hmem _ h0).2]
  exact mem_ball_self (by linarith)

end CobordismLow.DimensionTwo.Framed
