/-
Joined chart families along a triangle and a disc at its top vertex.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.DiscChartExists
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.GluedTriangleChart

/-!
# Joined chart families at the top vertex

A triangle and a disc that leaves its top vertex are sections of two chart families that coincide
beyond a time at that vertex: both are prescribed there to be the turn of one chart that flattens
the two tori.

## Main results

* `FloerAnalysis.exists_smallSection_triangle`: a triangle of a piece with small readings is a
  small section.
* `FloerAnalysis.MultiAnalyticData.exists_joinedTop`: the joined chart families.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

/-- A triangle of a piece whose readings in a chart family have norm at most `r` is a section of
the family with values of norm at most `r`. -/
theorem exists_smallSection_triangle {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : X → W} {T₀ T₁ Tα Tβ Tγ : Set X} (he : IsStripTarget (E := Fin d → ℂ) T₀ T₁ e)
    {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₀ : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hΦ : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W₀ ρ R) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) puncturedTriangle)
    {K : ℝ} (hK : 0 < K) (hpc : IsPieceTriangle e x y v K u) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ρ)
    (hread : ∀ q ∈ triangleStrip, (q, stripForm u q) ∈ W₀ ∧ ‖Ψ (q, stripForm u q)‖ ≤ r) :
    ∃ ξ : Punctured.PuncturedSections d isSpaced_zero p,
      IsTriangleSection Φ ρ (Punctured.rep ξ) u ∧ ∀ q, ‖Punctured.rep ξ q‖ ≤ r := by
  obtain ⟨K', hK', hdecay⟩ := hΦ.exists_piece_decay he hK hr
  obtain ⟨ξ, hξ⟩ := Punctured.exists_section_of_decay (hC := isSpaced_zero) (p := p) hp' hK'
    (one_div_pos.2 hK) (hdecay u hu hsm hpc hread)
  rw [puncturedStrip_zero] at hξ
  refine ⟨ξ, ⟨⟨r, hr, fun q hq => (hξ hq).symm ▸ (hread q hq).2⟩,
    fun q hq => by rw [hξ hq]; exact (hΦ.right_inv _ (hread q hq).1).2.symm⟩, fun q => ?_⟩
  by_cases hq : q ∈ triangleStrip
  · exact (hξ hq).symm ▸ (hread q hq).2
  · rw [Punctured.rep_of_notMem ξ (puncturedStrip_zero.symm ▸ hq), norm_zero]
    exact hr0

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}

/-- **Joined chart families.**  A triangle of a piece and a disc that leaves its top vertex are
sections of joined chart families, of at most a quarter of their common radius. -/
theorem exists_joinedTop (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJp : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jp)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve i)) e)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {x y v z : SymmetricProductSpace D.Surface D.d}
    {u w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) puncturedTriangle)
    {K : ℝ} (hK : 0 < K) (hpc : IsPieceTriangle e x y v K u)
    (hw : IsWhitneyDisk (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v z w)
    (hv : v ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve l))
    (hz : z ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve l))
    (hwsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) w)
    (hwends : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) w v z) :
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R, IsJoinedTop (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂
        ρ R ∧
      (∃ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ₁ ρ (Punctured.rep ξ) u ∧ ∀ q, ‖Punctured.rep ξ q‖ ≤ ρ / 4) ∧
      ∀ q ∈ strip, (q, stripForm w q) ∈ W₂ ∧ ‖Ψ₂ (q, stripForm w q)‖ ≤ ρ / 4 := by
  obtain ⟨c, S, hd, hS₁, hS₀⟩ := Δ.exists_triangleData hij hjl hil hJp hu hsm
  obtain ⟨A, hA, hAinj, hA₀, hA₁⟩ := GLUA.exists_rotation D.d
  have hA₁' : MapsTo (A 1) (S 2 0) (realVectors D.d) := by
    rw [hS₁]; intro w hw; rw [hA₁]; exact hw
  have hA₀' : MapsTo (A 0) (S 2 2) (realVectors D.d) := by
    rw [hS₀]; exact fun w hw => hA₀ w hw
  obtain ⟨Ω, κ, Γ, F, O, R, δ, ε, hF, htop⟩ :=
    hd.exists_coordinates_top hA (fun s _ => hAinj s) hA₁' hA₀'
  -- the coordinates along the disc, prescribed at the same vertex by the same chart
  obtain ⟨ez, hez, hze, hz0, hzf⟩ :=
    GLUA.exists_generatorChart (Δ.pairData i l hil).toNearlySymmetricData hJp ⟨z, hz⟩
  have hflat : ∀ a, ∀ q ∈ (![torus (range ∘ D.curve i), torus (range ∘ D.curve j),
      torus (range ∘ D.curve l)] : Fin 3 → _) a,
      ∃ c : OpenPartialHomeomorph (SymmetricProductSpace D.Surface D.d) (Fin D.d → ℂ),
        q ∈ c.source ∧ ContMDiffOn 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ c c.source ∧
        ContMDiffOn 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ c.symm c.target ∧
        ∀ q' ∈ c.source, q' ∈ (![torus (range ∘ D.curve i), torus (range ∘ D.curve j),
          torus (range ∘ D.curve l)] : Fin 3 → _) a ↔ c q' ∈ realVectors D.d := fun a q hq => by
    obtain ⟨c', hc', hqc, hcS⟩ := hd.flattened a q hq
    exact ⟨c', hqc, contMDiffOn_of_mem_maximalAtlas hc',
      contMDiffOn_symm_of_mem_maximalAtlas hc', hcS⟩
  obtain ⟨hwz, hwv⟩ := GLUA.stripForm_limits hw
  have hr : ∀ q ∈ strip, (q.1, -q.2) ∈ strip := fun q hq => ⟨hq.1, mem_univ _⟩
  obtain ⟨F₂, O₂, S₂, hF₂, heq₂⟩ := GLUA.exists_discCoordinates
    (g := fun q => stripForm w (q.1, -q.2))
    ((TR.contMDiffOn_stripForm_of_smooth hwsm).comp
      (contDiff_fst.prodMk contDiff_snd.neg).contMDiff.contMDiffOn hr)
    (fun t => StripDisc.stripForm_mem_of_zero hw (-t))
    (fun t => StripDisc.stripForm_mem_of_one hw (-t))
    (x := z) (y := v)
    (fun U hU => (hwv U hU).imp fun M h q hq hM => h _ (hr q hq) (neg_le_neg hM))
    (fun U hU => (hwz U hU).imp fun M h q hq hM => h _ (hr q hq) (le_neg.1 hM))
    (hflat 2) (hflat 0) ez (c 2)
    (fun _ => ⟨contMDiffOn_of_mem_maximalAtlas hez, contMDiffOn_symm_of_mem_maximalAtlas hez⟩)
    (fun _ => hd.smooth_charts 2) ⟨hze, hz0⟩ ⟨hd.mem_source 2, hd.chart_zero 2⟩
    (Sx₀ := imaginarySubspace D.d) (Sx₁ := CR.realSubspace D.d)
    (fun q hq => ⟨(hzf q hq).2, (hzf q hq).1⟩)
    (fun q hq => ⟨hd.chart_edge 2 2 (by simp [oppositeEdge]) q hq,
      hd.chart_edge 2 0 (by simp [oppositeEdge]) q hq⟩)
    hA (fun s _ => hAinj s) hA₀' hA₁'
  replace hF₂ := hF₂.reflect
  simp only [neg_neg] at hF₂
  -- chart families of one radius, time and band
  obtain ⟨ρ₁, hρ₁, h₁⟩ := hF.exists_chart hd
  obtain ⟨ρ₂, hρ₂, h₂⟩ := hF₂.exists_sectionChart (p := p) hw hwsm hwends hv hz
    (hd.flattened 2) (hd.flattened 0)
  set ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  obtain ⟨R₁, hR₁, h₁⟩ := h₁ ρ ⟨hρ, min_le_left _ _⟩
  obtain ⟨R₂, hR₂, h₂⟩ := h₂ ρ ⟨hρ, min_le_right _ _⟩
  set R' := max R₁ R₂ + 1
  have hRlt : R₁ < R' ∧ R₂ < R' :=
    ⟨(le_max_left _ _).trans_lt (lt_add_one _), (le_max_right _ _).trans_lt (lt_add_one _)⟩
  obtain ⟨δ₀, hδ₀, h₂⟩ := h₂ R' hRlt.2
  set δ' := min δ₀ (δ / 2)
  have hδ' : 0 < δ' := lt_min hδ₀ (half_pos hF.delta_pos)
  obtain ⟨Φ₁, Ψ₁, W₁, P, hΦ₁, -, hband, hΨ₁, hread⟩ := h₁ R' hRlt.1 δ' ⟨hδ', min_le_right _ _⟩
  obtain ⟨Φ₂, Ψ₂, W₂, hΦ₂, hΨ₂, ξ₂, hξ₂, hξ₂le⟩ := h₂ δ' ⟨hδ', min_le_left _ _⟩
  refine ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, _, _, W₁, W₂, ρ, R', ⟨hΦ₁, hΦ₂, ?_⟩,
    exists_smallSection_triangle he hΦ₁ hp' hu hsm hK hpc (by positivity) (by linarith) hread,
    fun q hq => ?_⟩
  · intro s t t' v' ht ht'
    have hR'0 : 0 ≤ R' := hΦ₁.time_nonneg
    have hs : ((s, t) : ℝ × ℝ) ∈ P ↔ s ∈ Ioo (-δ') (1 + δ') :=
      hband (s, t) (show R' < |t| from ht.trans_le (le_abs_self t))
    refine ⟨by simp [hs], fun hm => ?_⟩
    have hsI : s ∈ Ioo (-δ') (1 + δ') := hs.1 hm.1
    obtain ⟨hW₁, hinv₁⟩ := hΦ₁.left_inv _ hm
    obtain ⟨hW₂, hinv₂⟩ := hΦ₂.left_inv ((s, t'), v') ⟨⟨hsI, mem_univ _⟩, hm.2⟩
    obtain ⟨hO₁, hval₁⟩ := hΨ₁ _ hW₁ (ht.le.trans (le_abs_self t))
    obtain ⟨hO₂, hval₂⟩ := hΨ₂ _ hW₂ (show R' ≤ |t'| by linarith [neg_le_abs t'])
    have hend : ((s, t) : ℝ × ℝ) ∈ triangleEnd Ω R δ ε 2 := by
      refine ⟨⟨?_, ?_⟩, show R < t by linarith⟩ <;>
        linarith [hsI.1, hsI.2, min_le_right δ₀ (δ / 2), hF.delta_pos]
    have hsrc := (hF.mem_end 2 _ hend _).1 hO₁
    rw [hF.value_end 2 _ hend _ hsrc, htop _ (show R ≤ t by linarith)] at hval₁
    obtain ⟨hiff, hF₂val⟩ := heq₂ (s, -t') (show S₂ < -t' by linarith) (Φ₂ ((s, t'), v'))
    have hsrc₂ := hiff.1 hO₂
    exact (c 2).injOn hsrc hsrc₂ (hAinj s
      ((hval₁.symm.trans hinv₁).trans
        ((hF₂val hsrc₂).symm.trans (hval₂.symm.trans hinv₂)).symm))
  · obtain ⟨⟨r, hrlt, hle⟩, hval⟩ := hξ₂
    obtain ⟨hW₂, hinv⟩ := hΦ₂.left_inv (q, CR.rep ξ₂ q)
      (hΦ₂.subset_source ⟨hq, mem_ball_zero_iff.2 ((hle q).trans_lt hrlt)⟩)
    rw [hval q hq]
    exact ⟨hW₂, hinv.symm ▸ hξ₂le q⟩

end MultiAnalyticData

end FloerAnalysis
