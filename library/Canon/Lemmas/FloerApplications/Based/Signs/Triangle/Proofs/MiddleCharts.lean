/-
Lemmas only: chart families joined at the middle vertex of a based multi-diagram.
-/
import Canon.Lemmas.FloerApplications.Based.GLUA.DiagramFlattening
import Canon.Lemmas.FloerApplications.Based.TRI.DiagramTriangleCharts
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerChart
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerChartExists
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.CornerCoordinates
import Canon.Lemmas.FloerAnalysis.TRI.JoinedTopCharts

/-!
# Joined chart families at the middle vertex, for based multi-diagrams

The results of `Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.MiddleCharts` that concern the
diagram, for a based multi-diagram: a triangle and a disc that arrives at its middle vertex are
sections of two chart families that agree near that vertex.

## Main results

* `FarFloer.Based.exists_joinedCorner`: the joined chart families.
-/

open Set Metric HeegaardFloer Manifold3 FloerAnalysis FarFloer.Signs
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Based

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJp : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jp)
include hij hjl hil hJp

/-- **Joined chart families at the middle vertex.**  A disc that arrives at the middle vertex of a
triangle of a piece and the triangle are sections of joined chart families, of at most a quarter
of their common radius. -/
theorem exists_joinedCorner {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve i)) e)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {x y' y v : SymmetricProductSpace D.Surface D.d}
    {u w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) puncturedTriangle)
    {K : ℝ} (hK : 0 < K) (hpc : IsPieceTriangle e x y v K u)
    (hw : IsWhitneyDisk (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) y' y w)
    (hy' : y' ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l))
    (hy : y ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l))
    (hwsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) w)
    (hwends : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) w y' y) :
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R, Signs.IsJoinedCorner (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂
        O g ρ R ∧
      (∃ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ₁ ρ (Punctured.rep ξ) u ∧ ∀ q, ‖Punctured.rep ξ q‖ ≤ ρ / 4) ∧
      ∀ q ∈ strip, (q, stripForm w q) ∈ W₂ ∧ ‖Ψ₂ (q, stripForm w q)‖ ≤ ρ / 4 := by
  obtain ⟨c, S, hd, hS₁, hS₀⟩ := Δ.exists_triangleData hij hjl hil hJp hu hsm
  obtain ⟨A, hA, hAinj, hA₀, hA₁⟩ := GLUA.exists_rotation D.d
  have hA₁' : MapsTo (A 1) (S 2 0) (realVectors D.d) := by
    rw [hS₁]; intro w hw; rw [hA₁]; exact hw
  have hA₀' : MapsTo (A 0) (S 2 2) (realVectors D.d) := by
    rw [hS₀]; exact fun w hw => hA₀ w hw
  obtain ⟨Ω, κ, Γ, F, O₀, R, δ, ε, hF, B, U, g, η, hB, hBinj, hB₁, hB₀, hη, hU, hUs, hg, hge,
    hcor⟩ := exists_coordinates_corner hd hA (fun s _ => hAinj s) hA₁' hA₀'
  -- the coordinates along the disc, prescribed at the same vertex by the same family
  obtain ⟨ey, hey, hye, hy0, hyf⟩ :=
    FarFloer.Based.GLUA.exists_generatorChart (Δ.pairData j l hjl).toNearlySymmetricData hJp
      ⟨y', hy'⟩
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
  obtain ⟨hwy, hwy'⟩ := GLUA.stripForm_limits hw
  obtain ⟨F₂, O₂, S₂, hF₂, heq₂⟩ := GLUA.exists_discCoordinates
    (TR.contMDiffOn_stripForm_of_smooth hwsm)
    (StripDisc.stripForm_mem_of_zero hw) (StripDisc.stripForm_mem_of_one hw)
    (x := y') (y := y) hwy hwy' (hflat 2) (hflat 1) ey (c 1)
    (fun _ => ⟨contMDiffOn_of_mem_maximalAtlas hey, contMDiffOn_symm_of_mem_maximalAtlas hey⟩)
    (fun _ => hd.smooth_charts 1) ⟨hye, hy0⟩ ⟨hd.mem_source 1, hd.chart_zero 1⟩
    (Sx₀ := imaginarySubspace D.d) (Sx₁ := CR.realSubspace D.d)
    (fun q hq => ⟨(hyf q hq).2, (hyf q hq).1⟩)
    (fun q hq => ⟨hd.chart_edge 1 2 (by simp [oppositeEdge]) q hq,
      hd.chart_edge 1 1 (by simp [oppositeEdge]) q hq⟩)
    hB (fun s _ => hBinj s) hB₀ hB₁
  -- chart families of one radius and time
  obtain ⟨ρ₁, hρ₁, h₁⟩ := exists_cornerChart hF hd
  obtain ⟨ρ₂, hρ₂, h₂⟩ := hF₂.exists_sectionChart (p := p) hw hwsm hwends hy' hy
    (hd.flattened 2) (hd.flattened 1)
  set ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  obtain ⟨R₁, hR₁, h₁⟩ := h₁ ρ ⟨hρ, min_le_left _ _⟩
  obtain ⟨R₂, hR₂, h₂⟩ := h₂ ρ ⟨hρ, min_le_right _ _⟩
  obtain ⟨R₃, -, hsmall⟩ := exists_corner_small hF.eps_pos
  set R' := max (max R₁ R₂) (max R₃ 1) + 1
  have hRlt : R₁ < R' ∧ R₂ < R' ∧ R₃ < R' ∧ 1 < R' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [R'] <;>
      linarith [le_max_left (max R₁ R₂) (max R₃ 1), le_max_right (max R₁ R₂) (max R₃ 1),
        le_max_left R₁ R₂, le_max_right R₁ R₂, le_max_left R₃ 1, le_max_right R₃ 1]
  obtain ⟨Φ₁, Ψ₁, W₁, P, a, ha, hΦ₁, hP, hΨ₁, hdeep, hread⟩ := h₁ R' hRlt.1
  obtain ⟨δ₀, hδ₀, h₂⟩ := h₂ R' hRlt.2.1
  set δ' := min δ₀ η
  have hδ' : 0 < δ' := lt_min hδ₀ hη
  obtain ⟨Φ₂, Ψ₂, W₂, hΦ₂, hΨ₂, ξ₂, hξ₂, hξ₂le⟩ := h₂ δ' ⟨hδ', min_le_left _ _⟩
  -- the domain of the coordinate at the puncture
  set G : Set (ℝ × ℝ) :=
    Ω ∩ ball 0 ε ∩ ball 0 a ∩ P ∩ {q | ‖ContactIndependence.halfPlanePoint q - 1‖ < 1 / 2}
  have hGo : IsOpen G := (((hF.isOpen_domain.inter isOpen_ball).inter isOpen_ball).inter hP).inter
    (isOpen_lt (by unfold ContactIndependence.halfPlanePoint; fun_prop) continuous_const)
  set O : Set (ℝ × ℝ) := (U ∩ g ⁻¹' (univ ×ˢ Ioi (-R'))) ∪
    (U ∩ g ⁻¹' (Ioo (-δ') (1 + δ') ×ˢ univ) ∩ G)
  have hOo : IsOpen O := (hg.continuousOn.isOpen_inter_preimage hU
    (isOpen_univ.prod isOpen_Ioi)).union ((hg.continuousOn.isOpen_inter_preimage hU
      (isOpen_Ioo.prod isOpen_univ)).inter hGo)
  have hOsub : FloerAnalysis.triangleStrip ⊆ O := fun q hq => by
    rcases lt_or_ge (-R') (g q).2 with hlt | hle
    · exact Or.inl ⟨hUs hq, trivial, hlt⟩
    have hle' : (cornerCoord q).2 ≤ -R' := by rwa [← hge hq]
    have hs : (g q).1 ∈ Icc (0 : ℝ) 1 := by rw [hge hq]; exact cornerCoord_fst_mem hq
    refine Or.inr ⟨⟨hUs hq, ⟨by linarith [hs.1], by linarith [hs.2]⟩, trivial⟩,
      ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact hF.subset_domain hq
    · exact mem_ball_zero_iff.2 (hsmall q hq (hle'.trans_lt (neg_lt_neg hRlt.2.2.1)))
    · exact mem_ball_zero_iff.2 (hdeep q hq hle')
    · exact (hΦ₁.zero_mem hq).1
    · exact norm_halfPlanePoint_sub_one_lt (hle'.trans_lt (neg_lt_neg hRlt.2.2.2))
  have hnear : ∀ q ∈ O, (g q).2 < -R' →
      q ∈ U ∧ (g q).1 ∈ Ioo (-δ') (1 + δ') ∧ q ∈ G := fun q hq hlt => by
    rcases hq with hq | hq
    · exact absurd hq.2.2 hlt.not_gt
    · exact ⟨hq.1.1, hq.1.2.1, hq.2⟩
  refine ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, _, _, W₁, W₂, O, g, ρ, R',
    { fst := hΦ₁
      snd := hΦ₂
      isOpen_extension := hOo
      subset_extension := hOsub
      smooth_extension := hg.mono fun q hq => hq.elim And.left fun h => h.1.1
      eq_coordinate := hge
      near := fun q hq hlt => (hnear q hq hlt).2.2.2
      agree := fun q hq hlt t ht v' => ?_ },
    exists_smallSection_triangle he hΦ₁ hp' hu hsm hK hpc (by positivity) (by linarith) hread,
    fun q hq => ?_⟩
  · obtain ⟨hqU, hband, ⟨⟨⟨hqΩ, hqε⟩, hqa⟩, hqP⟩, -⟩ := hnear q hq hlt
    refine ⟨by simp [hqP, hband], fun hm => ?_⟩
    obtain ⟨hW₁, hinv₁⟩ := hΦ₁.left_inv _ hm
    obtain ⟨hW₂, hinv₂⟩ := hΦ₂.left_inv (((g q).1, t), v') ⟨⟨hband, trivial⟩, hm.2⟩
    obtain ⟨hO₁, hval₁⟩ := hΨ₁ _ hW₁ (mem_ball_zero_iff.1 hqa)
    obtain ⟨hO₂, hval₂⟩ := hΨ₂ _ hW₂ (ht.le.trans (le_abs_self t))
    have hend : q ∈ triangleEnd Ω R δ ε 1 := ⟨hqΩ, hqε⟩
    have hsrc := (hF.mem_end 1 q hend _).1 hO₁
    have hI : (g q).1 ∈ Ioo (-η) (1 + η) :=
      ⟨by linarith [hband.1, min_le_right δ₀ η], by linarith [hband.2, min_le_right δ₀ η]⟩
    rw [hF.value_end 1 q hend _ hsrc, hcor q ⟨hqU, hqε⟩ hI] at hval₁
    obtain ⟨hiff, hF₂val⟩ := heq₂ ((g q).1, t) (show S₂ < t by linarith)
      (Φ₂ (((g q).1, t), v'))
    have hsrc₂ := hiff.1 hO₂
    exact (c 1).injOn hsrc hsrc₂ (hBinj _ ((hval₁.symm.trans hinv₁).trans
      ((hF₂val hsrc₂).symm.trans (hval₂.symm.trans hinv₂)).symm))
  · obtain ⟨⟨r, hrlt, hle⟩, hval⟩ := hξ₂
    obtain ⟨hW₂, hinv⟩ := hΦ₂.left_inv (q, CR.rep ξ₂ q)
      (hΦ₂.subset_source ⟨hq, mem_ball_zero_iff.2 ((hle q).trans_lt hrlt)⟩)
    rw [hval q hq]
    exact ⟨hW₂, hinv.symm ▸ hξ₂le q⟩

end FarFloer.Based

end
