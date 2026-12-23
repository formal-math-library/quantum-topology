/-
Lemmas only: chart families joined at the first vertex, along a disc and a triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomChart
import Canon.Lemmas.FloerAnalysis.TRI.JoinedTopCharts

/-!
# Joined chart families at the first vertex

A disc that arrives at the first vertex of a triangle and the triangle are sections of two chart
families that agree near that vertex, where both are the same rotation of one chart.

## Main results

* `FarFloer.Signs.exists_triangleData_bottom`: the data of coordinates with a chart of the pair at
  the first vertex.
* `FarFloer.Signs.exists_joinedBottom`: the joined chart families.
-/

open Set Metric HeegaardFloer Manifold3 FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Signs

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJp : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jp)
include hij hjl hil hJp

/-- At the first vertex the data of static coordinates may be taken with a chart that makes the
first torus real and the second imaginary. -/
theorem exists_triangleData_bottom {x y v : SymmetricProductSpace D.Surface D.d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) puncturedTriangle) :
    ∃ e S, IsTriangleData ![torus (range ∘ D.curve i), torus (range ∘ D.curve j),
        torus (range ∘ D.curve l)] ![x, y, v] (stripForm u) e S ∧
      S 0 0 = CR.realSubspace D.d ∧ S 0 1 = imaginarySubspace D.d := by
  obtain ⟨mx, -, -⟩ := hu.vertices_mem_inter
  obtain ⟨ex, hex, hxe, hx0, hxf⟩ :=
    GLUA.exists_generatorChart (Δ.pairData i j hij).toNearlySymmetricData hJp ⟨x, mx⟩
  obtain ⟨c, S, h, -, -⟩ := Δ.exists_triangleData hij hjl hil hJp hu hsm
  refine ⟨Function.update c 0 ex, Function.update S 0
    ![CR.realSubspace D.d, imaginarySubspace D.d, CR.realSubspace D.d],
    { h with
      smooth_charts := fun k => ?_
      mem_source := fun k => ?_
      chart_zero := fun k => ?_
      chart_edge := fun k a hne z hz => ?_
      le_finrank := fun k a hne => ?_
      disjoint_corner := by simpa using h.disjoint_corner }, by simp, by simp⟩
  · rcases eq_or_ne k 0 with rfl | hk
    · simp only [Function.update_self]
      exact ⟨contMDiffOn_of_mem_maximalAtlas hex, contMDiffOn_symm_of_mem_maximalAtlas hex⟩
    · simpa [hk] using h.smooth_charts k
  · rcases eq_or_ne k 0 with rfl | hk
    · simpa using hxe
    · simpa [hk] using h.mem_source k
  · rcases eq_or_ne k 0 with rfl | hk
    · simpa using hx0
    · simpa [hk] using h.chart_zero k
  · rcases eq_or_ne k 0 with rfl | hk
    · simp only [Function.update_self] at hz ⊢
      fin_cases a
      exacts [(hxf z hz).1, (hxf z hz).2, absurd rfl hne]
    · rw [Function.update_of_ne hk] at hz ⊢
      rw [Function.update_of_ne hk]
      exact h.chart_edge k a hne z hz
  · rcases eq_or_ne k 0 with rfl | hk
    · fin_cases a
      exacts [finrank_realSubspace.ge, le_finrank_imaginarySubspace D.d, absurd rfl hne]
    · rw [Function.update_of_ne hk]
      exact h.le_finrank k a hne

/-- **Joined chart families at the first vertex.**  A disc that arrives at the first vertex of a
triangle of a piece and the triangle are sections of joined chart families, of at most a quarter
of their common radius. -/
theorem exists_joinedBottom {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve i)) e)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {x x' y v : SymmetricProductSpace D.Surface D.d}
    {u w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x' y v u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) puncturedTriangle)
    {K : ℝ} (hK : 0 < K) (hpc : IsPieceTriangle e x' y v K u)
    (hw : IsWhitneyDisk (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x x' w)
    (hx : x ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j))
    (hx' : x' ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j))
    (hwsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) w)
    (hwends : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) w x x') :
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R, IsJoinedBottom (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x x' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂
        ρ R ∧
      (∃ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ₂ ρ (Punctured.rep ξ) u ∧ ∀ q, ‖Punctured.rep ξ q‖ ≤ ρ / 4) ∧
      ∀ q ∈ strip, (q, stripForm w q) ∈ W₁ ∧ ‖Ψ₁ (q, stripForm w q)‖ ≤ ρ / 4 := by
  obtain ⟨c, S, hd, hS₁, hS₀⟩ := exists_triangleData_bottom Δ hij hjl hil hJp hu hsm
  obtain ⟨A, hA, hAinj, hA₀, hA₁⟩ := GLUA.exists_rotation D.d
  have hA₁' : MapsTo (A 1) (S 0 0) (realVectors D.d) := by
    rw [hS₁]; intro w hw; rw [hA₁]; exact hw
  have hA₀' : MapsTo (A 0) (S 0 1) (realVectors D.d) := by
    rw [hS₀]; exact fun w hw => hA₀ w hw
  obtain ⟨Ω, κ, Γ, F, O, R, δ, ε, hF, hbot⟩ :=
    hd.exists_coordinates_bottom hA (fun s _ => hAinj s) hA₁' hA₀'
  -- the coordinates along the disc, prescribed at the same vertex by the same chart
  obtain ⟨ex, hex, hxe, hx0, hxf⟩ :=
    GLUA.exists_generatorChart (Δ.pairData i j hij).toNearlySymmetricData hJp ⟨x, hx⟩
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
  obtain ⟨hwx', hwx⟩ := GLUA.stripForm_limits hw
  obtain ⟨F₁, O₁, S₁, hF₁, heq₁⟩ := GLUA.exists_discCoordinates
    (TR.contMDiffOn_stripForm_of_smooth hwsm)
    (StripDisc.stripForm_mem_of_zero hw) (StripDisc.stripForm_mem_of_one hw)
    (x := x) (y := x') hwx' hwx (hflat 1) (hflat 0) ex (c 0)
    (fun _ => ⟨contMDiffOn_of_mem_maximalAtlas hex, contMDiffOn_symm_of_mem_maximalAtlas hex⟩)
    (fun _ => hd.smooth_charts 0) ⟨hxe, hx0⟩ ⟨hd.mem_source 0, hd.chart_zero 0⟩
    (Sx₀ := imaginarySubspace D.d) (Sx₁ := CR.realSubspace D.d)
    (fun q hq => ⟨(hxf q hq).2, (hxf q hq).1⟩)
    (fun q hq => ⟨hd.chart_edge 0 1 (by simp [oppositeEdge]) q hq,
      hd.chart_edge 0 0 (by simp [oppositeEdge]) q hq⟩)
    hA (fun s _ => hAinj s) hA₀' hA₁'
  -- chart families of one radius, time and band
  obtain ⟨ρ₁, hρ₁, h₁⟩ := hF₁.exists_sectionChart (p := p) hw hwsm hwends hx hx'
    (hd.flattened 1) (hd.flattened 0)
  obtain ⟨ρ₂, hρ₂, h₂⟩ := hF.exists_chart hd
  set ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  obtain ⟨R₁, hR₁, h₁⟩ := h₁ ρ ⟨hρ, min_le_left _ _⟩
  obtain ⟨R₂, hR₂, h₂⟩ := h₂ ρ ⟨hρ, min_le_right _ _⟩
  set R' := max R₁ R₂ + 1
  have hRlt : R₁ < R' ∧ R₂ < R' :=
    ⟨(le_max_left _ _).trans_lt (lt_add_one _), (le_max_right _ _).trans_lt (lt_add_one _)⟩
  obtain ⟨δ₀, hδ₀, h₁⟩ := h₁ R' hRlt.1
  set δ' := min δ₀ (δ / 2)
  have hδ' : 0 < δ' := lt_min hδ₀ (half_pos hF.delta_pos)
  obtain ⟨Φ₂, Ψ₂, W₂, P, hΦ₂, -, hband, hΨ₂, hread⟩ := h₂ R' hRlt.2 δ' ⟨hδ', min_le_right _ _⟩
  obtain ⟨Φ₁, Ψ₁, W₁, hΦ₁, hΨ₁, ξ₁, hξ₁, hξ₁le⟩ := h₁ δ' ⟨hδ', min_le_left _ _⟩
  refine ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, _, _, W₁, W₂, ρ, R', ⟨hΦ₁, hΦ₂, ?_⟩,
    exists_smallSection_triangle he hΦ₂ hp' hu hsm hK hpc (by positivity) (by linarith) hread,
    fun q hq => ?_⟩
  · intro s t t' v' ht ht'
    have hR'0 : 0 ≤ R' := hΦ₂.time_nonneg
    have hs : ((s, t') : ℝ × ℝ) ∈ P ↔ s ∈ Ioo (-δ') (1 + δ') :=
      hband (s, t') (show R' < |t'| by linarith [neg_le_abs t'])
    refine ⟨by simp [hs], fun hm => ?_⟩
    have hsI : s ∈ Ioo (-δ') (1 + δ') := hm.1.1
    obtain ⟨hW₁, hinv₁⟩ := hΦ₁.left_inv _ hm
    obtain ⟨hW₂, hinv₂⟩ := hΦ₂.left_inv ((s, t'), v') ⟨hs.2 hsI, hm.2⟩
    obtain ⟨hO₁, hval₁⟩ := hΨ₁ _ hW₁ (ht.le.trans (le_abs_self t))
    obtain ⟨hO₂, hval₂⟩ := hΨ₂ _ hW₂ (show R' ≤ |t'| by linarith [neg_le_abs t'])
    have hend : ((s, t') : ℝ × ℝ) ∈ triangleEnd Ω R δ ε 0 := by
      refine ⟨⟨?_, ?_⟩, show t' < -R by linarith⟩ <;>
        linarith [hsI.1, hsI.2, min_le_right δ₀ (δ / 2), hF.delta_pos]
    have hsrc := (hF.mem_end 0 _ hend _).1 hO₂
    rw [hF.value_end 0 _ hend _ hsrc, hbot _ (show t' ≤ -R by linarith)] at hval₂
    obtain ⟨hiff, hF₁val⟩ := heq₁ (s, t) (show S₁ < t by linarith) (Φ₁ ((s, t), v'))
    have hsrc₁ := hiff.1 hO₁
    exact (c 0).injOn hsrc₁ hsrc (hAinj s (((hF₁val hsrc₁).symm.trans
      (hval₁.symm.trans hinv₁)).trans (hinv₂.symm.trans hval₂)))
  · obtain ⟨⟨r, hrlt, hle⟩, hval⟩ := hξ₁
    obtain ⟨hW₁, hinv⟩ := hΦ₁.left_inv (q, CR.rep ξ₁ q)
      (hΦ₁.subset_source ⟨hq, mem_ball_zero_iff.2 ((hle q).trans_lt hrlt)⟩)
    rw [hval q hq]
    exact ⟨hW₁, hinv.symm ▸ hξ₁le q⟩

end FarFloer.Signs

end
