/-
Lemmas only: joined chart families along a disc and a triangle at its first vertex.
-/
import Canon.Lemmas.FloerApplications.Based.GLUA.DiscChartExists
import Canon.Lemmas.FloerApplications.Based.TRI.DiagramTriangleCharts
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.BottomChart
import Canon.Lemmas.FloerAnalysis.TRI.JoinedPairCharts

/-!
# Joined chart families at the first vertex, for based diagrams

A disc that arrives at the first vertex of a triangle and the triangle are sections of two chart
families that coincide beyond a time at that vertex: both are prescribed there to be the turn of
one chart that flattens the two tori.

## Main results

* `FarFloer.Based.MultiAnalyticData.exists_joinedBottom`: the joined chart families.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}

/-- **Joined chart families.**  A disc that arrives at the first vertex of a triangle of a piece
and the triangle are sections of joined chart families, of at most a quarter of their common
radius. -/
theorem exists_joinedBottom (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJp : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jp)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve i)) e)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
    {x x' : D.Generator i j} {y v : SymmetricProductSpace D.Surface D.d}
    {u w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x'.1 y v u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) puncturedTriangle)
    {K : ℝ} (hK : 0 < K) (hpc : IsPieceTriangle e x'.1 y v K u)
    (hw : IsWhitneyDisk (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 x'.1 w)
    (hwsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) w)
    (hwends : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) w x.1 x'.1) :
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R, Signs.IsJoinedBottom (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 x'.1 y v
        Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R ∧
      (∃ ξ : TR.StripSections D.d p, TR.IsSectionOf Φ₁ ρ ξ w ∧ ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4) ∧
      ∃ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ₂ ρ (Punctured.rep ξ) u ∧ ∀ q, ‖Punctured.rep ξ q‖ ≤ ρ / 4 := by
  obtain ⟨c, S, hd₀, -, -⟩ := Δ.exists_triangleData hij hjl hil hJp hu hsm
  obtain ⟨A, hA, hAinj, hA₀, hA₁⟩ := GLUA.exists_rotation D.d
  -- one chart at the common vertex
  obtain ⟨ex, hex, hxe, hx0, hxf⟩ :=
    GLUA.exists_generatorChart (Δ.pairData i j hij).toNearlySymmetricData hJp x'
  have hd := hd₀.replace_bottom (c := ex)
    ⟨contMDiffOn_of_mem_maximalAtlas hex, contMDiffOn_symm_of_mem_maximalAtlas hex⟩ hxe hx0
    (S₀ := ![CR.realSubspace D.d, imaginarySubspace D.d, CR.realSubspace D.d])
    (fun a ha z hz => by
      fin_cases a
      · exact (hxf z hz).1
      · exact (hxf z hz).2
      · simp [oppositeEdge] at ha)
    (fun a ha => by
      fin_cases a
      · exact finrank_realSubspace.ge
      · exact le_finrank_imaginarySubspace D.d
      · simp [oppositeEdge] at ha)
  obtain ⟨Ω, κ, Γ, F, O, R, δ, ε, hF, hbot⟩ :=
    hd.exists_coordinates_bottom hA (fun s _ => hAinj s)
      (by rw [Function.update_self]; simp only [Matrix.cons_val_zero]
          intro a ha; rw [hA₁]; exact ha)
      (by rw [Function.update_self]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          exact fun a ha => hA₀ a ha)
  -- the coordinates along the disc, prescribed at the same vertex by the same chart
  obtain ⟨hwx', hwx⟩ := GLUA.stripForm_limits hw
  obtain ⟨F₁, O₁, S₁, hF₁, heq₁⟩ :=
    GLUA.exists_discCoordinates_diagram (Δ.pairData i j hij) ⟨Jp, hJp⟩ x x'
      (TR.contMDiffOn_stripForm_of_smooth hwsm) (StripDisc.stripForm_mem_of_zero hw)
      (StripDisc.stripForm_mem_of_one hw) hwx' hwx hex ⟨hxe, hx0⟩ hxf hA hAinj hA₀ hA₁
  -- chart families of one radius, time and band
  obtain ⟨ρ₁, hρ₁, h₁⟩ := hF₁.exists_sectionChart (p := p) hw hwsm hwends x.2 x'.2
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
  obtain ⟨Φ₁, Ψ₁, W₁, hΦ₁, hΨ₁, hξ₁⟩ := h₁ δ' ⟨hδ', min_le_left _ _⟩
  obtain ⟨Φ₂, Ψ₂, W₂, P, hΦ₂, -, hband, hΨ₂, hread⟩ := h₂ R' hRlt.2 δ' ⟨hδ', min_le_right _ _⟩
  refine ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, _, _, W₁, W₂, ρ, R', ⟨hΦ₁, hΦ₂, ?_⟩, hξ₁,
    exists_smallSection_triangle he hΦ₂ hp' hu hsm hK hpc (by positivity) (by linarith) hread⟩
  intro s t t' v' ht ht'
  have hs : ((s, t') : ℝ × ℝ) ∈ P ↔ s ∈ Ioo (-δ') (1 + δ') :=
    hband (s, t') (show R' < |t'| by linarith [neg_le_abs t'])
  refine ⟨by simp [hs], fun hm => ?_⟩
  have hsI : s ∈ Ioo (-δ') (1 + δ') := hm.1.1
  obtain ⟨hW₁, hinv₁⟩ := hΦ₁.left_inv _ hm
  obtain ⟨hW₂, hinv₂⟩ := hΦ₂.left_inv ((s, t'), v') ⟨hs.2 hsI, hm.2⟩
  obtain ⟨hO₁, hval₁⟩ := hΨ₁ _ hW₁ (ht.le.trans (le_abs_self t))
  obtain ⟨hO₂, hval₂⟩ := hΨ₂ _ hW₂ (show R' ≤ |t'| by linarith [neg_le_abs t'])
  obtain ⟨hiff, hF₁val⟩ := heq₁ (s, t) (show S₁ < t by linarith) (Φ₁ ((s, t), v'))
  have hsrc₁ := hiff.1 hO₁
  have hend : ((s, t') : ℝ × ℝ) ∈ triangleEnd Ω R δ ε 0 := by
    refine ⟨⟨?_, ?_⟩, show t' < -R by linarith⟩ <;>
      linarith [hsI.1, hsI.2, min_le_right δ₀ (δ / 2), hF.delta_pos]
  have hsrc₂ := (hF.mem_end 0 _ hend _).1 hO₂
  rw [hF.value_end 0 _ hend _ hsrc₂, hbot _ (show t' ≤ -R by linarith)] at hval₂
  simp only [Function.update_self] at hsrc₂ hval₂
  exact ex.injOn hsrc₁ hsrc₂ (hAinj s
    (((hF₁val hsrc₁).symm.trans (hval₁.symm.trans hinv₁)).trans (hinv₂.symm.trans hval₂)))

end MultiAnalyticData

end FarFloer.Based
