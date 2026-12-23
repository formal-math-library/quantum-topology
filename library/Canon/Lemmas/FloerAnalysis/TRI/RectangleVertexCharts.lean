/-
Joined chart families along a rectangle and a disc at a vertex at an infinite end.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.DiscChartExists
import Canon.Lemmas.FloerAnalysis.TRI.DiagramRectangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandSections
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCoordinatesBottom
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexJoined

/-!
# Joined chart families at a vertex of a rectangle

A rectangle of a nearby height, read through the translation in the band, and a disc that leaves
it at the vertex at one of the two infinite ends are small sections of two chart families that
coincide beyond a time at that vertex: both are prescribed there to be the turn of one chart that
flattens the two tori.

## Main results

* `FloerAnalysis.agreeBeyond_of_coordinates`: families with the same coordinates at an end agree
  there.
* `FloerAnalysis.MultiAnalyticData.exists_joinedRectangleVertex`: the joined chart families.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerAnalysis

/-- Two families with bands as domains whose inverses are, at the upper end of the first and at
the lower end of the second, the same injective turn of one chart agree there. -/
theorem agreeBeyond_of_coordinates {X E F : Type*} [TopologicalSpace X] [TopologicalSpace E]
    {Φ₁ Φ₂ : (ℝ × ℝ) × F → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → F} {P₁ P₂ : Set (ℝ × ℝ)} {B : Set F}
    {W₁ W₂ : Set ((ℝ × ℝ) × X)} {R δ : ℝ} {c : OpenPartialHomeomorph X E} {A : ℝ → E → F}
    (hA : ∀ s, Function.Injective (A s))
    (h₁ : ∀ q ∈ P₁ ×ˢ B, (q.1, Φ₁ q) ∈ W₁ ∧ Ψ₁ (q.1, Φ₁ q) = q.2)
    (h₂ : ∀ q ∈ P₂ ×ˢ B, (q.1, Φ₂ q) ∈ W₂ ∧ Ψ₂ (q.1, Φ₂ q) = q.2)
    (hP₁ : ∀ p : ℝ × ℝ, R < p.2 → (p ∈ P₁ ↔ p.1 ∈ Ioo (-δ) (1 + δ)))
    (hP₂ : ∀ p : ℝ × ℝ, p.2 < -R → (p ∈ P₂ ↔ p.1 ∈ Ioo (-δ) (1 + δ)))
    (hc₁ : ∀ q ∈ W₁, R < q.1.2 → q.1.1 ∈ Ioo (-δ) (1 + δ) →
      q.2 ∈ c.source ∧ Ψ₁ q = A q.1.1 (c q.2))
    (hc₂ : ∀ q ∈ W₂, q.1.2 < -R → q.1.1 ∈ Ioo (-δ) (1 + δ) →
      q.2 ∈ c.source ∧ Ψ₂ q = A q.1.1 (c q.2)) :
    GLUB.AgreeBeyond R Φ₁ Φ₂ (P₁ ×ˢ B) (P₂ ×ˢ B) := by
  intro s t t' v ht ht'
  refine ⟨by simp [hP₁ (s, t) ht, hP₂ (s, t') ht'], fun hm => ?_⟩
  have hs : s ∈ Ioo (-δ) (1 + δ) := (hP₁ (s, t) ht).1 hm.1
  obtain ⟨hW₁, hinv₁⟩ := h₁ _ hm
  obtain ⟨hW₂, hinv₂⟩ := h₂ ((s, t'), v) ⟨(hP₂ (s, t') ht').2 hs, hm.2⟩
  obtain ⟨hsrc₁, hval₁⟩ := hc₁ _ hW₁ ht hs
  obtain ⟨hsrc₂, hval₂⟩ := hc₂ _ hW₂ ht' hs
  exact c.injOn hsrc₁ hsrc₂ (hA s ((hval₁.symm.trans hinv₁).trans (hval₂.symm.trans hinv₂).symm))

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}

/-- **Joined chart families at a vertex.**  A rectangle of the height `h + δ` with the exponential
bounds at its four vertices and a disc at the vertex `v` (`k = false`) or `x`
(`k = true`) are sections of joined chart families, of at most a quarter of their common
radius. -/
theorem exists_joinedRectangleVertex (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    {Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJp : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jp)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T₀ T₁ : Set (SymmetricProductSpace D.Surface D.d)}
    {e : SymmetricProductSpace D.Surface D.d → E}
    (he : IsStripTarget (E := Fin D.d → ℂ) T₀ T₁ e) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
    (k : Bool) {h δ : ℝ} (hh : 1 / 5 ≤ h) (hδ : |δ| < bandRadius h)
    {x y z v w : SymmetricProductSpace D.Surface D.d}
    {J : ℂ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
    {u g : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * (h + δ))) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
      x y z v) u)
    (hf : IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (h + δ) J (diskExtension u))
    (hx : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, p.2 ≤ -R₀ →
      dist (e (stripForm u p)) (e x) ≤ C₀ * Real.exp (η * p.2) ∧
      ‖fderivWithin ℝ (e ∘ stripForm u) strip p‖ ≤ C₀ * Real.exp (η * p.2))
    (hv : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ p.2 →
      dist (e (stripForm u p)) (e v) ≤ C₀ * Real.exp (-η * p.2) ∧
      ‖fderivWithin ℝ (e ∘ stripForm u) strip p‖ ≤ C₀ * Real.exp (-η * p.2))
    (hy : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ (-1) * p.2 →
      ContinuousWithinAt (fun q => stripForm u (holoMap (cornerInv 0) q)) strip p ∧
      DifferentiableWithinAt ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv 0) q)) strip p ∧
      dist (e (stripForm u (holoMap (cornerInv 0) p))) (e y) ≤
        C₀ * Real.exp (-η * ((-1) * p.2)) ∧
      ‖fderivWithin ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv 0) q)) strip p‖ ≤
        C₀ * Real.exp (-η * ((-1) * p.2)))
    (hz : ∃ η > 0, ∃ C₀ R₀ : ℝ, ∀ p ∈ strip, R₀ ≤ (-1) * p.2 →
      ContinuousWithinAt (fun q => stripForm u (holoMap (cornerInv (h + δ)) q)) strip p ∧
      DifferentiableWithinAt ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv (h + δ)) q)) strip p ∧
      dist (e (stripForm u (holoMap (cornerInv (h + δ)) p))) (e z) ≤
        C₀ * Real.exp (-η * ((-1) * p.2)) ∧
      ‖fderivWithin ℝ (e ∘ fun q => stripForm u (holoMap (cornerInv (h + δ)) q)) strip p‖ ≤
        C₀ * Real.exp (-η * ((-1) * p.2)))
    (hg : IsWhitneyDisk (torus (range ∘ D.curve i)) (torus (range ∘ D.curve (bif k then j else o)))
      (bif k then w else v) (bif k then x else w) g)
    (hw : w ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve (bif k then j else o)))
    (hgsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) g)
    (hgends : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) g (bif k then w else v)
      (bif k then x else w)) :
    ∃ Φ Ψ V W ρ R, IsJoinedRectangleVertex k (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
        h x y z v w Φ Ψ V W ρ R ∧
      (∃ ξ : Punctured.PuncturedSections D.d (isSpaced_pair hh) p,
        IsBandSection h (Φ k) ρ δ (Punctured.rep ξ) u ∧ ∀ q, ‖Punctured.rep ξ q‖ ≤ ρ / 4) ∧
      ∀ q ∈ strip, (q, stripForm g q) ∈ W (!k) ∧ ‖Ψ (!k) (q, stripForm g q)‖ ≤ ρ / 4 := by
  have hh0 : 0 < h := by linarith
  obtain ⟨c, S, hd, ⟨hS₀₀, hS₀₁⟩, hS₃₀, hS₃₃⟩ :=
    Δ.exists_rectangleData hij hjl hlo hio hJp hh0 hδ hu hf
  obtain ⟨A, hA, hAinj, hA₀, hA₁⟩ := GLUA.exists_rotation D.d
  have hreal : MapsTo (A 1) (CR.realSubspace D.d) (realVectors D.d) := fun η hη => by
    rw [hA₁]; exact hη
  have himag : MapsTo (A 0) (imaginarySubspace D.d) (realVectors D.d) := fun η hη => hA₀ η hη
  have hflat : ∀ a, ∀ q ∈ (![torus (range ∘ D.curve i), torus (range ∘ D.curve j),
      torus (range ∘ D.curve l), torus (range ∘ D.curve o)] : Fin 4 → _) a,
      ∃ c : OpenPartialHomeomorph (SymmetricProductSpace D.Surface D.d) (Fin D.d → ℂ),
        q ∈ c.source ∧ ContMDiffOn 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ c c.source ∧
        ContMDiffOn 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ c.symm c.target ∧
        ∀ q' ∈ c.source, q' ∈ (![torus (range ∘ D.curve i), torus (range ∘ D.curve j),
          torus (range ∘ D.curve l), torus (range ∘ D.curve o)] : Fin 4 → _) a ↔
            c q' ∈ realVectors D.d := fun a q hq => by
    obtain ⟨c', hc', hqc, hcS⟩ := hd.flattened a q hq
    exact ⟨c', hqc, contMDiffOn_of_mem_maximalAtlas hc',
      contMDiffOn_symm_of_mem_maximalAtlas hc', hcS⟩
  have hvert : ∀ m a, a ∈ rectangleVertexEdges m →
      (![x, y, z, v] : Fin 4 → _) m ∈ (![torus (range ∘ D.curve i), torus (range ∘ D.curve j),
        torus (range ∘ D.curve l), torus (range ∘ D.curve o)] : Fin 4 → _) a := fun m a ha => by
    rw [hd.chart_edge m a ha _ (hd.mem_source m), hd.chart_zero]
    exact (S m a).zero_mem
  obtain ⟨hge, hgs⟩ := GLUA.stripForm_limits hg
  have hgsm' := TR.contMDiffOn_stripForm_of_smooth hgsm
  -- coordinates along the two pieces, prescribed at the common vertex by the same chart
  obtain ⟨Ω, κ, Γ, F, O, R₀, δc, ε, F', O', R₀', c₀, hF, hF', heq, heq'⟩ :
      ∃ Ω κ Γ F O R₀ δc ε F' O' R₀',
        ∃ c₀ : OpenPartialHomeomorph (SymmetricProductSpace D.Surface D.d) (Fin D.d → ℂ),
        IsRectangleCoordinates h ![torus (range ∘ D.curve i), torus (range ∘ D.curve j),
          torus (range ∘ D.curve l), torus (range ∘ D.curve o)]
          (fun q => stripForm u (bandPoint h δ q)) c Ω κ Γ F O R₀ δc ε ∧
        GLUA.IsDiscCoordinates (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve (bif k then j else o))) (bif k then w else v)
          (bif k then x else w) (stripForm g) F' O' R₀' ∧
        (∀ q : ℝ × ℝ, q.1 ∈ Ioo (-δc) (1 + δc) → (bif k then q.2 < -R₀ else R₀ < q.2) →
          ∀ a, ((q, a) ∈ O ↔ a ∈ c₀.source) ∧ (a ∈ c₀.source → F (q, a) = A q.1 (c₀ a))) ∧
        ∀ q : ℝ × ℝ, (bif k then R₀' < q.2 else q.2 < -R₀') →
          ∀ a, ((q, a) ∈ O' ↔ a ∈ c₀.source) ∧ (a ∈ c₀.source → F' (q, a) = A q.1 (c₀ a)) := by
    cases k <;> simp only [cond_true, cond_false] at hg hw hge hgs ⊢
    · obtain ⟨ew, hew, hwe, hw0, hwf⟩ :=
        GLUA.exists_generatorChart (Δ.pairData i o hio).toNearlySymmetricData hJp ⟨w, hw⟩
      obtain ⟨Ω, κ, Γ, F, O, R₀, δc, ε, hF, htop⟩ := hd.exists_coordinates hA
        (fun s _ => hAinj s) (hS₃₀ ▸ hreal) (hS₃₃ ▸ himag)
      have hr : ∀ q ∈ strip, (q.1, -q.2) ∈ strip := fun q hq => ⟨hq.1, mem_univ _⟩
      obtain ⟨F', O', R₀', hF', heq'⟩ := GLUA.exists_discCoordinates
        (g := fun q => stripForm g (q.1, -q.2))
        (hgsm'.comp (contDiff_fst.prodMk contDiff_snd.neg).contMDiff.contMDiffOn hr)
        (fun t => StripDisc.stripForm_mem_of_zero hg (-t))
        (fun t => StripDisc.stripForm_mem_of_one hg (-t)) (x := w) (y := v)
        (fun U hU => (hgs U hU).imp fun M h q hq hM => h _ (hr q hq) (neg_le_neg hM))
        (fun U hU => (hge U hU).imp fun M h q hq hM => h _ (hr q hq) (le_neg.1 hM))
        (hflat 3) (hflat 0) ew (c 3)
        (fun _ => ⟨contMDiffOn_of_mem_maximalAtlas hew, contMDiffOn_symm_of_mem_maximalAtlas hew⟩)
        (fun _ => hd.smooth_charts 3) ⟨hwe, hw0⟩ ⟨hd.mem_source 3, hd.chart_zero 3⟩
        (Sx₀ := imaginarySubspace D.d) (Sx₁ := CR.realSubspace D.d)
        (fun q hq => ⟨(hwf q hq).2, (hwf q hq).1⟩)
        (fun q hq => ⟨hd.chart_edge 3 3 (by decide) q hq, hd.chart_edge 3 0 (by decide) q hq⟩)
        hA (fun s _ => hAinj s) (hS₃₃ ▸ himag) (hS₃₀ ▸ hreal)
      replace hF' := hF'.reflect
      simp only [neg_neg] at hF'
      refine ⟨Ω, κ, Γ, F, O, R₀, δc, ε, _, _, R₀', c 3, hF, hF', fun q hq hqR a => ?_,
        fun q hqR a => heq' (q.1, -q.2) (show R₀' < -q.2 by linarith) a⟩
      have hend : q ∈ rectangleEndRegion h Ω R₀ δc ε 3 := ⟨hq, hqR⟩
      exact ⟨hF.mem_end 3 q hend a, fun ha => by
        rw [hF.value_end 3 q hend a ha, htop q hqR.le]⟩
    · obtain ⟨ew, hew, hwe, hw0, hwf⟩ :=
        GLUA.exists_generatorChart (Δ.pairData i j hij).toNearlySymmetricData hJp ⟨w, hw⟩
      obtain ⟨Ω, κ, Γ, F, O, R₀, δc, ε, hF, hbot⟩ := hd.exists_coordinates_bottom hA
        (fun s _ => hAinj s) (hS₀₀ ▸ hreal) (hS₀₁ ▸ himag)
      obtain ⟨F', O', R₀', hF', heq'⟩ := GLUA.exists_discCoordinates hgsm'
        (fun t => StripDisc.stripForm_mem_of_zero hg t)
        (fun t => StripDisc.stripForm_mem_of_one hg t) (x := w) (y := x) hge hgs
        (hflat 1) (hflat 0) ew (c 0)
        (fun _ => ⟨contMDiffOn_of_mem_maximalAtlas hew, contMDiffOn_symm_of_mem_maximalAtlas hew⟩)
        (fun _ => hd.smooth_charts 0) ⟨hwe, hw0⟩ ⟨hd.mem_source 0, hd.chart_zero 0⟩
        (Sx₀ := imaginarySubspace D.d) (Sx₁ := CR.realSubspace D.d)
        (fun q hq => ⟨(hwf q hq).2, (hwf q hq).1⟩)
        (fun q hq => ⟨hd.chart_edge 0 1 (by decide) q hq, hd.chart_edge 0 0 (by decide) q hq⟩)
        hA (fun s _ => hAinj s) (hS₀₁ ▸ himag) (hS₀₀ ▸ hreal)
      refine ⟨Ω, κ, Γ, F, O, R₀, δc, ε, F', O', R₀', c 0, hF, hF', fun q hq hqR a => ?_, heq'⟩
      have hend : q ∈ rectangleEndRegion h Ω R₀ δc ε 0 := ⟨hq, hqR⟩
      exact ⟨hF.mem_end 0 q hend a, fun ha => by
        rw [hF.value_end 0 q hend a ha, hbot q hqR.le]⟩
  -- chart families of one radius, time and band
  have hends' : (bif k then w else v) ∈ torus (range ∘ D.curve i) ∩
        torus (range ∘ D.curve (bif k then j else o)) ∧
      (bif k then x else w) ∈ torus (range ∘ D.curve i) ∩
        torus (range ∘ D.curve (bif k then j else o)) ∧
      GLUB.IsFlattened (d := D.d) (torus (range ∘ D.curve (bif k then j else o))) := by
    cases k
    · exact ⟨⟨hvert 3 0 (by decide), hvert 3 3 (by decide)⟩, hw, hd.flattened 3⟩
    · exact ⟨hw, ⟨hvert 0 0 (by decide), hvert 0 1 (by decide)⟩, hd.flattened 1⟩
  obtain ⟨ρ₁, hρ₁, h₁⟩ := hF.exists_chart hd
  obtain ⟨ρ₂, hρ₂, h₂⟩ := hF'.exists_sectionChart (p := p) hg hgsm hgends hends'.1 hends'.2.1
    hends'.2.2 (hd.flattened 0)
  set ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  obtain ⟨R₁, hR₁, h₁⟩ := h₁ ρ ⟨hρ, min_le_left _ _⟩
  obtain ⟨R₂, hR₂, h₂⟩ := h₂ ρ ⟨hρ, min_le_right _ _⟩
  set R := max R₁ R₂ + 1
  have hRlt : R₁ < R ∧ R₂ < R :=
    ⟨(le_max_left _ _).trans_lt (lt_add_one _), (le_max_right _ _).trans_lt (lt_add_one _)⟩
  obtain ⟨δ₀', hδ₀', h₂⟩ := h₂ R hRlt.2
  set δ' := min δ₀' (δc / 2)
  have hδ' : 0 < δ' := lt_min hδ₀' (half_pos hF.delta_pos)
  obtain ⟨Φ₁, Ψ₁, W₁, P, hΦ₁, hband, hΨ₁, hread⟩ := h₁ R hRlt.1 δ' ⟨hδ', min_le_right _ _⟩
  obtain ⟨Φ₂, Ψ₂, W₂, hΦ₂, hΨ₂, ξ₂, hξ₂, hξ₂le⟩ := h₂ δ' ⟨hδ', min_le_left _ _⟩
  have hc₁ : ∀ q ∈ W₁, (bif k then q.1.2 < -R else R < q.1.2) →
      q.1.1 ∈ Ioo (-δ') (1 + δ') → q.2 ∈ c₀.source ∧ Ψ₁ q = A q.1.1 (c₀ q.2) := by
    intro q hq hqR hqs
    have hle : δ' ≤ δc / 2 := min_le_right _ _
    obtain ⟨hO, hval⟩ := hΨ₁ q hq (by
      cases k <;> simp only [cond_true, cond_false] at hqR
      · exact hqR.le.trans (le_abs_self _)
      · exact (show R ≤ -q.1.2 by linarith).trans (neg_le_abs _))
    obtain ⟨hiff, hcv⟩ := heq q.1 ⟨by linarith [hqs.1, hF.delta_pos],
      by linarith [hqs.2, hF.delta_pos]⟩ (by
        cases k <;> simp only [cond_true, cond_false] at hqR ⊢ <;> linarith) q.2
    exact ⟨hiff.1 hO, hval.trans (hcv (hiff.1 hO))⟩
  have hc₂ : ∀ q ∈ W₂, (bif k then R < q.1.2 else q.1.2 < -R) →
      q.1.1 ∈ Ioo (-δ') (1 + δ') → q.2 ∈ c₀.source ∧ Ψ₂ q = A q.1.1 (c₀ q.2) := by
    intro q hq hqR _
    obtain ⟨hO, hval⟩ := hΨ₂ q hq (by
      cases k <;> simp only [cond_true, cond_false] at hqR
      · exact (show R ≤ -q.1.2 by linarith).trans (neg_le_abs _)
      · exact hqR.le.trans (le_abs_self _))
    obtain ⟨hiff, hcv⟩ := heq' q.1
      (by cases k <;> simp only [cond_true, cond_false] at hqR ⊢ <;> linarith) q.2
    exact ⟨hiff.1 hO, hval.trans (hcv (hiff.1 hO))⟩
  have hP₂ : ∀ q : ℝ × ℝ, q ∈ Ioo (-δ') (1 + δ') ×ˢ (univ : Set ℝ) ↔
      q.1 ∈ Ioo (-δ') (1 + δ') := fun q => ⟨fun hq => hq.1, fun hq => ⟨hq, mem_univ _⟩⟩
  obtain ⟨ξ, hξ, hξsec⟩ := hΦ₁.exists_bandSection_of_bounds hp' he (hC := isSpaced_pair hh) hδ hf
    hx hv hy hz (by linarith : ρ / 4 < ρ) hread
  refine ⟨fun b => bif b == k then Φ₁ else Φ₂, fun b => bif b == k then Ψ₁ else Ψ₂,
    fun b => bif b == k then P ×ˢ ball 0 ρ else (Ioo (-δ') (1 + δ') ×ˢ univ) ×ˢ ball 0 ρ,
    fun b => bif b == k then W₁ else W₂, ρ, R, ⟨?_, ?_, ?_⟩, ⟨ξ, ?_, fun q => ?_⟩, fun q hq => ?_⟩
  · simpa using hΦ₁
  · cases k <;> simpa using hΦ₂
  · cases k
    · exact agreeBeyond_of_coordinates hAinj hΦ₁.left_inv hΦ₂.left_inv
        (fun q hq => hband q (hq.trans_le (le_abs_self _))) (fun q _ => hP₂ q) hc₁ hc₂
    · exact agreeBeyond_of_coordinates hAinj hΦ₂.left_inv hΦ₁.left_inv (fun q _ => hP₂ q)
        (fun q hq => hband q (lt_abs.2 (Or.inr (by linarith)))) hc₂ hc₁
  · simpa using hξsec
  · by_cases hq : q ∈ rectangleStrip h
    · exact (hξ hq).symm ▸ (hread q hq).2
    · rw [Punctured.rep_of_notMem ξ (rectangleStrip_eq h ▸ hq), norm_zero]
      positivity
  · obtain ⟨⟨r, hrlt, hle⟩, hval⟩ := hξ₂
    obtain ⟨hW₂, hinv⟩ := hΦ₂.left_inv (q, CR.rep ξ₂ q)
      (hΦ₂.subset_source ⟨hq, mem_ball_zero_iff.2 ((hle q).trans_lt hrlt)⟩)
    rw [hval q hq]
    have hle₂ : ‖Ψ₂ (q, Φ₂ (q, CR.rep ξ₂ q))‖ ≤ ρ / 4 :=
      (congrArg norm hinv).trans_le (hξ₂le q)
    cases k <;> exact ⟨hW₂, hle₂⟩

end MultiAnalyticData

end FloerAnalysis
