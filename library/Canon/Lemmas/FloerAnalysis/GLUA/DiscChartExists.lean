/-
Chart families along the discs of a pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.DiagramFlattening
import Canon.Lemmas.FloerAnalysis.GLUA.DiscCoordinatesChart
import Canon.Lemmas.FloerAnalysis.GLUA.DiscSections
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.TR.NearbySections

/-!
# Chart families along discs

A disc between two generators that is smooth up to the boundary and has exponential ends is a
section of a chart family: static coordinates along its strip form are inverted and recentred.

## Main results

* `FloerAnalysis.GLUA.IsDiscCoordinates.exists_sectionChart`: from coordinates to chart families
  of every small radius and large time with the disc as a section.
* `FloerAnalysis.GLUA.exists_discCoordinates_diagram`: coordinates along a disc of a diagram,
  prescribed at the positive end.
* `FloerAnalysis.GLUA.exists_sectionChart_diagram`: a chart family with the disc as a section.
* `FloerAnalysis.GLUA.exists_joinedChart_diagram`: joined chart families with two consecutive
  discs as small sections.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.GLUA

section General

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ : Set X} {x y : X} {u : C(closedBall (0 : ℂ) 1, X)}

omit [ChartedSpace (Fin d → ℂ) X] in
/-- The two limits of the strip form of a Whitney disc, uniformly across the strip. -/
theorem stripForm_limits (hu : IsWhitneyDisk Tα Tβ x y u) :
    (∀ U ∈ 𝓝 y, ∃ M, ∀ q ∈ strip, M ≤ q.2 → stripForm u q ∈ U) ∧
      ∀ U ∈ 𝓝 x, ∃ M, ∀ q ∈ strip, q.2 ≤ -M → stripForm u q ∈ U := by
  refine ⟨fun U hU => ?_, fun U hU => ?_⟩
  · obtain ⟨M, hM⟩ := StripDisc.exists_mapsTo_halfStrip_top hu hU
    exact ⟨M, fun q hq hqM => hM ⟨hq.1, hqM⟩⟩
  · obtain ⟨M, hM⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu hU
    exact ⟨M, fun q hq hqM => by
      simpa using hM (x := (q.1, -q.2)) ⟨hq.1, le_neg.1 hqM⟩⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] {F : (ℝ × ℝ) × X → Fin d → ℂ}
  {O : Set ((ℝ × ℝ) × X)} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Coordinates along the strip form of a disc give, for every small radius, every large time and
every narrow band, a chart family that at the ends is the coordinates and has the disc as a
section. -/
theorem IsDiscCoordinates.exists_sectionChart
    (h : IsDiscCoordinates Tα Tβ x y (stripForm u) F O R) (hu : IsWhitneyDisk Tα Tβ x y u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hxT : x ∈ Tα ∩ Tβ) (hyT : y ∈ Tα ∩ Tβ)
    (hflat₀ : GLUB.IsFlattened (d := d) Tβ) (hflat₁ : GLUB.IsFlattened (d := d) Tα) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∃ R₀ ≥ R, ∀ R' > R₀, ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∃ Φ Ψ W,
      TR.IsDiscChart Tα Tβ x y Φ Ψ ((Ioo (-δ) (1 + δ) ×ˢ univ) ×ˢ ball 0 ρ) W ρ R' ∧
        (∀ q ∈ W, R' ≤ |q.1.2| → q ∈ O ∧ Ψ q = F q) ∧
        ∃ ξ : TR.StripSections d p, TR.IsSectionOf Φ ρ ξ u ∧ ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4 := by
  have hg := TR.contMDiffOn_stripForm_of_smooth hsm
  have hg₀ := StripDisc.stripForm_mem_of_zero hu
  have hg₁ := StripDisc.stripForm_mem_of_one hu
  obtain ⟨hy, hx⟩ := stripForm_limits hu
  obtain ⟨Φ, R₁, ρ₁, hR₁, hρ₁, hΦ, H⟩ := h.exists_discChart hg.continuousOn hg₀ hg₁ hy hx hxT hyT
    hflat₀ hflat₁
  refine ⟨ρ₁, hρ₁, fun ρ hρ => ?_⟩
  obtain ⟨R₂, hR₂, hη⟩ := exists_recentering h.isOpen h.contMDiffOn hg
    (fun q hq => (h.graph q hq).1)
    (fun t => ⟨h.edge_zero t _ (h.graph (0, t) ⟨by simp, mem_univ _⟩).1 (hg₀ t),
      h.edge_one t _ (h.graph (1, t) ⟨by simp, mem_univ _⟩).1 (hg₁ t)⟩)
    h.static_pos h.static_neg (fun q hq hR => ⟨(h.end_pos q hq hR).1, (h.end_pos q hq hR).2.1⟩)
    (fun q hq hR => ⟨(h.end_neg q hq hR).1, (h.end_neg q hq hR).2.1⟩) hy hx
    (show 0 < ρ / 4 by linarith [hρ.1])
  refine ⟨max R₁ R₂, le_max_of_le_right hR₂.le, fun R' hR' => ?_⟩
  obtain ⟨η, hηs, hηreal, hηzero, hηclose⟩ := hη R' ((le_max_right _ _).trans_lt hR')
  have hsmall : ∀ q ∈ strip, ‖F (q, stripForm u q) - η q‖ ≤ ρ / 4 := fun q hq =>
    norm_sub_rev (η q) _ ▸ (hηclose q hq).le
  obtain ⟨δ₀, hδ₀, H'⟩ := H η R' ((le_max_left _ _).trans hR'.le) hηs hηreal hηzero
    fun q hq => (hηclose q hq).trans_le (by linarith [hρ.1, hρ.2])
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨W, hWO, hW, hmem⟩ := H' δ hδ ρ hρ
  have hlt : ρ / 4 < ρ := by linarith [hρ.1]
  obtain ⟨ξ, hξ, hrep⟩ := exists_isSectionOf (p := p) hW hu hg hends hlt
    fun q hq => ⟨hmem q hq ((hsmall q hq).trans_lt hlt), hsmall q hq⟩
  refine ⟨_, _, W, hW, fun q hq hqR => ⟨hWO hq, by simp [hηzero q.1 hqR]⟩, ξ, hξ, fun q => ?_⟩
  by_cases hq : q ∈ strip
  · rw [hrep hq]
    exact hsmall q hq
  · simpa [CR.rep_of_notMem ξ hq] using (show 0 ≤ ρ / 4 by linarith [hρ.1])

end General

variable {D : PointedDiagram} (A : AnalyticData D)

/-- At the generators a chart makes the lower torus the real and the upper one the imaginary
vectors; following it by rotations gives coordinates along a disc that are prescribed at the
positive end. -/
theorem exists_discCoordinates_diagram (J : A.PathsOf) (x y : D.Generator)
    {g : ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) ∞ g strip)
    (hg₀ : ∀ t, g (0, t) ∈ TR.upperTorus D) (hg₁ : ∀ t, g (1, t) ∈ TR.lowerTorus D)
    (hy : ∀ U ∈ 𝓝 y.1, ∃ M, ∀ q ∈ strip, M ≤ q.2 → g q ∈ U)
    (hx : ∀ U ∈ 𝓝 x.1, ∃ M, ∀ q ∈ strip, q.2 ≤ -M → g q ∈ U)
    {e : OpenPartialHomeomorph (SymmetricProductSpace D.Surface D.d) (Fin D.d → ℂ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin D.d → ℂ) (∞ : ℕ∞ω)
      (SymmetricProductSpace D.Surface D.d))
    (hye : y.1 ∈ e.source ∧ e y.1 = 0)
    (heflat : ∀ z ∈ e.source, (z ∈ TR.lowerTorus D ↔ e z ∈ realVectors D.d) ∧
      (z ∈ TR.upperTorus D ↔ Complex.I • e z ∈ realVectors D.d))
    {T : ℝ → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)} (hT : ContDiff ℝ ∞ T)
    (hTinj : ∀ s, Function.Injective (T s))
    (hT₀ : ∀ v, Complex.I • v ∈ realVectors D.d → T 0 v ∈ realVectors D.d)
    (hT₁ : ∀ v, T 1 v = v) :
    ∃ F O R, IsDiscCoordinates (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 g F O R ∧
      ∀ q : ℝ × ℝ, R < q.2 → ∀ z, ((q, z) ∈ O ↔ z ∈ e.source) ∧
        (z ∈ e.source → F (q, z) = T q.1 (e z)) := by
  obtain ⟨ex, hex, hxe, hx0, hexflat⟩ := exists_generatorChart A.toNearlySymmetricData J.2 x
  have hflat : ∀ {S : Set (SymmetricProductSpace D.Surface D.d)},
      GLUB.IsFlattened (d := D.d) S → ∀ z ∈ S,
      ∃ c : OpenPartialHomeomorph (SymmetricProductSpace D.Surface D.d) (Fin D.d → ℂ),
        z ∈ c.source ∧ ContMDiffOn 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ c c.source ∧
        ContMDiffOn 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ c.symm c.target ∧
        ∀ z' ∈ c.source, z' ∈ S ↔ c z' ∈ realVectors D.d := fun hS z hz => by
    obtain ⟨c, hc, hzc, hcS⟩ := hS z hz
    exact ⟨c, hzc, contMDiffOn_of_mem_maximalAtlas hc, contMDiffOn_symm_of_mem_maximalAtlas hc,
      hcS⟩
  refine exists_discCoordinates hg hg₀ hg₁ hy hx
    (hflat (isFlattened_upperTorus A.toNearlySymmetricData J.2))
    (hflat (isFlattened_lowerTorus A.toNearlySymmetricData J.2)) ex e
    (fun _ => ⟨contMDiffOn_of_mem_maximalAtlas hex, contMDiffOn_symm_of_mem_maximalAtlas hex⟩)
    (fun _ => ⟨contMDiffOn_of_mem_maximalAtlas he, contMDiffOn_symm_of_mem_maximalAtlas he⟩)
    ⟨hxe, hx0⟩ hye
    (Sx₀ := (CR.realSubspace D.d).comap
      (Complex.I • (LinearMap.id : (Fin D.d → ℂ) →ₗ[ℝ] (Fin D.d → ℂ))))
    (Sx₁ := CR.realSubspace D.d)
    (Sy₀ := (CR.realSubspace D.d).comap
      (Complex.I • (LinearMap.id : (Fin D.d → ℂ) →ₗ[ℝ] (Fin D.d → ℂ))))
    (Sy₁ := CR.realSubspace D.d)
    (fun z hz => ⟨(hexflat z hz).2, (hexflat z hz).1⟩)
    (fun z hz => ⟨(heflat z hz).2, (heflat z hz).1⟩) hT (fun s _ => hTinj s)
    (fun v hv => hT₀ v hv) fun v hv => by rw [hT₁]; exact hv

/-- A disc of a diagram that is smooth up to the boundary and has exponential ends is a section
of some chart family. -/
theorem exists_sectionChart_diagram (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : A.PathsOf) (x y : D.Generator)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyDisk (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1) :
    ∃ Φ Ψ V W ρ R, TR.IsDiscChart (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R ∧
      ∃ ξ : TR.StripSections D.d p, TR.IsSectionOf Φ ρ ξ u := by
  obtain ⟨e, he, hye, hy0, heflat⟩ := exists_generatorChart A.toNearlySymmetricData J.2 y
  obtain ⟨T, hT, hTinj, hT₀, hT₁⟩ := exists_rotation D.d
  obtain ⟨hy, hx⟩ := stripForm_limits hu
  obtain ⟨F, O, R, hF, -⟩ := exists_discCoordinates_diagram A J x y
    (TR.contMDiffOn_stripForm_of_smooth hsm) (StripDisc.stripForm_mem_of_zero hu)
    (StripDisc.stripForm_mem_of_one hu) hy hx he ⟨hye, hy0⟩ heflat hT hTinj hT₀ hT₁
  obtain ⟨ρ, hρ, h⟩ := hF.exists_sectionChart (p := p) hu hsm hends x.2 y.2
    (isFlattened_upperTorus A.toNearlySymmetricData J.2)
    (isFlattened_lowerTorus A.toNearlySymmetricData J.2)
  obtain ⟨R₀, -, h⟩ := h ρ ⟨hρ, le_rfl⟩
  obtain ⟨δ, hδ, h⟩ := h (R₀ + 1) (lt_add_one R₀)
  obtain ⟨Φ, Ψ, W, hW, -, hξ⟩ := h δ ⟨hδ, le_rfl⟩
  obtain ⟨ξ, hξ, -⟩ := hξ
  exact ⟨Φ, Ψ, _, W, ρ, R₀ + 1, hW, ξ, hξ⟩

/-- Two consecutive discs of a diagram that are smooth up to the boundary and have exponential
ends are sections of two joined chart families, of at most a quarter of the radius. -/
theorem exists_joinedChart_diagram (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : A.PathsOf) (x y z : D.Generator)
    {u v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyDisk (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u)
    (husm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u)
    (huends : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1)
    (hv : IsWhitneyDisk (TR.lowerTorus D) (TR.upperTorus D) y.1 z.1 v)
    (hvsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) v)
    (hvends : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) v y.1 z.1) :
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R, GLUB.IsJoinedChart (TR.lowerTorus D) (TR.upperTorus D)
        x.1 y.1 z.1 Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R ∧
      (∃ ξ : TR.StripSections D.d p, TR.IsSectionOf Φ₁ ρ ξ u ∧ ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4) ∧
      ∃ ξ : TR.StripSections D.d p, TR.IsSectionOf Φ₂ ρ ξ v ∧ ∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4 := by
  obtain ⟨e, he, hye, hy0, heflat⟩ := exists_generatorChart A.toNearlySymmetricData J.2 y
  obtain ⟨T, hT, hTinj, hT₀, hT₁⟩ := exists_rotation D.d
  obtain ⟨huy, hux⟩ := stripForm_limits hu
  obtain ⟨hvz, hvy⟩ := stripForm_limits hv
  obtain ⟨F₁, O₁, S₁, hF₁, heq₁⟩ := exists_discCoordinates_diagram A J x y
    (TR.contMDiffOn_stripForm_of_smooth husm) (StripDisc.stripForm_mem_of_zero hu)
    (StripDisc.stripForm_mem_of_one hu) huy hux he ⟨hye, hy0⟩ heflat hT hTinj hT₀ hT₁
  have hr : ∀ q ∈ strip, (q.1, -q.2) ∈ strip := fun q hq => ⟨hq.1, mem_univ _⟩
  obtain ⟨F₂, O₂, S₂, hF₂, heq₂⟩ := exists_discCoordinates_diagram A J z y
    (g := fun q => stripForm v (q.1, -q.2))
    ((TR.contMDiffOn_stripForm_of_smooth hvsm).comp
      (contDiff_fst.prodMk contDiff_snd.neg).contMDiff.contMDiffOn hr)
    (fun t => StripDisc.stripForm_mem_of_zero hv (-t))
    (fun t => StripDisc.stripForm_mem_of_one hv (-t))
    (fun U hU => (hvy U hU).imp fun M h q hq hM => h _ (hr q hq) (neg_le_neg hM))
    (fun U hU => (hvz U hU).imp fun M h q hq hM => h _ (hr q hq) (le_neg.1 hM))
    he ⟨hye, hy0⟩ heflat hT hTinj hT₀ hT₁
  replace hF₂ := hF₂.reflect
  simp only [neg_neg] at hF₂
  obtain ⟨ρ₁, hρ₁, h₁⟩ := hF₁.exists_sectionChart (p := p) hu husm huends x.2 y.2
    (isFlattened_upperTorus A.toNearlySymmetricData J.2)
    (isFlattened_lowerTorus A.toNearlySymmetricData J.2)
  obtain ⟨ρ₂, hρ₂, h₂⟩ := hF₂.exists_sectionChart (p := p) hv hvsm hvends y.2 z.2
    (isFlattened_upperTorus A.toNearlySymmetricData J.2)
    (isFlattened_lowerTorus A.toNearlySymmetricData J.2)
  obtain ⟨R₁, hR₁, h₁⟩ := h₁ (min ρ₁ ρ₂) ⟨lt_min hρ₁ hρ₂, min_le_left _ _⟩
  obtain ⟨R₂, hR₂, h₂⟩ := h₂ (min ρ₁ ρ₂) ⟨lt_min hρ₁ hρ₂, min_le_right _ _⟩
  set R := max R₁ R₂ + 1
  have hRlt : R₁ < R ∧ R₂ < R :=
    ⟨(le_max_left _ _).trans_lt (lt_add_one _), (le_max_right _ _).trans_lt (lt_add_one _)⟩
  obtain ⟨δ₁, hδ₁, h₁⟩ := h₁ R hRlt.1
  obtain ⟨δ₂, hδ₂, h₂⟩ := h₂ R hRlt.2
  obtain ⟨Φ₁, Ψ₁, W₁, hW₁, hΨ₁, hξ₁⟩ := h₁ (min δ₁ δ₂) ⟨lt_min hδ₁ hδ₂, min_le_left _ _⟩
  obtain ⟨Φ₂, Ψ₂, W₂, hW₂, hΨ₂, hξ₂⟩ := h₂ (min δ₁ δ₂) ⟨lt_min hδ₁ hδ₂, min_le_right _ _⟩
  refine ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, _, _, W₁, W₂, min ρ₁ ρ₂, R,
    ⟨hW₁, hW₂, agreeBeyond_of_eq (e := e) hW₁ hW₂ (fun s _ => hTinj s) (fun q hq hqR => ?_)
      fun q hq hqR => ?_⟩, hξ₁, hξ₂⟩
  · obtain ⟨hO, hval⟩ := hΨ₁ q hq (hqR.le.trans (le_abs_self _))
    have hsrc := ((heq₁ q.1 (by linarith) q.2).1).1 hO
    exact ⟨hsrc, hval.trans ((heq₁ q.1 (by linarith) q.2).2 hsrc)⟩
  · obtain ⟨hO, hval⟩ := hΨ₂ q hq (le_trans (by linarith) (neg_le_abs _))
    have hlt : S₂ < ((q.1.1, -q.1.2) : ℝ × ℝ).2 := show S₂ < -q.1.2 by linarith
    have hsrc := ((heq₂ _ hlt q.2).1).1 hO
    exact ⟨hsrc, hval.trans ((heq₂ _ hlt q.2).2 hsrc)⟩

end FloerAnalysis.GLUA
