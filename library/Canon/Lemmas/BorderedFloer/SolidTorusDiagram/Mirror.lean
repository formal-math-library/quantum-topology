import Canon.Lemmas.BorderedFloer.SolidTorusDiagram.Code

/-!
# The mirror image of the code of the solid torus

The charts of the diagram followed by complex conjugation number the ends and the corners at every
crossing clockwise.  The code that they show is the mirror image of the code of the diagram.
-/

namespace BorderedFloer.BorderedDiagramTest

noncomputable section

open HeegaardFloer SolidTorus
open Set Topology

/-- The end at which a mirror shows an end. -/
def mirror (d : Fin 3 × ZMod 4) : Fin 3 × ZMod 4 := (d.1, -d.2)

/-- The arcs as a mirror shows them. -/
def mirrorEdge (d : Fin 3 × ZMod 4) : Fin 3 × ZMod 4 := mirror (solidEdge (mirror d))

/-- The corners of the triangle between the end of the first loop and the start of the second one,
as a mirror shows them. -/
def mirrorBase : Finset (Fin 3 × ZMod 4) := {(0, 0), (1, 2), (2, 1)}

/-- The charts followed by complex conjugation. -/
def mirrorChart (p : Fin 3) : OpenPartialHomeomorph surface ℂ :=
  (chart p).trans Complex.conjCLE.toHomeomorph.toOpenPartialHomeomorph

theorem mirrorChart_symm (p : Fin 3) (z : ℂ) :
    (mirrorChart p).symm z = (chart p).symm (starRingEnd ℂ z) := rfl

theorem conj_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := by
  simpa using hz

theorem mirrorChart_target (p : Fin 3) : (mirrorChart p).target = Metric.ball 0 1 := by
  refine Set.ext fun z => ⟨fun h => ?_, fun h => ⟨mem_univ _, conj_mem_ball h⟩⟩
  have h' : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := h.2
  simpa using h'

theorem diag_mirror (j : ZMod 4) : diag (3 - j) = starRingEnd ℂ (diag j) := by
  have h : (3 - j = 3 ∧ j = 0) ∨ (3 - j = 2 ∧ j = 1) ∨ (3 - j = 1 ∧ j = 2) ∨
      (3 - j = 0 ∧ j = 3) := by
    revert j; decide
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [h] <;>
    simp [diag, Complex.ext_iff]

theorem ray_mirror (j : ZMod 4) : ray (-j) = starRingEnd ℂ (ray j) := by
  have h : (-j = 0 ∧ j = 0) ∨ (-j = 3 ∧ j = 1) ∨ (-j = 2 ∧ j = 2) ∨ (-j = 1 ∧ j = 3) := by
    revert j; decide
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [h] <;> simp [ray]

/-- The conjugate of a point of a quarter lies in the quarter that a mirror shows. -/
theorem conj_mem_sector {j : ZMod 4} {z : ℂ} (hz : z ∈ sector j) :
    starRingEnd ℂ z ∈ sector (3 - j) := by
  have h : ∀ j : ZMod 4, ∀ z : ℂ, ‖z‖ < 1 → 0 < (diag j).re * z.re → 0 < (diag j).im * z.im →
      z ∈ sector j := fun j z h0 h1 h2 => by
    refine ⟨h0, ?_⟩
    fin_cases j <;> simp [diag, ZMod.val, pow_succ] at h1 h2 ⊢ <;> constructor <;> linarith
  obtain ⟨h0, h1, h2⟩ := sector_signs hz
  refine h _ _ (by simpa using h0) ?_ ?_ <;> rw [diag_mirror] <;> simpa

/-- A corner of a mirrored chart is the corner of the chart that a mirror shows. -/
theorem cornerSet_mirrorChart (p : Fin 3) (j : ZMod 4) :
    cornerSet (mirrorChart p) j = cornerSet (chart p) (3 - j) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, conj_mem_sector hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨starRingEnd ℂ z, by simpa using conj_mem_sector hz, ?_⟩
    simp [mirrorChart_symm]

/-- In the mirrored charts the curves are the axes. -/
theorem mirror_charts (p : Fin 3) : (mirrorChart p).target = Metric.ball 0 1 ∧
    (((mirrorChart p).symm 0 : surface) : Space) = crossing p ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((((mirrorChart p).symm z : surface) : Space) ∈
        (if p = 0 then range (solidLoop 0) else solidA) ↔ z.im = 0) ∧
      ((((mirrorChart p).symm z : surface) : Space) ∈
        (if p = 0 then range (solidLoop 1) else solidB) ↔ z.re = 0) ∧
      (p = 0 → (((mirrorChart p).symm z : surface) : Space) ∈ solidA → z.im = 0 ∨ z.re = 0) ∧
      (p = 0 → (((mirrorChart p).symm z : surface) : Space) ∉ solidB) := by
  obtain ⟨-, h0, h⟩ := solid_charts areCharts_chart p
  refine ⟨mirrorChart_target p, by rw [mirrorChart_symm, map_zero, h0], fun z hz => ?_⟩
  simpa [mirrorChart_symm] using h _ (conj_mem_ball hz)

/-- The mirrored charts induce one orientation. -/
theorem mirror_coherent : AreCoherentlyOriented mirrorChart := by
  intro p q
  obtain ⟨h, hc, hinj, hends⟩ := solid_coherent isAlmostAll_surface areCharts_chart p q
  refine ⟨fun t z => h t (starRingEnd ℂ z), ?_, fun t ht => ⟨fun z hz w hw e => ?_, fun z hz => ?_⟩,
    fun z hz => hends _ (conj_mem_ball hz)⟩
  · exact hc.comp (by fun_prop : Continuous fun v : ℝ × ℂ => (v.1, starRingEnd ℂ v.2)).continuousOn
      fun v hv => ⟨hv.1, conj_mem_ball hv.2⟩
  · exact (starRingEnd ℂ).injective ((hinj t ht).1 (conj_mem_ball hz) (conj_mem_ball hw) e)
  · exact (hinj t ht).2 (conj_mem_ball hz)

/-- Each arc bounds a strip on the other side. -/
theorem mirror_arcs (d : Fin 3 × ZMod 4) :
    mirrorEdge (mirrorEdge d) = d ∧ mirrorEdge d ≠ d ∧ ∃ h : ℝ → ℝ → Space,
      ContinuousOn (Function.uncurry h) (Icc 0 1 ×ˢ Icc 0 1) ∧
      h 0 0 = crossing d.1 ∧ h 1 0 = crossing (mirrorEdge d).1 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, h t 0 ∈ solidA ∪ solidB ∧ h t 0 ∉ range crossing) ∧
      (∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, ∃ r ∈ Ioo (0 : ℝ) 1,
        h t 0 = (((mirrorChart d.1).symm (r * Complex.I ^ d.2.val) : surface) : Space)) ∧
      (∃ ε > 0, ∀ t ∈ Ioo (1 - ε) (1 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
        h t 0 = (((mirrorChart (mirrorEdge d).1).symm
          (r * Complex.I ^ (mirrorEdge d).2.val) : surface) : Space)) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, h 0 s ∈ cornerSet (mirrorChart d.1) d.2 ∧
        h 1 s ∈ cornerSet (mirrorChart (faceNext mirrorEdge d).1) (faceNext mirrorEdge d).2 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, h t s ∈ surface \ (solidA ∪ solidB) := by
  obtain ⟨-, -, h, hc, h0, h1, harc, ⟨ε, hε, hstart⟩, ⟨ε', hε', hend⟩, hs⟩ :=
    solid_arcs isAlmostAll_surface areCharts_chart (solidEdge (mirror d))
  have hee : solidEdge (solidEdge (mirror d)) = mirror d :=
    (by decide : ∀ d, solidEdge (solidEdge d) = d) _
  have hray : ∀ (r : ℝ) (j : ZMod 4), starRingEnd ℂ (r * Complex.I ^ j.val) =
      r * Complex.I ^ (-j).val := fun r j => by
    rw [ray_eq, ray_eq, ray_mirror, map_mul, Complex.conj_ofReal]
  rw [hee] at h1 hend
  refine ⟨(by decide : ∀ d, mirrorEdge (mirrorEdge d) = d) d,
    (by decide : ∀ d, mirrorEdge d ≠ d) d, fun t s => h (1 - t) s, ?_, ?_, ?_, fun t ht => ?_,
    ⟨ε', hε', fun t ht => ?_⟩, ⟨ε, hε, fun t ht => ?_⟩, fun s hs' => ⟨?_, ?_, fun t ht => ?_⟩⟩
  · exact hc.comp (by fun_prop : Continuous fun v : ℝ × ℝ => (1 - v.1, v.2)).continuousOn
      fun v hv => ⟨⟨by linarith [hv.1.2], by linarith [hv.1.1]⟩, hv.2⟩
  · simpa [mirror] using h1
  · simpa [mirrorEdge, mirror] using h0
  · exact harc _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · obtain ⟨r, hr, e⟩ := hend (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨r, hr, e.trans (by rw [mirrorChart_symm, hray]; rfl)⟩
  · obtain ⟨r, hr, e⟩ := hstart (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨r, hr, e.trans (by simp only [mirrorChart_symm, hray, mirrorEdge, mirror, neg_neg])⟩
  · have h' := (hs s hs').2.1
    rw [faceNext, hee] at h'
    rw [cornerSet_mirrorChart, (by decide : ∀ j : ZMod 4, 3 - j = -j - 1) d.2]
    simpa [mirror] using h'
  · have h' := (hs s hs').1
    rw [cornerSet_mirrorChart, faceNext, mirrorEdge, mirror,
      (by decide : ∀ j : ZMod 4, 3 - (-j - 1) = j) _]
    simpa using h'
  · exact (hs s hs').2.2 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- A triangle contains the corners that a mirror shows there. -/
theorem mirror_corners {w : Space} (hw : w ∈ face 2) (d : Fin 3 × ZMod 4) : d ∈ mirrorBase ↔
    cornerSet (mirrorChart d.1) d.2 ⊆ region surface (solidA ∪ solidB) w := by
  rw [cornerSet_mirrorChart, (solid_corners subset_rfl areCharts_chart hw
    ((face_subset 2).trans sdiff_subset)).2 (d.1, 3 - d.2)]
  exact (by decide : ∀ d : Fin 3 × ZMod 4, d ∈ mirrorBase ↔ pieceOf (d.1, 3 - d.2) = 2) d

end

end BorderedFloer.BorderedDiagramTest
