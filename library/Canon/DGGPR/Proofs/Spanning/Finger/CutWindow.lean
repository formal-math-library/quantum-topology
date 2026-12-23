/-
The shift of a pushed down finger in the bordism.
-/
import Canon.DGGPR.Proofs.Spanning.Finger.CutCube

/-!
# The shift in the bordism

Where the graph of a pushed down finger meets the support of the shift in the window of the
collar, it runs along the arch.  So the shift is defined at the points of the cut drawing, and it
carries the straight ribbons of the legs onto straight ribbons down to the end.

## Main definitions

* `DGGPR.Finger.Site.cutSet`: the arch up to height `1` in the window.

## Main results

* `DGGPR.Finger.Site.exists_arch_of_mem_window`: the graph in the support runs along the arch.
* `DGGPR.Finger.Site.image_coreFigure_leg`: the shift lowers the straight ribbons of the legs.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold

noncomputable section

universe v u

namespace DGGPR.Finger

variable {C : Type u} {R S : DecoratedSurface C} {W : BordismB R.surface S.surface} (σ : Site S)

/-- A shift which fixes what is outside a set keeps the points of the set in it. -/
theorem legShift_mem {p : E3} (hp : p ∈ legSupport) : legShift p ∈ legSupport := by
  by_contra h
  have e : legShift p = p := legShift.injective (legShift_of_notMem h)
  exact h (e.symm ▸ hp)

variable (W) in
/-- The support of the shift in the bordism. -/
def Site.shiftRange : Set W.carrier :=
  σ.outWindow W '' (legSupport ∩ {p | 0 ≤ p 2})

variable (W) in
/-- The points of the window of the arch up to height `1`. -/
def Site.cutSet : Set W.carrier :=
  σ.outWindow W '' (arch '' {b | b ^ 2 ≤ 1 / 2})

/-- The support of the shift is below height `4` of the collar. -/
theorem Site.shiftRange_subset :
    σ.shiftRange W ⊆ W.outCollar '' {q | halfLineCoord q.1 < 4} := by
  rintro _ ⟨p, ⟨hp, hp0⟩, rfl⟩
  refine ⟨_, ?_, rfl⟩
  show halfLineCoord (halfLineMk (p 2)) < 4
  rw [halfLineCoord_mk_of_nonneg hp0]
  linarith [height_le_of_mem_legSupport hp]

/-- The arch up to height `1` is below height `4` of the collar. -/
theorem Site.cutSet_subset :
    σ.cutSet W ⊆ W.outCollar '' {q | halfLineCoord q.1 < 4} := by
  rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
  refine ⟨_, ?_, rfl⟩
  show halfLineCoord (halfLineMk (arch b 2)) < 4
  rw [halfLineCoord_mk_of_nonneg (le_trans (by norm_num) (two_thirds_le_arch_height b))]
  have h : ¬1 < arch b 2 := fun h => not_lt.2 hb ((one_lt_arch_height_iff b).1 h)
  linarith

/-- A marked point is not under the window. -/
theorem Site.collar_ne_outWindow {p : MarkedPoint C S.surface} (hp : p ∈ S.marks)
    (a : EuclideanHalfSpace 1) (q : E3) : W.outCollar (a, p.pt) ≠ σ.outWindow W q := fun h =>
  σ.plane_ne hp _ (Prod.ext_iff.1 (W.injective_outCollar h)).2.symm

/-- **The shift lowers the straight ribbons of the legs.** -/
theorem Site.image_coreFigure_leg {Ψ : W.carrier → W.carrier}
    (hΨ : ∀ p : E3, 0 ≤ p 2 → Ψ (σ.outWindow W p) = σ.outWindow W (legShift p))
    (top : Bool) {h : ℝ} (hh : 1 < h)
    (hd : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Ψ
      (σ.outWindow W !₂[0, outward top, h])) :
    (fun z => (⟨Ψ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Ψ z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Ψ z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
      coreFigure (collarLine W.outCollar true) (σ.mark top) (-h) =
      coreFigure (collarLine W.outCollar true) (σ.mark top) (-lower h) := by
  have hlow : 0 < lower h := lower_one ▸ strictMono_lower hh
  have hc := W.isLocalDiffeomorph_outCollar
  have e : -lower (- -h) = -lower h := by rw [neg_neg]
  rw [← e]
  refine image_coreFigure (f := fun v => -lower (-v)) ?_
    (mdifferentiableAt_collarLine hc (by simp [outward]; linarith) _)
    (mdifferentiableAt_collarLine hc (by simp [outward]; linarith) _)
    (((contDiff_lower.differentiable (by simp) _).hasDerivAt.comp (-h)
      (hasDerivAt_neg (-h))).neg) (by simpa using deriv_lower_pos h) ?_
  · have : σ.outWindow W !₂[0, outward top, h] =
        collarLine W.outCollar true (-h, (σ.mark top).pt) := by
      rw [σ.outWindow_eq_collarLine, Site.planePart_leg]
      rfl
    rwa [← this]
  · set a₀ := Site.legFoot top
    have hU : {a : E2 | ∀ u : ℝ, (u • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + planeIncl a) ∈
        nearLeg top} ∈ 𝓝 a₀ := by
      have hopen : IsOpen {a : E2 | |a 0| < 1 / 4 ∧ |a 1 - outward top| < 1 / 10} :=
        (isOpen_Iio.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).inter
          (isOpen_Iio.preimage (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub
            continuous_const).abs))
      filter_upwards [hopen.mem_nhds (show a₀ ∈ _ by simp [a₀, Site.legFoot])] with a ha u
      simpa [nearLeg, planeIncl] using ha
    filter_upwards [prod_mem_nhds (Iio_mem_nhds (show -h < 0 by linarith))
      ((σ.isLocalDiffeomorph_plane.isOpenMap).image_mem_nhds hU)] with ⟨v, y⟩ ⟨hv, a, ha, hy⟩
    subst hy
    set q : E3 := (-v) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) + planeIncl a
    have hq2 : q 2 = -v := by simp [q, planeIncl]
    have hqa : planePart q = a := by
      ext i
      fin_cases i <;> simp [q, planeIncl]
    have e1 : collarLine W.outCollar true (v, σ.plane a) = σ.outWindow W q := by
      rw [σ.outWindow_eq_collarLine, hq2, hqa, neg_neg]
    have e2 : planePart (legShift q) = a ∧ legShift q 2 = lower (-v) := by
      rw [legShift_of_mem_nearLeg (show q ∈ nearLeg top from ha (-v))]
      refine ⟨?_, by simp [hq2]⟩
      rw [← hqa]
      ext i
      fin_cases i <;> simp
    show Ψ (collarLine W.outCollar true (v, σ.plane a)) =
      collarLine W.outCollar true (-lower (-v), σ.plane a)
    rw [e1, hΨ q (by rw [hq2]; linarith [show v < 0 from hv]), σ.outWindow_eq_collarLine, e2.1,
      e2.2]

variable {σ}
variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {T : CobordismGraph (S := R) (S' := S) W} (hpd : σ.IsPushedDown T) (col : Column σ T)

include hpd

/-- **The graph in the support of the shift runs along the arch.** -/
theorem Site.IsPushedDown.exists_arch_of_mem_window {w : W.carrier} (hw : w ∈ T.support)
    {p : E3} (hp : p 2 < 5) (hp0 : 0 ≤ p 2) (he : w = σ.outWindow W p) :
    ∃ b, p = arch b := by
  have h5 : halfLineCoord (halfLineMk (p 2)) < 5 := by rwa [halfLineCoord_mk_of_nonneg hp0]
  subst he
  rcases (hpd.support_iff (halfLineMk (p 2), σ.plane (planePart p)) h5).1 hw with
    ⟨m, hm, e⟩ | ⟨b, hb⟩
  · exact absurd e.symm (σ.plane_ne hm _)
  · exact ⟨b, σ.injOn_outWindow W hp0 (le_trans (by norm_num) (two_thirds_le_arch_height b)) hb⟩

/-- A point of the drawing which the chart takes into the window below height `5` is on the
arch. -/
theorem Site.IsPushedDown.exists_arch_of_chart {y : ℝ × ℝ × ℝ}
    (hy : y ∈ T.diagram.support ∩ openCube) {p : E3} (hp : p 2 < 5) (hp0 : 0 ≤ p 2)
    (he : T.chart col.nonempty_nhd y = σ.outWindow W p) :
    ∃ b : ℝ, b ^ 2 < 19 / 25 ∧ p = arch b ∧ y = col.cube (arch b) ∧
      y = T.diagram.strand col.ribbon (col.time b) := by
  obtain ⟨b, rfl⟩ := hpd.exists_arch_of_mem_window
    (Or.inl (Or.inl (mem_iUnion.2 ⟨_, y, hy, rfl⟩))) hp hp0 he
  have hb := sq_lt_of_arch_height_lt hp
  obtain ⟨hm, hc⟩ := (col.eventually_chart b hp).self_of_nhds
  have hy' : y = col.cube (arch b) :=
    T.injOn_chart _ (T.support_subset_nhd hy) hm (he.trans hc.symm)
  exact ⟨b, hb, rfl, hy', hy'.trans (col.strand_time b hb).1.symm⟩

/-- No coupon comes into the support of the shift in the bordism. -/
theorem Site.IsPushedDown.chart_plaque_notMem (c : Fin T.diagram.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    T.chart col.nonempty_nhd (T.diagram.plaque c q) ∉ σ.shiftRange W := by
  rintro ⟨p, ⟨hp, hp0⟩, e⟩
  obtain ⟨b, -, rfl, hy, -⟩ := hpd.exists_arch_of_chart col
    ⟨Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩), T.diagram.plaque_mem_openCube c q hq⟩
    ((height_le_of_mem_legSupport hp).trans_lt (by norm_num)) hp0 e.symm
  exact col.plaque_ne c q hq _ ((height_le_of_mem_legSupport hp).trans_lt (by norm_num)) hy

/-- The shift in the cube keeps in the open cube the points of the drawing that it keeps, and in
the bordism it is defined at them. -/
theorem Site.IsPushedDown.chart_notMem {Z : Set W.carrier}
    (hZ : Z = σ.outWindow W '' (legSupport ∩ {p | 0 ≤ p 2} ∩ {p | p 2 ≤ 0 ∨ legShift p 2 ≤ 0}))
    {y : ℝ × ℝ × ℝ} (hy : y ∈ T.diagram.support) (hz : col.shift y ∈ openCube)
    (hkept : y ∉ T.diagram.strand col.ribbon ''
      Ioo (col.cut !T.diagram.graph.dir col.ribbon) (col.cut (T.diagram.graph.dir col.ribbon))) :
    y ∈ openCube ∧ T.chart col.nonempty_nhd y ∉ Z := by
  have hcube : y ∈ openCube := by
    by_cases hm : y ∈ col.cube '' legSupport
    · obtain ⟨p, hp, rfl⟩ := hm
      rcases hy with hy | hy
      · obtain ⟨r, u, hu, e⟩ := mem_iUnion.1 hy
        obtain ⟨-, b, -, -, -, he⟩ := col.exists_arch_of_mem hu ⟨p, hp, e.symm⟩
        rw [← e, he]
        exact col.cube_mem_openCube (lt_of_lt_of_le (by norm_num) (two_thirds_le_arch_height b))
      · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 hy
        exact absurd ⟨p, hp, e.symm⟩ (col.plaque_notMem c hq)
    · rwa [col.shift_of_notMem hm] at hz
  refine ⟨hcube, fun hmem => ?_⟩
  rw [hZ] at hmem
  obtain ⟨p, ⟨⟨hp, hp0⟩, hbad⟩, e⟩ := hmem
  obtain ⟨b, hb, rfl, hyc, hys⟩ := hpd.exists_arch_of_chart col ⟨hy, hcube⟩
    ((height_le_of_mem_legSupport hp).trans_lt (by norm_num)) hp0 e.symm
  have hb' : 1 / 2 ≤ b ^ 2 := not_lt.1 fun h => hkept ⟨_, (col.time_mem_iff (b := b)).1.2 h, hys.symm⟩
  obtain ⟨top, htop⟩ := exists_leg hb' hb
  rcases hbad with h | h
  · linarith [two_thirds_le_arch_height b, show arch b 2 ≤ 0 from h]
  · rw [hyc, (col.shift_arch htop).1] at hz
    have h2 : legShift (arch b) 2 = lower (arch b 2) := by
      rw [arch_of_mem_legRange htop, legShift_leg]
      simp
    have hlt : col.height (lower (arch b 2)) < col.height 0 := by
      rw [col.height_zero]
      simpa [Column.cube, windowMap] using hz.2.2
    linarith [col.strictAnti_height.lt_iff_gt.1 hlt, show legShift (arch b) 2 ≤ 0 from h]

end DGGPR.Finger

end
