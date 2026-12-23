/-
Another picture drawn in a cube of a bordism, in the chart of a ribbon graph.
-/
import Canon.DGGPR.Proofs.Local.Redraw
import Canon.Lemmas.DGGPR.ColumnMaps
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherNotions.CubeReplace.Exists
import Canon.Lemmas.RibbonGraph.CollarPush
import Canon.Lemmas.RibbonGraph.PositiveDerivative
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# Another picture drawn in a cube

The chart of a ribbon graph in a bordism contains an oriented cube without a thin layer at its
faces, and in this layer the graph consists of vertical segments.  Then any picture between the same
boundaries can be drawn in the cube in place of the contents, in the same chart.

## Main definitions

* `DGGPR.CobordismGraph.Draws`: a map of space that draws a part of a cube in the chart of a graph.

## Main results

* `DGGPR.CobordismGraph.exists_redrawn`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter

noncomputable section

universe v u

namespace DGGPR.CobordismGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {T : CobordismGraph (S := S) (S' := S') W} {h : T.nhd.Nonempty} {β : ℝ × ℝ × ℝ → W.carrier}
  {P : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {N : Set (ℝ × ℝ × ℝ)}

/-- The map `P` of space draws the part `N` of the cube `β` in the chart of the graph `T`. -/
structure Draws (T : CobordismGraph (S := S) (S' := S') W) (h : T.nhd.Nonempty)
    (β : ℝ × ℝ × ℝ → W.carrier) (P : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (N : Set (ℝ × ℝ × ℝ)) : Prop where
  contDiff : ContDiff ℝ ∞ P
  eventually {p : ℝ × ℝ × ℝ} (hp : p ∈ N) :
    ∀ᶠ q in 𝓝 p, P q ∈ T.nhd ∧ P q ∈ openCube ∧ T.chart h (P q) = β q

namespace Draws

variable (hD : T.Draws h β P N)
include hD

/-- The map draws the points. -/
theorem mem {p : ℝ × ℝ × ℝ} (hp : p ∈ N) :
    P p ∈ T.nhd ∧ P p ∈ openCube ∧ T.chart h (P p) = β p :=
  (hD.eventually hp).self_of_nhds

theorem differentiable : Differentiable ℝ P :=
  hD.contDiff.differentiable (by simp)

/-- The map preserves the orientation. -/
theorem det_pos (hβ : IsOrientedCube W.orientation β) {p : ℝ × ℝ × ℝ} (hp : p ∈ N) :
    0 < det3 (fderiv ℝ P p (1, 0, 0)) (fderiv ℝ P p (0, 1, 0)) (fderiv ℝ P p (0, 0, 1)) := by
  refine det3_fderiv_pos_of_preservesAt_space (.of_comp_left (T.preservesAt_chart h _ (hD.mem hp).1)
    ((hβ.2.1 p).congr_of_eventuallyEq ((hD.eventually hp).mono fun q hq => hq.2.2.symm))
    (T.mdifferentiableAt_chart h (hD.mem hp).1) (hD.differentiable p).mdifferentiableAt)

/-- The image of a coloured point in the chart is its image in the cube. -/
theorem pushPoint_eq {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z.1 ∈ N) :
    pushPoint (T.chart h) (P z.1, fderiv ℝ P z.1 z.2.1, fderiv ℝ P z.1 z.2.2.1, z.2.2.2) =
      pushPoint β z :=
  (pushPoint_comp z (T.mdifferentiableAt_chart h (hD.mem hz).1) (hD.differentiable _)).symm.trans
    (pushPoint_congr z ((hD.eventually hz).mono fun _ hq => hq.2.2))

/-- The map is injective on the part. -/
theorem injOn (hβ : IsOrientedCube W.orientation β) (hN : N ⊆ Icc 0 1) : InjOn P N :=
  fun p hp q hq e => hβ.2.2 (hN hp) (hN hq) (by rw [← (hD.mem hp).2.2, e, (hD.mem hq).2.2])

/-- Over an image point lie the images of coloured points only. -/
theorem exists_eq (hβ : IsOrientedCube W.orientation β) {p : ℝ × ℝ × ℝ} (hp : p ∈ N)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z.1 = P p) :
    ∃ y : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, y.1 = p ∧
      (P y.1, fderiv ℝ P y.1 y.2.1, fderiv ℝ P y.1 y.2.2.1, y.2.2.2) = z := by
  have hs : Function.Surjective (fderiv ℝ P p) :=
    LinearMap.surjective_of_injective (f := (fderiv ℝ P p).toLinearMap)
      (injective_of_det3_pos _ (hD.det_pos hβ hp))
  obtain ⟨u, hu⟩ := hs z.2.1
  obtain ⟨v, hv⟩ := hs z.2.2.1
  exact ⟨(p, u, v, z.2.2.2), rfl, by simp only [hu, hv, ← hz]⟩

/-- The map is injective on coloured points. -/
theorem eq_of_eq (hβ : IsOrientedCube W.orientation β) (hN : N ⊆ Icc 0 1)
    {y z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hy : y.1 ∈ N) (hz : z.1 ∈ N)
    (e : (P y.1, fderiv ℝ P y.1 y.2.1, fderiv ℝ P y.1 y.2.2.1, y.2.2.2) =
      (P z.1, fderiv ℝ P z.1 z.2.1, fderiv ℝ P z.1 z.2.2.1, z.2.2.2)) : y = z := by
  have e1 := hD.injOn hβ hN hy hz (congrArg Prod.fst e)
  obtain ⟨A, hA, -⟩ := hβ.2.1 y.1
  exact eq_of_pushPoint_eq
    ((hD.pushPoint_eq hy).symm.trans ((congrArg (pushPoint _) e).trans (hD.pushPoint_eq hz))) e1
    fun v w hvw => A.injective (by rw [hA, hA, hvw])

variable {E : Figure C} {rest : BordismFigure C W.carrier}

/-- The drawing shows the coloured points of the contents of the cube. -/
theorem mem_diagram_iff (hβ : IsOrientedCube W.orientation β) (hN : N ⊆ Icc 0 1)
    (hE : ∀ z ∈ E.1, z.1 ∈ Icc 0 1) (h₁ : ∀ z ∈ rest.1, z.1 ∉ β '' Icc 0 1)
    (hT : T.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) β E)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z.1 ∈ N) :
    (P z.1, fderiv ℝ P z.1 z.2.1, fderiv ℝ P z.1 z.2.2.1, z.2.2.2) ∈ T.diagram.figure.1 ↔
      z ∈ E.1 := by
  constructor
  · intro h
    have h' : pushPoint β z ∈ T.figure.1 :=
      (T.mem_figure_fst_iff _).2 ⟨_, _, h, (hD.mem hz).2.1, hD.pushPoint_eq hz⟩
    rw [hT] at h'
    rcases h' with h' | ⟨y, hy, e⟩
    · exact absurd (mem_image_of_mem β (hN hz)) (h₁ _ h')
    · have e1 : y.1 = z.1 := hβ.2.2 (hE y hy) (hN hz) (congrArg Sigma.fst e)
      obtain ⟨A, hA, -⟩ := hβ.2.1 y.1
      rwa [← eq_of_pushPoint_eq e e1 fun v w hvw => A.injective (by rw [hA, hA, hvw])]
  · intro h
    have h' : pushPoint β z ∈ T.figure.1 := by
      rw [hT]
      exact Or.inr ⟨z, h, rfl⟩
    obtain ⟨_, w, hw, hwc, e⟩ := (T.mem_figure_fst_iff _).1 h'
    rwa [← T.pushPoint_inj _ (T.mem_nhd_of_mem_figure hw hwc) (hD.mem hz).1
      (e.trans (hD.pushPoint_eq hz).symm)]

/-- A coupon of the drawing that meets the part is a coupon of the contents of the cube. -/
theorem coupon_mem (hN : N ⊆ Icc 0 1) {K : Set (ℝ × ℝ × ℝ)}
    (hK : K ⊆ N) (hE : ∀ w ∈ E.2, ∀ q, w.1 q ∈ K)
    (h₂ : ∀ w ∈ rest.2, Disjoint (range w.1) (β '' Icc 0 1))
    (hT : T.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) β E)
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ T.diagram.figure.2) {q₀ : unitSquare}
    (hq₀ : w.1 q₀ ∈ P '' N) (q : unitSquare) : w.1 q ∈ P '' K := by
  have h' : (T.chart h ∘ w.1, w.2) ∈ T.figure.2 :=
    (T.mem_figure_snd_iff _).2 ⟨h, w, hw, rfl, .refl _⟩
  rw [hT] at h'
  rcases h' with h' | ⟨w₀, hw₀, -, hs⟩
  · obtain ⟨p, hp, e⟩ := hq₀
    refine absurd (mem_image_of_mem β (hN hp)) (disjoint_left.1 (h₂ _ h') ⟨q₀, ?_⟩)
    rw [← (hD.mem hp).2.2, e]
    rfl
  · obtain ⟨q', hq'⟩ := hs.range_eq.subset (mem_range_self q)
    have hm := hE w₀ hw₀ q'
    refine ⟨_, hm, T.injOn_chart h (hD.mem (hK hm)).1 (T.mem_nhd_of_mem_coupon hw q) ?_⟩
    exact (hD.mem (hK hm)).2.2.trans hq'

end Draws

variable {X Y : Boundary C} {F : Diagram X Y} {E : Figure C} {rest : BordismFigure C W.carrier}
  {η : ℝ} {b : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **Another picture drawn in a cube.** -/
theorem exists_redrawn (hβ : IsOrientedCube W.orientation β) (hη : 0 < η)
    (hD : T.Draws h β P (innerCube η)) (hE : E.IsStraightOff X Y (2 * η))
    (hEI : ∀ z ∈ E.1, z.1 ∈ Icc 0 1) (h₁ : ∀ z ∈ rest.1, z.1 ∉ β '' Icc 0 1)
    (h₂ : ∀ w ∈ rest.2, Disjoint (range w.1) (β '' Icc 0 1))
    (hT : T.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) β E)
    (hF : F.figure.IsStraightOff X Y (2 * η)) (hb : IsCollarPush F.figure η b)
    (hup : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => P (F.plaque c q)) q (0, 1)).2.2) :
    ∃ T' : CobordismGraph (S := S) (S' := S') W,
      T'.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) β F.figure := by
  have hN : innerCube η ⊆ Icc 0 1 := (innerCube_subset_openCube hη).trans openCube_subset_Icc
  have hN2 : innerCube (2 * η) ⊆ innerCube η := innerCube_subset_innerCube (by linarith)
  have hbN : ∀ {x}, x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 → b x ∈ innerCube η := fun hx =>
    hb.image_eq.subset (mem_image_of_mem b hx)
  have hΦ : ContDiff ℝ ∞ (P ∘ b) := hD.contDiff.comp hb.contDiff
  have hcube : P ∘ b '' Icc 0 1 = P '' innerCube η := by rw [image_comp, hb.image_eq]
  have hmap : F.figure.map (P ∘ b) =
      Figure.map P ({z | z ∈ F.figure.1 ∧ z.1 ∈ innerCube η}, F.figure.2) := by
    rw [← hb.map_eq, Figure.map_map (hb.contDiff.differentiable (by simp)) hD.differentiable]
  have hEF : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1 ∈ Icc 0 1 →
      z.1 ∉ innerCube (2 * η) → (z ∈ E.1 ↔ z ∈ F.figure.1) := fun z h h' =>
    (hE.1 z h h').trans (hF.1 z h h').symm
  have hbid : ∀ {x}, b x ∈ innerCube (2 * η) → b x = x := fun hx => hb.injective (hb.apply_eq hx)
  set G : Figure C := ({z | z ∈ F.figure.1 ∧ z.1 ∈ innerCube η}, F.figure.2) with hG
  obtain ⟨D', hD'⟩ : ∃ D' : Diagram T.bottom T.top, D'.figure =
      ({z | z ∈ T.diagram.figure.1 ∧ z.1 ∉ P '' innerCube η} ∪ (G.map P).1,
        {w | w ∈ T.diagram.figure.2 ∧ Disjoint (range w.1) (P '' innerCube η)} ∪ (G.map P).2) := by
    rw [← hcube, ← hmap]
    refine FurtherNotions.CubeReplace.exists_replaced_of_germ hΦ
      ((hD.injOn hβ hN).comp hb.injective.injOn fun x hx => hbN hx)
      (fun x hx => (hD.mem (hbN hx)).2.1) (fun x hx => ?_) T.diagram F (fun top a ha => ?_)
      (fun z hz hz' => ?_) (fun w hw => ?_) fun c q hq => ?_
    · rw [fderiv_comp x (hD.differentiable _) (hb.contDiff.differentiable (by simp) x)]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
      rw [det3_map]
      exact mul_pos (hD.det_pos hβ (hbN hx)) (hb.det_pos x)
    · have hg := FurtherNotions.CubeReplace.Data.mem_Icc_of_mem_pts ha
      set g : ℝ × ℝ × ℝ := (a.1.1, a.1.2, level top) with hgdef
      have hbg := hbN hg
      have hbg' : b g ∉ innerCube (2 * η) := fun h => by
        have h' := (innerCube_subset_openCube (by linarith) (hbid h ▸ h)).2
        cases top <;> simp [hgdef, level] at h'
      have hloc : Filter.map P (𝓝 (b g)) = 𝓝 ((P ∘ b) g) :=
        (hD.contDiff.contDiffAt.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
          (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1
            (injective_of_det3_pos _ (hD.det_pos hβ hbg))))
      rw [← hloc, eventually_map]
      filter_upwards [(isCompact_innerCube (2 * η)).isClosed.isOpen_compl.mem_nhds hbg',
        isOpen_openCube.mem_nhds (innerCube_subset_openCube hη hbg), hD.eventually hbg]
        with p hp1 hp2 hp3 z hz
      have hpN : P p ∈ P '' innerCube η → p ∈ innerCube η := by
        rintro ⟨p', hp', e⟩
        have e' := hβ.2.2 (hN hp') (openCube_subset_Icc hp2)
          ((hD.mem hp').2.2.symm.trans ((congrArg _ e).trans hp3.2.2))
        exact e' ▸ hp'
      rw [hcube, hmap]
      by_cases h : p ∈ innerCube η
      · obtain ⟨y, rfl, rfl⟩ := hD.exists_eq hβ h hz
        rw [hD.mem_diagram_iff hβ hN hEI h₁ hT h, hEF y (hN h) hp1]
        refine ⟨fun hy => ⟨y, ⟨hy.1, h⟩, rfl⟩, ?_⟩
        rintro ⟨y', hy', e⟩
        exact ⟨hD.eq_of_eq hβ hN hy'.2 h e ▸ hy'.1, mem_image_of_mem P h⟩
      · refine iff_of_false (fun h' => h (hpN h'.2)) ?_
        rintro ⟨y', hy', e⟩
        exact h (hpN ⟨y'.1, hy'.2, (congrArg Prod.fst e).trans hz⟩)
    · obtain ⟨x, hx, e⟩ := hz'
      by_cases hx2 : b x ∈ innerCube (2 * η)
      · exact Or.inl ⟨x, innerCube_subset_openCube (by linarith) (hbid hx2 ▸ hx2), e⟩
      obtain ⟨y, hy, rfl⟩ := hD.exists_eq hβ (hbN hx) e.symm
      rw [hD.mem_diagram_iff hβ hN hEI h₁ hT (hy ▸ hbN hx),
        hEF y (hN (hy ▸ hbN hx)) (hy ▸ hx2)] at hz
      obtain ⟨y', hy', rfl⟩ : y ∈ (F.figure.map b).1 := by
        rw [hb.map_eq]
        exact ⟨hz, hy ▸ hbN hx⟩
      obtain rfl := hb.injective hy
      rcases mem_openCube_or_face F (F.fst_mem_support_of_mem_figure hy') with h | ⟨top, a, ha, h⟩
      · exact Or.inl ⟨_, h, rfl⟩
      · exact Or.inr ⟨top, a, ha, congrArg (P ∘ b) h⟩
    · by_cases hw' : ∀ q, w.1 q ∉ P ∘ b '' Icc 0 1
      · exact Or.inl hw'
      push Not at hw'
      obtain ⟨q₀, hq₀⟩ := hw'
      rw [hcube] at hq₀
      refine Or.inr fun q => ?_
      obtain ⟨p, hp, e⟩ := hD.coupon_mem hN hN2 (fun w hw q => interior_subset (hE.2 w hw q)) h₂ hT
        hw hq₀ q
      exact ⟨p, innerCube_subset_openCube (by linarith) hp, (congrArg P (hb.apply_eq hp)).trans e⟩
    · have he : (fun q => (P ∘ b) (F.plaque c q)) =ᶠ[𝓝 q] fun q => P (F.plaque c q) := by
        filter_upwards [(F.plaque_contDiff c).continuous.continuousAt.eventually
          (isOpen_interior.mem_nhds (hF.2 _ ⟨c, rfl⟩ ⟨q, hq⟩))] with q hq
        exact congrArg P (hb.apply_eq (interior_subset hq))
      rw [he.fderiv_eq]
      exact hup c q hq
  have hF2 : ∀ w ∈ F.figure.2, ∀ q, w.1 q ∈ innerCube η := fun w hw q =>
    hN2 (interior_subset (hF.2 w hw q))
  have hsupp : D'.support ∩ openCube ⊆ T.nhd := by
    refine support_inter_subset D' (fun z hz hzc => ?_) fun w hw q => ?_
    · rw [hD'] at hz
      rcases hz with hz | ⟨y, hy, rfl⟩
      exacts [T.mem_nhd_of_mem_figure hz.1 hzc, (hD.mem hy.2).1]
    · rw [hD'] at hw
      rcases hw with hw | ⟨w, hw, rfl⟩
      exacts [T.mem_nhd_of_mem_coupon hw.1 q, (hD.mem (hF2 w hw q)).1]
  refine ⟨T.redraw D' hsupp, Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)⟩
  · rw [(T.redraw D' hsupp).mem_figure_fst_iff]
    constructor
    · rintro ⟨h', w, hw, hwc, rfl⟩
      rw [show (T.redraw D' hsupp).diagram.figure = _ from hD'] at hw
      rcases hw with ⟨hw, hwn⟩ | ⟨y, hy, rfl⟩
      · have hz : pushPoint (T.chart h') w ∈ T.figure.1 :=
          (T.mem_figure_fst_iff _).2 ⟨h', w, hw, hwc, rfl⟩
        rw [hT] at hz
        rcases hz with hz | ⟨y, hy, e⟩
        · exact Or.inl hz
        · have hyn : y.1 ∉ innerCube η := fun hn => hwn ⟨y.1, hn, T.injOn_chart h (hD.mem hn).1
            (T.mem_nhd_of_mem_figure hw hwc) ((hD.mem hn).2.2.trans (congrArg Sigma.fst e))⟩
          exact Or.inr ⟨y, (hEF y (hEI y hy) fun hn => hyn (hN2 hn)).1 hy, e⟩
      · exact Or.inr ⟨y, hy.1, (hD.pushPoint_eq hy.2).symm⟩
    · rintro (hz | ⟨y, hy, rfl⟩)
      · have hz' : z ∈ T.figure.1 := by
          rw [hT]
          exact Or.inl hz
        obtain ⟨h', w, hw, hwc, rfl⟩ := (T.mem_figure_fst_iff _).1 hz'
        refine ⟨h', w, hD'.ge.1 (Or.inl ⟨hw, ?_⟩), hwc, rfl⟩
        rintro ⟨p, hp, e⟩
        exact h₁ _ hz ⟨p, hN hp, (hD.mem hp).2.2.symm.trans (congrArg _ e)⟩
      · by_cases hyn : y.1 ∈ innerCube η
        · exact ⟨h, _, hD'.ge.1 (Or.inr ⟨y, ⟨hy, hyn⟩, rfl⟩), (hD.mem hyn).2.1,
            hD.pushPoint_eq hyn⟩
        · have hyI := F.mem_Icc_of_mem_figure.1 y hy
          have hz : pushPoint β y ∈ T.figure.1 := by
            rw [hT]
            exact Or.inr ⟨y, (hEF y hyI fun hn => hyn (hN2 hn)).2 hy, rfl⟩
          obtain ⟨h', w, hw, hwc, e⟩ := (T.mem_figure_fst_iff _).1 hz
          refine ⟨h', w, hD'.ge.1 (Or.inl ⟨hw, ?_⟩), hwc, e⟩
          rintro ⟨p, hp, e'⟩
          have e'' := hβ.2.2 (hN hp) hyI
            ((hD.mem hp).2.2.symm.trans ((congrArg _ e').trans (congrArg Sigma.fst e)))
          exact hyn (e'' ▸ hp)
  · have hco : ∀ w ∈ F.figure.2, T.chart h ∘ P ∘ w.1 = β ∘ w.1 := fun w hw =>
      funext fun q => (hD.mem (hF2 w hw q)).2.2
    rw [(T.redraw D' hsupp).mem_figure_snd_iff]
    constructor
    · rintro ⟨h', w₀, hw₀, e, hs⟩
      rw [show (T.redraw D' hsupp).diagram.figure = _ from hD'] at hw₀
      rcases hw₀ with ⟨hw₀, hwn⟩ | ⟨w₁, hw₁, rfl⟩
      · have hw : w ∈ T.figure.2 := (T.mem_figure_snd_iff _).2 ⟨h', w₀, hw₀, e, hs⟩
        rw [hT] at hw
        rcases hw with hw | ⟨w₁, hw₁, -, hs₁⟩
        · exact Or.inl hw
        · let q₀ : unitSquare := ⟨0, ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
          have hm := hN2 (interior_subset (hE.2 w₁ hw₁ q₀))
          obtain ⟨q, hq⟩ := (hs₁.range_eq.symm.trans hs.range_eq).subset (mem_range_self q₀)
          refine absurd ⟨_, hm, T.injOn_chart h (hD.mem hm).1 (T.mem_nhd_of_mem_coupon hw₀ q) ?_⟩
            (disjoint_left.1 hwn (mem_range_self q))
          exact (hD.mem hm).2.2.trans hq.symm
      · exact Or.inr ⟨w₁, hw₁, e, hco w₁ hw₁ ▸ hs⟩
    · rintro (hw | ⟨w₁, hw₁, e, hs⟩)
      · have hw' : w ∈ T.figure.2 := by
          rw [hT]
          exact Or.inl hw
        obtain ⟨h', w₀, hw₀, e, hs⟩ := (T.mem_figure_snd_iff _).1 hw'
        refine ⟨h', w₀, hD'.ge.2 (Or.inl ⟨hw₀, disjoint_left.2 ?_⟩), e, hs⟩
        rintro _ ⟨q, rfl⟩ ⟨p, hp, e'⟩
        exact disjoint_left.1 (h₂ w hw) (hs.range_eq.ge (mem_range_self q))
          ⟨p, hN hp, (hD.mem hp).2.2.symm.trans (congrArg _ e')⟩
      · exact ⟨h, _, hD'.ge.2 (Or.inr ⟨w₁, hw₁, rfl⟩), e, (hco w₁ hw₁).symm ▸ hs⟩

end DGGPR.CobordismGraph

end
