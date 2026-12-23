import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Blend
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.ChartReindex
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Region

/-!
# Straight data of a chart cut to a straight grid

Let intervals lie over the first times of the fold of a chart, and let critical values which
coincide with those of the chart there make a straight fold in them.  The family cut to these
intervals is all the region of the model, of one colour, so frames and labels read in the chart
give moving data with this family as model patch.  For positive charts the data are those of the
faces, and so are the points.

## Main definitions

* `CobordismLow.Sites.BirthChart.IsStraightCut`: the hypotheses on intervals and critical values.
* `CobordismLow.Sites.BirthChart.IsStraightCut.data`: the data.

## Main results

* `CobordismLow.Sites.BirthChart.IsStraightCut.isModelPatch`: the cut family is their model patch.
* `CobordismLow.Sites.BirthChart.IsStraightCut.agrees_data`, `point_data`: faces.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites.BirthChart

variable {m : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory} {ε : ℝ}
  {σ : StructuredFamily (fieldStructure labelType) m k a} (C : BirthChart ε σ)

/-- Intervals over the first times of the fold at which the members submerse, and critical values
which are straight in them and near their span those of the chart. -/
structure IsStraightCut (G : MovingGrid (Canon.TopologicalSimplex a.len) k)
    (μ : ℝ × Canon.TopologicalSimplex a.len → ℝ) (p q : C(Canon.TopologicalSimplex a.len, ℝ)) :
    Prop where
  /-- The critical values are straight in the intervals. -/
  straight : IsStraightFold G μ p q
  /-- The intervals give a family cut from the given one. -/
  regridding : IsRegridding σ (ContinuousMap.id _) (G.grid (ContinuousMap.id _))
  /-- The span of the first time lies over the fold. -/
  subset : ∀ s, Ioo (G.lo 0 0 s) (G.hi 0 (Fin.last _) s) ⊆ C.foldSet s
  /-- The critical values there are those of the chart. -/
  profile : ∀ s x, x ∈ Ioo (G.lo 0 0 s) (G.hi 0 (Fin.last _) s) →
    (fun y ↦ μ (y, s)) =ᶠ[𝓝 x] fun y ↦ C.profile (y, s)

namespace IsStraightCut

variable {C} {G : MovingGrid (Canon.TopologicalSimplex a.len) k}
  {μ : ℝ × Canon.TopologicalSimplex a.len → ℝ} {p q : C(Canon.TopologicalSimplex a.len, ℝ)}
  (h : C.IsStraightCut G μ p q) {x : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}
include h

/-- Over the span of the first time the critical values are those of the chart. -/
theorem profile_eq {X : ℝ} {s : Canon.TopologicalSimplex a.len}
    (hX : X ∈ Ioo (G.lo 0 0 s) (G.hi 0 (Fin.last _) s)) : μ (X, s) = C.profile (X, s) :=
  (h.profile s X hX).self_of_nhds

/-- The region of the model lies in the domain of the chart. -/
theorem mem_dom (hx : foldTimes ε μ x ∈ G.span x.2) : x ∈ C.dom := by
  have hX : x.1 0 ∈ Ioo (G.lo 0 0 x.2) (G.hi 0 (Fin.last _) x.2) := hx 0
  refine C.mem_dom_of_mem_span (h.subset _ hX) ?_
  rw [← h.profile_eq hX]
  exact h.regridding.mapsTo_box (q := (foldTimes ε μ x, x.2))
    ((MovingGrid.mem_box_grid _ _).2 hx)

/-- The times there are those of the model. -/
theorem times_eq (hx : foldTimes ε μ x ∈ G.span x.2) : (C.map x).2 = foldTimes ε μ x := by
  rw [C.times_eq (h.mem_dom hx), ← h.profile_eq (show x.1 0 ∈ Ioo _ _ from hx 0)]
  rfl

/-- The chart parametrises the cut family by the region of the model. -/
theorem isPatchOf : IsPatchOf (regrid h.regridding).family.total univ
    {x | foldTimes ε μ x ∈ G.span x.2} C.map := by
  have hsub : {x | foldTimes ε μ x ∈ G.span x.2} ⊆ C.dom := fun x hx ↦ h.mem_dom hx
  refine
    { isOpen := ?_
      smooth := C.isPatch.smooth.mono hsub
      injOn := C.isPatch.injOn.mono hsub
      injective_fibreDeriv := fun y hy ↦ C.isPatch.injective_fibreDeriv y (hsub hy)
      image_eq := Set.ext fun z ↦ ?_ }
  · have e : {x | foldTimes ε μ x ∈ G.span x.2} =
        (fun x : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len ↦ (foldTimes ε μ x, x.2)) ⁻¹'
          (G.grid (ContinuousMap.id _)).box :=
      Set.ext fun y ↦ ((MovingGrid.mem_box_grid (D := G) (q := (foldTimes ε μ y, y.2))
        (ContinuousMap.id _)).symm :)
    rw [e]
    exact (IntervalGrid.isOpen_box _).preimage
      ((continuous_foldTimes h.straight.smooth).prodMk continuous_snd)
  · rw [univ_inter]
    refine Iff.trans ?_ (mem_total_regridFamily_iff h.regridding).symm
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(MovingGrid.mem_box_grid _ _).2 ?_, C.point_mem (hsub hy)⟩
      show (inclPoint C.size (C.map y, y.2)).1.2 ∈ G.span (inclPoint C.size (C.map y, y.2)).2
      rw [inclPoint_eq]
      exact (h.times_eq hy).symm ▸ hy
    · rintro ⟨hb, hz⟩
      obtain ⟨y, hy, rfl⟩ : z ∈ (fun y ↦ inclPoint C.size (C.map y, y.2)) '' C.dom := by
        rw [C.isPatch.image_eq]
        exact ⟨trivial, hz⟩
      have hb' : (C.map y).2 ∈ G.span y.2 := by
        have := (MovingGrid.mem_box_grid _ _).1 hb
        simp only [timeParam, inclPoint_eq] at this
        exact this
      rw [C.times_eq hy] at hb'
      refine ⟨y, ?_, rfl⟩
      show foldTimes ε μ y ∈ G.span y.2
      have e : foldTimes ε μ y = ![y.1 0, C.profile (y.1 0, y.2) + ε * y.1 1 ^ 2] := by
        rw [foldTimes, h.profile_eq (show y.1 0 ∈ Ioo _ _ from hb' 0)]
      exact e ▸ hb'

/-- A continuous point of the fold over the box of the cut. -/
theorem exists_foldPoint :
    ∃ c : C(Canon.TopologicalSimplex a.len, ℝ), ∀ s, c s ∈ spanFold G μ s :=
  have hl : IsLevel G (lowerLevel G (1 / 2)) := isLevel_lowerLevel (by norm_num) (by norm_num)
  ⟨⟨_, h.straight.isStarFold.continuous_levelPoint h.straight.smooth hl
      (lowerLevel G (1 / 2)).continuous⟩, fun s ↦ (h.straight.isStarFold.levelPoint_spec hl s).1⟩

/-- All points of the cut family have one colour. -/
theorem exists_colour : ∃ β : Fin m, ∀ γ, γ ≠ β → (regrid h.regridding).family.part γ = ∅ := by
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  set R := {x : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len | foldTimes ε μ x ∈ G.span x.2}
  obtain ⟨c, hc⟩ := h.exists_foldPoint
  have : PreconnectedSpace R := isPreconnected_iff_preconnectedSpace.1
    (h.straight.isPreconnected_region C.sign c hc)
  have hex : ∀ x : R, ∃ γ, C.point x.1 ∈ σ.family.part γ := fun x ↦
    mem_iUnion.1 (C.point_mem (h.mem_dom x.2))
  choose colourAt hcol using hex
  have huniq : ∀ (x : R) γ, C.point x.1 ∈ σ.family.part γ → colourAt x = γ := fun x γ hγ ↦ by
    by_contra hne
    exact Set.disjoint_left.1 (σ.family.disjoint hne) (hcol x) hγ
  have hpt : Continuous fun x : R ↦ C.point x.1 :=
    (continuous_inclPoint _).comp ((C.isPatch.smooth.continuousOn.comp_continuous
      continuous_subtype_val fun x ↦ h.mem_dom x.2).prodMk continuous_subtype_val.snd)
  have hclosed : ∀ γ, IsClosed (colourAt ⁻¹' {γ}) := fun γ ↦ by
    have e : colourAt ⁻¹' {γ} = (fun x : R ↦ C.point x.1) ⁻¹' closure (σ.family.part γ) := by
      refine Set.ext fun x ↦ ⟨fun hx ↦ subset_closure ((show colourAt x = γ from hx) ▸ hcol x),
        fun hx ↦ huniq x γ ((σ.family.isBordismFamily γ).isClosed _ hx ?_)⟩
      show ((C.point x.1).1.2, (C.point x.1).2) ∈ σ.family.intervals.box
      rw [C.point_time, C.point_snd]
      exact C.isPatch.mem_box (h.mem_dom x.2)
    rw [e]
    exact isClosed_closure.preimage hpt
  have hloc : IsLocallyConstant colourAt := IsLocallyConstant.iff_isOpen_fiber.2 fun γ ↦ by
    have e : colourAt ⁻¹' {γ} = (⋃ δ ∈ ({γ}ᶜ : Set (Fin m)), colourAt ⁻¹' {δ})ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, not_exists]
      exact ⟨fun h δ hδ e ↦ hδ (e.symm.trans h), fun h ↦ by_contra fun e ↦ h _ e rfl⟩
    rw [e]
    exact ((Set.toFinite _).isClosed_biUnion fun δ _ ↦ hclosed δ).isOpen_compl
  have s₀ : Nonempty (Canon.TopologicalSimplex a.len) := inferInstance
  obtain ⟨s₀⟩ := s₀
  let x₀ : R := ⟨(![c s₀, 0], s₀), by simpa [R, foldTimes, spanFold] using hc s₀⟩
  refine ⟨colourAt x₀, fun γ hγ ↦ eq_empty_iff_forall_notMem.2 fun z hz ↦ hγ ?_⟩
  obtain ⟨y, hy, rfl⟩ : z ∈ (fun y ↦ inclPoint C.size (C.map y, y.2)) '' R := by
    rw [h.isPatchOf.image_eq]
    exact ⟨trivial, mem_iUnion.2 ⟨γ, hz⟩⟩
  exact (huniq ⟨y, hy⟩ γ hz.2).symm.trans (hloc.apply_eq_of_preconnectedSpace _ _)

/-- The colour of the cut family. -/
def colour : Fin m := h.exists_colour.choose

/-- The other parts of the cut family are empty. -/
theorem part_eq_empty {γ : Fin m} (hγ : γ ≠ h.colour) :
    (regrid h.regridding).family.part γ = ∅ :=
  h.exists_colour.choose_spec γ hγ

/-- The moving data read in the chart. -/
def data : BirthData (Canon.TopologicalSimplex a.len) k m ε :=
  BirthData.ofStraight C.sign h.straight h.colour C.frame C.tag
    (C.continuousOn_frame.mono fun _ hx ↦ h.mem_dom hx)
    (C.continuousOn_tag.mono fun _ hx ↦ h.mem_dom hx) fun x hx ↦ by
      rw [(h.profile x.2 _ (show x.1 0 ∈ Ioo _ _ from hx 0)).iteratedDeriv_eq 2]
      exact C.isAligned (h.mem_dom hx)

/-- **The cut family is the model patch of its data.** -/
theorem isModelPatch : IsModelPatch (regrid h.regridding) C.map h.data where
  isPatch := h.isPatchOf
  grid := rfl
  times _ hx := h.times_eq hx
  coords x hx := by
    have hv : coordinateValue (regrid h.regridding) C.map x = coordinateValue σ C.map x := by
      rw [h.isPatchOf.coordinateValue_eq hx, C.isPatch.coordinateValue_eq (h.mem_dom hx)]
      rfl
    refine ⟨funext fun j ↦ ?_, congrArg Prod.snd hv⟩
    show coordinateFrame (regrid h.regridding) C.map x j = coordinateFrame σ C.map x j
    unfold coordinateFrame
    rw [hv]
  colour _ hγ := h.part_eq_empty hγ

end IsStraightCut

/-! ### Faces -/

section Faces

variable {C} {τ : StructuredFamily (fieldStructure labelType) m k b} {C' : BirthChart ε τ}
  {f : b ⟶ a} {G : MovingGrid (Canon.TopologicalSimplex a.len) k}
  {μ : ℝ × Canon.TopologicalSimplex a.len → ℝ} {p q : C(Canon.TopologicalSimplex a.len, ℝ)}
  {G' : MovingGrid (Canon.TopologicalSimplex b.len) k}
  {μ' : ℝ × Canon.TopologicalSimplex b.len → ℝ} {p' q' : C(Canon.TopologicalSimplex b.len, ℝ)}
  (h : C.IsStraightCut G μ p q) (h' : C'.IsStraightCut G' μ' p' q')
  (hτ : τ = σ.reindex some (fun _ ↦ OrderHom.id) f)
  (hC : C.IsPositive) (hC' : C'.IsPositive)
include h' hτ hC hC'

/-- The points of positive charts agree on faces over the cut family. -/
theorem IsStraightCut.point_data (u : Fin 2 → ℝ) (s : Canon.TopologicalSimplex b.len)
    (hu : foldTimes ε μ' (u, s) ∈ G'.span s) :
    inclLinear 2 C'.size (C'.map (u, s)) =
      inclLinear 2 C.size (C.map (u, Canon.TopologicalSimplex.map f s)) := by
  obtain ⟨-, hp, -⟩ := C.point_eq_reindex f hτ C' hC hC' (q := (u, s)) (h'.mem_dom hu)
    (h'.subset s (show u 0 ∈ Ioo _ _ from hu 0))
  simpa [point, inclPoint_eq] using hp

variable (hG : G' = G.comap (Canon.TopologicalSimplex.map f))
  (hμ : ∀ x s, μ' (x, s) = μ (x, Canon.TopologicalSimplex.map f s))
include h hG hμ

/-- **The data of positive charts agree on faces.** -/
theorem IsStraightCut.agrees_data :
    h'.data.Agrees (h.data.comap (Canon.TopologicalSimplex.map f)) where
  colour := by
    -- a point of the fold has both colours
    obtain ⟨c, hc⟩ := h'.exists_foldPoint
    obtain ⟨s⟩ : Nonempty (Canon.TopologicalSimplex b.len) := inferInstance
    set t := Canon.TopologicalSimplex.map f s with ht
    have hu : foldTimes ε μ' (![c s, 0], s) ∈ G'.span s := by
      simpa [foldTimes, spanFold] using hc s
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 (h'.isPatchOf.mem_inter (q := (![c s, 0], s)) hu).2
    have hu' : foldTimes ε μ (![c s, 0], t) ∈ G.span t := by
      subst hG
      have := hu
      simp only [foldTimes, hμ] at this
      exact this
    obtain ⟨δ, hδ⟩ := mem_iUnion.1 (h.isPatchOf.mem_inter (q := (![c s, 0], t)) hu').2
    have e₁ : γ = h'.colour := by
      by_contra hne
      rw [h'.part_eq_empty hne] at hγ
      exact hγ
    have e₂ : δ = h.colour := by
      by_contra hne
      rw [h.part_eq_empty hne] at hδ
      exact hδ
    show h.colour = h'.colour
    rw [← e₁, ← e₂]
    -- the parts of the reindexed family are those of the given one
    by_contra hne
    have hp : C.point (![c s, 0], t) ∈ σ.family.part γ := by
      have hγ₂ : C'.point (![c s, 0], s) ∈ τ.family.part γ := hγ.2
      obtain ⟨-, hpt, -⟩ := C.point_eq_reindex f hτ C' hC hC'
        (q := (![c s, 0], s)) (h'.mem_dom hu) (h'.subset s (show (![c s, 0] : Fin 2 → ℝ) 0 ∈
          Ioo _ _ from hu 0))
      subst hτ
      have hr := (σ.family.mem_reindex_part_iff f).1 hγ₂
      have e : ((C'.point (![c s, 0], s)).1,
          Canon.TopologicalSimplex.map f (C'.point (![c s, 0], s)).2) = C.point (![c s, 0], t) := by
        rw [C'.point_snd]
        exact Prod.ext hpt (C.point_snd (q := (![c s, 0], t))).symm
      exact e ▸ hr
    exact Set.disjoint_left.1 (σ.family.disjoint hne) hδ.2 hp
  grid := hG.symm
  profile x s := (hμ x s).symm
  coords u s hu := by
    obtain ⟨-, -, hF, hT⟩ := C.point_eq_reindex f hτ C' hC hC' (q := (u, s)) (h'.mem_dom hu)
      (h'.subset s (show u 0 ∈ Ioo _ _ from hu 0))
    exact ⟨hF.symm, hT.symm⟩

end Faces

end CobordismLow.Sites.BirthChart
