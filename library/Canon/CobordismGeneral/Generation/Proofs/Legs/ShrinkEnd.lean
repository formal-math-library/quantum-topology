import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisBirth
import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkChartStages
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarMarks
import Canon.CobordismGeneral.Generation.Proofs.Star.AxisData

/-!
# The end of the shrink of a star family

At scale zero the shrink of a star family sees only the data along its axis: the frames and labels
there, the differential of the chart across it and the second derivative of the last time across
it, multiplied by the factor.  With the profile continued to all of the line and these data taken
at a retraction of the times onto the fold, these form a model with data along the axis, and the
family of the last stage is the family of this model.  The model is in the coordinates of the
chart.

## Main definitions

* `CobordismGeneral.Generation.BirthChart.foldTime`: the retraction of the times onto the fold.
* `CobordismGeneral.Generation.BirthChart.IsEndFactor`: large factors for all pairs of the span.
* `CobordismGeneral.Generation.BirthChart.axisColour`: the colour of the axis over the span.
* `CobordismGeneral.Generation.BirthChart.shrinkEnd`: the model.

## Main results

* `CobordismGeneral.Generation.BirthChart.isAxisModel_shrinkEnd`: it is a model.
* `CobordismGeneral.Generation.BirthChart.shrinkFamily_eq_family`: the end of the shrink is its
  family.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (value)
open CobordismLow.Sites (windowCutoff windowCutoff_eq_one windowCutoff_eq_zero
  isSmoothAlongFibres_windowCutoff)
open CobordismLow.DimensionTwo (zoom zoom_zero fibreDeriv_zoom_zero)
open CobordismGeneral.Sites (gridOf IsPatchOf coordinateFrame coordinateValue)
open scoped Topology ContDiff

noncomputable section

-- The second derivatives are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

/-- The rows of a model are the timed rows. -/
theorem axisRows_eq_rowPart {j : ℕ} (p : Fin (j + 2)) (u : Coord (j + 2)) {r : Fin (j + 1)}
    (hr : (r : ℕ) < j) : axisRows p u r = rowPart p u r.castSucc := by
  rcases le_or_gt j ((r : ℕ) + p) with h | h
  · rw [axisRows_apply_of_le _ _ h, rowPart_apply p (r := r.castSucc) hr h]
    rfl
  · rw [axisRows_apply_of_lt _ _ h,
      rowPart_of_not p (r := r.castSucc) fun e ↦ h.not_ge e.2]

/-- At scale zero the rescaled function is half the second derivative across the axis. -/
theorem axisZoom_zero {N : ℕ} {P : Type} [TopologicalSpace P] (p : Fin N) {F : Coord N × P → ℝ}
    (hF : IsSmoothAlongFibres F univ) (u : Coord N) (s : P) :
    axisZoom p F (u, s, 0) =
      2⁻¹ * fibreDeriv (fibreDeriv F) (Pi.single p (u p), s) (axisCross p u) (axisCross p u) := by
  rw [axisZoom, zoom_zero, fibreDeriv_fibreDeriv_axisSlice p hF]
  simp

/-- At scale zero a point is free critical when the second derivative pairs it to zero with the
directions without a time. -/
theorem fibreDeriv_axisZoom_zero {N : ℕ} {P : Type} [TopologicalSpace P] (p : Fin N)
    {F : Coord N × P → ℝ} (hF : IsSmoothAlongFibres F univ) (u : Coord N) (s : P) {v : Coord N}
    (hv : v p = 0) :
    fibreDeriv (axisZoom p F) (u, s, 0) v =
      fibreDeriv (fibreDeriv F) (Pi.single p (u p), s) (axisCross p u) v := by
  rw [fibreDeriv_axisZoom_cross p hF u s 0 hv,
    fibreDeriv_zoom_zero (isSmoothAlongFibres_axisSlice p hF),
    fibreDeriv_fibreDeriv_axisSlice p hF, axisCross_eq_self p hv]
  simp

namespace BirthChart

variable {j m : ℕ} {k : Fin (j + 2) → ℕ} {a : SimplexCategory} {p : Fin (j + 2)}
  {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
  (C : BirthChart p Q σ)

/-! ### The retraction of the times onto the fold -/

/-- The times pulled back to the centre outside the points at one twelfth, and kept between those
at one eighth. -/
def foldTime (z : ℝ × Canon.TopologicalSimplex a.len) : ℝ :=
  C.starProfile.centre z.2 +
    windowCutoff (C.starProfile.lowerPoint (1 / 12) (by norm_num) (by norm_num))
      (C.starProfile.lowerPoint (1 / 8) (by norm_num) (by norm_num))
      (C.starProfile.upperPoint (1 / 8) (by norm_num) (by norm_num))
      (C.starProfile.upperPoint (1 / 12) (by norm_num) (by norm_num)) z *
      (z.1 - C.starProfile.centre z.2)

/-- The retraction is smooth along fibres. -/
theorem isSmoothAlongFibres_foldTime : IsSmoothAlongFibres C.foldTime univ :=
  IsSmoothAlongFibres.comp_contDiff (g := fun w : ℝ × ℝ × ℝ ↦ w.2.1 + w.2.2 * (w.1 - w.2.1))
    (by fun_prop) ((IsSmoothAlongFibres.of_contDiff (g := fun x : ℝ ↦ x) contDiff_id).prodMk
      ((IsSmoothAlongFibres.of_contDiff_param (g := fun w : ℝ × ℝ ↦ w.2) contDiff_snd
        C.starProfile.centre.continuous univ).prodMk
          (isSmoothAlongFibres_windowCutoff (C.starProfile.lowerPoint_lt (by norm_num))
            (C.starProfile.upperPoint_lt (by norm_num))))) isOpen_univ

/-- The retraction takes its values in the fold. -/
theorem foldTime_mem (z : ℝ × Canon.TopologicalSimplex a.len) :
    C.foldTime z ∈ C.foldSet z.2 := by
  obtain ⟨X, s⟩ := z
  have hc : C.starProfile.centre s ∈ C.foldSet s := (C.starProfile.lowerPoint_spec _ _ s).1
  have hw : windowCutoff (C.starProfile.lowerPoint (1 / 12) (by norm_num) (by norm_num))
      (C.starProfile.lowerPoint (1 / 8) (by norm_num) (by norm_num))
      (C.starProfile.upperPoint (1 / 8) (by norm_num) (by norm_num))
      (C.starProfile.upperPoint (1 / 12) (by norm_num) (by norm_num)) (X, s) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  by_cases hX : X ∈ Ioo (C.starProfile.lowerPoint (1 / 12) (by norm_num) (by norm_num) s)
      (C.starProfile.upperPoint (1 / 12) (by norm_num) (by norm_num) s)
  · have hX' : X ∈ C.foldSet s := C.Icc_subset_foldSet (C.starProfile.lowerPoint_spec _ _ s).1
      (C.starProfile.upperPoint_spec _ _ s).1 (Ioo_subset_Icc_self hX)
    have hoc : OrdConnected (C.foldSet s) :=
      ordConnected_iff.2 fun x hx y hy _ ↦ C.Icc_subset_foldSet hx hy
    have := hoc.convex.add_smul_sub_mem hc hX' hw
    simpa [foldTime] using this
  · rw [foldTime, windowCutoff_eq_zero (C.starProfile.lowerPoint_lt (by norm_num))
      (C.starProfile.upperPoint_lt (by norm_num)) hX, zero_mul, add_zero]
    exact hc

/-- The retraction keeps the times between the points at one eighth. -/
theorem foldTime_eq_self {s : Canon.TopologicalSimplex a.len} {X : ℝ}
    (hX : X ∈ Icc (C.starProfile.lowerPoint (1 / 8) (by norm_num) (by norm_num) s)
      (C.starProfile.upperPoint (1 / 8) (by norm_num) (by norm_num) s)) :
    C.foldTime (X, s) = X := by
  rw [foldTime, windowCutoff_eq_one (C.starProfile.lowerPoint_lt (by norm_num))
    (C.starProfile.upperPoint_lt (by norm_num)) hX, one_mul, add_sub_cancel]

/-- The closed span is that between the points at one sixth. -/
theorem Icc_axisStart_eq (s : Canon.TopologicalSimplex a.len) :
    Icc (C.axisStart s) (C.axisEnd s) =
      Icc (C.starProfile.spanStart s) (C.starProfile.spanEnd s) := by
  obtain ⟨h₀, h₁⟩ := C.starProfile.first_zero_last s
  have e : lastTwoGrid C.starGrid = C.starProfile.squeezedGrid :=
    lastTwoGrid_replaceLastTwo _ _
  have e₀ : C.starGrid.lo (Fin.last j).castSucc 0 s =
      (lastTwoGrid C.starGrid).lo 0 0 s := rfl
  have e₁ : C.starGrid.hi (Fin.last j).castSucc (Fin.last _) s =
      (lastTwoGrid C.starGrid).hi 0 (Fin.last _) s := rfl
  rw [axisStart, axisEnd, e₀, e₁, e]
  exact congrArg₂ Icc (if_pos h₀) (if_neg h₁)

/-- Near the closed span the retraction keeps the times and the extension is the profile. -/
theorem eventually_foldTime {s : Canon.TopologicalSimplex a.len} {X : ℝ}
    (hX : X ∈ Icc (C.axisStart s) (C.axisEnd s)) :
    ∀ᶠ Y in 𝓝 X, C.foldTime (Y, s) = Y ∧
      C.starProfile.extension (Y, s) = C.profile (Y, s) := by
  rw [Icc_axisStart_eq] at hX
  filter_upwards [Icc_mem_nhds
    ((C.starProfile.lowerPoint_lt (θ := 1 / 8) (h₀ := by norm_num) (h₁ := by norm_num)
      (by norm_num) s).trans_le hX.1)
    (hX.2.trans_lt (C.starProfile.upperPoint_lt (θ := 1 / 8) (h₀ := by norm_num)
      (h₁ := by norm_num) (by norm_num) s))] with Y hY
  exact ⟨C.foldTime_eq_self hY, CobordismLow.Sites.thirdExtension_eq_of_mem
    (C.starProfile.lowerPoint_lt (by norm_num)) (C.starProfile.upperPoint_lt (by norm_num)) _
    (Ioo_subset_Icc_self (C.starProfile.centre_mem_Ioo s)) hY⟩

/-- On the closed span the retraction is the identity. -/
theorem foldTime_of_mem {s : Canon.TopologicalSimplex a.len} {X : ℝ}
    (hX : X ∈ Icc (C.axisStart s) (C.axisEnd s)) :
    C.foldTime (X, s) = X :=
  (C.eventually_foldTime hX).self_of_nhds.1

/-- On the closed span the axis lies in the chart. -/
theorem axis_mem_dom {s : Canon.TopologicalSimplex a.len} {X : ℝ}
    (hX : X ∈ Icc (C.axisStart s) (C.axisEnd s)) :
    (Pi.single p X, s) ∈ C.dom :=
  C.isAxisSqueeze.axis_mem s X hX

/-- On the closed span the retraction has derivative one. -/
theorem fibreDeriv_foldTime {s : Canon.TopologicalSimplex a.len} {X : ℝ}
    (hX : X ∈ Icc (C.axisStart s) (C.axisEnd s)) : fibreDeriv C.foldTime (X, s) 1 = 1 :=
  (C.isSmoothAlongFibres_foldTime.hasFDerivAt (q := (X, s)) trivial).hasDerivAt.unique
    ((hasDerivAt_id X).congr_of_eventuallyEq
      ((C.eventually_foldTime hX).mono fun _ h ↦ h.1))

/-- The point of the axis at the retracted time. -/
def foldAxis (z : ℝ × Canon.TopologicalSimplex a.len) :
    Coord (j + 2) × Canon.TopologicalSimplex a.len :=
  (Pi.single p (C.foldTime z), z.2)

/-- It lies in the chart. -/
theorem foldAxis_mem (z : ℝ × Canon.TopologicalSimplex a.len) : C.foldAxis z ∈ C.dom :=
  C.foldTime_mem z

/-- It moves continuously. -/
theorem continuous_foldAxis : Continuous C.foldAxis :=
  ((continuous_single (A := fun _ : Fin (j + 2) ↦ ℝ) p).comp
    (continuousOn_univ.1 C.isSmoothAlongFibres_foldTime.continuousOn)).prodMk continuous_snd

/-- Functions smooth along fibres on the chart are so along the retracted axis. -/
theorem isSmoothAlongFibres_foldAxis {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Coord (j + 2) × Canon.TopologicalSimplex a.len → G}
    (hf : IsSmoothAlongFibres f C.dom) :
    IsSmoothAlongFibres (fun z : ℝ × Canon.TopologicalSimplex a.len ↦ f (C.foldAxis z)) univ :=
  hf.comp (C.isSmoothAlongFibres_foldTime.comp_left
    (ContinuousLinearMap.single ℝ (fun _ : Fin (j + 2) ↦ ℝ) p)) isOpen_univ C.isPatch.isOpen
    fun z _ ↦ C.foldTime_mem z

/-- So they are along the retracted axis of the coordinate along it. -/
theorem isSmoothAlongFibres_foldAxis_apply {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Coord (j + 2) × Canon.TopologicalSimplex a.len → G}
    (hf : IsSmoothAlongFibres f C.dom) :
    IsSmoothAlongFibres
      (fun q : Coord (j + 2) × Canon.TopologicalSimplex a.len ↦ f (C.foldAxis (q.1 p, q.2)))
      univ :=
  (C.isSmoothAlongFibres_foldAxis hf).comp
    (IsSmoothAlongFibres.of_contDiff (g := fun u : Coord (j + 2) ↦ u p) (contDiff_apply ℝ ℝ p))
    isOpen_univ isOpen_univ (mapsTo_univ _ _)

/-! ### The colour of the axis -/

/-- **The axis over the span has one colour.** -/
theorem exists_axisColour :
    ∃ β, ∀ s, ∀ X ∈ Icc (C.axisStart s) (C.axisEnd s), (Pi.single p X, s) ∈ C.colourSet β := by
  set K := Icc (0 : ℝ) 1 ×ˢ (univ : Set (Canon.TopologicalSimplex a.len))
  set f : ℝ × Canon.TopologicalSimplex a.len → Coord (j + 2) × Canon.TopologicalSimplex a.len :=
    fun z ↦ (Pi.single p (spanPoint C.starGrid z.1 z.2), z.2)
  have hf : Continuous f :=
    ((continuous_single (A := fun _ : Fin (j + 2) ↦ ℝ) p).comp continuous_spanPoint).prodMk
      continuous_snd
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (a.len + 1))).isPreconnected
  have hK : _root_.IsPreconnected (f '' K) :=
    (isPreconnected_Icc.prod isPreconnected_univ).image f hf.continuousOn
  have hdom : ∀ z ∈ K, f z ∈ C.dom := fun z hz ↦ C.axis_mem_dom (spanPoint_mem hz.1 z.2)
  obtain ⟨s₀⟩ : Nonempty (Canon.TopologicalSimplex a.len) := inferInstance
  have h₀ : ((0 : ℝ), s₀) ∈ K := ⟨⟨le_rfl, zero_le_one⟩, trivial⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 (C.dom_subset_iUnion_colourSet (hdom _ h₀))
  refine ⟨β, fun s X hX ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := exists_spanPoint_eq hX
  have hsub : f '' K ⊆ C.colourSet β := by
    refine (hK.subset_or_subset (C.isOpen_colourSet β)
      (isOpen_biUnion fun γ _ ↦ C.isOpen_colourSet γ) (v := ⋃ γ ∈ {γ | γ ≠ β}, C.colourSet γ)
      (disjoint_iUnion₂_right.2 fun γ hγ ↦ C.pairwise_disjoint_colourSet (Ne.symm hγ))
      ?_).resolve_right fun h ↦ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨γ, hγ⟩ := mem_iUnion.1 (C.dom_subset_iUnion_colourSet (hdom z hz))
      rcases eq_or_ne γ β with rfl | hne
      · exact Or.inl hγ
      · exact Or.inr (mem_biUnion (x := γ) hne hγ)
    · obtain ⟨γ, hne, hγ⟩ := mem_iUnion₂.1 (h (mem_image_of_mem f h₀))
      exact disjoint_left.1 (C.pairwise_disjoint_colourSet hne) hγ hβ
  exact hsub (mem_image_of_mem f (show (t, s) ∈ K from ⟨ht, trivial⟩))

/-- The colour of the axis over the span. -/
def axisColour : Fin m := C.exists_axisColour.choose

/-- The axis over the span has this colour. -/
theorem mem_colourSet_axisColour {s : Canon.TopologicalSimplex a.len} {X : ℝ}
    (hX : X ∈ Icc (C.axisStart s) (C.axisEnd s)) : (Pi.single p X, s) ∈ C.colourSet C.axisColour :=
  C.exists_axisColour.choose_spec s X hX

/-! ### The model -/

/-- A factor large for all pairs of the span: positive, and where a free critical point at scale
zero has a row over an interval, every value of the profile on the span with the scaled value
there is below the window. -/
def IsEndFactor (L : C(Canon.TopologicalSimplex a.len, ℝ)) : Prop :=
  ∀ s, 0 < L s ∧ ∀ (u : Coord (j + 2)), u p ∈ Icc (C.axisStart s) (C.axisEnd s) →
    IsFreeCritical p C.func u s 0 →
    ∀ r : Fin (j + 2), (r : ℕ) < j → j ≤ (r : ℕ) + p → ∀ i,
      rowPart p u r + (C.map (Pi.single p (u p), s)).2 r ∈
        Icc (C.starGrid.lo r i s) (C.starGrid.hi r i s) →
      ∀ X ∈ Icc (C.axisStart s) (C.axisEnd s),
        C.profile (X, s) + L s * axisZoom p C.func (u, s, 0) ≤
        C.starGrid.lo (Fin.last (j + 1)) 0 s

/-- **The end of the shrink**: the data along the axis, with the second derivative across it
multiplied by the factor. -/
def shrinkEnd (L : C(Canon.TopologicalSimplex a.len, ℝ)) :
    AxisModel (Canon.TopologicalSimplex a.len) k m where
  grid := C.starGrid
  centre := 0
  left := C.starProfile.straightStart
  right := C.starProfile.straightEnd
  coords := ContinuousMap.const _ (ContinuousLinearMap.id ℝ (Coord (j + 2)))
  shift z r := (C.map (C.foldAxis z)).2 r.castSucc
  profile := C.starProfile.extension
  form z := (L z.2 / 2) •
    (fibreDeriv (fibreDeriv C.func) (C.foldAxis z)).bilinearComp (axisCross p) (axisCross p)
  size := blowCoords j C.size
  place q := blowPosition 1 (fibreDeriv C.map (C.foldAxis (q.1 p, q.2)) (axisCross p q.1)) 0
  frame z := coordinateFrame σ C.map (C.foldAxis z)
  tilt q := fibreDeriv C.foldTime (q.1 p, q.2) 1 •
    fibreDeriv (axisVector p (Fin.last j).castSucc C.map) (C.foldAxis (q.1 p, q.2))
      (axisCross p q.1)
  label z := (coordinateValue σ C.map (C.foldAxis z)).2
  colour := C.axisColour

variable (L : C(Canon.TopologicalSimplex a.len, ℝ))

/-- The time before the last of the model is the coordinate of the axis. -/
theorem axisTime_shrinkEnd (q : Coord (j + 2) × Canon.TopologicalSimplex a.len) :
    (C.shrinkEnd L).axisTime p q = q.1 p := by
  simp [AxisModel.axisTime, shrinkEnd]

/-- The values of the form. -/
theorem form_shrinkEnd (z : ℝ × Canon.TopologicalSimplex a.len) (v w : Coord (j + 2)) :
    (C.shrinkEnd L).form z v w = L z.2 / 2 *
      fibreDeriv (fibreDeriv C.func) (C.foldAxis z) (axisCross p v) (axisCross p w) :=
  rfl

/-- On the retracted axis the axis vector is over the axis in the chart. -/
theorem foldAxis_mem_axisDom (z : ℝ × Canon.TopologicalSimplex a.len) :
    C.foldAxis z ∈ axisDom p C.dom :=
  ⟨C.foldAxis_mem z, by simpa [foldAxis] using C.foldAxis_mem z⟩

/-- Where the second derivative is taken it is symmetric. -/
theorem fibreDeriv_fibreDeriv_symm (q : Coord (j + 2) × Canon.TopologicalSimplex a.len)
    (v w : Coord (j + 2)) :
    fibreDeriv (fibreDeriv C.func) q v w = fibreDeriv (fibreDeriv C.func) q w v :=
  (((C.contDiff_func q.2).of_le (WithTop.coe_le_coe.2 le_top : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt
    (x := q.1)).isSymmSndFDerivAt (by simp) v w

/-- At the last stage the positions are linear in the difference. -/
theorem exists_blowPosition_one_eq {N : ℕ} :
    ∃ Φ : ((Fin N → ℝ) × Coord (j + 2)) →L[ℝ] (Fin (blowCoords j N) → ℝ),
      ∀ D, Φ D = blowPosition 1 D (0 : Fin N → ℝ) := by
  obtain ⟨Φ, -, hΦ⟩ := hasFDerivAt_blowPosition (j := j) (N := N) (l := 1)
    (f := fun D : (Fin N → ℝ) × Coord (j + 2) ↦ D) (g := fun _ ↦ (0 : Fin N → ℝ))
    (hasFDerivAt_id 0) (hasFDerivAt_const (0 : Fin N → ℝ) (0 : (Fin N → ℝ) × Coord (j + 2)))
  exact ⟨Φ, fun D ↦ hΦ D⟩

/-- The positions of the model are smooth along fibres. -/
theorem isSmoothAlongFibres_place_shrinkEnd :
    IsSmoothAlongFibres (C.shrinkEnd L).place univ := by
  obtain ⟨Φ, hΦ⟩ := exists_blowPosition_one_eq (j := j) (N := C.size)
  have hA : IsSmoothAlongFibres
      (fun q : Coord (j + 2) × Canon.TopologicalSimplex a.len ↦
        fibreDeriv C.map (C.foldAxis (q.1 p, q.2))) univ :=
    C.isSmoothAlongFibres_foldAxis_apply (C.isPatch.smooth.fibreDeriv C.isPatch.isOpen)
  have hD : IsSmoothAlongFibres
      (fun q : Coord (j + 2) × Canon.TopologicalSimplex a.len ↦
        fibreDeriv C.map (C.foldAxis (q.1 p, q.2)) (axisCross p q.1)) univ :=
    IsSmoothAlongFibres.comp_contDiff
      (g := fun w : (Coord (j + 2) →L[ℝ] (Fin C.size → ℝ) × Coord (j + 2)) × Coord (j + 2) ↦
        w.1 w.2) (contDiff_fst.clm_apply contDiff_snd)
      (hA.prodMk (IsSmoothAlongFibres.of_contDiff (axisCross p).contDiff)) isOpen_univ
  exact (hD.comp_left Φ).congr isOpen_univ fun q _ ↦ (hΦ _).symm

/-- A vector across the axis is seen by the positions of the model. -/
theorem eq_zero_of_fibreDeriv_place {q : Coord (j + 2) × Canon.TopologicalSimplex a.len}
    {v : Coord (j + 2)} (hv : v p = 0) (he : fibreDeriv (C.shrinkEnd L).place q v = 0) :
    v = 0 := by
  obtain ⟨u, s⟩ := q
  obtain ⟨Φ, hΦ⟩ := exists_blowPosition_one_eq (j := j) (N := C.size)
  set A := fibreDeriv C.map (C.foldAxis (u p, s))
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := Sites.hasDerivAt_add_smul _ _ _
  have h₁ := ((C.isSmoothAlongFibres_place_shrinkEnd L).hasFDerivAt (q := (u, s))
    trivial).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  rw [he] at h₁
  have h₂ : HasDerivAt (fun t : ℝ ↦ Φ (A (axisCross p u)) + t • Φ (A v)) (Φ (A v)) 0 :=
    Sites.hasDerivAt_add_smul _ _ _
  have e : Φ (A v) = 0 := h₂.unique (h₁.congr_of_eventuallyEq (.of_forall fun t ↦ by
    change Φ (A (axisCross p u)) + t • Φ (A v) = blowPosition 1
      (fibreDeriv C.map (C.foldAxis ((u + t • v) p, s)) (axisCross p (u + t • v))) 0
    rw [← hΦ, show (u + t • v) p = u p by simp [hv], map_add, map_smul, axisCross_eq_self p hv,
      map_add, map_smul, map_add, map_smul]))
  rw [hΦ] at e
  obtain ⟨h₁', h₂'⟩ := blowPosition_one_injective (e.trans (by
    rw [← hΦ (0 : (Fin C.size → ℝ) × Coord (j + 2)), map_zero]))
  exact eq_zero_of_blow C.isAxisPatch C.isPatch.smooth C.isPatch.injective_fibreDeriv
    (u := Pi.single p (C.foldTime (u p, s))) (s := s)
    (by rw [Pi.single_eq_same]; exact C.foldAxis_mem (u p, s)) hv
    (by simpa [A, foldAxis] using h₁') (by simpa [A, foldAxis] using h₂')

/-- The forms of the model are smooth along fibres. -/
theorem isSmoothAlongFibres_form_shrinkEnd :
    IsSmoothAlongFibres (C.shrinkEnd L).form univ := by
  let B : (Coord (j + 2) →L[ℝ] Coord (j + 2) →L[ℝ] ℝ) →L[ℝ]
      (Coord (j + 2) →L[ℝ] Coord (j + 2) →L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun G ↦ G.bilinearComp (axisCross p) (axisCross p)
        map_add' := fun G H ↦ by ext; simp
        map_smul' := fun c G ↦ by ext; simp }
  exact IsSmoothAlongFibres.comp_contDiff
    (g := fun w : ℝ × (Coord (j + 2) →L[ℝ] Coord (j + 2) →L[ℝ] ℝ) ↦ (w.1 / 2) • B w.2)
    (((contDiff_fst.div_const 2)).smul (B.contDiff.comp contDiff_snd))
    ((IsSmoothAlongFibres.of_contDiff_param (g := fun w : ℝ × ℝ ↦ w.2) contDiff_snd
      L.continuous univ).prodMk (C.isSmoothAlongFibres_foldAxis
        (((C.smooth.fibreDeriv isOpen_univ).fibreDeriv isOpen_univ).mono (subset_univ _))))
    isOpen_univ

/-- The shears of the model are continuous. -/
theorem continuous_tilt_shrinkEnd : Continuous (C.shrinkEnd L).tilt := by
  have hξ : IsSmoothAlongFibres (axisVector p (Fin.last j).castSucc C.map) (axisDom p C.dom) :=
    isSmoothAlongFibres_axisVector p _ C.isPatch.isOpen C.isPatch.smooth C.time_axis
      C.isPatch.injective_fibreDeriv
  refine (((continuousOn_univ.1 (C.isSmoothAlongFibres_foldTime.fibreDeriv
    isOpen_univ).continuousOn).comp
      ((by fun_prop : Continuous fun q : Coord (j + 2) × Canon.TopologicalSimplex a.len ↦
        (q.1 p, q.2)))).clm_apply continuous_const).smul ?_
  refine Continuous.clm_apply ((hξ.fibreDeriv (isOpen_axisDom p C.isPatch.isOpen)).continuousOn
    |>.comp_continuous (C.continuous_foldAxis.comp (by fun_prop)) fun q ↦
      C.foldAxis_mem_axisDom _) ((axisCross p).continuous.comp continuous_fst)

/-- **The positions and the time before the last of the model determine the point.** -/
theorem eq_of_place_shrinkEnd {s : Canon.TopologicalSimplex a.len} {u u' : Coord (j + 2)}
    (ht : (C.shrinkEnd L).axisTime p (u, s) = (C.shrinkEnd L).axisTime p (u', s))
    (he : (C.shrinkEnd L).place (u, s) = (C.shrinkEnd L).place (u', s)) : u = u' := by
  have hφ := C.isPatch.smooth
  rw [axisTime_shrinkEnd, axisTime_shrinkEnd] at ht
  dsimp only at ht
  obtain ⟨h₁, h₂⟩ := blowPosition_one_injective he
  dsimp only at h₁ h₂
  rw [← ht] at h₁ h₂
  have hv := eq_zero_of_blow C.isAxisPatch hφ C.isPatch.injective_fibreDeriv
    (u := Pi.single p (C.foldTime (u p, s))) (s := s) (v := axisCross p u - axisCross p u')
    (by rw [Pi.single_eq_same]; exact C.foldAxis_mem (u p, s)) (by simp)
    (by simpa [foldAxis, sub_eq_zero] using h₁)
    (by simpa [foldAxis, sub_eq_zero] using h₂)
  rw [← single_add_axisCross p u, ← single_add_axisCross p u', ← ht, sub_eq_zero.1 hv]

variable {L} (hL : C.IsEndFactor L)
include hL

/-- **Over an interval of a row the flat values of the model are below the window.** -/
theorem profile_add_form_le_shrinkEnd {r : Fin (j + 1)} (hr : (r : ℕ) < j)
    (hr' : j ≤ (r : ℕ) + p) {i : Fin (k r.castSucc + 1)} {s : Canon.TopologicalSimplex a.len}
    {X Y : ℝ} (hX : X ∈ (C.shrinkEnd L).axisSpan s) (hY : Y ∈ (C.shrinkEnd L).axisSpan s)
    {u : Coord (j + 2)} (hu : (C.shrinkEnd L).IsFlat p Y s r u)
    (hi : (C.shrinkEnd L).shift (Y, s) r + axisRows p ((C.shrinkEnd L).coords s u) r ∈
      Icc ((C.shrinkEnd L).grid.lo r.castSucc i s) ((C.shrinkEnd L).grid.hi r.castSucc i s)) :
    (C.shrinkEnd L).profile (X, s) + (C.shrinkEnd L).form (Y, s) u u ≤
      (C.shrinkEnd L).grid.lo (Fin.last (j + 1)) 0 s := by
  have hhalf : ∀ {v : Coord (j + 2)}, v p = 0 → axisCross p v = v := fun hv ↦ axisCross_eq_self p hv
  set v : Coord (j + 2) := Pi.single p Y + u
  have hup : u p = 0 := hu.1
  have hvp : v p = Y := by simp [v, hup]
  have hvu : axisCross p v = u := by simp [v, hhalf hup]
  have hform : ∀ w, (C.shrinkEnd L).form (Y, s) u w =
      L s / 2 * fibreDeriv (fibreDeriv C.func) (Pi.single p Y, s) u (axisCross p w) := fun w ↦ by
    rw [form_shrinkEnd, foldAxis, C.foldTime_of_mem hY, hhalf hup]
  have hcrit : IsFreeCritical p C.func v s 0 := fun w hw hrow ↦ by
    have h := hu.2 w hw fun r' _ ↦ by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 r'.isLt) with h | h
      · change axisRows p w r' = 0
        rw [axisRows_eq_rowPart p w h, hrow]
        rfl
      · obtain rfl : r' = Fin.last j := Fin.ext h
        exact (axisRows_last p w).trans hw
    rw [hform, hhalf hw] at h
    rw [fibreDeriv_axisZoom_zero p C.smooth v s hw, hvp, hvu]
    exact (mul_eq_zero.1 h).resolve_left (half_pos (hL s).1).ne'
  have hrow : rowPart p v = rowPart p u := rowPart_congr p fun l hl ↦ by simp [v, hl.ne]
  have key := (hL s).2 v (by rw [hvp]; exact hY) hcrit r.castSucc hr hr' i (by
    have h : (C.map (C.foldAxis (Y, s))).2 r.castSucc + axisRows p u r ∈
      Icc (C.starGrid.lo r.castSucc i s) (C.starGrid.hi r.castSucc i s) := hi
    rw [foldAxis, C.foldTime_of_mem hY, axisRows_eq_rowPart p u hr] at h
    rw [hvp, hrow]
    convert h using 1
    exact add_comm _ _) X hX
  change C.starProfile.extension (X, s) + (C.shrinkEnd L).form (Y, s) u u ≤ _
  rw [(C.eventually_foldTime hX).self_of_nhds.2, hform, hhalf hup]
  rw [axisZoom_zero p C.smooth, hvp, hvu] at key
  change _ ≤ C.starGrid.lo (Fin.last (j + 1)) 0 s
  linarith [key, show L s / 2 * fibreDeriv (fibreDeriv C.func) (Pi.single p Y, s) u u =
    L s * (2⁻¹ * fibreDeriv (fibreDeriv C.func) (Pi.single p Y, s) u u) by ring]

/-- **The end of the shrink is a model.** -/
theorem isAxisModel_shrinkEnd : IsAxisModel p (C.shrinkEnd L) := by
  have hφ := C.isPatch.smooth
  have hX : ∀ q ∈ C.dom, (C.map q).2 (Fin.last j).castSucc = q.1 p := C.time_axis
  have hcross : ∀ {v : Coord (j + 2)}, (∀ i, i ≠ p → v i = 0) → axisCross p v = 0 :=
    fun {v} hv ↦ funext fun i ↦ by
      rw [axisCross_apply]
      split_ifs with h
      · rfl
      · exact hv i h
  have hhalf : ∀ {v : Coord (j + 2)}, v p = 0 → axisCross p v = v := fun hv ↦ axisCross_eq_self p hv
  refine
    { smooth_shift := ?_
      smooth_form := ?_
      continuous_frame := C.isPatch.continuousOn_frame.comp_continuous C.continuous_foldAxis
        C.foldAxis_mem
      continuous_label := (continuous_snd.comp_continuousOn
        C.isPatch.continuousOn_coordinateValue).comp_continuous C.continuous_foldAxis C.foldAxis_mem
      frame_indep := fun z ↦ C.isPatch.linearIndependent_coordinateFrame (C.foldAxis_mem z)
      continuous_tilt := C.continuous_tilt_shrinkEnd L
      tilt_cross := fun q ↦ ?_
      tilt_axis := fun q hq ↦ ?_
      smooth_place := ?_
      inj_place := fun _ _ _ ht he ↦ C.eq_of_place_shrinkEnd L ht he
      imm_place := fun q v hv he ↦ ?_
      bijective := fun s ↦ bijective_id
      symm := fun z u w ↦ by
        simp only [form_shrinkEnd, C.fibreDeriv_fibreDeriv_symm _ (axisCross p u)]
      kernel := fun z u hu ↦ ContinuousLinearMap.ext fun w ↦ by
        rw [form_shrinkEnd, hcross (v := u) hu]
        simp
      neg := fun z u hu₀ hu ↦ ?_
      pos := fun z u hu₀ hu ↦ ?_
      fold := isStraightFold_starSqueezedGrid _ C.starProfile
      shift_mem := fun r hr s X hX ↦ ?_
      untimed := fun r hr i s X hX ↦ ?_
      row := fun _ hr hr' _ _ _ hX _ hY _ hu hi ↦
        C.profile_add_form_le_shrinkEnd hL hr hr' hX hY hu hi }
  · exact IsSmoothAlongFibres.comp_left
      (C.isSmoothAlongFibres_foldAxis
        (hφ.comp_left (ContinuousLinearMap.snd ℝ (Fin C.size → ℝ) (Coord (j + 2)))))
      (ContinuousLinearMap.pi fun r : Fin (j + 1) ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ) r.castSucc)
  · exact C.isSmoothAlongFibres_form_shrinkEnd L
  · have h := axisBlow_axisVector_self p (Fin.last j).castSucc C.isPatch.isOpen hφ hX
      C.isPatch.injective_fibreDeriv
      (u := Pi.single p (C.foldTime (q.1 p, q.2)) + axisCross p q.1) (s := q.2) (r := 0)
      (by
        constructor <;>
          simpa [axisScale_zero, foldAxis] using C.foldAxis_mem (q.1 p, q.2))
    have h' : fibreDeriv (axisVector p (Fin.last j).castSucc C.map)
        (C.foldAxis (q.1 p, q.2)) (axisCross p q.1) p = 0 := by
      simpa [foldAxis, axisBlow_zero, axisCross_eq_self p (axisCross_self p q.1)] using h
    simp [shrinkEnd, h']
  · change fibreDeriv C.foldTime _ 1 •
      fibreDeriv (axisVector p (Fin.last j).castSucc C.map) _ (axisCross p q.1) = 0
    rw [hcross (v := q.1) hq, map_zero, smul_zero]
  · exact C.isSmoothAlongFibres_place_shrinkEnd L
  · exact C.eq_zero_of_fibreDeriv_place L (q := q) hv he
  · have hv : ∀ i, p ≤ i → u i = 0 := hu
    rw [form_shrinkEnd, hhalf (hv p le_rfl)]
    exact mul_neg_of_pos_of_neg (half_pos (hL z.2).1) ((C.axis z.2).neg _ u hu₀ hv)
  · have hv : ∀ i, i ≤ p → u i = 0 := hu
    rw [form_shrinkEnd, hhalf (hv p le_rfl)]
    exact mul_pos (half_pos (hL z.2).1) ((C.axis z.2).pos _ u hu₀ hv)
  · obtain ⟨e, e'⟩ := C.isAxisSqueeze.lower r.castSucc hr 0 s
    obtain ⟨f, f'⟩ := C.isAxisSqueeze.lower r.castSucc hr (Fin.last _) s
    change (C.map (C.foldAxis (X, s))).2 r.castSucc ∈
      Ioo (C.starGrid.lo r.castSucc 0 s) (C.starGrid.hi r.castSucc (Fin.last _) s)
    rw [e, f']
    exact C.isPatch.mem_box (C.foldAxis_mem (X, s)) r.castSucc
  · change (C.map (C.foldAxis (X, s))).2 r.castSucc ∉ _
    rw [foldAxis, C.foldTime_of_mem hX]
    exact C.isAxisPatch.notMem_Icc_squeeze C.isAxisSqueeze hX (r := r.castSucc)
      (show (r : ℕ) < j by omega) i

omit hL in
/-- **Over times near the span the times of the model are the times scaled to zero.** -/
theorem axisTimes_shrinkEnd {u : Coord (j + 2)} {s : Canon.TopologicalSimplex a.len}
    (hu : C.foldTime (u p, s) = u p)
    (he : C.starProfile.extension (u p, s) = C.profile (u p, s)) :
    (C.shrinkEnd L).axisTimes p (u, s) =
      scaledTimes p (fun q ↦ (C.map q).2) C.func (u, s, 0, L s) := by
  have hmem : (Pi.single p (u p), s) ∈ C.dom := by
    have h := C.foldAxis_mem (u p, s)
    rwa [foldAxis, hu] at h
  funext r
  cases r using Fin.lastCases with
  | last =>
    rw [IsAxisPatch.scaledTimes_last, AxisModel.axisTimes_last, axisTime_shrinkEnd,
      form_shrinkEnd, foldAxis, axisZoom_zero p C.smooth]
    dsimp only
    rw [hu]
    change C.starProfile.extension (u p, s) + _ = C.profile (u p, s) + _
    rw [he]
    ring
  | cast r =>
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 r.isLt) with hr | hr
    · rw [IsAxisPatch.scaledTimes_of_ne (Fin.castSucc_lt_last r).ne, AxisModel.axisTimes_castSucc,
        axisTime_shrinkEnd, AxisModel.axisBase, if_neg (Fin.ne_of_val_ne hr.ne),
        axisRows_eq_rowPart p _ hr]
      simp [shrinkEnd, foldAxis, hu, axisScale_zero]
    · obtain rfl : r = Fin.last j := Fin.ext hr
      rw [AxisModel.axisTimes_penult, axisTime_shrinkEnd,
        C.isAxisPatch.scaledTimes_pen ⟨hmem, by rwa [axisScale_zero]⟩]

variable {b : SimplexCategory} {R : Type} [TopologicalSpace R] [T2Space R]
  {S : BlowStage (Canon.TopologicalSimplex a.len) R}
  (hS : (C.shrinkPatches S C.starGrid).IsPlaced (C.starGrid.comap S.base))
  (g : C(Canon.TopologicalSimplex b.len, R))

omit [T2Space R] hL in
/-- **Near the span the patch of the last stage is that of the model.** -/
theorem blowParam_eventuallyEq_shrinkEnd {t : Canon.TopologicalSimplex b.len}
    (h₀ : S.shift (g t) = 1) (h₁ : S.scale (g t) = 0) (h₂ : S.factor (g t) = L (S.base (g t)))
    {u : Coord (j + 2)} (hu : u p ∈ Icc (C.axisStart (S.base (g t))) (C.axisEnd (S.base (g t)))) :
    (fun e ↦ blowParam p C.map C.func S (e, g t)) =ᶠ[𝓝 u] fun e ↦
      ((C.shrinkEnd L).place (e, S.base (g t)),
        (C.shrinkEnd L).axisTimes p (e, S.base (g t))) := by
  filter_upwards [((continuous_apply p).continuousAt (x := u)).eventually
    (C.eventually_foldTime hu)] with e he
  refine Prod.ext ?_ ?_
  · change blowPosition _ _ _ = blowPosition 1 (fibreDeriv C.map
      (C.foldAxis (e p, S.base (g t))) (axisCross p e)) 0
    simp only [h₀, h₁, axisBlow_zero, foldAxis, he.1]
    simp [blowPosition]
  · change scaledTimes p (fun q ↦ (C.map q).2) C.func (S.lift (e, g t)) =
      (C.shrinkEnd L).axisTimes p (e, S.base (g t))
    rw [C.axisTimes_shrinkEnd he.1 he.2]
    simp [BlowStage.lift, h₁, h₂]

omit [T2Space R] hL in
/-- **The domain of the model is that of the last stage.** -/
theorem mem_dom_shrinkEnd_iff {t : Canon.TopologicalSimplex b.len}
    (h₁ : S.scale (g t) = 0) (h₂ : S.factor (g t) = L (S.base (g t))) (u : Coord (j + 2)) :
    (u, S.base (g t)) ∈ (axisPatches p (C.shrinkEnd L)).dom 0 ↔
      (u, g t) ∈ blowSpan p C.map C.func S C.starGrid C.dom := by
  have hlift : S.lift (u, g t) =
      ((u, S.base (g t), 0, L (S.base (g t))) : Coord (j + 2) × _ × ℝ × ℝ) := by
    simp [BlowStage.lift, h₁, h₂]
  change (C.shrinkEnd L).axisTimes p (u, S.base (g t)) ∈ C.starGrid.span (S.base (g t)) ↔ _
  constructor
  · intro hq
    have hX : u p ∈ Icc (C.axisStart (S.base (g t))) (C.axisEnd (S.base (g t))) := by
      have h' := hq (Fin.last j).castSucc
      rw [AxisModel.axisTimes_penult, C.axisTime_shrinkEnd] at h'
      exact Ioo_subset_Icc_self h'
    have hmem := C.axis_mem_dom hX
    obtain ⟨e₁, e₂⟩ := (C.eventually_foldTime hX).self_of_nhds
    refine ⟨⟨hmem, ?_⟩, ?_⟩
    · simpa [BlowStage.lift, h₁, axisScale_zero] using hmem
    · rw [hlift, ← C.axisTimes_shrinkEnd e₁ e₂]
      exact hq
  · intro hu
    have hX : u p ∈ Icc (C.axisStart (S.base (g t))) (C.axisEnd (S.base (g t))) := by
      have h' := hu.2 (Fin.last j).castSucc
      rw [C.isAxisPatch.scaledTimes_pen hu.1] at h'
      exact Ioo_subset_Icc_self h'
    obtain ⟨e₁, e₂⟩ := (C.eventually_foldTime hX).self_of_nhds
    rw [C.axisTimes_shrinkEnd e₁ e₂, ← hlift]
    exact hu.2

/-- **The end of the shrink is the family of the model.** -/
theorem shrinkFamily_eq_family (h₀ : ∀ t, S.shift (g t) = 1) (h₁ : ∀ t, S.scale (g t) = 0)
    (h₂ : ∀ t, S.factor (g t) = L (S.base (g t))) :
    C.shrinkFamily hS g = (C.isAxisModel_shrinkEnd hL).family (S.base.comp g) := by
  set A := C.shrinkEnd L with hA
  set h := C.isAxisModel_shrinkEnd hL
  -- over the span the stage has the points of the model
  have heq : ∀ u t, u p ∈ Icc (C.axisStart (S.base (g t))) (C.axisEnd (S.base (g t))) →
      (fun e ↦ blowParam p C.map C.func S (e, g t)) =ᶠ[𝓝 u]
        fun e ↦ (A.place (e, S.base (g t)), A.axisTimes p (e, S.base (g t))) := fun u t ↦
    C.blowParam_eventuallyEq_shrinkEnd g (h₀ t) (h₁ t) (h₂ t)
  have hspan : ∀ u t, (u, g t) ∈ blowSpan p C.map C.func S C.starGrid C.dom →
      u p ∈ Icc (C.axisStart (S.base (g t))) (C.axisEnd (S.base (g t))) := fun u t hu ↦ by
    have h' := hu.2 (Fin.last j).castSucc
    rw [C.isAxisPatch.scaledTimes_pen hu.1] at h'
    exact Ioo_subset_Icc_self h'
  have hdom : ∀ u t, (u, S.base (g t)) ∈ (axisPatches p A).dom 0 ↔
      (u, g t) ∈ blowSpan p C.map C.func S C.starGrid C.dom := fun u t ↦
    C.mem_dom_shrinkEnd_iff g (h₁ t) (h₂ t) u
  have hpoint : ∀ u t, u p ∈ Icc (C.axisStart (S.base (g t))) (C.axisEnd (S.base (g t))) →
      (axisPatches p A).point 0 (u, S.base (g t)) =
        inclLinear (j + 2) (blowCoords j C.size) (blowParam p C.map C.func S (u, g t)) :=
    fun u t hu ↦ congrArg (inclLinear (j + 2) (blowCoords j C.size)) (heq u t hu).self_of_nhds.symm
  have hcolour : ∀ u t β, (u, g t) ∈ blowSpan p C.map C.func S C.starGrid C.dom →
      ((axisScale p (S.scale (g t)) u, S.base (g t)) ∈ C.colourSet β ↔ C.axisColour = β) :=
    fun u t β hu ↦ by
      have hc := C.mem_colourSet_axisColour (hspan u t hu)
      rw [h₁ t, axisScale_zero]
      exact ⟨fun hβ ↦ by_contra fun hne ↦
        disjoint_left.1 (C.pairwise_disjoint_colourSet hne) hc hβ, fun e ↦ e ▸ hc⟩
  refine Sites.eq_labelled h.isPlaced _ _ rfl (fun β ↦ Set.ext fun x ↦ ?_) fun i u x hu he ↦ ?_
  · change (x ∈ (C.shrinkPatches S C.starGrid).piece g fun γ ↦ γ = β) ↔ _
    refine ((C.shrinkPatches S C.starGrid).mem_piece_iff g _ x).trans
      (Iff.trans ?_ ((axisPatches p A).mem_piece_iff _ _ x).symm)
    constructor
    · rintro ⟨γ, u, rfl, ⟨hu, hc⟩, he⟩
      exact ⟨0, u, (hcolour u x.2 γ hu).1 hc, (hdom u x.2).2 hu,
        (hpoint u x.2 (hspan u x.2 hu)).trans he⟩
    · rintro ⟨i, u, hi, hu, he⟩
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      have hu' := (hdom u x.2).1 hu
      exact ⟨β, u, rfl, ⟨hu', (hcolour u x.2 β hu').2 hi⟩,
        (hpoint u x.2 (hspan u x.2 hu')).symm.trans he⟩
  · obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    have hu' := (hdom u x.1.2).1 hu
    have hX := hspan u x.1.2 hu'
    refine (C.value_shrinkFamily hS g x hu' ((hpoint u x.1.2 hX).symm.trans he)).trans
      (Prod.ext (funext fun l ↦ ?_) ?_)
    · have e₁ := C.foldTime_of_mem hX
      have hD : fibreDeriv (blowParam p C.map C.func S) (u, g x.1.2) =
          (axisPatches p A).deriv 0 (u, S.base (g x.1.2)) := (heq u x.1.2 hX).fderiv_eq
      change inclLinear (j + 2) (blowCoords j C.size) (fibreDeriv (blowParam p C.map C.func S)
        (u, g x.1.2) (C.shrinkFrame S (u, g x.1.2) l)) = _
      rw [hD]
      refine congrArg (fun v ↦ inclLinear (j + 2) (blowCoords j C.size)
        ((axisPatches p A).deriv 0 (u, S.base (g x.1.2)) v)) ?_
      change _ = A.frame (A.axisTime p (u, S.base (g x.1.2)), S.base (g x.1.2)) l +
        A.coords (S.base (g x.1.2)) (A.frame (A.axisTime p (u, S.base (g x.1.2)),
          S.base (g x.1.2)) l) p • A.tilt (u, S.base (g x.1.2))
      rw [hA, C.axisTime_shrinkEnd]
      simp [shrinkFrame, blowFrame, shrinkEnd, foldAxis, h₁ x.1.2, axisScale_zero, e₁,
        C.fibreDeriv_foldTime hX]
    · change (coordinateValue σ C.map (axisScale p (S.scale (g x.1.2)) u, S.base (g x.1.2))).2 =
        A.label (A.axisTime p (u, S.base (g x.1.2)), S.base (g x.1.2))
      rw [h₁ x.1.2, axisScale_zero, hA, C.axisTime_shrinkEnd]
      change _ = (coordinateValue σ C.map (C.foldAxis (u p, S.base (g x.1.2)))).2
      rw [foldAxis, C.foldTime_of_mem hX]

end BirthChart

end CobordismGeneral.Generation
