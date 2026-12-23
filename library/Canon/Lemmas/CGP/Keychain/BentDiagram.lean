/-
The ribbon diagram along the axes of bent tubes, and its ends.
-/
import Canon.Lemmas.CGP.CylinderFigure
import Canon.Lemmas.CGP.Keychain.BentTubes

/-!
# The diagram of bent ribbons

The arcs along the axes of the bent tubes of a decorated surface `T` form a ribbon diagram whose
ribbons all end on one face of the cube.  Through `CGP.MarkDiscs.straighten` and the chart of the
vertical tubes it is drawn in the cylinder over `T` as the vertical ribbons over the marked
points, and near each of its ends the drawing is a product with a collar of the cylinder.

## Main definitions and results

* `CGP.MarkDiscs.bentDiagram`: the diagram.
* `CGP.MarkDiscs.bentChart`: the drawing in the cylinder.
* `CGP.MarkDiscs.isProductEnd_bent`: the ends are products with collars.
* `CGP.MarkDiscs.exists_bentMeridian`: every ribbon has a meridian disc in the tubes.
* `CGP.MarkDiscs.ofChart_bentFigure`: the drawn figure is that of the vertical ribbons.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB QuantumGroup.UnrolledSl2 Set Filter

noncomputable section

namespace CGP.MarkDiscs

open BentTube UnitBall

variable {r : ℕ} {T : DecoratedSurface r} {n : ℕ} (D : MarkDiscs T n)

/-! ### The ends of the arcs -/

/-- The position in the square of an end of the `i`-th arc on the face `top`. -/
def endPos (n : ℕ) (top e : Bool) (i : Fin n) : ℝ × ℝ :=
  (1 / 2 + outward top * outward e * (1 / 4), ((i : ℕ) + 1 / 2) / n)

/-- The framing vector in the square at an end of the `i`-th arc on the face `top`. -/
def endFrame (top e : Bool) (i : Fin n) : ℝ × ℝ :=
  (outward top * outward e * (D.bentDir i).2.2, (D.bentDir i).2.1 / n)

/-- The U-shaped tube over the part of its parameter near an end. -/
theorem piece_of_end (top e : Bool) (i : Fin n) {t : ℝ} (ht : 1 / 2 ≤ -outward e * t)
    (a b : ℝ) :
    piece n top i (t, a, b) = (1 / 2 + outward top * outward e * (1 / 4 + b),
      ((i : ℕ) + 1 / 2 + a) / n, 1 / 2 + outward top * (t ^ 2 / 2)) := by
  cases e
  · have ht' : 1 / 2 ≤ t := by simpa [outward] using ht
    simp only [piece, cubeTube, turn, shift]
    rw [bendSide_of_ge ht', bendCap_of_le_abs (ht'.trans (le_abs_self t))]
    cases top <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [outward] <;> ring
  · have ht' : t ≤ -1 / 2 := by
      simp [outward] at ht
      linarith
    simp only [piece, cubeTube, turn, shift]
    rw [bendSide_of_le ht', bendCap_of_le_abs (by rw [le_abs]; right; linarith)]
    cases top <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [outward] <;> ring

/-- An arc near one of its ends. -/
theorem bentArc_of_end (top e : Bool) (i : Fin n) {s : ℝ}
    (hs : 1 / 2 ≤ -outward e * (1 - 2 * s)) :
    bentArc n top i s = ((endPos n top e i).1, (endPos n top e i).2,
      1 / 2 + outward top * ((1 - 2 * s) ^ 2 / 2)) := by
  rw [bentArc, piece_of_end top e i hs]
  simp [endPos]

/-- The framing of an arc near one of its ends. -/
theorem bentFraming_of_end (top e : Bool) (i : Fin n) {s : ℝ}
    (hs : 1 / 2 ≤ -outward e * (1 - 2 * s)) :
    D.bentFraming top i s = ((D.endFrame top e i).1, (D.endFrame top e i).2, 0) := by
  have hd : D.bentDir i = (D.bentDir i).2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) +
      (D.bentDir i).2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    simp [bentDir]
  rw [bentFraming, fderiv_piece, hd, map_add (fderiv ℝ cubeTube _), map_smul, map_smul,
    fderiv_cubeTube_two, fderiv_cubeTube_three]
  cases e
  · have ht' : 1 / 2 ≤ 1 - 2 * s := by simpa [outward] using hs
    rw [bendSide_of_ge ht', bendCap_of_le_abs (ht'.trans (le_abs_self _))]
    cases top <;> simp [turnLin, shiftLin, endFrame, outward, bentDir, div_eq_inv_mul]
  · have ht' : 1 - 2 * s ≤ -1 / 2 := by
      simp [outward] at hs
      linarith
    rw [bendSide_of_le ht', bendCap_of_le_abs (by rw [le_abs]; right; linarith)]
    cases top <;> simp [turnLin, shiftLin, endFrame, outward, bentDir, div_eq_inv_mul]

/-- The parameter of an end is near it. -/
theorem le_of_level (e : Bool) : 1 / 2 ≤ -outward e * (1 - 2 * level e) := by
  cases e <;> norm_num [outward, level]

/-- An arc at one of its ends is on the face. -/
theorem bentArc_level (top e : Bool) (i : Fin n) :
    bentArc n top i (level e) = ((endPos n top e i).1, (endPos n top e i).2, level top) := by
  rw [bentArc_of_end top e i (le_of_level e)]
  cases top <;> cases e <;> norm_num [outward, level]

/-- The framing vectors at the ends are not zero. -/
theorem endFrame_ne_zero (top e : Bool) (i : Fin n) : D.endFrame top e i ≠ 0 := by
  intro h
  have h' := D.linearIndependent_bentFraming top i (level e)
  rw [D.bentFraming_of_end top e i (le_of_level e)] at h'
  refine h'.ne_zero 1 ?_
  simp [h]

/-- The ends lie in the open square. -/
theorem endPos_mem_openSquare (top e : Bool) (i : Fin n) :
    endPos n top e i ∈ openSquare := by
  have hn := cast_pos_of_fin i
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  refine ⟨?_, ?_, ?_⟩
  · cases top <;> cases e <;> norm_num [endPos, outward]
  · show 0 < (((i : ℕ) : ℝ) + 1 / 2) / n
    positivity
  · show (((i : ℕ) : ℝ) + 1 / 2) / n < 1
    rw [div_lt_one hn]
    linarith

/-- The positions of the ends are distinct. -/
theorem endPos_injective {top e e' : Bool} {i j : Fin n}
    (h : endPos n top e i = endPos n top e' j) : i = j ∧ e = e' := by
  simp only [endPos, Prod.mk.injEq] at h
  refine ⟨Fin.ext ?_, ?_⟩
  · have h2 := h.2
    rw [div_left_inj' (cast_pos_of_fin i).ne', add_left_inj] at h2
    exact_mod_cast h2
  · have h1 := h.1
    cases top <;> cases e <;> cases e' <;> first | rfl | (norm_num [outward] at h1)

variable [NeZero r]

/-- A point of a face over an end of an arc. -/
def bentEnd (top : Bool) (x : Fin n × Bool) : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool :=
  (endPos n top x.2 x.1, D.endFrame top x.2 x.1, (D.mark x.1).colour,
    (strands n fun i => (D.mark i).positive).upward x top)

/-- The points of the face `face` for the arcs with their ends on the face `top`. -/
def bentBoundary (top face : Bool) : Boundary (WeightModuleB r) where
  pts := {a | face = top ∧ a ∈ range (D.bentEnd top)}
  finite := (finite_range _).subset fun _ h => h.2
  mem_openSquare := by
    rintro _ ⟨-, ⟨x, rfl⟩⟩
    exact endPos_mem_openSquare top x.2 x.1
  framing_ne_zero := by
    rintro _ ⟨-, ⟨x, rfl⟩⟩
    exact D.endFrame_ne_zero top x.2 x.1
  position_injective := by
    rintro _ ⟨-, ⟨⟨i, e⟩, rfl⟩⟩ _ ⟨-, ⟨⟨j, e'⟩, rfl⟩⟩ h
    obtain ⟨rfl, rfl⟩ := endPos_injective h
    rfl

/-- Two parameters of arcs with the same point are equal. -/
theorem bentArc_injective {top : Bool} {i j : Fin n} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : bentArc n top i s = bentArc n top j s') :
    i = j ∧ s = s' := by
  have key : ∀ {i j : Fin n} {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ e : Bool,
      bentArc n top i (level e) = bentArc n top j s → i = j ∧ level e = s := by
    intro i j s hs e h
    by_cases hs0 : s ∈ Ioo (0 : ℝ) 1
    · exfalso
      have hc := piece_mem_openCube n top j (axis_mem hs0)
      have h' : piece n top j (1 - 2 * s, 0, 0) = bentArc n top i (level e) := h.symm
      rw [h', bentArc_level] at hc
      cases top <;> simp [openCube, level] at hc
    · obtain ⟨e', rfl⟩ : ∃ e', s = level e' := by
        rcases eq_or_lt_of_le hs.1 with h0 | h0
        · exact ⟨false, h0.symm⟩
        · rcases eq_or_lt_of_le hs.2 with h1 | h1
          · exact ⟨true, h1⟩
          · exact absurd ⟨h0, h1⟩ hs0
      rw [bentArc_level, bentArc_level] at h
      obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
      obtain ⟨rfl, rfl⟩ := endPos_injective (Prod.ext h1 (Prod.mk.injEq .. ▸ h2).1)
      exact ⟨rfl, rfl⟩
  by_cases h0 : s ∈ Ioo (0 : ℝ) 1
  · by_cases h1 : s' ∈ Ioo (0 : ℝ) 1
    · obtain ⟨rfl, h2⟩ := piece_injOn (axis_mem h0) (axis_mem h1) h
      exact ⟨rfl, by linarith [congrArg Prod.fst h2]⟩
    · obtain ⟨e', rfl⟩ : ∃ e', s' = level e' := by
        rcases eq_or_lt_of_le hs'.1 with h3 | h3
        · exact ⟨false, h3.symm⟩
        · rcases eq_or_lt_of_le hs'.2 with h4 | h4
          · exact ⟨true, h4⟩
          · exact absurd ⟨h3, h4⟩ h1
      obtain ⟨a, b⟩ := key hs e' h.symm
      exact ⟨a.symm, b.symm⟩
  · obtain ⟨e, rfl⟩ : ∃ e, s = level e := by
      rcases eq_or_lt_of_le hs.1 with h3 | h3
      · exact ⟨false, h3.symm⟩
      · rcases eq_or_lt_of_le hs.2 with h4 | h4
        · exact ⟨true, h4⟩
        · exact absurd ⟨h3, h4⟩ h0
    exact key hs' e h

/-- The ribbon diagram along the axes of the bent tubes on the face `top`. -/
def bentDiagram (top : Bool) :
    Diagram (D.bentBoundary top false) (D.bentBoundary top true) where
  graph := strands n fun i => (D.mark i).positive
  colouring := { ribbon := fun i : Fin n => (D.mark i).colour, coupon := fun c => c.elim0 }
  strand := bentArc n top
  framing := D.bentFraming top
  plaque := fun c => c.elim0
  boundary_covered := by
    intro face a ha
    obtain ⟨rfl, ⟨x, rfl⟩⟩ : face = top ∧ a ∈ range (D.bentEnd top) := by
      cases face <;> exact ha
    exact ⟨x, strands_isFree _ _ _, bentArc_level _ x.2 x.1⟩
  plaque_upward := fun c => c.elim0
  strand_contDiff := contDiff_bentArc top
  framing_contDiff := D.contDiff_bentFraming top
  plaque_contDiff := fun c => c.elim0
  framing_independent := fun i s _ => D.linearIndependent_bentFraming top i s
  plaque_immersion := fun c => c.elim0
  annular_periodic := fun _ h => by cases h
  strand_injective := by
    intro i j s s' hs hs' h
    obtain ⟨h1, h2⟩ := bentArc_injective hs hs' h
    exact ⟨h1, Or.inl h2⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := by
    intro i s hs hfree
    have h0 : s ≠ 0 := by simpa [level] using hfree false (strands_isFree _ _ _)
    have h1 : s ≠ 1 := by simpa [level] using hfree true (strands_isFree _ _ _)
    exact piece_mem_openCube n top i
      (axis_mem ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩)
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro ⟨(i : Fin n), e⟩ -
    refine ⟨top, D.bentEnd top (i, e), ?_, rfl, rfl, bentArc_level top e i,
      D.bentFraming_of_end top e i (le_of_level e), ?_⟩
    · cases top <;> exact ⟨rfl, mem_range_self _⟩
    · have hnear : ∀ᶠ s in 𝓝[Icc 0 1] (level e), 1 / 2 ≤ -outward e * (1 - 2 * s) := by
        refine nhdsWithin_le_nhds ?_
        cases e
        · filter_upwards [Iio_mem_nhds (show level false < 1 / 4 by norm_num [level])] with s hs
          simp [outward]
          linarith [show s < 1 / 4 from hs]
        · filter_upwards [Ioi_mem_nhds (show 3 / 4 < level true by norm_num [level])] with s hs
          simp [outward]
          linarith [show 3 / 4 < s from hs]
      filter_upwards [hnear] with s hs
      rw [bentArc_of_end top e i hs, D.bentFraming_of_end top e i hs,
        D.bentFraming_of_end top e i (le_of_level e)]
      exact ⟨rfl, rfl, rfl⟩

/-- The part of the drawing in the open cube consists of the arcs without their ends. -/
theorem mem_support_bentDiagram_inter_openCube {top : Bool} {p : ℝ × ℝ × ℝ} :
    p ∈ (D.bentDiagram top).support ∩ openCube ↔
      ∃ i, ∃ s ∈ Ioo (0 : ℝ) 1, p = bentArc n top i s := by
  constructor
  · rintro ⟨hp | hp, hc⟩
    · obtain ⟨_, ⟨(i : Fin n), rfl⟩, s, hs, rfl⟩ := hp
      have hne : ∀ e : Bool, s ≠ level e := by
        rintro e rfl
        change bentArc n top i (level e) ∈ openCube at hc
        rw [bentArc_level] at hc
        cases top <;> simp [openCube, level] at hc
      exact ⟨i, s, ⟨lt_of_le_of_ne hs.1 (Ne.symm (hne false)), lt_of_le_of_ne hs.2 (hne true)⟩, rfl⟩
    · obtain ⟨_, ⟨c, rfl⟩, -⟩ := hp
      exact c.elim0
  · rintro ⟨i, s, hs, rfl⟩
    exact ⟨Or.inl (mem_iUnion.2 ⟨i, s, Ioo_subset_Icc_self hs, rfl⟩),
      piece_mem_openCube n top i (axis_mem hs)⟩

/-- The part of the drawing in the open cube lies in the placed tubes. -/
theorem support_bentDiagram_subset (top : Bool) :
    (D.bentDiagram top).support ∩ openCube ⊆ BentTube.nhd n top := by
  intro p hp
  obtain ⟨i, s, hs, rfl⟩ := D.mem_support_bentDiagram_inter_openCube.1 hp
  exact piece_mem_nhd n top i (axis_mem hs)

/-- The placed tube of a numbered point is not empty. -/
theorem bentNhd_nonempty (n : ℕ) (top : Bool) (i : Fin n) : (BentTube.nhd n top).Nonempty :=
  ⟨_, piece_mem_nhd n top i (axis_mem (s := 1 / 2) (by norm_num))⟩

/-! ### The drawing in the cylinder -/

variable [Nonempty T.surface.carrier]

/-- The drawing of the bent tubes in the cylinder. -/
def bentChart (top : Bool) : ℝ × ℝ × ℝ → (BordismB.cylinder T.surface).carrier :=
  D.chart ∘ straighten n top

omit [NeZero r] in
/-- The drawing of the bent tubes is smooth. -/
theorem contMDiffOn_bentChart (top : Bool) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (D.bentChart top) (BentTube.nhd n top) :=
  D.contMDiffOn_chart.comp (contDiffOn_straighten top).contMDiffOn
    fun _ hq => D.straighten_mem_nhd top hq

omit [NeZero r] in
/-- The drawing of the bent tubes is injective. -/
theorem injOn_bentChart (top : Bool) : InjOn (D.bentChart top) (BentTube.nhd n top) :=
  D.injOn_chart.comp (injOn_straighten top) fun _ hq => D.straighten_mem_nhd top hq

omit [NeZero r] in
/-- The drawing of the bent tubes preserves orientation. -/
theorem preservesAt_bentChart (top : Bool) {q : ℝ × ℝ × ℝ} (hq : q ∈ BentTube.nhd n top) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (BordismB.cylinder T.surface).orientation (D.bentChart top) q :=
  Manifold.Orientation.PreservesAt.comp (D.preservesAt_chart (D.straighten_mem_nhd top hq))
    (preservesAt_straighten top hq)
    (D.mdifferentiableAt_chart (D.straighten_mem_nhd top hq))
    (((contDiffOn_straighten top).contDiffAt
      ((BentTube.isOpen_nhd n top).mem_nhds hq)).differentiableAt (by simp)).mdifferentiableAt

omit [NeZero r] in
/-- The drawing carries an arc to the vertical segment over its marked point. -/
theorem bentChart_bentArc (top : Bool) (i : Fin n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    D.bentChart top (bentArc n top i s) = cylinderPoint T.surface s (D.mark i).pt := by
  rw [bentChart, Function.comp_apply, straighten_bentArc top i hs, D.chart_tubeCentre]

/-- The coordinates in the squares of the vertical tubes near an end of a bent tube. -/
def endCoord (top e : Bool) (i : Fin n) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((tubeCentre n i).1 + slope n * (n * q.2 - (i : ℕ) - 1 / 2),
    (tubeCentre n i).2 - slope n * (outward top * outward e * (q.1 - 1 / 2) - 1 / 4))

/-- The height in the cylinder near an end of an arc, at a parameter of the collar. -/
def endHeight (e : Bool) (u : ℝ) : ℝ :=
  if e then 1 - collarProfile u else collarProfile u

omit [NeZero r] in
/-- Near every end the drawing is a product with a collar over the marked point: the map `j`
takes `T` into the surface `F` of the collar `c`, the marked point to `p`, and `c` is, over the
image of `j`, the collar of the corresponding end of the cylinder. -/
theorem isProductEnd_bent {F : ClosedOrientedManifold 2}
    (c : EuclideanHalfSpace 1 × F.carrier → (BordismB.cylinder T.surface).carrier)
    (top : Bool) (x : Fin n × Bool) (j : T.surface.carrier → F.carrier)
    (hj : ContMDiff (𝓡 2) (𝓡 2) ∞ j) (p : MarkedPoint r F)
    (hcol : (D.mark x.1).colour = p.colour)
    (hpos : (strands n fun i => (D.mark i).positive).upward x top = p.positive)
    (hpt : j (D.mark x.1).pt = p.pt)
    (hvec : (mfderiv (𝓡 2) (𝓡 2) j (D.mark x.1).pt (D.mark x.1).vec : EuclideanSpace ℝ (Fin 2))
      = p.vec)
    (hc : ∀ u : ℝ, 0 ≤ u → ∀ y, c (Manifold.halfLineMk u, j y) =
      cylinderPoint T.surface (endHeight x.2 u) y) :
    IsProductEnd c (BentTube.nhd n top) (D.bentChart top) top (D.bentEnd top x) p := by
  obtain ⟨i, e⟩ := x
  have hw := BentTube.outward_mul_self
  have hn := (cast_pos_of_fin i).ne'
  set A : ℝ × ℝ → ℝ := fun q => n * q.2 - (i : ℕ) - 1 / 2 with hA
  set B : ℝ × ℝ → ℝ := fun q => outward top * outward e * (q.1 - 1 / 2) - 1 / 4 with hB
  have hAB : A (endPos n top e i) = 0 ∧ B (endPos n top e i) = 0 := by
    constructor
    · simp only [hA, endPos]
      field_simp
      ring
    · simp only [hB, endPos]
      cases top <;> cases e <;> norm_num [outward]
  have hP : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), 0 < collarProfile u ∧ collarProfile u ≤ 1 / 4 := by
    intro u hu
    unfold collarProfile
    refine ⟨div_pos hu.1 (by linarith [hu.1]), ?_⟩
    rw [div_le_iff₀ (by linarith [hu.1])]
    linarith [hu.2]
  refine ⟨hcol, hpos, fun q => j (D.disc i (D.planeCoord i (endCoord top e i q))),
    fun u => 1 / 2 + outward top * ((1 - 2 * collarProfile u) ^ 2 / 2),
    {q | A q ^ 2 + B q ^ 2 < (1 / 8) ^ 2}, 1 / 2, isOpen_lt (by fun_prop) continuous_const, ?_,
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show A (endPos n top e i) ^ 2 + B (endPos n top e i) ^ 2 < (1 / 8) ^ 2
    rw [hAB.1, hAB.2]
    norm_num
  · have hc : ContinuousOn collarProfile (Ioo 0 (1 / 2)) :=
      collarHeight_bottom.1.mono (Ioo_subset_Ioo le_rfl (by norm_num))
    exact continuousOn_const.add
      (continuousOn_const.mul
        (((continuousOn_const.sub (continuousOn_const.mul hc)).pow 2).div_const 2))
  · intro u hu
    obtain ⟨h1, h2⟩ := hP u hu
    cases top <;> simp [outward] <;> constructor <;> nlinarith
  · have h0 : Tendsto collarProfile (𝓝[>] 0) (𝓝 0) := by
      simpa [level] using collarHeight_bottom.2.2
    have h := ((((h0.const_mul 2).const_sub 1).pow 2).div_const 2).const_mul (outward top)
      |>.const_add (1 / 2)
    convert h using 2
    cases top <;> norm_num [outward, level]
  · show j (D.disc i (D.planeCoord i (endCoord top e i (endPos n top e i)))) = p.pt
    have hcc : endCoord top e i (endPos n top e i) = tubeCentre n i := by
      refine Prod.ext ?_ ?_
      · show (tubeCentre n i).1 + slope n * A (endPos n top e i) = _
        rw [hAB.1, mul_zero, add_zero]
      · show (tubeCentre n i).2 - slope n * B (endPos n top e i) = _
        rw [hAB.2, mul_zero, sub_zero]
    rw [hcc, D.planeCoord_tubeCentre, D.disc_zero, hpt]
  · have hcc : endCoord top e i (endPos n top e i) = tubeCentre n i := by
      refine Prod.ext ?_ ?_
      · show (tubeCentre n i).1 + slope n * A (endPos n top e i) = _
        rw [hAB.1, mul_zero, add_zero]
      · show (tubeCentre n i).2 - slope n * B (endPos n top e i) = _
        rw [hAB.2, mul_zero, sub_zero]
    set L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
      ((slope n * n) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((-(slope n * (outward top * outward e))) • ContinuousLinearMap.fst ℝ ℝ ℝ) with hL
    have hcoord : HasFDerivAt (endCoord top e i) L (endPos n top e i) := by
      have h : endCoord top e i = fun q => L q +
          (((tubeCentre n i).1 - slope n * ((i : ℕ) + 1 / 2),
            (tubeCentre n i).2 + slope n * (outward top * outward e * (1 / 2) + 1 / 4)) :
          ℝ × ℝ) := by
        funext q
        refine Prod.ext ?_ ?_ <;> simp [endCoord, hL] <;> ring
      rw [h]
      exact L.hasFDerivAt.add_const _
    have hLf : L (D.endFrame top e i) = D.frame i := by
      have := (slope_pos n).ne'
      refine Prod.ext ?_ ?_
      · simp [hL, endFrame, bentDir]
        field_simp
      · simp [hL, endFrame, bentDir]
        cases top <;> cases e <;> simp [outward] <;> field_simp
    have key : ∀ q₀ : ℝ × ℝ, endCoord top e i (endPos n top e i) = q₀ →
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => j (D.disc i (D.planeCoord i (endCoord top e i q))))
          (endPos n top e i) (D.endFrame top e i) =
        mfderiv (𝓡 2) (𝓡 2) j (D.disc i (D.planeCoord i q₀))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => D.disc i (D.planeCoord i q)) q₀ (D.frame i)) := by
      rintro q₀ rfl
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => D.disc i (D.planeCoord i q))
          (endCoord top e i (endPos n top e i)) :=
        ((D.contMDiff_disc i).mdifferentiableAt (by simp)).comp _
          (D.hasFDerivAt_planeCoord i _).differentiableAt.mdifferentiableAt
      have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) j
          (D.disc i (D.planeCoord i (endCoord top e i (endPos n top e i)))) :=
        hj.mdifferentiableAt (by simp)
      have h3 := mfderiv_comp (endPos n top e i)
        (g := j ∘ fun q => D.disc i (D.planeCoord i q))
        (h2.comp (endCoord top e i (endPos n top e i)) h1)
        hcoord.differentiableAt.mdifferentiableAt
      have h4 := mfderiv_comp (endCoord top e i (endPos n top e i)) h2 h1
      have h5 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (endCoord top e i) (endPos n top e i)
          (D.endFrame top e i) = D.frame i := by
        rw [mfderiv_eq_fderiv, hcoord.fderiv]
        exact hLf
      refine (congrArg (fun L => L (D.endFrame top e i)) h3).trans ?_
      refine (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (j ∘ fun q => D.disc i (D.planeCoord i q))
        (endCoord top e i (endPos n top e i))) h5).trans ?_
      exact congrArg (fun L => L (D.frame i)) h4
    have key2 : ∀ y : T.surface.carrier, y = (D.mark i).pt → ∀ v : TangentSpace (𝓡 2) y,
        (v : EuclideanSpace ℝ (Fin 2)) = -(D.mark i).vec →
        (mfderiv (𝓡 2) (𝓡 2) j y v : EuclideanSpace ℝ (Fin 2)) = -p.vec := by
      rintro y rfl v rfl
      exact ((mfderiv (𝓡 2) (𝓡 2) j (D.mark i).pt).map_neg (D.mark i).vec).trans
        (congrArg Neg.neg hvec)
    refine (key (tubeCentre n i) hcc).trans ?_
    exact key2 _ (by rw [D.planeCoord_tubeCentre, D.disc_zero]) _
      (D.mfderiv_disc_planeCoord_frame i)
  · intro q hq u hu
    obtain ⟨h1, h2⟩ := hP u hu
    set t : ℝ := -outward e * (1 - 2 * collarProfile u) with ht
    have ht' : 1 / 2 ≤ -outward e * t := by
      rw [ht, ← mul_assoc, neg_mul_neg, hw, one_mul]
      linarith
    have hdom : ((t, A q, B q) : ℝ × ℝ × ℝ) ∈ tubeDomain := by
      refine ⟨?_, hq⟩
      show |t| < 1
      rw [ht, abs_lt]
      cases e <;> simp [outward] <;> constructor <;> linarith
    have hp : piece n top i (t, A q, B q) =
        (q.1, q.2, 1 / 2 + outward top * ((1 - 2 * collarProfile u) ^ 2 / 2)) := by
      rw [piece_of_end top e i ht']
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [hB]
        cases top <;> cases e <;> simp [outward]
      · simp only [hA]
        field_simp
        ring
      · show 1 / 2 + outward top * (t ^ 2 / 2) = _
        rw [ht, mul_pow, neg_sq, pow_two (outward e), hw, one_mul]
    rw [← hp]
    refine ⟨piece_mem_nhd n top i hdom, ?_⟩
    rw [hc u hu.1.le, bentChart, Function.comp_apply, straighten_piece top i hdom]
    have hline : line n i (t, A q, B q) =
        ((endCoord top e i q).1, (endCoord top e i q).2, endHeight e u) := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      show (1 - t) / 2 = endHeight e u
      rw [ht]
      cases e
      · simp [endHeight, outward]
      · simp [endHeight, outward]
        ring
    have htube : endCoord top e i q ∈ tube n i := line_mem_tube i hdom
    rw [hline, D.chart_of_mem (p := ((endCoord top e i q).1, (endCoord top e i q).2,
      endHeight e u)) htube]

omit [NeZero r] in
/-- The image under the drawing of a decorated point of an arc. -/
theorem ofChart_bentPoint (top : Bool) (i : Fin n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (a b c : ℝ) :
    (⟨D.bentChart top (bentArc n top i s),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (D.bentChart top) (bentArc n top i s)
        (a • deriv (bentArc n top i) s),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (D.bentChart top) (bentArc n top i s)
        (b • D.bentFraming top i s + c • deriv (bentArc n top i) s),
      (D.mark i).colour⟩ :
      Σ x : (BordismB.cylinder T.surface).carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) =
    ⟨cylinderPoint T.surface s (D.mark i).pt,
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => cylinderPoint T.surface u (D.mark i).pt) s 1,
      b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint T.surface s) (D.mark i).pt
          (-(D.mark i).vec) +
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => cylinderPoint T.surface u (D.mark i).pt) s 1,
      (D.mark i).colour⟩ := by
  set p := bentArc n top i s with hp
  have hq : p ∈ BentTube.nhd n top := piece_mem_nhd n top i (axis_mem hs)
  have hst : straighten n top p = ((tubeCentre n i).1, (tubeCentre n i).2, s) :=
    straighten_bentArc top i hs
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (straighten n top) p :=
    (((contDiffOn_straighten top).contDiffAt
      ((BentTube.isOpen_nhd n top).mem_nhds hq)).differentiableAt (by simp)).mdifferentiableAt
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D.chart (straighten n top p) :=
    D.mdifferentiableAt_chart (D.straighten_mem_nhd top hq)
  have h3 := mfderiv_comp p h1 h2
  have key : ∀ q₀ : ℝ × ℝ × ℝ, straighten n top p = q₀ → ∀ v w : ℝ × ℝ × ℝ,
      fderiv ℝ (straighten n top) p v = w →
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (D.bentChart top) p v :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D.chart q₀ w := by
    rintro q₀ rfl v w rfl
    have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (straighten n top) p v =
        fderiv ℝ (straighten n top) p v := by
      rw [mfderiv_eq_fderiv]
      rfl
    exact (congrArg (fun L => L v) h3).trans
      (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D.chart (straighten n top p)) h4)
  set L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D.chart
      ((tubeCentre n i).1, (tubeCentre n i).2, s) with hL
  have hh := D.mfderiv_chart_horizontal i hs (D.frame i)
  rw [D.planeEuclid_scale_smul_frame] at hh
  have hneg : mfderiv (𝓡 2) (𝓡 2) (D.disc i) 0 (-D.frameVec i) = -(D.mark i).vec :=
    (ContinuousLinearMap.map_neg (mfderiv (𝓡 2) (𝓡 2) (D.disc i) 0) (D.frameVec i)).trans
      (congrArg Neg.neg (D.mfderiv_frameVec i))
  rw [hneg] at hh
  have hv' : L (0, 0, 1) = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
      (fun u => cylinderPoint T.surface u (D.mark i).pt) s 1 := D.mfderiv_chart_vertical i hs
  have hh' : L ((D.frame i).1, (D.frame i).2, 0) = mfderiv (𝓡 2) (𝓡∂ (2 + 1))
      (cylinderPoint T.surface s) (D.mark i).pt (-(D.mark i).vec) := hh
  refine figurePoint_ext (D.bentChart_bentArc top i hs) ?_ ?_ _
  · refine (key _ hst _ (a • (0, 0, 1))
      (by rw [map_smul, fderiv_straighten_velocity top i hs])).trans ?_
    show L (a • (0, 0, 1)) = _
    rw [map_smul, hv']
    rfl
  · refine (key _ hst _ (b • ((D.frame i).1, (D.frame i).2, 0) + c • (0, 0, 1)) (by
      rw [map_add, map_smul, map_smul, fderiv_straighten_velocity top i hs,
        D.fderiv_straighten_bentFraming top i hs])).trans ?_
    show L (b • ((D.frame i).1, (D.frame i).2, 0) + c • (0, 0, 1)) = _
    rw [map_add, map_smul, map_smul, hv', hh']
    rfl

/-- The figure of the drawing of the bent ribbons in the cylinder is that of the vertical ribbons
over the marked points, directed upwards exactly over positive points and framed by minus their
tangent vectors; there is no coupon. -/
theorem ofChart_bentFigure (top : Bool) :
    (ManifoldFigure.ofChart (D.bentChart top)
      ({z ∈ (D.bentDiagram top).figure.1 | z.1 ∈ openCube}, (D.bentDiagram top).figure.2) :
      ManifoldFigure r (BordismB.cylinder T.surface).carrier) =
    ({z | ∃ p ∈ T.marks, ∃ t ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = ⟨cylinderPoint T.surface t p.pt,
        (a * if p.positive then 1 else -1) •
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint T.surface s p.pt) t 1,
        b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint T.surface t) p.pt (-p.vec) +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint T.surface s p.pt) t 1,
        p.colour⟩}, ∅) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨_, ⟨⟨(i : Fin n), s, hs, a, ha, b, hb, c, rfl⟩, hc⟩, rfl⟩
    obtain ⟨j, s', hs', h⟩ := D.mem_support_bentDiagram_inter_openCube.1
      (show bentArc n top i s ∈ (D.bentDiagram top).support ∩ openCube from
        ⟨Or.inl (mem_iUnion.2 ⟨i, s, hs, rfl⟩), hc⟩)
    obtain ⟨rfl, rfl⟩ := bentArc_injective hs (Ioo_subset_Icc_self hs') h
    exact ⟨D.mark i, D.mark_mem i, s, hs', a, ha, b, hb, c,
      D.ofChart_bentPoint top i hs' (a * outward (D.mark i).positive) b c⟩
  · rintro ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩
    obtain ⟨i, rfl⟩ := D.exists_mark p hp
    exact ⟨_, ⟨⟨i, t, Ioo_subset_Icc_self ht, a, ha, b, hb, c, rfl⟩,
      piece_mem_openCube n top i (axis_mem ht)⟩,
      D.ofChart_bentPoint top i ht (a * outward (D.mark i).positive) b c⟩
  · simp only [ManifoldFigure.ofChart, image_eq_empty]
    exact eq_empty_of_forall_notMem fun _ ⟨k, _⟩ => k.elim0

/-- Every bent ribbon has a meridian disc in its tube whose boundary the drawing sends away from
the vertical segments over the marked points. -/
theorem exists_bentMeridian (top : Bool) (i : Fin n) :
    ∃ p u v : ℝ × ℝ × ℝ, (D.bentDiagram top).IsMeridianDisc i p u v ∧
      (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ BentTube.nhd n top) ∧
      ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
        cylinderProj T.surface (D.bentChart top (p + a • u + b • v)) ∉
          MarkedPoint.pt '' T.marks := by
  set o : ℝ := outward (D.mark i).positive with ho
  have ho2 : o * o = 1 := BentTube.outward_mul_self _
  set L := fderiv ℝ (piece n top i) ((0, 0, 0) : ℝ × ℝ × ℝ) with hL
  have haff : ∀ a b : ℝ, piece n top i (0, a, b) =
      piece n top i (0, 0, 0) + a • L (0, 1, 0) + b • L (0, 0, 1) := by
    intro a b
    rw [hL, fderiv_piece, fderiv_piece, fderiv_cubeTube_two, fderiv_cubeTube_three]
    simp only [piece, cubeTube, turn, shift, turnLin, shiftLin]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  refine ⟨piece n top i (0, 0, 0), (1 / 16 : ℝ) • L (0, 1, 0), (-(o / 16)) • L (0, 0, 1),
    ?_, ?_, ?_⟩
  all_goals
    have hdom : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 →
        ((0, a / 16, -(o * b) / 16) : ℝ × ℝ × ℝ) ∈ tubeDomain := by
      intro a b hab
      refine ⟨by norm_num, ?_⟩
      show (a / 16) ^ 2 + (-(o * b) / 16) ^ 2 < (1 / 8) ^ 2
      have : (-(o * b) / 16) ^ 2 = b ^ 2 / 256 := by linear_combination (b ^ 2 / 256) * ho2
      nlinarith
    have hsum : ∀ a b : ℝ, piece n top i (0, 0, 0) + a • ((1 / 16 : ℝ) • L (0, 1, 0)) +
        b • ((-(o / 16)) • L (0, 0, 1)) = piece n top i (0, a / 16, -(o * b) / 16) := by
      intro a b
      rw [haff (a / 16) (-(o * b) / 16)]
      module
  · refine ⟨1 / 2, by norm_num, ?_, ?_, ?_⟩
    · show piece n top i (0, 0, 0) = bentArc n top i (1 / 2)
      rw [bentArc]
      norm_num
    · intro a b hab hmem
      rw [hsum] at hmem
      obtain ⟨j, s, hs, h⟩ := D.mem_support_bentDiagram_inter_openCube.1
        ⟨hmem, piece_mem_openCube n top i (hdom a b hab)⟩
      obtain ⟨-, h2⟩ := piece_injOn (hdom a b hab) (axis_mem hs) h
      simp only [Prod.mk.injEq] at h2
      refine ⟨by linarith [h2.2.1], ?_⟩
      have : o * b = 0 := by linarith [h2.2.2]
      exact (mul_eq_zero.1 this).resolve_left fun h0 => by simp [h0] at ho2
    · show 0 < det3 _ _ (o • deriv (bentArc n top i) (1 / 2))
      rw [(hasDerivAt_bentArc top i (1 / 2)).deriv]
      rw [show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, ← hL, ← map_smul, ← map_smul, ← map_smul,
        det3_map L]
      refine mul_pos (det3_fderiv_piece_pos n top i (p := (0, 0, 0)) (by norm_num)) ?_
      simp [det3]
      nlinarith [ho2]
  · intro a b hab
    rw [hsum]
    exact piece_mem_nhd n top i (hdom a b hab)
  · intro a b hab hmem
    rw [hsum, bentChart, Function.comp_apply, straighten_piece top i (hdom a b hab.le),
      D.chart_of_mem (line_mem_tube i (hdom a b hab.le)), cylinderProj_cylinderPoint] at hmem
    have h0 := D.eq_zero_of_disc_mem
      ((D.norm_planeCoord_lt (line_mem_tube i (hdom a b hab.le))).le.trans D.radius_le_one) hmem
    have h1 := D.planeCoord_injective i (h0.trans (D.planeCoord_tubeCentre i).symm)
    simp only [line, Prod.ext_iff, add_eq_left, sub_eq_self, mul_eq_zero] at h1
    have ha : a / 16 = 0 := h1.1.resolve_left (slope_pos n).ne'
    have hb : -(o * b) / 16 = 0 := h1.2.resolve_left (slope_pos n).ne'
    have : o * b = 0 := by linarith
    have hb0 : b = 0 := (mul_eq_zero.1 this).resolve_left fun h => by simp [h] at ho2
    have ha0 : a = 0 := by linarith
    simp [ha0, hb0] at hab

end CGP.MarkDiscs
