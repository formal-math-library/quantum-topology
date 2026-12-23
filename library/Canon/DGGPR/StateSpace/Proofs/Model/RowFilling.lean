/-
The fillings of the standard surface with rows of marks on its top sheet.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.RowMap

/-!
# Fillings with rows of marks

The surface of genus `g + 1` carries a row of marks on a line of the top sheet, at the places
where a shrinking of the segment puts evenly spread points, framed across the line.  The drawing of
a coupon with straight ribbons to a row and one loop round each hole, put into the handlebody by
the bent cube, is a filling of this surface.

## Main definitions

* `FieldTheoryResults.DGGPR.rowMark`, `FieldTheoryResults.DGGPR.rowSurface`: the marks and the surface.
* `FieldTheoryResults.DGGPR.rowChart`: the bent cube in the handlebody.
* `FieldTheoryResults.DGGPR.rowFilling`: **the fillings**.

## Main results

* `FieldTheoryResults.DGGPR.rowChart_rowTime`: the chart near the top face.
* `FieldTheoryResults.DGGPR.isAdmissible_rowFilling`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function DGGPR
open DGGPR.StateSpace DGGPR.Spanning

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable (g : ℕ) (s : Shrink)

/-! ### The chart -/

/-- The bent cube in the handlebody. -/
def rowChart (p : ℝ × ℝ × ℝ) : (Handlebody.bordism g).carrier :=
  Handlebody.ofSpace g (rowMap g s p)

theorem toSpace_rowChart {p : ℝ × ℝ × ℝ} (hp : p ∈ rowNhd g s) :
    Handlebody.toSpace g (rowChart g s p) = rowMap g s p :=
  Handlebody.toSpace_ofSpace g (Handlebody.openSolid_subset_solid g hp.2)

theorem contMDiffOn_rowChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (rowChart g s) (rowNhd g s) :=
  (Handlebody.contMDiffOn_ofSpace g).comp
    (contMDiff_iff_contDiff.2 (contDiff_rowMap g s)).contMDiffOn fun _ hp => hp.2

theorem injOn_rowChart : InjOn (rowChart g s) (rowNhd g s) := fun p hp q hq h => by
  refine injOn_rowMap g s hp.1 hq.1 ?_
  rw [← toSpace_rowChart g s hp, ← toSpace_rowChart g s hq, h]

theorem preservesAt_rowChart {p : ℝ × ℝ × ℝ} (hp : p ∈ rowNhd g s) :
    spaceManifoldOrientation.PreservesAt (Handlebody.bordism g).orientation (rowChart g s) p :=
  (Handlebody.preservesAt_ofSpace g hp.2).comp (preservesAt_rowMap g s hp.1)
    (((Handlebody.contMDiffOn_ofSpace g).contMDiffAt
      ((Handlebody.isOpen_openSolid g).mem_nhds hp.2)).mdifferentiableAt (by simp))
    ((contDiff_rowMap g s).differentiable (by simp) p).mdifferentiableAt

/-- The part of the top face over which the chart is a product with the collar. -/
def rowTopFace : Set (ℝ × ℝ) :=
  openSquare ∩ {q | |rowOffset (q.1, q.2, 1)| < rowWidth g} ∩ rowFoot g s ⁻¹' topRegion

theorem isOpen_rowTopFace : IsOpen (rowTopFace g s) :=
  ((isOpen_Ioo.prod isOpen_Ioo).inter
    (isOpen_lt (by unfold rowOffset; fun_prop) continuous_const)).inter
      (isOpen_topRegion.preimage (contDiff_rowFoot g s).continuous)

/-- **Near the top face the chart is the collar over the strip.** -/
theorem rowChart_rowTime {q : ℝ × ℝ} (hq : q ∈ rowTopFace g s) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 6) :
    (q.1, q.2, rowTime g u) ∈ rowNhd g s ∧
      rowChart g s (q.1, q.2, rowTime g u) =
        (Handlebody.bordism g).outCollar (Manifold.halfLineMk u, rowStrip g s q) := by
  obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
  obtain ⟨h0, h1⟩ := rowTime_mem_Ioo g hu
  have e := rowMap_rowTime g s hu hq3
  refine ⟨⟨⟨⟨hq1, by linarith, h1⟩, hq2⟩, ?_⟩, ?_⟩
  · show rowMap g s (q.1, q.2, rowTime g u) ∈ Handlebody.openSolid g
    rw [e, rowStrip, toSpace_outCollar_topPoint g hq3]
    refine mem_openSolid_of_flat g (fun k => ?_) ?_
    · exact (half_lt_factor g hq3 (by simp [Skein.ofCoords3_apply])
        (by simp [Skein.ofCoords3_apply]) k).le
    · rw [Manifold.halfLineMk, abs_of_pos (collarHeightAt_pos g _)]
      exact strictAnti_collarHeightAt g (by simpa [max_eq_left hu.1.le] using hu.1)
  · rw [rowChart, e, Handlebody.ofSpace_toSpace]

/-- The top part of the chart lies in the collar at the depth of its height. -/
theorem exists_rowTime_eq {t : ℝ} (ht : t ∈ Ioo (rowTime g 6) 1) :
    ∃ u ∈ Ioo (0 : ℝ) 6, rowTime g u = t := by
  obtain ⟨u, hu, e⟩ := intermediate_value_Ioo' (show (0 : ℝ) ≤ 6 by norm_num)
    (continuous_rowTime g).continuousOn (by rwa [rowTime_zero])
  exact ⟨u, hu, e⟩

/-! ### The points of a row -/

/-- The point of the plane under the mark `i` of a row of `n`. -/
def rowSpot (n : ℕ) (i : Fin n) : ℝ × ℝ :=
  (s.scale * Handlebody.rowPlace n i + s.shift, 27 / 10)

theorem abs_rowPlace_lt (n : ℕ) (i : Fin n) : |Handlebody.rowPlace n i| < 9 / 10 :=
  abs_lt.2 (Handlebody.rowPlace_mem n i)

theorem rowSpot_mem (n : ℕ) (i : Fin n) : rowSpot s n i ∈ topRegion := by
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_rowPlace_lt n i)
  obtain ⟨h3, h4⟩ := abs_le.1 s.abs_shift_le
  have := s.scale_le_one
  have := s.scale_pos
  refine ⟨⟨?_, ?_⟩, by norm_num [rowSpot], by norm_num [rowSpot]⟩ <;>
    simp only [rowSpot] <;> nlinarith

theorem injective_rowSpot (n : ℕ) : Function.Injective (rowSpot s n) := fun i j h => by
  have e : s.scale * Handlebody.rowPlace n i + s.shift =
      s.scale * Handlebody.rowPlace n j + s.shift := congrArg Prod.fst h
  exact (Handlebody.strictMono_rowPlace n).injective
    (mul_left_cancel₀ s.scale_pos.ne' (add_right_cancel e))

theorem rowFoot_xinv {q : ℝ} (hq : |q| ≤ 9 / 10) :
    rowFoot g s (Handlebody.xinv g q, 1 / 2) = (s.scale * q + s.shift, 27 / 10) := by
  simp [rowFoot, xinv_left_inverse, s.extend_of_abs_le hq]

theorem rowFoot_xinv_rowPlace (n : ℕ) (i : Fin n) :
    rowFoot g s (Handlebody.xinv g (Handlebody.rowPlace n i), 1 / 2) = rowSpot s n i :=
  rowFoot_xinv g s (abs_rowPlace_lt n i).le

theorem xinv_rowPlace_mem_rowTopFace (n : ℕ) (i : Fin n) :
    (Handlebody.xinv g (Handlebody.rowPlace n i), (1 / 2 : ℝ)) ∈ rowTopFace g s := by
  refine ⟨⟨⟨Handlebody.rowPlace_mem_cube g n i, by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · simpa [rowOffset] using rowWidth_pos g
  · show rowFoot g s _ ∈ topRegion
    rw [rowFoot_xinv_rowPlace]
    exact rowSpot_mem s n i

variable {C : Type u}

/-- The mark `i` of a row, framed across the line of the row. -/
def rowMark (row : List (C × Bool)) (i : Fin row.length) :
    MarkedPoint C (Handlebody.surface g) where
  pt := topPoint g (rowSpot s row.length i)
  positive := (row.get i).2
  vec := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topPoint g) (rowSpot s row.length i) (0, -rowScale g)
  vec_ne_zero h := (neg_ne_zero.2 (rowScale_pos g).ne') <| by
    exact congrArg Prod.snd
      (injective_mfderiv_topPoint g (rowSpot_mem s _ i) (h.trans (map_zero _).symm))
  colour := (row.get i).1

theorem injective_pt_rowMark (row : List (C × Bool)) :
    Function.Injective fun i => (rowMark g s row i).pt := fun i j h =>
  injective_rowSpot s _ (injOn_topPoint g (rowSpot_mem s _ i) (rowSpot_mem s _ j) h)

/-- **The surface of genus `g + 1` with a row of marks.** -/
@[reducible] def rowSurface (row : List (C × Bool)) : DecoratedSurface C where
  toExtendedSurface := Handlebody.extendedSurface g
  marks := range (rowMark g s row)
  finite_marks := finite_range _
  injOn_pt := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    exact congrArg (rowMark g s row) (injective_pt_rowMark g s row h)

/-! ### The fillings -/

/-- A product end from its data. -/
theorem isProductEnd_of {F : ClosedOrientedManifold 2} {X : Type}
    {c : EuclideanHalfSpace 1 × F.carrier → X} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X}
    {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}
    {f : ℝ × ℝ → F.carrier} {k : ℝ → ℝ} {U : Set (ℝ × ℝ)} {δ : ℝ}
    (hc : a.2.2.1 = p.colour) (hd : a.2.2.2 = p.positive) (hU : IsOpen U) (ha : a.1 ∈ U)
    (hδ : 0 < δ) (hk : ContinuousOn k (Ioo 0 δ)) (hk' : ∀ u ∈ Ioo (0 : ℝ) δ, k u ∈ Ioo (0 : ℝ) 1)
    (hlim : Tendsto k (𝓝[>] 0) (𝓝 (level top))) (hp : f a.1 = p.pt)
    (hv : @Eq (EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f a.1 a.2.1) p.vec)
    (he : ∀ q ∈ U, ∀ u ∈ Ioo (0 : ℝ) δ,
      (q.1, q.2, k u) ∈ N ∧ φ (q.1, q.2, k u) = c (Manifold.halfLineMk u, f q)) :
    IsProductEnd c N φ top a p :=
  ⟨hc, hd, f, k, U, δ, hU, ha, hδ, hk, hk', hlim, hp, hv, he⟩

/-- The strip carries the framing of the top face to that of the marks. -/
theorem mfderiv_rowStrip {q w : ℝ × ℝ} (e : rowFoot g s q = w) (hw : w ∈ topRegion) :
    @Eq (EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (rowStrip g s) q (0, -1))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topPoint g) w (0, -rowScale g)) := by
  subst e
  have hd : HasFDerivAt (rowFoot g s) _ q :=
    ((s.contDiff_extend.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_mul (3 * (g : ℝ) + 6)).sub_const
        (3 / 2))).prodMk
      ((((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).sub_const (1 / 2 : ℝ)).const_mul
        (rowScale g)).const_add (27 / 10))
  have h := mfderiv_comp q ((contMDiffAt_topPoint g hw).mdifferentiableAt (by simp))
    hd.differentiableAt.mdifferentiableAt
  refine (congrArg (fun L => L ((0, -1) : ℝ × ℝ)) h).trans ?_
  rw [mfderiv_eq_fderiv, hd.fderiv]
  refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (topPoint g) (rowFoot g s q))
    (show _ = ((0, -rowScale g) : ℝ × ℝ) from ?_)
  refine Prod.ext ?_ ?_
  · show deriv s.extend _ * ((3 * (g : ℝ) + 6) * 0) = 0
    ring
  · show rowScale g * (-1) = -rowScale g
    ring

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The ends on the coupon of a filling. -/
abbrev fillingRow (row : List (C × Bool)) (X : Fin (g + 1) → C) : List (C × Bool) :=
  Handlebody.handleRow g row (DefectTQFT.HandlebodyModel.loopColours g X)

variable {g s} in
omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Over the segment for marks the curve of the bend stays inside the handlebody. -/
theorem rowMap_mem_openSolid_of_bend {q t : ℝ} (hq : |q| ≤ 9 / 10)
    (ht : t ∈ Ico (9 / 10 : ℝ) 1) :
    rowMap g s (Handlebody.xinv g q, 1 / 2, t) ∈ Handlebody.openSolid g := by
  have hx : (3 * (g : ℝ) + 6) * Handlebody.xinv g q - 3 / 2 = q := xinv_left_inverse q
  obtain ⟨hA1, hA2⟩ : Handlebody.bendAlong t ∈ Icc (12 / 5 : ℝ) (27 / 10) := by
    have h0 : 0 ≤ Handlebody.bendShare t := Real.smoothTransition.nonneg _
    have h1 : Handlebody.bendShare t ≤ 1 := Real.smoothTransition.le_one _
    rcases le_or_gt t (19 / 20) with h | h
    · constructor <;> rw [Handlebody.bendAlong] <;> nlinarith [ht.1]
    · rw [Handlebody.bendAlong_of_ge h.le]; norm_num
  have hB : 0 ≤ Handlebody.bendUp (bendHeight g) t ∧
      Handlebody.bendUp (bendHeight g) t < bendHeight g / 10 := by
    have h0 : 0 ≤ Handlebody.bendShare t := Real.smoothTransition.nonneg _
    have h1 : Handlebody.bendShare t ≤ 1 := Real.smoothTransition.le_one _
    have := bendHeight_pos g
    have htl : t < 1 := ht.2
    rw [Handlebody.bendUp]
    exact ⟨mul_nonneg (by linarith) (mul_nonneg (by linarith [ht.1]) h0),
      by nlinarith [mul_le_of_le_one_right (show 0 ≤ t - 9 / 10 by linarith [ht.1]) h1]⟩
  refine mem_openSolid_of_flat g (fun k => ?_) ?_
  · have hw : s.scale * q + s.shift ∈ Ioo (-(5 / 4) : ℝ) (5 / 4) := by
      obtain ⟨h1, h2⟩ := abs_le.1 hq
      obtain ⟨h3, h4⟩ := abs_le.1 s.abs_shift_le
      have := s.scale_pos
      constructor <;> nlinarith
    refine (half_lt_factor g (w := (s.scale * q + s.shift, Handlebody.bendAlong t))
      ⟨hw, by linarith, by linarith⟩ ?_ ?_ k).le
    · simp [rowMap, bentMap, Skein.ofCoords3_apply, hx, s.extend_of_abs_le hq]
    · simp [rowMap, bentMap, Handlebody.bendMap, rowOffset, Skein.ofCoords3_apply]
  · have hpos : 0 ≤ raiseBy g (Handlebody.bendUp (bendHeight g) t) := by
      rw [← raiseBy_of_le g (z := 0) (by linarith [bendHeight_pos g])]
      exact (strictMono_raiseBy g).monotone hB.1
    simpa [rowMap, bentMap, Handlebody.bendMap, rowOffset, abs_of_nonneg hpos] using
      (strictMono_raiseBy g hB.2).trans_eq (raiseBy_bendHeight g)

variable {g s} in
theorem support_subset_rowNhd {row : List (C × Bool)} {X : Fin (g + 1) → C}
    {φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)} :
    (Handlebody.handleDiagram g row (DefectTQFT.HandlebodyModel.loopColours g X) φ).support ∩
      openCube ⊆ rowNhd g s := fun p hp => by
  have hwidth : p.2.1 = 1 / 2 → p ∈ rowStripSet g := fun hy =>
    ⟨hp.2, by simpa [rowOffset, hy] using rowWidth_pos g⟩
  rcases Handlebody.handleDiagram_support g hp.1 with h | ⟨i, t, ht, rfl⟩
  · exact ⟨hwidth h.1, rowMap_mem_openSolid g s h hp.2.2.1.le⟩
  · exact ⟨hwidth rfl, rowMap_mem_openSolid_of_bend (abs_rowPlace_lt _ i).le ⟨ht.1, hp.2.2.2⟩⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The end of a ribbon to the top face is a product at its mark. -/
theorem isProductEnd_rowMark (row : List (C × Bool)) (i : Fin row.length) :
    IsProductEnd (Handlebody.bordism g).outCollar (rowNhd g s) (rowChart g s) true
      ((Handlebody.xinv g (Handlebody.rowPlace row.length i), 1 / 2), ((0, -1) : ℝ × ℝ),
        (row.get i).1, (row.get i).2) (rowMark g s row i) := by
  refine isProductEnd_of (f := rowStrip g s) (k := rowTime g) (U := rowTopFace g s) (δ := 1) rfl
    rfl (isOpen_rowTopFace g s) (xinv_rowPlace_mem_rowTopFace g s _ i) one_pos
    (continuous_rowTime g).continuousOn (fun u hu => ?_) ?_ ?_ ?_
    fun q hq u hu => rowChart_rowTime g s hq ⟨hu.1, by linarith [hu.2]⟩
  · obtain ⟨h1, h2⟩ := rowTime_mem_Ioo g (u := u) ⟨hu.1, by linarith [hu.2]⟩
    exact ⟨by linarith, h2⟩
  · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa [level, rowTime_zero] using (continuous_rowTime g).tendsto 0
  · exact congrArg (topPoint g) (rowFoot_xinv_rowPlace g s _ i)
  · exact mfderiv_rowStrip g s (rowFoot_xinv_rowPlace g s row.length i) (rowSpot_mem s _ i)

/-- The graph of a filling. -/
def rowCobordismGraph (row : List (C × Bool)) (X : Fin (g + 1) → C)
    (φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)) :
    CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := rowSurface g s row) (Handlebody.bordism g) where
  bottom := Boundary.empty
  top := Handlebody.rowBoundary g row
  diagram := Handlebody.handleDiagram g row (DefectTQFT.HandlebodyModel.loopColours g X) φ
  nhd := rowNhd g s
  chart _ := rowChart g s
  isOpen_nhd := isOpen_rowNhd g s
  support_subset_nhd := support_subset_rowNhd
  contMDiffOn_chart _ := contMDiffOn_rowChart g s
  injOn_chart _ := injOn_rowChart g s
  preservesAt_chart _ _ hp := preservesAt_rowChart g s hp
  bottom_end _ ha := False.elim ha
  marks_bottom _ hp := False.elim hp
  top_end := by
    rintro _ ⟨i, rfl⟩
    exact ⟨rowMark g s row i, mem_range_self i,
      ⟨_, (rowChart_rowTime g s (xinv_rowPlace_mem_rowTopFace g s _ i) (u := 1)
        ⟨one_pos, by norm_num⟩).1⟩, isProductEnd_rowMark g s row i⟩
  marks_top := by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, mem_range_self i,
      ⟨_, (rowChart_rowTime g s (xinv_rowPlace_mem_rowTopFace g s _ i) (u := 1)
        ⟨one_pos, by norm_num⟩).1⟩, isProductEnd_rowMark g s row i⟩

/-- **The filling of the surface with a row by the handlebody with a coupon and loops.** -/
def rowFilling (row : List (C × Bool)) (X : Fin (g + 1) → C)
    (φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)) :
    DecoratedCobordism DecoratedSurface.empty (rowSurface g s row) :=
  ⟨Handlebody.bordism g, rowCobordismGraph g s row X φ, 0⟩

variable {g s}

/-- A filling with a projective colour in its row or on a loop is admissible. -/
theorem isAdmissible_rowFilling {row : List (C × Bool)} {X : Fin (g + 1) → C}
    {φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)}
    (h : (∃ i, Projective (row.get i).1) ∨ ∃ j, Projective (X j)) :
    (rowFilling g s row X φ).IsAdmissible := fun x _ => by
  have := Handlebody.connectedSpace g
  obtain ⟨r, hr, hmem⟩ : ∃ r : Fin (row.length + (g + 1)),
      Projective ((rowFilling g s row X φ).graph.diagram.colouring.ribbon r) ∧
      (rowFilling g s row X φ).graph.diagram.strand r (1 / 2) ∈ openCube := by
    rcases h with ⟨i, hi⟩ | ⟨j, hj⟩
    · refine ⟨Fin.castAdd (g + 1) i, ?_, ?_⟩
      · simpa [rowFilling, rowCobordismGraph, Handlebody.handleDiagram,
          Handlebody.handleColouring, Handlebody.handleColour] using hi
      · simp only [rowFilling, rowCobordismGraph, Handlebody.handleDiagram,
          Handlebody.handleStrand, Fin.addCases_left, Handlebody.rowStrand]
        exact ⟨⟨Handlebody.rowPlace_mem_cube g _ i, by norm_num, by norm_num⟩, by norm_num,
          by norm_num⟩
    · refine ⟨Fin.natAdd row.length j, ?_, ?_⟩
      · simpa [rowFilling, rowCobordismGraph, Handlebody.handleDiagram,
          Handlebody.handleColouring, Handlebody.handleColour,
          DefectTQFT.HandlebodyModel.loopColours] using hj
      · obtain ⟨h0, h1⟩ := Handlebody.sin_pi_mul_mem (s := 1 / 2) ⟨by norm_num, by norm_num⟩
        simp only [rowFilling, rowCobordismGraph, Handlebody.handleDiagram,
          Handlebody.handleStrand, Fin.addCases_right, Handlebody.loopStrand,
          Handlebody.loopHeight]
        exact ⟨⟨Handlebody.loopPlace_mem_cube g j _, by norm_num, by norm_num⟩, by linarith,
          by linarith⟩
  refine ⟨⟨_, (rowFilling g s row X φ).graph.support_subset_nhd ⟨Or.inl
    (mem_iUnion.2 ⟨r, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩), hmem⟩⟩, r, 1 / 2,
    ⟨by norm_num, by norm_num⟩, ?_, hr⟩
  exact (PreconnectedSpace.connectedComponent_eq_univ (X := (Handlebody.bordism g).carrier) x).ge
    (mem_univ _)

end FieldTheoryResults.DGGPR

end
