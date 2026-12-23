import Canon.CategoryTheory.Tricategory.VertexSource
import Canon.Lemmas.Tricategory.VertexBox
import Canon.Lemmas.Tricategory.PointBesideLine
import Canon.Lemmas.Tricategory.SlantedLine
import Canon.Lemmas.Tricategory.Cylinder
import Canon.Lemmas.Tricategory.VertexLines

/-!
# Tests for sources and targets

* every vertex has a source and a target, and in whichever box they are read, their points lie on
  the same lines;
* the values at the vertex of a rising line, in every box, at a vertex on a slanted line and at one
  beside a line;
* a square is source and target of its cylinder.
-/

namespace CategoryTheory.VertexSourceSanity

open Set Topology Filter
open scoped ContDiff unitInterval

noncomputable section

open ProgressiveExample Progressive3dDiagram

/-- The vertex of the rising line. -/
def risingVertex : rising.Vertex :=
  rising.toVertex ((dimAt_rising centre).trans risingDim_centre)

/-- The square with the wall `x = ½`. -/
def wallSquare : Progressive2dDiagram :=
  Progressive2dDiagram.ofDimFun wallDim isProgressive_wallDim

/-- The dimensions in the square with a wall. -/
theorem dimAt_wallSquare (q : Fin 2 → I) : wallSquare.dimAt q = wallDim q :=
  CubeStratification.dimAt_ofDimFun isProgressive_wallDim q

/-- The quarter of the unit interval. -/
def quarter : I :=
  ⟨1 / 4, by norm_num, by norm_num⟩

theorem half_lt_one : half < 1 := by
  rw [← Subtype.coe_lt_coe, coe_half]; norm_num

theorem zero_lt_half : 0 < half := by
  rw [← Subtype.coe_lt_coe, coe_half]; norm_num

/-- The bottom of the rising line is a square without strata of lower dimension. -/
theorem source_rising (q : Fin 2 → I) : rising.source.dimAt q = 2 := by
  rw [show rising.source.dimAt q = _ from rising.dimAt_face _ _ q, dimAt_rising,
    risingDim_bottom _ zero_lt_half]

/-- The top of the rising line has the point where the line ends. -/
theorem target_rising : rising.target.dimAt ![half, half] = 0 := by
  rw [show rising.target.dimAt ![half, half] = _ from rising.dimAt_face _ _ _, dimAt_rising]
  show risingDim ![half, half, 1] - 1 = 0
  rw [risingDim_eq_one_iff.2 ⟨rfl, rfl, half_lt_one⟩]

/-- The top of the rising line is otherwise one region. -/
theorem target_rising_off (q : Fin 2 → I) (h : q 0 ≠ half) : rising.target.dimAt q = 2 := by
  rw [show rising.target.dimAt q = _ from rising.dimAt_face _ _ q, dimAt_rising,
    risingDim_eq_three_iff.2 fun e => h e.1]

/-- Source and target differ. -/
theorem source_ne_target : rising.source.dimAt ≠ rising.target.dimAt := fun h => by
  have := source_rising ![half, half]
  rw [h, target_rising] at this
  exact absurd this (by decide)

/-- The box is empty of other vertices. -/
theorem risingVertex_unique (ν : rising.Vertex) : ν = risingVertex := by
  refine Subtype.ext ?_
  have h : risingDim ν.1 = 0 := (dimAt_rising ν.1).symm.trans (rising.dimAt_vertex ν)
  unfold risingDim at h
  split_ifs at h with hc
  exact hc

/-- A cube of side `½` around the vertex is a small box. -/
theorem isVertexBox_rising : rising.IsVertexBox risingVertex fun _ => 1 / 4 := by
  refine ⟨fun _ => by norm_num, fun i => ?_, fun q _ h => ?_, fun q _ i hi => ?_,
    fun q _ j _ => centre_mem_closure_stratum j⟩
  · show (1 / 4 : ℝ) ≤ half ∧ (half : ℝ) + 1 / 4 ≤ 1
    rw [coe_half]; norm_num
  · by_contra hne
    have h' : risingDim q = 0 := (dimAt_rising q).symm.trans h
    unfold risingDim at h'
    split_ifs at h' with hc
    exact hne hc
  · by_cases hl : q 0 = half ∧ q 1 = half ∧ half ≤ q 2
    · fin_cases i
      · show |(q 0 : ℝ) - half| < 1 / 4
        rw [hl.1]; simp
      · show |(q 1 : ℝ) - half| < 1 / 4
        rw [hl.2.1]; simp
      · have hi' : 2 < 3 - rising.dimAt q := hi
        show |(q 2 : ℝ) - half| < 1 / 4
        rw [show q = centre from
          congrArg Subtype.val (risingVertex_unique (rising.toVertex (p := q) (by omega)))]
        simp [centre]
    · have : rising.dimAt q = 3 := (dimAt_rising q).trans (risingDim_eq_three_iff.2 hl)
      omega

/-- The bottom of the box sees no stratum of lower dimension. -/
theorem vertexSource_rising (q : Fin 2 → I) :
    (vertexSource isVertexBox_rising).dimAt q = 2 := by
  rw [show (vertexSource isVertexBox_rising).dimAt q = _ from
    IsVertexBox.dimAt_face _ _ _ q, dimAt_rising]
  rw [risingDim_bottom _ ?_]
  rw [← Subtype.coe_lt_coe, isVertexBox_rising.coe_boxPoint (by norm_num)]
  show (half : ℝ) + 1 / 4 * -1 < half
  rw [coe_half]; norm_num

/-- The top of the box sees the point where it meets the line, in the middle. -/
theorem vertexTarget_rising : (vertexTarget isVertexBox_rising).dimAt ![half, half] = 0 := by
  rw [show (vertexTarget isVertexBox_rising).dimAt ![half, half] = _ from
    IsVertexBox.dimAt_face _ _ _ _, dimAt_rising]
  rw [risingDim_eq_one_iff.2 ⟨?_, ?_, ?_⟩]
  · refine Subtype.ext ?_
    rw [isVertexBox_rising.coe_boxPoint (by norm_num)]
    show (half : ℝ) + 1 / 4 * (2 * half - 1) = half
    rw [coe_half]; norm_num
  · refine Subtype.ext ?_
    rw [isVertexBox_rising.coe_boxPoint (by norm_num)]
    show (half : ℝ) + 1 / 4 * (2 * half - 1) = half
    rw [coe_half]; norm_num
  · rw [← Subtype.coe_lt_coe, isVertexBox_rising.coe_boxPoint (by norm_num)]
    show (half : ℝ) < half + 1 / 4 * 1
    rw [coe_half]; norm_num

/-- Away from the middle the top of the box is a region. -/
theorem vertexTarget_rising_off :
    (vertexTarget isVertexBox_rising).dimAt ![quarter, half] = 2 := by
  rw [show (vertexTarget isVertexBox_rising).dimAt ![quarter, half] = _ from
    IsVertexBox.dimAt_face _ _ _ _, dimAt_rising]
  rw [risingDim_eq_three_iff.2 fun e => ?_]
  have := congrArg Subtype.val e.1
  rw [isVertexBox_rising.coe_boxPoint (by norm_num)] at this
  change (half : ℝ) + 1 / 4 * (2 * (1 / 4) - 1) = half at this
  rw [coe_half] at this
  norm_num at this

/-- The vertex on the slanted line. -/
def slantedVertex : slanted.Vertex :=
  slanted.toVertex ((dimAt_slanted centre).trans slantDim_centre)

/-- A cube of side `½` around the vertex on the slanted line is a small box. -/
theorem isVertexBox_slanted : slanted.IsVertexBox slantedVertex fun _ => 1 / 4 := by
  refine ⟨fun _ => by norm_num, fun i => ?_,
    fun q _ h => slantDim_eq_zero_iff.1 ((dimAt_slanted q).symm.trans h), fun q hq i hi => ?_,
    fun q _ j _ => centre_mem_closure_slanted j⟩
  · show (1 / 4 : ℝ) ≤ half ∧ (half : ℝ) + 1 / 4 ≤ 1
    rw [coe_half]; norm_num
  · rcases slantDim_cases q with h | h | h
    · rw [slantDim_eq_zero_iff.1 h]
      show |(half : ℝ) - half| < 1 / 4
      simp
    · have hd : slanted.dimAt q = 1 := (dimAt_slanted q).trans h
      rw [hd] at hi
      have hz : |(q 2 : ℝ) - half| ≤ 1 / 4 := hq 2
      rw [coe_half, abs_le] at hz
      have e := (slantDim_eq_one_iff.1 h).2
      fin_cases i
      · show |(q 0 : ℝ) - half| < 1 / 4
        rw [congrFun e 0, coe_slantPoint_zero, coe_half, abs_lt]
        constructor <;> linarith [hz.1, hz.2]
      · show |(q 1 : ℝ) - half| < 1 / 4
        rw [congrFun e 1, coe_slantPoint_one, coe_half, abs_lt]
        constructor <;> linarith [hz.1, hz.2]
      · exact absurd hi (by decide)
    · have := (dimAt_slanted q).trans h
      omega

/-- Three eighths. -/
def threeEighths : I :=
  ⟨3 / 8, by norm_num, by norm_num⟩

/-- Five eighths. -/
def fiveEighths : I :=
  ⟨5 / 8, by norm_num, by norm_num⟩

/-- Three quarters. -/
def threeQuarters : I :=
  ⟨3 / 4, by norm_num, by norm_num⟩

/-- The point of the box `[¼, ¾]³` above the point `q` of its horizontal section at height `t`. -/
theorem boxPoint_slanted_eq {w : ℝ} (hw : w ∈ Icc (-1 : ℝ) 1) (q : Fin 2 → I) (t : I)
    (h2 : (t : ℝ) = 1 / 2 + 1 / 4 * w) (h0 : (q 0 : ℝ) = (t : ℝ))
    (h1 : (q 1 : ℝ) = (t : ℝ) / 2 + 1 / 4) :
    slanted.boxPoint slantedVertex (fun _ => 1 / 4) w q = slantPoint t := by
  funext i
  apply Subtype.ext
  rw [isVertexBox_slanted.coe_boxPoint hw]
  fin_cases i
  · show (half : ℝ) + 1 / 4 * (2 * (q 0 : ℝ) - 1) = (t : ℝ) / 2 + 1 / 4
    rw [coe_half, h0]; ring
  · show (half : ℝ) + 1 / 4 * (2 * (q 1 : ℝ) - 1) = (t : ℝ) / 4 + 3 / 8
    rw [coe_half, h1]; ring
  · show (half : ℝ) + 1 / 4 * w = t
    rw [coe_half, h2]

/-- The source of the vertex on the slanted line has the point where the line comes in, left of
the middle. -/
theorem vertexSource_slanted :
    (vertexSource isVertexBox_slanted).dimAt ![quarter, threeEighths] = 0 := by
  rw [show (vertexSource isVertexBox_slanted).dimAt ![quarter, threeEighths] = _ from
    IsVertexBox.dimAt_face _ _ _ _, dimAt_slanted,
    boxPoint_slanted_eq (t := quarter) (by norm_num) _ (by norm_num [quarter]) rfl
      (by norm_num [quarter, threeEighths]),
    slantDim_slantPoint fun e => by
      have := congrArg Subtype.val e
      norm_num [quarter, coe_half] at this]

/-- The source has no point at the mirror image. -/
theorem vertexSource_slanted_mirror :
    (vertexSource isVertexBox_slanted).dimAt ![threeQuarters, threeEighths] = 2 := by
  rw [show (vertexSource isVertexBox_slanted).dimAt ![threeQuarters, threeEighths] = _ from
    IsVertexBox.dimAt_face _ _ _ _, dimAt_slanted, slantDim_eq_three_iff.2 fun e => ?_]
  have := congrArg Subtype.val (congrFun e 0)
  rw [coe_slantPoint_zero, isVertexBox_slanted.coe_boxPoint (by norm_num),
    isVertexBox_slanted.coe_boxPoint (by norm_num)] at this
  change (half : ℝ) + 1 / 4 * (2 * (3 / 4) - 1) = ((half : ℝ) + 1 / 4 * -1) / 2 + 1 / 4 at this
  rw [coe_half] at this
  norm_num at this

/-- The target has the point where the line goes out, right of the middle. -/
theorem vertexTarget_slanted :
    (vertexTarget isVertexBox_slanted).dimAt ![threeQuarters, fiveEighths] = 0 := by
  rw [show (vertexTarget isVertexBox_slanted).dimAt ![threeQuarters, fiveEighths] = _ from
    IsVertexBox.dimAt_face _ _ _ _, dimAt_slanted,
    boxPoint_slanted_eq (t := threeQuarters) (by norm_num) _ (by norm_num [threeQuarters]) rfl
      (by norm_num [threeQuarters, fiveEighths]),
    slantDim_slantPoint fun e => by
      have := congrArg Subtype.val e
      norm_num [threeQuarters, coe_half] at this]

/-- The target has no point at the mirror image. -/
theorem vertexTarget_slanted_mirror :
    (vertexTarget isVertexBox_slanted).dimAt ![quarter, fiveEighths] = 2 := by
  rw [show (vertexTarget isVertexBox_slanted).dimAt ![quarter, fiveEighths] = _ from
    IsVertexBox.dimAt_face _ _ _ _, dimAt_slanted, slantDim_eq_three_iff.2 fun e => ?_]
  have := congrArg Subtype.val (congrFun e 0)
  rw [coe_slantPoint_zero, isVertexBox_slanted.coe_boxPoint (by norm_num),
    isVertexBox_slanted.coe_boxPoint (by norm_num)] at this
  change (half : ℝ) + 1 / 4 * (2 * (1 / 4) - 1) = ((half : ℝ) + 1 / 4 * 1) / 2 + 1 / 4 at this
  rw [coe_half] at this
  norm_num at this

/-- A straight wall looks the same along the edges where it ends as everywhere. -/
theorem wallSquare_straight (x y y' : I) :
    wallSquare.dimAt ![x, y] = wallSquare.dimAt ![x, y'] := by
  rw [dimAt_wallSquare, dimAt_wallSquare]
  rfl

/-- A cup with both ends on the edge `y = 1` is no progressive square, although it keeps away from
the sides `x = 0, 1`: it turns round. -/
theorem cup_not_square : ¬ ∃ s : Progressive2dDiagram, ∀ q,
    s.dimAt q = if (q 1 : ℝ) = 1 / 2 + 8 * ((q 0 : ℝ) - 1 / 2) ^ 2 then 1 else 2 := by
  rintro ⟨s, h⟩
  set p : Fin 2 → I := ![half, half]
  set g : ℝ → Fin 2 → I := fun e =>
    ![projIcc 0 1 zero_le_one (1 / 2 + e), projIcc 0 1 zero_le_one (1 / 2 + 8 * e ^ 2)]
  have hp : s.dimAt p = 1 := by
    rw [h, if_pos]
    show (half : ℝ) = 1 / 2 + 8 * ((half : ℝ) - 1 / 2) ^ 2
    rw [coe_half]; norm_num
  have hg : Continuous g := continuous_pi fun i => by
    fin_cases i <;>
      exact (continuous_projIcc (h := zero_le_one (α := ℝ))).comp (by fun_prop)
  have hg0 : g 0 = p := by
    funext i
    fin_cases i <;> simp [g, p] <;>
      exact Subtype.ext (by rw [projIcc_of_mem _ (by norm_num)]; norm_num [coe_half])
  obtain ⟨f, -, hdep, hev⟩ := s.isGraph.exists_graph p
  rw [hp] at hdep hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hg.tendsto' 0 p hg0).eventually hev)
  set e : ℝ := min (ε / 2) (1 / 8) with he
  have he0 : 0 < e := lt_min (half_pos hε) (by norm_num)
  have he1 : e ≤ 1 / 8 := min_le_right _ _
  have he2 : e < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hval : ∀ u : ℝ, |u| ≤ 1 / 8 →
      (g u 0 : ℝ) = 1 / 2 + u ∧ (g u 1 : ℝ) = 1 / 2 + 8 * u ^ 2 := fun u hu => by
    obtain ⟨hu1, hu2⟩ := abs_le.1 hu
    have : u ^ 2 ≤ 1 / 64 := by nlinarith
    constructor <;> simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      rw [projIcc_of_mem _ ⟨by nlinarith, by nlinarith⟩]
  have hon : ∀ u : ℝ, |u| = e → (g u 0 : ℝ) = f (fun l => (g u l : ℝ)) 0 := fun u hu => by
    obtain ⟨e0, e1⟩ := hval u (hu.le.trans he1)
    refine (hball u ?_).1 ?_ 0 (by norm_num)
    · rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, hu]
    · rw [h, if_pos]
      rw [e0, e1]; ring
  obtain ⟨a0, a1⟩ := hval e (by rw [abs_of_pos he0]; exact he1)
  obtain ⟨b0, b1⟩ := hval (-e) (by rw [abs_neg, abs_of_pos he0]; exact he1)
  have hf : f (fun l => (g e l : ℝ)) = f (fun l => (g (-e) l : ℝ)) := hdep _ _ fun i hi => by
    fin_cases i
    · exact absurd hi (by decide)
    · show (g e 1 : ℝ) = g (-e) 1
      rw [a1, b1]; ring
  have := hon e (abs_of_pos he0)
  have hn := hon (-e) (by rw [abs_neg, abs_of_pos he0])
  rw [hf, ← hn, a0, b0] at this
  linarith

/-- The dimensions in a cylinder. -/
theorem dimAt_cylinder (s : Progressive2dDiagram) (p : Fin 3 → I) :
    s.cylinder.dimAt p = s.dimAt ![p 0, p 1] + 1 :=
  Progressive3dDiagram.dimAt_ofDimFun _ _ p

/-- A square is the source of its cylinder. -/
theorem source_cylinder (s : Progressive2dDiagram) : s.cylinder.source.dimAt = s.dimAt := by
  funext q
  rw [show s.cylinder.source.dimAt q = _ from s.cylinder.dimAt_face _ _ q, dimAt_cylinder,
    Nat.add_sub_cancel]
  exact congrArg s.dimAt (funext fun i => by fin_cases i <;> rfl)

/-- A square is the target of its cylinder. -/
theorem target_cylinder (s : Progressive2dDiagram) : s.cylinder.target.dimAt = s.dimAt := by
  funext q
  rw [show s.cylinder.target.dimAt q = _ from s.cylinder.dimAt_face _ _ q, dimAt_cylinder,
    Nat.add_sub_cancel]
  exact congrArg s.dimAt (funext fun i => by fin_cases i <;> rfl)

/-- A cylinder has no vertices. -/
theorem cylinder_isEmpty_vertex (s : Progressive2dDiagram) : IsEmpty s.cylinder.Vertex :=
  ⟨fun ν => Nat.succ_ne_zero _ ((dimAt_cylinder s ν.1).symm.trans (s.cylinder.dimAt_vertex ν))⟩

/-- The cylinder over the wall is the surface `x = ½`. -/
theorem cylinder_wall (z : I) : wallSquare.cylinder.dimAt ![half, 0, z] = 2 := by
  simp [dimAt_cylinder, dimAt_wallSquare, wallDim]

/-- The lines of a square do not touch the sides `x = 0, 1`, its points lie inside, and there is
nothing of dimension above two. -/
theorem square_boundary (s : Progressive2dDiagram) (q : Fin 2 → I) :
    s.dimAt q ≤ 2 ∧ (s.dimAt q ≤ 1 → (q 0 : ℝ) ≠ 0 ∧ (q 0 : ℝ) ≠ 1) ∧
      (s.dimAt q = 0 → (q 1 : ℝ) ≠ 0 ∧ (q 1 : ℝ) ≠ 1) := by
  refine ⟨s.isGraph.dim_le q, fun h => ?_, fun h => ?_⟩
  · have h' := s.isGraph.boundary q 0 (by simp; omega)
    exact ⟨h'.1.ne', h'.2.ne⟩
  · have h' := s.isGraph.boundary q 1 (by simp; omega)
    exact ⟨h'.1.ne', h'.2.ne⟩

/-- A horizontal wall is no progressive square. -/
theorem horizontal_not_square :
    ¬ ∃ s : Progressive2dDiagram, ∀ q, s.dimAt q = if q 1 = half then 1 else 2 := by
  rintro ⟨s, h⟩
  have h' := s.isGraph.boundary ![0, half] 0 (by rw [h]; simp)
  simp at h'

/-- A line does not reach the sides of a vertex box. -/
theorem line_inside {Γ : Progressive3dDiagram} {ν : Γ.Vertex} {r : Fin 3 → ℝ}
    (h : Γ.IsVertexBox ν r) {q : Fin 3 → I} (hq : ∀ i, |(q i : ℝ) - ν.1 i| ≤ r i)
    (h1 : Γ.dimAt q = 1) : |(q 0 : ℝ) - ν.1 0| < r 0 ∧ |(q 1 : ℝ) - ν.1 1| < r 1 :=
  ⟨h.lt_of_mem q hq 0 (by omega), h.lt_of_mem q hq 1 (by omega)⟩

/-- Every vertex has a source and a target. -/
theorem exists_source_and_target (Γ : Progressive3dDiagram) (ν : Γ.Vertex) :
    ∃ (s t : Progressive2dDiagram) (r : Fin 3 → ℝ) (h : Γ.IsVertexBox ν r),
      vertexSource h = s ∧ vertexTarget h = t := by
  obtain ⟨r, h⟩ := exists_isVertexBox ν
  exact ⟨_, _, r, h, rfl, rfl⟩

variable {Γ : Progressive3dDiagram} {ν : Γ.Vertex} {r r' : Fin 3 → ℝ}

/-- The points of the source lie on the same lines in whichever box it is read. -/
theorem exists_equiv_points_vertexSource (h : Γ.IsVertexBox ν r) (h' : Γ.IsVertexBox ν r') :
    ∃ e : {q // (vertexSource h).dimAt q = 0} ≃ {q // (vertexSource h').dimAt q = 0},
      ∀ q : {q // (vertexSource h).dimAt q = 0}, ∃ j,
        Γ.boxPoint ν r (-1) q ∈ Γ.stratum j ∧ Γ.boxPoint ν r' (-1) (e q) ∈ Γ.stratum j := by
  obtain ⟨e, he⟩ := exists_equiv_vertexSource h
  obtain ⟨e', he'⟩ := exists_equiv_vertexSource h'
  refine ⟨e.trans e'.symm, fun q => ⟨e q, he q, ?_⟩⟩
  have := he' (e'.symm (e q))
  rwa [Equiv.apply_symm_apply] at this

/-- So do the points of the target. -/
theorem exists_equiv_points_vertexTarget (h : Γ.IsVertexBox ν r) (h' : Γ.IsVertexBox ν r') :
    ∃ e : {q // (vertexTarget h).dimAt q = 0} ≃ {q // (vertexTarget h').dimAt q = 0},
      ∀ q : {q // (vertexTarget h).dimAt q = 0}, ∃ j,
        Γ.boxPoint ν r 1 q ∈ Γ.stratum j ∧ Γ.boxPoint ν r' 1 (e q) ∈ Γ.stratum j := by
  obtain ⟨e, he⟩ := exists_equiv_vertexTarget h
  obtain ⟨e', he'⟩ := exists_equiv_vertexTarget h'
  refine ⟨e.trans e'.symm, fun q => ⟨e q, he q, ?_⟩⟩
  have := he' (e'.symm (e q))
  rwa [Equiv.apply_symm_apply] at this

/-- In every box the source of the vertex of the rising line is one region, and the target has one
point, in the middle. -/
theorem vertexSource_rising_of_box (h : rising.IsVertexBox risingVertex r) (q : Fin 2 → I) :
    (vertexSource h).dimAt q = 2 ∧
      (vertexTarget h).dimAt q = if q 0 = half ∧ q 1 = half then 0 else 2 := by
  have h0 := h.pos 0
  have h1 := h.pos 1
  have h2 := h.pos 2
  constructor
  · rw [show (vertexSource h).dimAt q = _ from h.dimAt_face _ _ q, dimAt_rising,
      risingDim_bottom _ ?_]
    rw [← Subtype.coe_lt_coe, h.coe_boxPoint (by norm_num)]
    show (half : ℝ) + r 2 * -1 < half
    linarith
  · rw [show (vertexTarget h).dimAt q = _ from h.dimAt_face _ _ q, dimAt_rising]
    have hc := h.coe_boxPoint (w := 1) (by norm_num) q
    have key : ∀ (i : Fin 3) (x : I), 0 < r i →
        ((half : ℝ) + r i * (2 * x - 1) = half ↔ x = half) := fun i x hi => by
        rw [add_eq_left, mul_eq_zero_iff_left hi.ne', sub_eq_zero, ← Subtype.coe_inj, coe_half]
        constructor <;> intro h <;> linarith
    have e0 : rising.boxPoint risingVertex r 1 q 0 = half ↔ q 0 = half := by
      rw [← Subtype.coe_inj, hc]
      exact key 0 _ h0
    have e1 : rising.boxPoint risingVertex r 1 q 1 = half ↔ q 1 = half := by
      rw [← Subtype.coe_inj, hc]
      exact key 1 _ h1
    have e2 : half < rising.boxPoint risingVertex r 1 q 2 := by
      rw [← Subtype.coe_lt_coe, hc]
      show (half : ℝ) < half + r 2 * 1
      linarith
    split_ifs with hq
    · rw [risingDim_eq_one_iff.2 ⟨e0.2 hq.1, e1.2 hq.2, e2⟩]
    · rw [risingDim_eq_three_iff.2 fun e => hq ⟨e0.1 e.1, e1.1 e.2.1⟩]

/-- A box reaching out of the cube is not small. -/
theorem not_isVertexBox_large : ¬ rising.IsVertexBox risingVertex fun _ => 3 / 4 := fun h => by
  have := (h.subset_cube 0).1
  change (3 / 4 : ℝ) ≤ half at this
  rw [coe_half] at this
  norm_num at this

/-- The vertex beside a line. -/
def besideVertex : beside.Vertex :=
  beside.toVertex ((dimAt_beside centre).trans (besideDim_eq_zero_iff.2 rfl))

/-- Source and target of a vertex beside a line are one region in every box, since no box reaches
the line. -/
theorem vertexSource_beside (h : beside.IsVertexBox besideVertex r) (q : Fin 2 → I) :
    (vertexSource h).dimAt q = 2 ∧ (vertexTarget h).dimAt q = 2 := by
  have key : ∀ j, beside.dim j = 1 → besideVertex.1 ∉ closure (beside.stratum j) :=
      fun j hj hc => by
    have hs : beside.stratum j ⊆ {p | p 0 = aside ∧ p 1 = half} := fun p hp =>
      besideDim_eq_one_iff.1
        ((dimAt_beside p).symm.trans ((CubeStratification.dimAt_eq hp).trans hj))
    exact centre_not_line (closure_minimal hs ((isClosed_eq (continuous_apply 0)
      continuous_const).inter (isClosed_eq (continuous_apply 1) continuous_const)) hc)
  have hd : ∀ p, beside.dimAt p - 1 = 0 ∨ beside.dimAt p - 1 = 2 := fun p => by
    rw [dimAt_beside, besideDim]
    split_ifs <;> simp
  constructor
  · obtain ⟨e, -⟩ := exists_equiv_vertexSource h
    refine (h.dimAt_face _ _ q).trans ((hd _).resolve_left fun h0 => ?_)
    have := (e ⟨q, (h.dimAt_face _ _ q).trans h0⟩).2
    exact key _ this.1 this.2.1
  · obtain ⟨e, -⟩ := exists_equiv_vertexTarget h
    refine (h.dimAt_face _ _ q).trans ((hd _).resolve_left fun h0 => ?_)
    have := (e ⟨q, (h.dimAt_face _ _ q).trans h0⟩).2
    exact key _ this.1 this.2.1

/-- A box of width zero is not small. -/
theorem not_isVertexBox_zero : ¬ rising.IsVertexBox risingVertex 0 := fun h =>
  lt_irrefl (0 : ℝ) (h.pos 0)

/-- The box need not be a cube: the source may be read in one that is flatter. -/
theorem vertexSource_of_unequal_sides :
    ∃ (r : Fin 3 → ℝ) (h : rising.IsVertexBox risingVertex r), r 0 ≠ r 2 ∧
      ∀ q, (vertexSource h).dimAt q = 2 := by
  have h : rising.IsVertexBox risingVertex ![1 / 4, 1 / 4, 1 / 8] := by
    refine ⟨fun i => by fin_cases i <;> norm_num, fun i => ?_,
      fun q _ h => congrArg Subtype.val (risingVertex_unique (rising.toVertex h)),
      fun q hq i hi => ?_, fun q _ j _ => centre_mem_closure_stratum j⟩
    · show (_ : ℝ) ≤ (half : ℝ) ∧ (half : ℝ) + _ ≤ 1
      rw [coe_half]
      fin_cases i <;> norm_num
    · by_cases hl : q 0 = half ∧ q 1 = half ∧ half ≤ q 2
      · fin_cases i
        · show |(q 0 : ℝ) - half| < 1 / 4
          rw [hl.1]; simp
        · show |(q 1 : ℝ) - half| < 1 / 4
          rw [hl.2.1]; simp
        · have hi' : 2 < 3 - rising.dimAt q := hi
          show |(q 2 : ℝ) - half| < 1 / 8
          rw [show q = centre from
            congrArg Subtype.val (risingVertex_unique (rising.toVertex (p := q) (by omega)))]
          simp [centre]
      · have : rising.dimAt q = 3 := (dimAt_rising q).trans (risingDim_eq_three_iff.2 hl)
        omega
  exact ⟨_, h, show (1 / 4 : ℝ) ≠ 1 / 8 by norm_num, fun q => (vertexSource_rising_of_box h q).1⟩

end

end CategoryTheory.VertexSourceSanity
