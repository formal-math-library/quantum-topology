/-
Tests for webs, edges and Tait colourings.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Separation.Connected
import Canon.InstantonFloer.Webs.Web
import Canon.Lemmas.GaugeAnalysis.WebGraph
import Canon.Lemmas.GaugeAnalysis.WebGraph.LinkedBridge
import Canon.Lemmas.GaugeAnalysis.WebGraph.LoopEdge
import Canon.Lemmas.GaugeAnalysis.WebsExamples.AxesVertex
import Canon.Lemmas.GaugeAnalysis.WebsExamples.CornerEdge
import Canon.Lemmas.GaugeAnalysis.WebsExamples.SecondOrder
import Canon.Lemmas.Manifold.PlaneCircleInSpace
import Canon.Lemmas.Manifold.SphereSimpleZero

/-!
# Tests for webs

The empty web has no edges and one Tait colouring.  The theta web, three parabolas through two
points, is planar, has three edges, each incident at both vertices, and six Tait colourings.  A
segment is no web with no vertices, and three rays in independent directions are no vertex of a
web.  A round circle is a web with one edge and three colours; its edge is no embedded bridge,
since a sphere crossing the circle crosses it twice, and stood upright or raised it is not planar.
The dumbbell, two circles joined by a segment, has the segment as an embedded bridge, a loop as
none, each loop incident at its own vertex alone, and no Tait colouring; the segment between two
linked circles is a bridge that is not embedded.  A web is smooth, not only once differentiable,
along its edges.  Every web has finitely many edges and an even number of vertices, and no vertex
has degree two, so the vertices are determined by the points.  A Tait colouring tells the edges at
a vertex apart, and a web with a vertex has a multiple of six Tait colourings.
-/

noncomputable section

namespace InstantonWeb

open scoped ContDiff Manifold
open Set

namespace WebSanity

/-- A point of space. -/
def pt (a b c : ℝ) : Space := WithLp.toLp 2 ![a, b, c]

@[simp] theorem pt_zero (a b c : ℝ) : pt a b c 0 = a := rfl
@[simp] theorem pt_one (a b c : ℝ) : pt a b c 1 = b := rfl
@[simp] theorem pt_two (a b c : ℝ) : pt a b c 2 = c := rfl

theorem ext3 {x y : Space} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i <;> assumption

theorem continuous_coord (i : Fin 3) : Continuous fun x : Space => x i :=
  PiLp.continuous_apply 2 _ i

theorem contDiffOn_coord (i : Fin 3) (s : Set Space) : ContDiffOn ℝ ∞ (fun x : Space => x i) s :=
  (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := i)).contDiffOn

theorem contDiffOn_pt {a b c : Space → ℝ} {s : Set Space} (ha : ContDiffOn ℝ ∞ a s)
    (hb : ContDiffOn ℝ ∞ b s) (hc : ContDiffOn ℝ ∞ c s) :
    ContDiffOn ℝ ∞ (fun x => pt (a x) (b x) (c x)) s := by
  refine contDiffOn_euclidean.2 fun i => ?_
  fin_cases i <;> assumption

/-- The slopes of the three edges of the theta web. -/
def slope : Fin 3 → ℝ := ![-1, 0, 1]

/-- The `k`-th edge of the theta web with its two ends. -/
def arc (k : Fin 3) : Set Space := (fun s => pt s (slope k * (1 - s ^ 2)) 0) '' Icc (-1) 1

/-- The points of the theta web. -/
def thetaSet : Set Space := ⋃ k, arc k

theorem mem_arc {k : Fin 3} {x : Space} :
    x ∈ arc k ↔ x 2 = 0 ∧ -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = slope k * (1 - x 0 ^ 2) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨rfl, hs.1, hs.2, rfl⟩
  · rintro ⟨h2, h0, h0', h1⟩
    exact ⟨x 0, ⟨h0, h0'⟩, ext3 rfl (by simp [h1]) (by simp [h2])⟩

theorem mem_thetaSet {x : Space} :
    x ∈ thetaSet ↔ x 2 = 0 ∧ -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ ∃ k, x 1 = slope k * (1 - x 0 ^ 2) := by
  simp only [thetaSet, mem_iUnion, mem_arc]
  constructor
  · rintro ⟨k, a, b, c, d⟩
    exact ⟨a, b, c, k, d⟩
  · rintro ⟨a, b, c, k, d⟩
    exact ⟨k, a, b, c, d⟩

theorem slope_eq_of_abs_sub_lt {j k : Fin 3} (h : |slope j - slope k| < 1 / 2) : j = k := by
  rw [abs_lt] at h
  fin_cases j <;> fin_cases k <;> simp [slope] at h ⊢ <;> linarith

/-- The chart at a point of an edge of the theta web. -/
def edgeChart (k : Fin 3) (s : ℝ) : OpenPartialHomeomorph Space Space where
  toFun x := pt (x 0 - s) (x 1 - slope k * (1 - x 0 ^ 2)) (x 2)
  invFun y := pt (y 0 + s) (y 1 + slope k * (1 - (y 0 + s) ^ 2)) (y 2)
  source := {x | -1 < x 0 ∧ x 0 < 1 ∧ |x 1 - slope k * (1 - x 0 ^ 2)| < (1 - x 0 ^ 2) / 2}
  target := {y | -1 < y 0 + s ∧ y 0 + s < 1 ∧ |y 1| < (1 - (y 0 + s) ^ 2) / 2}
  map_source' x hx := by simpa using hx
  map_target' y hy := by simpa using hy
  left_inv' x _ := ext3 (by simp) (by simp) (by simp)
  right_inv' y _ := ext3 (by simp) (by simp) (by simp)
  open_source := by
    exact
      (isOpen_lt continuous_const (continuous_coord 0)).and
        ((isOpen_lt (continuous_coord 0) continuous_const).and
          (isOpen_lt (f := fun x : Space => |x 1 - slope k * (1 - x 0 ^ 2)|)
            (g := fun x : Space => (1 - x 0 ^ 2) / 2)
            ((continuous_coord 1).sub (continuous_const.mul
              (continuous_const.sub ((continuous_coord 0).pow 2)))).abs
            ((continuous_const.sub ((continuous_coord 0).pow 2)).div_const 2)))
  open_target := by
    exact
      (isOpen_lt continuous_const ((continuous_coord 0).add continuous_const)).and
        ((isOpen_lt ((continuous_coord 0).add continuous_const) continuous_const).and
          (isOpen_lt (f := fun y : Space => |y 1|)
            (g := fun y : Space => (1 - (y 0 + s) ^ 2) / 2) (continuous_coord 1).abs
            ((continuous_const.sub
              (((continuous_coord 0).add continuous_const).pow 2)).div_const 2)))
  continuousOn_toFun := (contDiffOn_pt ((contDiffOn_coord 0 _).sub contDiffOn_const)
    ((contDiffOn_coord 1 _).sub
      (contDiffOn_const.mul (contDiffOn_const.sub ((contDiffOn_coord 0 _).pow 2))))
    (contDiffOn_coord 2 _)).continuousOn
  continuousOn_invFun := (contDiffOn_pt ((contDiffOn_coord 0 _).add contDiffOn_const)
    ((contDiffOn_coord 1 _).add (contDiffOn_const.mul
      (contDiffOn_const.sub (((contDiffOn_coord 0 _).add contDiffOn_const).pow 2))))
    (contDiffOn_coord 2 _)).continuousOn

theorem contDiffOn_edgeChart (k : Fin 3) (s : ℝ) (u v : Set Space) :
    ContDiffOn ℝ ∞ (edgeChart k s) u ∧ ContDiffOn ℝ ∞ (edgeChart k s).symm v :=
  ⟨contDiffOn_pt ((contDiffOn_coord 0 _).sub contDiffOn_const)
    ((contDiffOn_coord 1 _).sub
      (contDiffOn_const.mul (contDiffOn_const.sub ((contDiffOn_coord 0 _).pow 2))))
    (contDiffOn_coord 2 _),
  contDiffOn_pt ((contDiffOn_coord 0 _).add contDiffOn_const)
    ((contDiffOn_coord 1 _).add (contDiffOn_const.mul
      (contDiffOn_const.sub (((contDiffOn_coord 0 _).add contDiffOn_const).pow 2))))
    (contDiffOn_coord 2 _)⟩

/-- The chart at the vertex `(σ, 0, 0)` of the theta web. -/
def vertexChart (σ : ℝ) (hσ : σ * σ = 1) : OpenPartialHomeomorph Space Space where
  toFun x := pt (1 - σ * x 0) (x 1 / (1 + σ * x 0)) (x 2)
  invFun y := pt (σ * (1 - y 0)) (y 1 * (2 - y 0)) (y 2)
  source := {x | 0 < σ * x 0}
  target := {y | y 0 < 1}
  map_source' x hx := by
    simp only [mem_ofPred_eq, pt_zero] at hx ⊢
    linarith
  map_target' y hy := by
    simp only [mem_ofPred_eq, pt_zero] at hy ⊢
    rw [← mul_assoc, hσ]
    linarith
  left_inv' x hx := by
    simp only [mem_ofPred_eq] at hx
    refine ext3 ?_ ?_ (by simp)
    · simp only [pt_zero]
      linear_combination (x 0) * hσ
    · simp only [pt_one, pt_zero]
      have : 1 + σ * x 0 ≠ 0 := by linarith
      field_simp
      ring
  right_inv' y hy := by
    simp only [mem_ofPred_eq] at hy
    refine ext3 ?_ ?_ (by simp)
    · simp only [pt_zero]
      linear_combination -(1 - y 0) * hσ
    · simp only [pt_one, pt_zero]
      have e : σ * (σ * (1 - y 0)) = 1 - y 0 := by linear_combination (1 - y 0) * hσ
      have : (2 : ℝ) - y 0 ≠ 0 := by linarith
      rw [e, div_eq_iff (by linarith)]
      ring
  open_source := isOpen_lt continuous_const (continuous_const.mul (continuous_coord 0))
  open_target := isOpen_lt (continuous_coord 0) continuous_const
  continuousOn_toFun := (contDiffOn_pt (contDiffOn_const.sub (contDiffOn_const.mul
    (contDiffOn_coord 0 _))) ((contDiffOn_coord 1 _).div (contDiffOn_const.add
      (contDiffOn_const.mul (contDiffOn_coord 0 _))) fun x (hx : 0 < σ * x 0) => by linarith)
    (contDiffOn_coord 2 _)).continuousOn
  continuousOn_invFun := (contDiffOn_pt (contDiffOn_const.mul (contDiffOn_const.sub
    (contDiffOn_coord 0 _))) ((contDiffOn_coord 1 _).mul (contDiffOn_const.sub
      (contDiffOn_coord 0 _))) (contDiffOn_coord 2 _)).continuousOn

theorem hasLocalModel_vertex {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    HasLocalModel thetaSet (pt σ 0 0) (rays fun k => pt 1 (slope k) 0) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨vertexChart σ hσ2, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · change 0 < σ * σ
    linarith
  · refine ext3 ?_ ?_ ?_ <;> simp [vertexChart, hσ2]
  · exact contDiffOn_pt (contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_coord 0 _)))
      ((contDiffOn_coord 1 _).div (contDiffOn_const.add
        (contDiffOn_const.mul (contDiffOn_coord 0 _))) fun x (hx : 0 < σ * x 0) => by linarith)
      (contDiffOn_coord 2 _)
  · exact contDiffOn_pt (contDiffOn_const.mul (contDiffOn_const.sub (contDiffOn_coord 0 _)))
      ((contDiffOn_coord 1 _).mul (contDiffOn_const.sub (contDiffOn_coord 0 _)))
      (contDiffOn_coord 2 _)
  · change 0 < σ * x 0 at hx
    have hne : 1 + σ * x 0 ≠ 0 := by linarith
    have hsq : x 0 ^ 2 = (σ * x 0) ^ 2 := by linear_combination -(x 0 ^ 2) * hσ2
    change x ∈ thetaSet ↔ pt (1 - σ * x 0) (x 1 / (1 + σ * x 0)) (x 2) ∈ _
    rw [mem_thetaSet]
    constructor
    · rintro ⟨h2, hl, hr, k, hk⟩
      refine ⟨k, 1 - σ * x 0, ?_, ext3 (by simp) ?_ (by simp [h2])⟩
      · rcases hσ with rfl | rfl <;> linarith
      · simp [div_eq_iff hne, hk, hsq]
        ring
    · rintro ⟨k, t, ht, h⟩
      have h0 : 1 - σ * x 0 = t := by simpa using congrArg (fun y : Space => y 0) h
      have h1 : x 1 / (1 + σ * x 0) = t * slope k := by
        simpa using congrArg (fun y : Space => y 1) h
      have h2 : x 2 = 0 := by simpa using congrArg (fun y : Space => y 2) h
      refine ⟨h2, ?_, ?_, k, ?_⟩
      · rcases hσ with rfl | rfl <;> linarith
      · rcases hσ with rfl | rfl <;> linarith
      · rw [div_eq_iff hne] at h1
        rw [h1, hsq, ← h0]
        ring

/-- The theta web: three parabolas in the plane through the points `(±1, 0, 0)`. -/
def theta : Web where
  carrier := thetaSet
  vertices := {pt 1 0 0, pt (-1) 0 0}
  isCompact_carrier := isCompact_iUnion fun k =>
    isCompact_Icc.image (by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop)
  finite_vertices := (finite_singleton _).insert _
  vertices_subset := by
    rintro x (rfl | rfl) <;> refine mem_thetaSet.2 ⟨rfl, ?_, ?_, 1, ?_⟩ <;> simp [slope]
  smooth_edge := by
    rintro p ⟨hp, hv⟩
    obtain ⟨h2, hl, hr, k, hk⟩ := mem_thetaSet.1 hp
    have hl' : -1 < p 0 := by
      refine lt_of_le_of_ne hl fun h => hv (Or.inr ?_)
      exact ext3 h.symm (by simp [hk, ← h]) h2
    have hr' : p 0 < 1 := by
      refine lt_of_le_of_ne hr fun h => hv (Or.inl ?_)
      exact ext3 h (by simp [hk, h]) h2
    refine ⟨edgeChart k (p 0), ⟨hl', hr', ?_⟩, ?_, (contDiffOn_edgeChart k _ _ univ).1,
      (contDiffOn_edgeChart k _ univ _).2, fun x hx => ?_⟩
    · rw [hk, sub_self, abs_zero]
      nlinarith
    · change pt (p 0 - p 0) (p 1 - slope k * (1 - p 0 ^ 2)) (p 2) = 0
      exact ext3 (by simp) (by simp [hk]) (by simp [h2])
    · obtain ⟨a, b, c⟩ := hx
      change x ∈ thetaSet ↔ x 1 - slope k * (1 - x 0 ^ 2) = 0 ∧ x 2 = 0
      rw [mem_thetaSet]
      refine ⟨fun ⟨h2', _, _, j, hj⟩ => ⟨?_, h2'⟩,
        fun ⟨h1, h2'⟩ => ⟨h2', a.le, b.le, k, by linarith⟩⟩
      have hpos : 0 < 1 - x 0 ^ 2 := by nlinarith
      have : j = k := by
        refine slope_eq_of_abs_sub_lt ?_
        rw [hj, ← sub_mul, abs_mul, abs_of_pos hpos] at c
        nlinarith
      rw [hj, this, sub_self]
  planar_vertex := by
    have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧
        (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧ ¬ LinearIndependent ℝ d ∧
          HasLocalModel thetaSet (pt σ 0 0) (rays d) := by
      intro σ hσ
      refine ⟨fun k => pt 1 (slope k) 0, fun i h => ?_, fun i j hij h => ?_, fun h => ?_,
        hasLocalModel_vertex hσ⟩
      · simpa using congrArg (fun y : Space => y 0) h
      · obtain ⟨r, hr, e⟩ := (h.exists_pos_left (fun h0 => by
          simpa using congrArg (fun y : Space => y 0) h0) (fun h0 => by
          simpa using congrArg (fun y : Space => y 0) h0))
        have h0 : r = 1 := by simpa using congrArg (fun y : Space => y 0) e
        have h1 : r * slope i = slope j := by simpa using congrArg (fun y : Space => y 1) e
        rw [h0, one_mul] at h1
        exact hij (slope_eq_of_abs_sub_lt (by rw [h1]; simp))
      · have hs := Fintype.linearIndependent_iff.1 h ![1, -2, 1] (by
          refine ext3 ?_ ?_ ?_ <;> simp [Fin.sum_univ_three, slope] <;> norm_num) 0
        simp at hs
    rintro v (rfl | rfl)
    · exact key 1 (Or.inl rfl)
    · exact key (-1) (Or.inr rfl)

theorem mem_theta_sdiff {x : Space} :
    x ∈ theta.carrier \ theta.vertices ↔
      x 2 = 0 ∧ -1 < x 0 ∧ x 0 < 1 ∧ ∃ k, x 1 = slope k * (1 - x 0 ^ 2) := by
  constructor
  · rintro ⟨hx, hv⟩
    obtain ⟨h2, hl, hr, k, hk⟩ := mem_thetaSet.1 hx
    refine ⟨h2, lt_of_le_of_ne hl fun h => hv (Or.inr (ext3 h.symm (by simp [hk, ← h]) h2)),
      lt_of_le_of_ne hr fun h => hv (Or.inl (ext3 h (by simp [hk, h]) h2)), k, hk⟩
  · rintro ⟨h2, hl, hr, k, hk⟩
    refine ⟨mem_thetaSet.2 ⟨h2, hl.le, hr.le, k, hk⟩, ?_⟩
    rintro (rfl | rfl) <;> simp at hl hr

/-- The middle point of an edge. -/
def middle (k : Fin 3) : Space := pt 0 (slope k) 0

theorem middle_mem (k : Fin 3) : middle k ∈ theta.carrier \ theta.vertices :=
  mem_theta_sdiff.2 ⟨rfl, by simp [middle], by simp [middle], k, by simp [middle]⟩

/-- An edge of the theta web without its ends. -/
def openArc (k : Fin 3) : Set Space := (fun s => pt s (slope k * (1 - s ^ 2)) 0) '' Ioo (-1) 1

theorem continuous_arc (k : Fin 3) : Continuous fun s : ℝ => pt s (slope k * (1 - s ^ 2)) 0 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem connectedComponentIn_middle (k : Fin 3) :
    connectedComponentIn (theta.carrier \ theta.vertices) (middle k) = openArc k := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨h2, hl, hr, j, hj⟩ := mem_theta_sdiff.1 (connectedComponentIn_subset _ _ hx)
    let g : Space → ℝ := fun y => y 1 / (1 - y 0 ^ 2)
    have hne : ∀ y ∈ theta.carrier \ theta.vertices, (1 : ℝ) - y 0 ^ 2 ≠ 0 := fun y hy => by
      obtain ⟨-, a, b, -⟩ := mem_theta_sdiff.1 hy
      nlinarith
    have hC : IsPreconnected (g '' connectedComponentIn (theta.carrier \ theta.vertices)
        (middle k)) :=
      isPreconnected_connectedComponentIn.image g ((((continuous_coord 1).continuousOn).div
        (continuous_const.sub ((continuous_coord 0).pow 2)).continuousOn
          fun y hy => hne y (connectedComponentIn_subset _ _ hy)))
    have hfin : (g '' connectedComponentIn (theta.carrier \ theta.vertices)
        (middle k)).Finite := by
      refine (finite_range slope).subset ?_
      rintro _ ⟨y, hy, rfl⟩
      have hy' := connectedComponentIn_subset _ _ hy
      obtain ⟨-, -, -, i, hi⟩ := mem_theta_sdiff.1 hy'
      exact ⟨i, (eq_div_iff (hne y hy')).2 hi.symm⟩
    have hsub : (g '' connectedComponentIn (theta.carrier \ theta.vertices)
        (middle k)).Subsingleton :=
      Set.not_nontrivial_iff.1 fun hnt => hfin.not_infinite (hC.infinite_of_nontrivial hnt)
    have hs := hsub (mem_image_of_mem g hx)
      (mem_image_of_mem g (mem_connectedComponentIn (middle_mem k)))
    have hjk : j = k := by
      refine slope_eq_of_abs_sub_lt ?_
      have : slope j = slope k := by
        have h1 : g x = slope j := (div_eq_iff (hne x (connectedComponentIn_subset _ _ hx))).2 hj
        have h3 : g (middle k) = slope k := by simp [g, middle]
        rw [← h1, hs, h3]
      rw [this]
      simp
    exact ⟨x 0, ⟨hl, hr⟩, ext3 rfl (by simp [hj, hjk]) (by simp [h2])⟩
  · refine IsPreconnected.subset_connectedComponentIn
      (isPreconnected_Ioo.image _ (continuous_arc k).continuousOn)
      ⟨0, ⟨by norm_num, by norm_num⟩, by simp [middle]⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact mem_theta_sdiff.2 ⟨rfl, hs.1, hs.2, k, rfl⟩

/-- The edge of the theta web through the middle point of index `k`. -/
def edge (k : Fin 3) : theta.Edge := ⟨openArc k, middle k, middle_mem k,
  connectedComponentIn_middle k⟩

theorem edge_bijective : Function.Bijective edge := by
  refine ⟨fun j k h => ?_, fun ⟨s, x, hx, h⟩ => ?_⟩
  · have hm : middle j ∈ openArc k := by
      rw [show openArc k = openArc j from congrArg Subtype.val h.symm]
      exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp [middle]⟩
    obtain ⟨s, -, hs⟩ := hm
    have h0 : s = 0 := by simpa [middle] using congrArg (fun y : Space => y 0) hs
    have h1 : slope k * (1 - s ^ 2) = slope j := by
      simpa [middle] using congrArg (fun y : Space => y 1) hs
    exact slope_eq_of_abs_sub_lt (by simp [← h1, h0])
  · obtain ⟨h2, hl, hr, k, hk⟩ := mem_theta_sdiff.1 hx
    refine ⟨k, Subtype.ext ?_⟩
    change openArc k = s
    rw [← connectedComponentIn_middle k, ← h]
    refine connectedComponentIn_eq ?_
    rw [connectedComponentIn_middle k]
    exact ⟨x 0, ⟨hl, hr⟩, ext3 rfl (by simp [hk]) (by simp [h2])⟩

theorem isIncident_edge (k : Fin 3) {v : Space} (hv : v ∈ theta.vertices) :
    theta.IsIncident (edge k) v := by
  refine ⟨hv, ?_⟩
  have h := image_closure_subset_closure_image (s := Ioo (-1 : ℝ) 1) (continuous_arc k)
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at h
  rcases hv with rfl | rfl
  · exact h ⟨1, ⟨by norm_num, le_rfl⟩, ext3 rfl (by simp) rfl⟩
  · exact h ⟨-1, ⟨le_rfl, by norm_num⟩, ext3 rfl (by simp) rfl⟩

/-- The Tait colourings of the theta web are the permutations of the three colours. -/
theorem taitCount_theta : theta.taitCount = 6 := by
  have hv : pt 1 0 0 ∈ theta.vertices := Or.inl rfl
  let F : Equiv.Perm (Fin 3) → theta.TaitColouring := fun σ =>
    ⟨σ ∘ (Equiv.ofBijective _ edge_bijective).symm, fun v hv' c =>
      ⟨edge (σ.symm c), isIncident_edge _ hv', by simp⟩⟩
  have hF : Function.Bijective F := by
    refine ⟨fun σ τ h => Equiv.ext fun k => ?_, fun c => ?_⟩
    · have := congrFun (congrArg Subtype.val h) (edge k)
      simpa [F] using this
    · have hs : Function.Surjective (c.1 ∘ edge) := fun k => by
        obtain ⟨e, -, he⟩ := c.2 _ hv k
        obtain ⟨j, rfl⟩ := edge_bijective.2 e
        exact ⟨j, he⟩
      refine ⟨Equiv.ofBijective _ (Finite.injective_iff_surjective.2 hs |>.bijective_of_finite),
        Subtype.ext (funext fun e => ?_)⟩
      obtain ⟨j, rfl⟩ := edge_bijective.2 e
      simp [F]
  rw [Web.taitCount, ← Nat.card_eq_of_bijective F hF, Nat.card_eq_fintype_card]
  rfl

/-- A Tait colouring of the theta web gives different edges different colours. -/
theorem injective_taitColouring_theta (c : theta.TaitColouring) :
    Function.Injective (c.1 ∘ edge) := by
  refine Finite.injective_iff_surjective.2 fun k => ?_
  obtain ⟨e, -, he⟩ := c.2 (pt 1 0 0) (Or.inl rfl) k
  obtain ⟨j, rfl⟩ := edge_bijective.2 e
  exact ⟨j, he⟩

/-- Interchanging two colours gives another colouring. -/
theorem taitCount_theta_ne_one : theta.taitCount ≠ 1 := by
  rw [taitCount_theta]
  norm_num

/-- The theta web is planar but does not lie on the line `x 2 = x 0 = 0`. -/
theorem exists_planar_point_off_line :
    ∃ K : Web, K.IsPlanar ∧ ∃ x ∈ K.carrier, x 0 ≠ 0 :=
  ⟨theta, fun _ hx => (mem_thetaSet.1 hx).1, pt 1 0 0, theta.vertices_subset (Or.inl rfl),
    by simp⟩

/-- The theta web is planar. -/
theorem isPlanar_theta : theta.IsPlanar := fun _ hx => (mem_thetaSet.1 hx).1

/-- The empty web has no edge. -/
theorem isEmpty_edge_empty : IsEmpty Web.empty.Edge := ⟨fun ⟨_, _, h, _⟩ => h.1.elim⟩

/-- The empty web has one Tait colouring. -/
theorem taitCount_empty : Web.empty.taitCount = 1 := by
  have := isEmpty_edge_empty
  have : Unique Web.empty.TaitColouring :=
    { default := ⟨isEmptyElim, fun v hv => hv.elim⟩
      uniq := fun c => Subtype.ext (funext isEmptyElim) }
  exact Nat.card_unique

/-- The colours of a web without vertices are free: if it has an edge, their number is a multiple
of three. -/
theorem three_dvd_taitCount_of_no_vertices (K : Web) (hv : K.vertices = ∅) (he : Nonempty K.Edge) :
    3 ∣ K.taitCount := by
  have e : K.TaitColouring ≃ (K.Edge → Fin 3) :=
    Equiv.subtypeUnivEquiv fun c v h => absurd h (by simp [hv])
  rw [Web.taitCount, Nat.card_congr e]
  rcases finite_or_infinite K.Edge with hf | hi
  · rw [Nat.card_fun, Nat.card_fin]
    exact dvd_pow_self 3 Nat.card_pos.ne'
  · simp

/-- The empty web has no embedded bridge. -/
theorem not_isEmbeddedBridge_empty (e : Web.empty.Edge) : ¬ Web.empty.IsEmbeddedBridge e :=
  (isEmpty_edge_empty.false e).elim

/-- An embedded bridge is an edge of a web with points. -/
theorem IsEmbeddedBridge.nonempty {K : Web} {e : K.Edge} (h : K.IsEmbeddedBridge e) :
    K.carrier.Nonempty := by
  obtain ⟨f, x, -, hx, -⟩ := h
  exact ⟨f x, (hx.symm ▸ mem_singleton (f x) : f x ∈ range f ∩ K.carrier).2⟩

/-- A single point is no web without vertices: no chart at it shows a line. -/
theorem not_web_point (K : Web) (hv : K.vertices = ∅) : K.carrier ≠ {0} := by
  intro hK
  obtain ⟨φ, h0, hφ, -, -, h⟩ := K.smooth_edge 0 ⟨by simp [hK], by simp [hv]⟩
  have ht : (0 : Space) ∈ φ.target := hφ ▸ φ.map_source h0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 φ.open_target 0 ht
  have hy : pt (ε / 2) 0 0 ∈ φ.target := hball (by
    simp only [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three,
      pt_zero, pt_one, pt_two]
    norm_num
    rw [abs_of_pos hε, Real.sqrt_sq (by linarith : (0 : ℝ) ≤ ε / 2)]
    linarith)
  have hmem := (h _ (φ.map_target hy)).2 (by rw [φ.right_inv hy]; exact ⟨rfl, rfl⟩)
  rw [hK, mem_singleton_iff] at hmem
  have := φ.right_inv hy
  rw [hmem, hφ] at this
  have := congrArg (fun y : Space => y 0) this
  simp at this
  linarith

open PlaneCircle in
/-- The round circle without vertices. -/
def ring : Web where
  carrier := {x | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = 1}
  vertices := ∅
  isCompact_carrier := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall
      (x := (0 : Space)) (r := 2)).subset fun x hx => ?_)
    · exact (isClosed_eq (continuous_coord 2) continuous_const).inter
        (isClosed_eq (((continuous_coord 0).pow 2).add ((continuous_coord 1).pow 2))
          continuous_const)
    · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      simp [Fin.sum_univ_three, hx.1, hx.2]
  finite_vertices := finite_empty
  vertices_subset := empty_subset _
  smooth_edge p hp := by
    obtain ⟨⟨h2, h⟩, -⟩ := hp
    have hp' : p = point (0 + p 0) (p 1) 0 := ext_coord (zero_add _).symm rfl h2
    refine ⟨chart 0 (p 0) (p 1) h, (congrArg (· ∈ _) hp').mpr (chart_center h).1,
      (congrArg (fun y => chart 0 (p 0) (p 1) h y) hp').trans (chart_center h).2,
      (contDiffOn_chart h subset_rfl subset_rfl).1, (contDiffOn_chart h subset_rfl subset_rfl).2,
      fun x hx => ?_⟩
    have := mem_circle_iff_chart h hx
    rwa [sub_zero] at this
  planar_vertex v hv := hv.elim

/-- The edge of the round circle. -/
theorem nonempty_edge_ring : Nonempty ring.Edge :=
  ⟨⟨_, pt 1 0 0, ⟨⟨rfl, by simp⟩, id⟩, rfl⟩⟩

/-- The round circle is connected. -/
theorem isPreconnected_ring : IsPreconnected ring.carrier := by
  have h : ring.carrier = range fun θ : ℝ => pt (Real.cos θ) (Real.sin θ) 0 := by
    refine Subset.antisymm (fun x ⟨h2, h⟩ => ?_) ?_
    · let z : ℂ := ⟨x 0, x 1⟩
      have hz : ‖z‖ = 1 := by
        rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
        linear_combination h
      have hc := Complex.norm_mul_cos_arg z
      have hs := Complex.norm_mul_sin_arg z
      rw [hz, one_mul] at hc hs
      exact ⟨z.arg, ext3 hc hs h2.symm⟩
    · rintro _ ⟨θ, rfl⟩
      exact ⟨rfl, by simp⟩
  rw [h]
  exact isPreconnected_range ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))

/-- The round circle has one edge and so three Tait colourings, one for each colour. -/
theorem taitCount_ring : ring.taitCount = 3 := by
  have hc : ring.carrier \ ring.vertices = ring.carrier := sdiff_empty
  have : Subsingleton ring.Edge := ⟨fun ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩ => Subtype.ext <|
    connectedComponentIn_eq <| by
      rw [hc] at hx hy ⊢
      exact isPreconnected_ring.subset_connectedComponentIn hx subset_rfl hy⟩
  have : Nonempty ring.Edge := nonempty_edge_ring
  have e : ring.TaitColouring ≃ (ring.Edge → Fin 3) :=
    Equiv.subtypeUnivEquiv fun c v h => absurd h (notMem_empty v)
  rw [Web.taitCount, Nat.card_congr e, Nat.card_fun, Nat.card_fin, Nat.card_of_subsingleton
    (Classical.arbitrary ring.Edge), pow_one]

/-- The exchange of the second and third coordinates of space. -/
def swapCoord : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 3) 2)

theorem swapCoord_apply (x : Space) (i : Fin 3) :
    swapCoord x i = x (Equiv.swap (1 : Fin 3) 2 i) := by
  simp [swapCoord, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- The round circle stood upright: the image of `ring` in the plane `x 1 = 0`. -/
def uprightRing : Web where
  carrier := swapCoord ⁻¹' ring.carrier
  vertices := ∅
  isCompact_carrier :=
    swapCoord.toHomeomorph.isClosedEmbedding.isCompact_preimage ring.isCompact_carrier
  finite_vertices := finite_empty
  vertices_subset := empty_subset _
  smooth_edge p hp := by
    obtain ⟨φ, h1, h2, h3, h4, h5⟩ := ring.smooth_edge (swapCoord p) ⟨hp.1, notMem_empty _⟩
    exact ⟨swapCoord.toHomeomorph.toOpenPartialHomeomorph.trans φ, ⟨trivial, h1⟩, h2,
      h3.comp swapCoord.contDiff.contDiffOn fun x hx => hx.2,
      (swapCoord.symm.contDiff.comp_contDiffOn h4).mono fun y hy => hy.1,
      fun x hx => h5 (swapCoord x) hx.2⟩
  planar_vertex v hv := hv.elim

/-- The upright round circle is not planar: it passes through `(0, 0, 1)`. -/
theorem not_isPlanar_uprightRing : ¬ uprightRing.IsPlanar := fun h => by
  have hmem : pt 0 0 1 ∈ uprightRing.carrier := by
    refine ⟨?_, ?_⟩ <;> simp [swapCoord_apply, Equiv.swap_apply_of_ne_of_ne]
  simpa using h _ hmem

/-- The round circle at height one. -/
def raisedRing : Web where
  carrier := Homeomorph.subRight (pt 0 0 1) ⁻¹' ring.carrier
  vertices := ∅
  isCompact_carrier :=
    (Homeomorph.subRight _).isClosedEmbedding.isCompact_preimage ring.isCompact_carrier
  finite_vertices := finite_empty
  vertices_subset := empty_subset _
  smooth_edge p hp := by
    obtain ⟨φ, h1, h2, h3, h4, h5⟩ := ring.smooth_edge (p - pt 0 0 1) ⟨hp.1, notMem_empty _⟩
    exact ⟨(Homeomorph.subRight (pt 0 0 1)).toOpenPartialHomeomorph.trans φ, ⟨trivial, h1⟩, h2,
      h3.comp (contDiff_id.sub contDiff_const).contDiffOn fun x hx => hx.2,
      ((contDiff_id.add contDiff_const).comp_contDiffOn h4).mono fun y hy => hy.1,
      fun x hx => h5 _ hx.2⟩
  planar_vertex v hv := hv.elim

/-- The raised circle is not planar: it lies in a plane, but not in that of height zero. -/
theorem not_isPlanar_raisedRing : ¬ raisedRing.IsPlanar := fun h => by
  have hmem : pt 1 0 1 ∈ raisedRing.carrier := by
    refine ⟨?_, ?_⟩ <;> simp
  simpa using h _ hmem

open PlaneCircle in
/-- A web that is one round circle has no embedded bridge: a sphere that crosses the circle does
so more than once. -/
theorem not_isEmbeddedBridge_of_circle {K : Web}
    (hK : K.carrier = {x | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = 1}) (e : K.Edge) :
    ¬ K.IsEmbeddedBridge e := by
  rintro ⟨f, x, hf, hfK, -, v, hv, hnot⟩
  let F : Space → EuclideanSpace ℝ (Fin 2) := fun y =>
    WithLp.toLp 2 ![y 0 ^ 2 + y 1 ^ 2 - 1, y 2]
  have hF : ContDiff ℝ ∞ F := contDiff_euclidean.2 fun i => by
    fin_cases i
    · exact (((contDiffOn_univ.1 (contDiffOn_coord 0 univ)).pow 2).add
        ((contDiffOn_univ.1 (contDiffOn_coord 1 univ)).pow 2)).sub contDiff_const
    · exact contDiffOn_univ.1 (contDiffOn_coord 2 univ)
  have hzero (y : Space) : F y = 0 ↔ y ∈ K.carrier := by
    rw [hK]
    constructor
    · intro h
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
      exact ⟨by simpa [F] using h1, by simpa [F, sub_eq_zero] using h0⟩
    · rintro ⟨h2, h⟩
      ext i
      fin_cases i <;> simp [F, h, h2]
  have hx : f x ∈ K.carrier := (hfK.ge rfl).2
  have hx' := hx
  rw [hK] at hx'
  obtain ⟨h2, h01⟩ := hx'
  let G : EuclideanSpace ℝ (Fin 2) → Space := fun z =>
    pt (Real.sqrt (1 + z 0) * f x 0) (Real.sqrt (1 + z 0) * f x 1) (z 1)
  have hG0 : G 0 = f x := ext3 (by simp [G]) (by simp [G]) (by simp [G, h2])
  have hGd : DifferentiableAt ℝ G 0 := by
    refine differentiableAt_euclidean.2 fun i => ?_
    have hs : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) => Real.sqrt (1 + z 0)) 0 :=
      (((contDiff_piLp_apply (𝕜 := ℝ) (n := ∞) (p := 2) (E := fun _ : Fin 2 => ℝ)
        (i := 0)).differentiable (by simp)).differentiableAt.const_add 1).sqrt (by simp)
    fin_cases i
    · exact hs.mul_const _
    · exact hs.mul_const _
    · exact ((contDiff_piLp_apply (𝕜 := ℝ) (n := ∞) (p := 2) (E := fun _ : Fin 2 => ℝ)
        (i := 1)).differentiable (by simp)).differentiableAt
  have hinv : F ∘ G =ᶠ[nhds 0] id := by
    have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 2) | 0 < 1 + z 0} :=
      isOpen_lt continuous_const (continuous_const.add (PiLp.continuous_apply 2 _ 0))
    filter_upwards [hopen.mem_nhds (by simp)] with z hz
    ext i
    fin_cases i
    · change (Real.sqrt (1 + z 0) * f x 0) ^ 2 + (Real.sqrt (1 + z 0) * f x 1) ^ 2 - 1 = z 0
      rw [mul_pow, mul_pow, Real.sq_sqrt hz.le]
      linear_combination (1 + z 0) * h01
    · rfl
  have hcomp : (fderiv ℝ F (f x)).comp (fderiv ℝ G 0) = ContinuousLinearMap.id ℝ _ := by
    rw [← hG0, ← fderiv_comp 0 ((hF.differentiable (by simp)).differentiableAt) hGd,
      hinv.fderiv_eq, fderiv_id]
  obtain ⟨w, hw⟩ := SphereZero.tangentConeAt_subset_range_mfderiv (x₀ := x) hf.contMDiff hF
    (Manifold.IsImmersion.injective_mfderiv (by decide) hf.isImmersion x)
    (fun z => ⟨fderiv ℝ G 0 z, DFunLike.congr_fun hcomp z⟩) ((hzero _).2 hx)
    (fun y hy => hf.isEmbedding.injective (hfK.le ⟨mem_range_self y, (hzero _).1 hy⟩))
    (fun y hy => (hzero y).2 hy) hv
  exact hnot ⟨w, hw⟩

/-- The round circle has no embedded bridge. -/
theorem not_isEmbeddedBridge_ring (e : ring.Edge) : ¬ ring.IsEmbeddedBridge e :=
  not_isEmbeddedBridge_of_circle rfl e

/-- The joining segment of the dumbbell. -/
def bar : Set Space := {x | x 1 = 0 ∧ x 2 = 0 ∧ -1 ≤ x 0 ∧ x 0 ≤ 1}

/-- The loop of the dumbbell about `(a, 0, 0)`. -/
def loop (a : ℝ) : Set Space := {x | x 2 = 0 ∧ (x 0 - a) ^ 2 + x 1 ^ 2 = 1}

theorem one_le_of_mem_loop {a : ℝ} {x : Space} (h : x ∈ loop a) : a - 1 ≤ x 0 ∧ x 0 ≤ a + 1 := by
  obtain ⟨-, h⟩ := h
  constructor <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 - a - 1), sq_nonneg (x 0 - a + 1)]

/-- The points of the dumbbell. -/
def dumbbellSet : Set Space := bar ∪ loop 2 ∪ loop (-2)

theorem mem_dumbbellSet_iff_of_pos {x : Space} (hx : 0 < x 0) :
    x ∈ dumbbellSet ↔ x ∈ bar ∨ x ∈ loop 2 := by
  refine ⟨fun h => h.resolve_right fun h' => ?_, Or.inl⟩
  linarith [(one_le_of_mem_loop h').2]

theorem mem_dumbbellSet_iff_of_neg {x : Space} (hx : x 0 < 0) :
    x ∈ dumbbellSet ↔ x ∈ bar ∨ x ∈ loop (-2) := by
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · linarith [(one_le_of_mem_loop h).1]
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

/-- The chart at the vertex `(σ, 0, 0)` of the dumbbell shows three rays. -/
theorem hasLocalModel_dumbbell_vertex {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    HasLocalModel dumbbellSet (pt σ 0 0) (rays ![pt 1 0 0, pt (-1) 0 0, pt 0 1 0]) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h : (-σ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by linear_combination hσ2
  have hW : IsOpen {x : Space | 0 < σ * x 0} :=
    isOpen_lt continuous_const (continuous_const.mul (continuous_coord 0))
  have hc : PlaneCircle.point (2 * σ + -σ) 0 0 = pt σ 0 0 := ext3 (by simp; ring) rfl rfl
  let φ := (PlaneCircle.chart (2 * σ) (-σ) 0 h).restrOpen _ hW
  refine ⟨φ, ⟨hc ▸ (PlaneCircle.chart_center h).1, by simp [hσ2]⟩,
    hc ▸ (PlaneCircle.chart_center h).2,
    (PlaneCircle.contDiffOn_chart h inter_subset_left subset_rfl).1,
    (PlaneCircle.contDiffOn_chart h subset_rfl inter_subset_left).2, ?_⟩
  rintro x ⟨hx, hxσ⟩
  have hxσ' : 0 < σ * x 0 := hxσ
  have hmem : x ∈ dumbbellSet ↔ x ∈ bar ∨ x ∈ loop (2 * σ) := by
    rcases hσ with rfl | rfl
    · rw [mul_one]; exact mem_dumbbellSet_iff_of_pos (by linarith)
    · rw [mul_neg_one]; exact mem_dumbbellSet_iff_of_neg (by linarith)
  have hloop : x ∈ loop (2 * σ) ↔ φ x 1 = 0 ∧ φ x 2 = 0 := PlaneCircle.mem_circle_iff_chart h hx
  have h0 : φ x 0 = -σ * x 1 := by
    change -σ * x 1 - 0 * (x 0 - 2 * σ) = _
    ring
  have h1 : φ x 1 = 2 - σ * x 0 - Real.sqrt (1 - (-σ * x 1) ^ 2) := by
    change -σ * (x 0 - 2 * σ) + 0 * x 1 - Real.sqrt (1 - (-σ * x 1 - 0 * (x 0 - 2 * σ)) ^ 2) = _
    rw [zero_mul, zero_mul, sub_zero, add_zero]
    linear_combination 2 * hσ2
  have h2 : φ x 2 = x 2 := rfl
  rw [hmem]
  constructor
  · rintro (⟨hb1, hb2, hl, hr⟩ | hl)
    · refine ⟨2, φ x 1, ?_, ext3 (by simp [h0, hb1]) (by simp) (by simp [h2, hb2])⟩
      simp only [h1, hb1, mul_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_one]
      rcases hσ with rfl | rfl <;> linarith
    · obtain ⟨e1, e2⟩ := hloop.1 hl
      rcases le_total 0 (φ x 0) with hp | hn
      · exact ⟨0, φ x 0, hp, ext3 (by simp) (by simp [e1]) (by simp [e2])⟩
      · exact ⟨1, -φ x 0, by linarith, ext3 (by simp) (by simp [e1]) (by simp [e2])⟩
  · rintro ⟨i, t, ht, he⟩
    fin_cases i
    · exact Or.inr (hloop.2 ⟨by rw [he]; simp, by rw [he]; simp⟩)
    · exact Or.inr (hloop.2 ⟨by rw [he]; simp, by rw [he]; simp⟩)
    · have e0 : -σ * x 1 = 0 := by rw [← h0, he]; simp
      have ex1 : x 1 = 0 := by
        rcases hσ with rfl | rfl <;> linarith
      have e2 : x 2 = 0 := by rw [← h2, he]; simp
      have e1 : φ x 1 = t := by rw [he]; simp
      simp only [h1, ex1, mul_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_one] at e1
      refine Or.inl ⟨ex1, e2, ?_, ?_⟩ <;> rcases hσ with rfl | rfl <;> linarith

/-- The dumbbell: two circles joined by a segment. -/
def dumbbell : Web where
  carrier := dumbbellSet
  vertices := {pt 1 0 0, pt (-1) 0 0}
  isCompact_carrier := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall
      (x := (0 : Space)) (r := 4)).subset fun x hx => ?_)
    · refine IsClosed.union (IsClosed.union ?_ ?_) ?_
      · exact (isClosed_eq (continuous_coord 1) continuous_const).inter
          ((isClosed_eq (continuous_coord 2) continuous_const).inter
            ((isClosed_le continuous_const (continuous_coord 0)).inter
              (isClosed_le (continuous_coord 0) continuous_const)))
      all_goals
        exact (isClosed_eq (continuous_coord 2) continuous_const).inter
          (isClosed_eq ((((continuous_coord 0).sub continuous_const).pow 2).add
            ((continuous_coord 1).pow 2)) continuous_const)
    · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      refine ⟨by norm_num, ?_⟩
      rcases hx with (⟨b1, b2, hl, hr⟩ | h) | h
      · nlinarith
      all_goals
        have := one_le_of_mem_loop h
        obtain ⟨h2, h⟩ := h
        nlinarith
  finite_vertices := (finite_singleton _).insert _
  vertices_subset := by
    rintro x (rfl | rfl) <;> exact Or.inl (Or.inl ⟨rfl, rfl, by simp, by simp⟩)
  smooth_edge := by
    rintro p ⟨hp, hv⟩
    have hne (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (h1 : p 1 = 0) (h2 : p 2 = 0) : p 0 ≠ σ := fun h =>
      hv (hσ.imp (fun e => ext3 (h.trans e) h1 h2) (fun e => ext3 (h.trans e) h1 h2))
    rcases hp with (⟨b1, b2, hl, hr⟩ | hp) | hp
    · -- a point of the segment
      have hl' : -1 < p 0 := lt_of_le_of_ne hl (hne _ (Or.inr rfl) b1 b2).symm
      have hr' : p 0 < 1 := lt_of_le_of_ne hr (hne _ (Or.inl rfl) b1 b2)
      have hW : IsOpen {x : Space | -1 < x 0 ∧ x 0 < 1} :=
        (isOpen_lt continuous_const (continuous_coord 0)).inter
          (isOpen_lt (continuous_coord 0) continuous_const)
      refine ⟨(Homeomorph.addRight (-p)).toOpenPartialHomeomorph.restrOpen _ hW,
        ⟨mem_univ p, hl', hr'⟩, by simp, (contDiff_id.add contDiff_const).contDiffOn,
        (contDiff_id.add contDiff_const).contDiffOn, fun x hx => ?_⟩
      obtain ⟨-, hxl, hxr⟩ := hx
      change x ∈ dumbbellSet ↔ x 1 + -p 1 = 0 ∧ x 2 + -p 2 = 0
      rw [b1, b2, neg_zero, add_zero, add_zero]
      constructor
      · rintro ((⟨h1, h2, -⟩ | h) | h)
        · exact ⟨h1, h2⟩
        all_goals linarith [(one_le_of_mem_loop h).1, (one_le_of_mem_loop h).2]
      · rintro ⟨h1, h2⟩
        exact Or.inl (Or.inl ⟨h1, h2, hxl.le, hxr.le⟩)
    · -- a point of the loop on the right
      obtain ⟨h2, h⟩ := hp
      have h1' : 1 < p 0 := by
        refine lt_of_le_of_ne (by linarith [(one_le_of_mem_loop ⟨h2, h⟩).1]) fun e => ?_
        refine hne 1 (Or.inl rfl) ?_ h2 e.symm
        rw [← e] at h
        nlinarith
      have hc : PlaneCircle.point (2 + (p 0 - 2)) (p 1) 0 = p := ext3 (by simp) rfl h2.symm
      refine ⟨(PlaneCircle.chart 2 (p 0 - 2) (p 1) h).restrOpen {x | 1 < x 0}
          (isOpen_lt continuous_const (continuous_coord 0)),
        ⟨(congrArg (· ∈ _) hc).mp (PlaneCircle.chart_center h).1, h1'⟩,
        (congrArg (fun y => PlaneCircle.chart 2 (p 0 - 2) (p 1) h y) hc).symm.trans
          (PlaneCircle.chart_center h).2,
        (PlaneCircle.contDiffOn_chart h inter_subset_left subset_rfl).1,
        (PlaneCircle.contDiffOn_chart h subset_rfl inter_subset_left).2, fun x hx => ?_⟩
      have hx0 : (1 : ℝ) < x 0 := hx.2
      refine Iff.trans ⟨fun hm => ?_, fun hm => Or.inl (Or.inr hm)⟩
        (PlaneCircle.mem_circle_iff_chart h hx.1)
      rcases hm with (⟨-, -, -, hr⟩ | hm) | hm
      · linarith
      · exact hm
      · linarith [(one_le_of_mem_loop hm).2]
    · -- a point of the loop on the left
      obtain ⟨h2, h⟩ := hp
      have h1' : p 0 < -1 := by
        refine lt_of_le_of_ne (by linarith [(one_le_of_mem_loop ⟨h2, h⟩).2]) fun e => ?_
        refine hne (-1) (Or.inr rfl) ?_ h2 e
        rw [e] at h
        nlinarith
      have hc : PlaneCircle.point (-2 + (p 0 - -2)) (p 1) 0 = p := ext3 (by simp) rfl h2.symm
      refine ⟨(PlaneCircle.chart (-2) (p 0 - -2) (p 1) h).restrOpen {x | x 0 < -1}
          (isOpen_lt (continuous_coord 0) continuous_const),
        ⟨(congrArg (· ∈ _) hc).mp (PlaneCircle.chart_center h).1, h1'⟩,
        (congrArg (fun y => PlaneCircle.chart (-2) (p 0 - -2) (p 1) h y) hc).symm.trans
          (PlaneCircle.chart_center h).2,
        (PlaneCircle.contDiffOn_chart h inter_subset_left subset_rfl).1,
        (PlaneCircle.contDiffOn_chart h subset_rfl inter_subset_left).2, fun x hx => ?_⟩
      have hx0 : x 0 < -1 := hx.2
      refine Iff.trans ⟨fun hm => ?_, fun hm => Or.inr hm⟩
        (PlaneCircle.mem_circle_iff_chart h hx.1)
      rcases hm with (⟨-, -, hl, -⟩ | hm) | hm
      · linarith
      · linarith [(one_le_of_mem_loop hm).1]
      · exact hm
  planar_vertex v hv := by
    refine ⟨![pt 1 0 0, pt (-1) 0 0, pt 0 1 0], fun i hi => ?_, fun i j hij hs => ?_, ?_, ?_⟩
    · have h0 := congrArg (fun y : Space => y 0) hi
      have h1 := congrArg (fun y : Space => y 1) hi
      fin_cases i <;> simp at h0 h1
    · have hne : ∀ k : Fin 3, (![pt 1 0 0, pt (-1) 0 0, pt 0 1 0] : Fin 3 → Space) k ≠ 0 := by
        intro k hk
        have h0 := congrArg (fun y : Space => y 0) hk
        have h1 := congrArg (fun y : Space => y 1) hk
        fin_cases k <;> simp at h0 h1
      obtain ⟨r₁, r₂, hr₁, hr₂, he⟩ := hs.exists_pos (hne i) (hne j)
      have h0 := congrArg (fun y : Space => y 0) he
      have h1 := congrArg (fun y : Space => y 1) he
      fin_cases i <;> fin_cases j <;> simp at hij h0 h1 <;> linarith
    · rw [Fintype.linearIndependent_iff]
      push Not
      refine ⟨![1, 1, 0], ext3 ?_ ?_ ?_, 0, by simp⟩ <;> simp [Fin.sum_univ_three]
    · rcases hv with rfl | rfl
      · exact hasLocalModel_dumbbell_vertex (Or.inl rfl)
      · exact hasLocalModel_dumbbell_vertex (Or.inr rfl)

/-- Two of the edges at a vertex may have opposite directions, as the two ends of the loop of the
dumbbell have. -/
theorem exists_opposite_edges : ∃ K : Web, ∃ v ∈ K.vertices,
    HasLocalModel K.carrier v (rays ![pt 1 0 0, pt (-1) 0 0, pt 0 1 0]) :=
  ⟨dumbbell, pt 1 0 0, Or.inl rfl, hasLocalModel_dumbbell_vertex (Or.inl rfl)⟩

/-- The segment of the dumbbell as an edge. -/
def barEdge : dumbbell.Edge :=
  ⟨connectedComponentIn (dumbbell.carrier \ dumbbell.vertices) 0, 0,
    ⟨Or.inl (Or.inl ⟨rfl, rfl, by simp, by simp⟩), by
      rintro (h | h) <;> simpa using congrArg (fun y : Space => y 0) h⟩, rfl⟩

/-- The segment of the dumbbell is an embedded bridge: the sphere of radius `2` about `(2, 0, 0)`
meets the dumbbell only at its middle, across it. -/
theorem isEmbeddedBridge_dumbbell : dumbbell.IsEmbeddedBridge barEdge := by
  have hx : pt (-1) 0 0 ∈ Metric.sphere (0 : Space) 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  let x : Metric.sphere (0 : Space) 1 := ⟨_, hx⟩
  have hfx : pt 2 0 0 + (2 : ℝ) • (x : Space) = 0 :=
    ext3 (by simp [x]) (by simp [x]) (by simp [x])
  have h0 : (0 : Space) ∈ dumbbell.carrier \ dumbbell.vertices :=
    ⟨Or.inl (Or.inl ⟨rfl, rfl, by simp, by simp⟩), by
      rintro (h | h) <;> simpa using congrArg (fun y : Space => y 0) h⟩
  refine ⟨fun y => pt 2 0 0 + (2 : ℝ) • (y : Space), x,
    PlaneCircle.isSmoothEmbedding_roundSphere _ two_ne_zero, ?_, ?_, pt 1 0 0, ?_, ?_⟩
  · simp only [hfx]
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨⟨x, hfx⟩, h0.1⟩)
    rintro _ ⟨⟨y, rfl⟩, hy⟩
    have hy1 := mem_sphere_zero_iff_norm.1 y.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hy1
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hy1
    rcases hy with (⟨b1, b2, hl, hr⟩ | ⟨b2, hb⟩) | hb
    · simp at b1 b2 hl hr
      refine mem_singleton_iff.2 (ext3 ?_ (by simp [b1]) (by simp [b2]))
      rw [b1, b2] at hy1
      simp
      rcases mul_self_eq_one_iff.1 (by linarith : (y : Space) 0 * (y : Space) 0 = 1) with e | e <;>
        linarith
    · simp at b2 hb
      rw [b2] at hy1
      nlinarith
    · have h := (one_le_of_mem_loop hb).2
      simp at h
      nlinarith [sq_nonneg ((y : Space) 0 + 1)]
  · change pt 2 0 0 + (2 : ℝ) • (x : Space) ∈ barEdge.points
    rw [hfx]
    exact mem_connectedComponentIn h0
  · have hseg : segment ℝ (0 : Space) (pt 1 0 0) ⊆ dumbbell.carrier := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      exact Or.inl (Or.inl ⟨by simp, by simp, by simp; linarith, by simp; linarith⟩)
    have := mem_tangentConeAt_of_segment_subset hseg
    rw [sub_zero] at this
    simpa [hfx] using this
  · rintro ⟨w, hw⟩
    have := PlaneCircle.inner_mfderiv_roundSphere (pt 2 0 0) 2 x w
    rw [show (mfderiv (𝓡 2) (𝓡 3) (fun y : Metric.sphere (0 : Space) 1 =>
      pt 2 0 0 + (2 : ℝ) • (y : Space)) x w : Space) = pt 1 0 0 from hw] at this
    simp [x, PiLp.inner_apply, Fin.sum_univ_three] at this

/-- The loop of the dumbbell on the right, less its vertex, as an edge. -/
def loopEdge : dumbbell.Edge :=
  ⟨connectedComponentIn (dumbbell.carrier \ dumbbell.vertices) (pt 3 0 0), pt 3 0 0,
    ⟨Or.inl (Or.inr ⟨by simp, by norm_num⟩), by
      rintro (h | h) <;> (have h0 := congrArg (fun y : Space => y 0) h; norm_num at h0)⟩, rfl⟩

theorem mem_loopEdge_base : pt 3 0 0 ∈ dumbbell.carrier \ dumbbell.vertices :=
  ⟨Or.inl (Or.inr ⟨by simp, by norm_num⟩), by
    rintro (h | h) <;> (have h0 := congrArg (fun y : Space => y 0) h; norm_num at h0)⟩

theorem one_lt_of_mem_loopEdge {q : Space} (hq : q ∈ loopEdge.points) : 1 < q 0 := by
  by_contra hle
  obtain ⟨y, hy, hy1⟩ := isPreconnected_connectedComponentIn.intermediate_value hq
    (mem_connectedComponentIn mem_loopEdge_base) (continuous_coord 0).continuousOn
    (show (1 : ℝ) ∈ Icc (q 0) (pt 3 0 0 0) from ⟨not_lt.1 hle, by norm_num⟩)
  obtain ⟨hyK, hyV⟩ := connectedComponentIn_subset _ _ hy
  change y 0 = 1 at hy1
  rcases (mem_dumbbellSet_iff_of_pos (by linarith)).1 hyK with ⟨e1, e2, -⟩ | ⟨e2, e1⟩
  · exact hyV (Or.inl (ext3 (by simpa using hy1) (by simpa using e1) (by simpa using e2)))
  · rw [hy1] at e1
    have e1' : y 1 = 0 := by nlinarith [sq_nonneg (y 1)]
    exact hyV (Or.inl (ext3 (by simpa using hy1) (by simpa using e1') (by simpa using e2)))

/-- The loop is no bridge: a sphere that crosses it at a point of the edge meets the web a second
time, on the loop or at its vertex. -/
theorem not_isEmbeddedBridge_loopEdge : ¬ dumbbell.IsEmbeddedBridge loopEdge := by
  refine GaugeAnalysis.WebGraph.not_isEmbeddedBridge_of_circle_subset 2
    (fun _ h => Or.inl (Or.inr h)) fun q hq => ?_
  filter_upwards [(isOpen_lt continuous_const (continuous_coord 0)).mem_nhds
    (one_lt_of_mem_loopEdge hq)] with y (hy : (1 : ℝ) < y 0) hyK
  exact ((mem_dumbbellSet_iff_of_pos (zero_lt_one.trans hy)).1 hyK).resolve_left
    fun hbar => not_le.2 hy hbar.2.2.2

/-- The loop on the right runs into the vertex on the right, twice, and into no other. -/
theorem isIncident_loopEdge_iff (v : Space) : dumbbell.IsIncident loopEdge v ↔ v = pt 1 0 0 := by
  constructor
  · rintro ⟨rfl | rfl, hv⟩
    · rfl
    · have : pt (-1) 0 0 ∈ {y : Space | 1 ≤ y 0} :=
        closure_minimal (fun q hq => (one_lt_of_mem_loopEdge hq).le)
          (isClosed_le continuous_const (continuous_coord 0)) hv
      norm_num at this
  · rintro rfl
    refine ⟨Or.inl rfl, ?_⟩
    let q : ℝ → Space := fun θ => pt (2 + Real.cos θ) (Real.sin θ) 0
    have hqc : Continuous q := (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
    have hq : q '' Ioo (-Real.pi) Real.pi ⊆ loopEdge.points := by
      refine (isPreconnected_Ioo.image _ hqc.continuousOn).subset_connectedComponentIn
        ⟨0, ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩,
          ext3 (by simp [q]; norm_num) (by simp [q]) rfl⟩ ?_
      rintro _ ⟨θ, hθ, rfl⟩
      refine ⟨Or.inl (Or.inr ⟨by simp [q], by simp [q]⟩), ?_⟩
      have hcos : -1 < Real.cos θ := by
        rw [← Real.cos_abs θ, ← Real.cos_pi]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) le_rfl (abs_lt.2 hθ)
      rintro (h | h) <;>
        · have := congrArg (fun y : Space => y 0) h
          simp [q] at this
          linarith
    have hpi : Real.pi ∈ closure (Ioo (-Real.pi) Real.pi) := by
      rw [closure_Ioo (neg_lt_self Real.pi_pos).ne]
      exact right_mem_Icc.2 (neg_le_self Real.pi_pos.le)
    have := closure_mono hq (image_closure_subset_closure_image hqc (mem_image_of_mem q hpi))
    rwa [show q Real.pi = pt 1 0 0 from ext3 (by simp [q]; norm_num) (by simp [q]) rfl] at this

/-- An embedded bridge is more than an edge whose removal cuts a connected web in two: the segment
between two linked circles does that and is no embedded bridge. -/
theorem exists_bridge_not_embedded :
    ∃ (K : Web) (e : K.Edge),
      (IsPreconnected K.carrier ∧ ¬ IsPreconnected (K.carrier \ e.points)) ∧
        ¬ K.IsEmbeddedBridge e :=
  let ⟨K, e, hconn, hcut, hno⟩ := GaugeAnalysis.WebGraph.exists_bridge_not_isEmbeddedBridge
  ⟨K, e, ⟨hconn, hcut⟩, hno⟩

/-- A loop takes up two of the three edge ends at its vertex, so the dumbbell has no Tait
colouring, though its segment and its loops can have different colours. -/
theorem isEmpty_taitColouring_dumbbell : IsEmpty dumbbell.TaitColouring := by
  have hv : pt 1 0 0 ∈ dumbbell.vertices := Or.inl rfl
  refine ⟨fun c => ?_⟩
  set S := dumbbell.carrier \ dumbbell.vertices with hS
  let q : ℝ → Space := fun θ => pt (2 + Real.cos θ) (Real.sin θ) 0
  have hq : q '' Ioo (-Real.pi) Real.pi ⊆ S := by
    rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨Or.inl (Or.inr ⟨by simp [q], by simp [q]⟩), ?_⟩
    have hcos : -1 < Real.cos θ := by
      rw [← Real.cos_abs θ, ← Real.cos_pi]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) le_rfl (abs_lt.2 hθ)
    rintro (h | h) <;>
      · have := congrArg (fun y : Space => y 0) h
        simp [q] at this
        linarith
  have hqc : IsPreconnected (q '' Ioo (-Real.pi) Real.pi) :=
    isPreconnected_Ioo.image _ ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)).continuousOn
  have hbarS : (fun t => pt t 0 0) '' Ioo (-1) 1 ⊆ S := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨Or.inl (Or.inl ⟨rfl, rfl, ht.1.le, ht.2.le⟩), ?_⟩
    rintro (h | h) <;>
      · have := congrArg (fun y : Space => y 0) h
        simp at this
        linarith [ht.1, ht.2]
  have hbarc : IsPreconnected ((fun t => pt t 0 0) '' Ioo (-1) 1) :=
    isPreconnected_Ioo.image _ ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)).continuousOn
  have key : ∀ e, dumbbell.IsIncident e (pt 1 0 0) →
      e.points = connectedComponentIn S (pt 0 0 0) ∨
        e.points = connectedComponentIn S (q 0) := by
    rintro ⟨_, x, hx, rfl⟩ ⟨-, hcl⟩
    obtain ⟨y, hy0, hy⟩ := mem_closure_iff.1 hcl {y : Space | 0 < y 0}
      (isOpen_lt continuous_const (continuous_coord 0)) (by simp)
    have hyS : y ∈ S := connectedComponentIn_subset _ _ hy
    change connectedComponentIn S x = _ ∨ connectedComponentIn S x = _
    rw [connectedComponentIn_eq hy]
    rcases (mem_dumbbellSet_iff_of_pos hy0).1 hyS.1 with ⟨h1, h2, hl, hr⟩ | ⟨h2, hy2⟩
    · left
      have hr' : y 0 < 1 := hr.lt_of_ne fun h => hyS.2 (Or.inl (ext3 h h1 h2))
      refine (connectedComponentIn_eq (hbarc.subset_connectedComponentIn
        ⟨0, by norm_num, rfl⟩ hbarS
        ⟨y 0, ⟨?_, hr'⟩, ext3 (by simp) (by simp [h1]) (by simp [h2])⟩)).symm
      linarith [show 0 < y 0 from hy0]
    · right
      let z : ℂ := ⟨y 0 - 2, y 1⟩
      have hz : ‖z‖ = 1 := by
        rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
        linear_combination hy2
      have hc := Complex.norm_mul_cos_arg z
      have hs := Complex.norm_mul_sin_arg z
      rw [hz, one_mul] at hc hs
      have hne : z.arg ≠ Real.pi := by
        intro h
        rw [h, Real.cos_pi] at hc
        rw [h, Real.sin_pi] at hs
        exact hyS.2 (Or.inl (ext3 (by simp [z] at hc ⊢; linarith)
          (by simp [z] at hs ⊢; linarith) (by simpa using h2)))
      refine (connectedComponentIn_eq (hqc.subset_connectedComponentIn
        ⟨0, ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩, rfl⟩ hq ⟨z.arg, ⟨Complex.neg_pi_lt_arg z,
          (Complex.arg_le_pi z).lt_of_ne hne⟩, ext3 ?_ (by simpa [q, z] using hs)
            (by simp [q, h2])⟩)).symm
      simp [q, z] at hc ⊢
      linarith
  choose e he hce using c.2 _ hv
  obtain ⟨i, j, hij, hp⟩ : ∃ i j, i ≠ j ∧ (e i).points = (e j).points := by
    rcases key _ (he 0) with h0 | h0 <;> rcases key _ (he 1) with h1 | h1 <;>
      rcases key _ (he 2) with h2 | h2 <;>
      first
        | exact ⟨0, 1, by decide, h0.trans h1.symm⟩
        | exact ⟨0, 2, by decide, h0.trans h2.symm⟩
        | exact ⟨1, 2, by decide, h1.trans h2.symm⟩
  exact hij ((hce i).symm.trans ((congrArg c.1 (Subtype.ext hp)).trans (hce j)))

theorem taitCount_dumbbell : dumbbell.taitCount = 0 := by
  have := isEmpty_taitColouring_dumbbell
  simp [Web.taitCount]

/-- A web has an even number of vertices, as each of its arcs has two ends. -/
theorem even_ncard_vertices (K : Web) : Even K.vertices.ncard :=
  GaugeAnalysis.WebGraph.even_ncard_vertices K

/-- A web has finitely many edges, so its Tait colourings form a finite set. -/
theorem finite_taitColouring (K : Web) : Finite K.Edge ∧ Finite K.TaitColouring := by
  have := GaugeAnalysis.WebGraph.finite_edge K
  exact ⟨this, Subtype.finite⟩

/-- At a vertex a Tait colouring gives different edges different colours: at most three edges run
into it, and all three colours occur. -/
theorem injOn_taitColouring (K : Web) (c : K.TaitColouring) {v : Space} (hv : v ∈ K.vertices) :
    InjOn c.1 {e | K.IsIncident e v} := by
  obtain ⟨σ⟩ := GaugeAnalysis.WebGraph.exists_star
    (GaugeAnalysis.WebGraph.hasStarModel_of_mem_vertices K hv) (W := (K.vertices \ {v})ᶜ)
    K.finite_vertices.sdiff.isClosed.isOpen_compl (by simp)
  obtain ⟨U, hUo, hvU, hU⟩ := σ.cover
  have hS : ∀ i, σ.arc i '' Ioo 0 1 ⊆ K.carrier \ K.vertices := by
    rintro i _ ⟨t, ht, rfl⟩
    have hm := σ.mapsTo i (Ioo_subset_Icc_self ht)
    refine ⟨hm.1, fun hP => hm.2 ⟨hP, fun e => ht.1.ne' ?_⟩⟩
    exact σ.injOn i (Ioo_subset_Icc_self ht) (left_mem_Icc.2 zero_le_one)
      ((mem_singleton_iff.1 e).trans (σ.start i).symm)
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  let f : Fin 3 → K.Edge := fun i => ⟨_, mem_image_of_mem _ (hS i ⟨_, hhalf, rfl⟩)⟩
  have hf : {e | K.IsIncident e v} ⊆ range f := by
    rintro ⟨_, x, hx, rfl⟩ ⟨-, hcl⟩
    obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hcl U hUo hvU
    have hyS := connectedComponentIn_subset _ _ hy
    obtain ⟨i, hi⟩ := hU y ⟨hyU, hyS.1⟩ fun e => hyS.2 (e ▸ hv)
    refine ⟨i, Subtype.ext ?_⟩
    exact (connectedComponentIn_eq ((isPreconnected_Ioo.image _ ((σ.continuousOn i).mono
      Ioo_subset_Icc_self)).subset_connectedComponentIn ⟨_, hhalf, rfl⟩ (hS i) hi)).trans
        (connectedComponentIn_eq hy).symm
  choose g hg hc using c.2 v hv
  have hgf : range g = range f := by
    refine eq_of_subset_of_ncard_le (by rintro _ ⟨k, rfl⟩; exact hf (hg k)) ?_
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_range_of_injective (Function.LeftInverse.injective hc)]
    exact Finite.card_range_le f
  intro e he e' he' h
  obtain ⟨k, rfl⟩ := hgf.ge (hf he)
  obtain ⟨k', rfl⟩ := hgf.ge (hf he')
  rw [hc, hc] at h
  rw [h]

/-- Permuting the colours gives another Tait colouring, a different one at each permutation if
there is a vertex, so the number of Tait colourings is then a multiple of six. -/
theorem six_dvd_taitCount (K : Web) (hK : K.vertices.Nonempty) : 6 ∣ K.taitCount := by
  obtain ⟨v, hv⟩ := hK
  let A : MulAction (Equiv.Perm (Fin 3)) K.TaitColouring :=
    { smul := fun σ c => ⟨σ ∘ c.1, fun w hw k =>
        let ⟨e, he, hk⟩ := c.2 w hw (σ.symm k)
        ⟨e, he, by simp [hk]⟩⟩
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have hfree : ∀ c : K.TaitColouring, MulAction.stabilizer (Equiv.Perm (Fin 3)) c = ⊥ := by
    refine fun c => (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => Equiv.ext fun k => ?_
    obtain ⟨e, -, rfl⟩ := c.2 v hv k
    have h : σ • c = c := hσ
    exact congrFun (congrArg (fun d : K.TaitColouring => d.1) h) e
  rw [Web.taitCount, Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd hfree), Nat.card_prod]
  exact Dvd.dvd.mul_left (by rw [Nat.card_perm, Nat.card_fin]; decide) _

/-- No vertex has degree two: near it the web never looks like two rays from a point. -/
theorem not_two_rays_at_vertex (K : Web) {v : Space} (hv : v ∈ K.vertices) (d : Fin 2 → Space)
    (hd : ∀ i, d i ≠ 0) (hne : ¬ SameRay ℝ (d 0) (d 1)) :
    ¬ HasLocalModel K.carrier v {x | ∃ i, ∃ t : ℝ, 0 ≤ t ∧ x = t • d i} := fun h => by
  refine absurd (GaugeAnalysis.WebGraph.hasStarModel_unique K (K.vertices_subset hv)
    (GaugeAnalysis.WebGraph.hasStarModel_of_mem_vertices K hv)
    ⟨d, hd, fun i j hij => ?_, h⟩) (by norm_num)
  fin_cases i <;> fin_cases j
  exacts [absurd rfl hij, hne, fun h' => hne h'.symm, absurd rfl hij]

/-- The rays go out from the origin in the given directions only.  With that reading no vertex of
a web has two rays only. -/
theorem rays_one_sided :
    ((WithLp.toLp 2 ![1, 0, 0] : Space) ∈ rays ![WithLp.toLp 2 ![1, 0, 0],
        WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 2, 0]] ∧
      (WithLp.toLp 2 ![-1, 0, 0] : Space) ∉ rays ![WithLp.toLp 2 ![1, 0, 0],
        WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 2, 0]]) ∧
      ∀ (K : Web), ∀ v ∈ K.vertices, ∀ d : Fin 2 → Space, (∀ i, d i ≠ 0) →
        ¬ SameRay ℝ (d 0) (d 1) →
          ¬ HasLocalModel K.carrier v {x | ∃ i, ∃ t : ℝ, 0 ≤ t ∧ x = t • d i} := by
  refine ⟨?_, fun K v hv d => not_two_rays_at_vertex K hv d⟩
  refine ⟨⟨0, 1, zero_le_one, by simp⟩, ?_⟩
  rintro ⟨i, t, ht, h⟩
  have := congrArg (fun y : Space => y 0) h
  fin_cases i <;> simp at this
  linarith

/-- The vertices are the points at which the web is no smooth curve, so a web is determined by its
points. -/
theorem eq_of_carrier_eq {K L : Web} (h : K.carrier = L.carrier) : K = L := by
  refine Web.ext h (Set.ext fun x => ?_)
  by_cases hx : x ∈ K.carrier
  · rw [GaugeAnalysis.WebGraph.mem_vertices_iff K hx,
      GaugeAnalysis.WebGraph.mem_vertices_iff L (h ▸ hx), h]
  · exact iff_of_false (fun hv => hx (K.vertices_subset hv))
      fun hv => hx (h ▸ L.vertices_subset hv)

/-- A point of the round circle cannot be declared a vertex. -/
theorem vertices_eq_empty_of_carrier_eq_ring {K : Web} (h : K.carrier = ring.carrier) :
    K.vertices = ∅ := by rw [eq_of_carrier_eq h]; rfl

/-- Two models of one point are models of each other. -/
theorem hasLocalModel_models {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A X S : Set E} {q : E} (h : HasLocalModel A q X) (h' : HasLocalModel A q S) :
    HasLocalModel X 0 S := by
  obtain ⟨φ, hp, hz, hs, ht, hm⟩ := h
  obtain ⟨ψ, hp', hz', hs', ht', hm'⟩ := h'
  have hsymm : φ.symm 0 = q := by rw [← hz, φ.left_inv hp]
  refine ⟨φ.symm.trans ψ, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · exact ⟨hz ▸ φ.map_source hp, by simpa [hsymm] using hp'⟩
  · simp [hsymm, hz']
  · exact hs'.comp (ht.mono inter_subset_left) fun x hx => hx.2
  · exact hs.comp (ht'.mono inter_subset_left) fun x hx => hx.2
  · have := hm _ (φ.map_target hx.1)
    rw [φ.right_inv hx.1] at this
    exact this.symm.trans (hm' _ hx.2)

/-- A corner is no smooth edge, although a homeomorphism of space straightens it. -/
theorem not_hasLocalModel_corner :
    ¬ HasLocalModel {x : Space | x 1 = |x 0| ∧ x 2 = 0} (0 : Space) {x | x 1 = 0 ∧ x 2 = 0} ∧
      ∀ K : Web, ∀ p ∈ K.carrier \ K.vertices,
        ¬ HasLocalModel K.carrier p {x : Space | x 1 = |x 0| ∧ x 2 = 0} :=
  ⟨GaugeAnalysis.WebsExamples.not_hasLocalModel_corner, fun K p hp h =>
    GaugeAnalysis.WebsExamples.not_hasLocalModel_corner
      (hasLocalModel_models h (K.smooth_edge p hp))⟩

/-- Where a web has a corner it has a vertex. -/
theorem corner_mem_vertices (K : Web) {U : Set Space} (hU : IsOpen U) (h0 : (0 : Space) ∈ U)
    (hK : K.carrier ∩ U = {x : Space | x 1 = |x 0| ∧ x 2 = 0} ∩ U) : (0 : Space) ∈ K.vertices :=
  GaugeAnalysis.WebsExamples.not_carrier_eq_corner_near K hU h0 hK

/-- No vertex of a web looks like the three coordinate half-axes: vertices are planar. -/
theorem not_hasLocalModel_axes_vertex (K : Web) {v : Space} (hv : v ∈ K.vertices) :
    ¬ HasLocalModel K.carrier v (rays fun i => EuclideanSpace.single i 1) :=
  GaugeAnalysis.WebsExamples.not_hasLocalModel_axes_vertex K hv

/-- A smooth submanifold needs more than a parametrisation with one continuous derivative: the
graph of `t ↦ t|t|` has one and is no smooth edge at the origin. -/
theorem not_smooth_edge_once_differentiable :
    ¬ HasLocalModel (range fun t : ℝ => pt t (t * |t|) 0) (0 : Space)
      {x | x 1 = 0 ∧ x 2 = 0} ∧
      ∀ K : Web, ∀ p ∈ K.carrier \ K.vertices,
        ¬ HasLocalModel K.carrier p (range fun t : ℝ => pt t (t * |t|) 0) := by
  suffices H : ¬ HasLocalModel (range fun t : ℝ => pt t (t * |t|) 0) (0 : Space)
      {x | x 1 = 0 ∧ x 2 = 0} from
    ⟨H, fun K p hp h => H (hasLocalModel_models h (K.smooth_edge p hp))⟩
  have hgraph : (range fun t : ℝ => pt t (t * |t|) 0) = GaugeAnalysis.WebsExamples.kink := Set.ext
    fun x => ⟨by rintro ⟨t, rfl⟩; exact ⟨by simp, by simp⟩,
      fun h => ⟨x 0, ext3 (by simp) (by simp [h.1]) (by simp [h.2])⟩⟩
  exact hgraph ▸ GaugeAnalysis.WebsExamples.not_hasLocalModel_kink

end WebSanity

end InstantonWeb

end
