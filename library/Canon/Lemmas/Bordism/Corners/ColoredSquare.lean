import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The square charted on the quadrant by its four corners

The charts of `I × I` on `ℝ²₊`, one at each corner, their changes of coordinates, and the frame
of coordinate directions.
-/

noncomputable section

namespace ColoredSquareModel

open Set Topology Manifold Filter unitInterval
open scoped ContDiff

/-- The plane `ℝ²`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The quadrant model of `ℝ²₊`. -/
abbrev Q2 := modelWithCornersEuclideanQuadrant 2

/-- `t` or `1 - t`, a coordinate of a chart of the square. -/
def jj (s : Bool) (t : ℝ) : ℝ := if s then 1 - t else t

/-- Applying `jj s` twice gives back the point. -/
theorem jj_jj (s : Bool) (t : ℝ) : jj s (jj s t) = t := by cases s <;> simp [jj]

/-- `jj s` maps `[0, 1]` to itself. -/
theorem jj_mem {s : Bool} {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : jj s t ∈ Icc (0:ℝ) 1 := by
  cases s <;> simp only [jj, Bool.false_eq_true, if_false, if_true] <;>
    [exact h; exact ⟨by linarith [h.2], by linarith [h.1]⟩]

/-- `jj s` is continuous. -/
theorem continuous_jj (s : Bool) : Continuous (jj s) := by
  cases s
  · exact continuous_id
  · exact continuous_const.sub continuous_id

/-- The point `(x, y)` of `ℝ²`. -/
def pt (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

/-- The first coordinate of `(x, y)` is `x`. -/
@[simp] theorem pt_zero (x y : ℝ) : pt x y 0 = x := rfl

/-- The second coordinate of `(x, y)` is `y`. -/
@[simp] theorem pt_one (x y : ℝ) : pt x y 1 = y := rfl

/-- A point of `ℝ²` built from two continuous coordinates depends continuously on its argument. -/
theorem continuous_pt {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => pt (f x) (g x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hf
  · exact hg

/-- A point of `ℝ²` built from two smooth coordinates depends smoothly on its argument. -/
theorem contDiff_pt {f g : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun z => pt (f z) (g z) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact hf
  · exact hg

/-- A coordinate function of `ℝ²` is smooth. -/
theorem contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ fun z : E2 => z i :=
  contDiff_piLp_apply 2

/-- A composite of two maps `jj` is smooth. -/
theorem contDiff_jj_jj (s s' : Bool) : ContDiff ℝ ∞ fun t : ℝ => jj s' (jj s t) := by
  cases s <;> cases s' <;> simp only [jj, Bool.false_eq_true, if_false, if_true] <;>
    fun_prop

/-- A point of `ℝ²` lies in the quadrant iff both its coordinates are nonnegative. -/
theorem mem_range_Q {z : E2} : z ∈ range Q2 ↔ ∀ i, 0 ≤ z i := by
  rw [show range Q2 = range (Subtype.val : EuclideanQuadrant 2 → E2) from rfl,
    range_euclideanQuadrant]
  rfl

/-- On the quadrant, the inverse of the model embedding is a right inverse. -/
theorem Q_symm_val {z : E2} (hz : z ∈ range Q2) : (Q2.symm z).1 = z :=
  Q2.right_inv hz

/-- The side of a chart around `t`: `false` near `0`, `true` near `1`. -/
def side (t : I) : Bool := decide ((1:ℝ) / 2 ≤ t)

/-- A point lies strictly below `1` in the coordinate of its own side. -/
theorem jj_side_lt (t : I) : jj (side t) t < 1 := by
  by_cases h : (1:ℝ) / 2 ≤ t <;> simp only [side, jj, h, decide_true, decide_false,
    if_true, Bool.false_eq_true, if_false] <;> linarith [t.2.1, t.2.2]

/-- The coordinate of its own side vanishes exactly at the two ends of `I`. -/
theorem jj_side_eq_zero_iff (t : I) : jj (side t) t = 0 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    by_cases ht : (1:ℝ) / 2 ≤ t
    · refine Or.inr (Subtype.ext ?_)
      simp only [side, jj, ht, decide_true, if_true] at h
      change (t : ℝ) = 1
      linarith
    · refine Or.inl (Subtype.ext ?_)
      simp only [side, jj, ht, decide_false, Bool.false_eq_true, if_false] at h
      exact h
  · rintro (rfl | rfl) <;> norm_num [side, jj]

/-- The end `0` of `I` lies on the side `false`. -/
theorem side_zero : side 0 = false := by norm_num [side]

/-- The chart coordinates of a point of the square are nonnegative. -/
theorem chartS_nonneg (s₁ s₂ : Bool) (p : I × I) : ∀ i, 0 ≤ pt (jj s₁ p.1) (jj s₂ p.2) i := by
  intro i
  fin_cases i
  · exact (jj_mem p.1.2).1
  · exact (jj_mem p.2.2).1

/-- The chart of the square on `jj s₁ t < 1`, `jj s₂ s < 1`: `(t, s) ↦ (jj s₁ t, jj s₂ s)`. -/
def chartS (s₁ s₂ : Bool) : OpenPartialHomeomorph (I × I) (EuclideanQuadrant 2) where
  toFun p := ⟨pt (jj s₁ p.1) (jj s₂ p.2), chartS_nonneg s₁ s₂ p⟩
  invFun y := (projIcc 0 1 zero_le_one (jj s₁ (y.1 0)), projIcc 0 1 zero_le_one (jj s₂ (y.1 1)))
  source := {p | jj s₁ p.1 < 1} ∩ {p | jj s₂ p.2 < 1}
  target := {y | y.1 0 < 1 ∧ y.1 1 < 1}
  map_source' p hp := hp
  map_target' y hy := by
    refine ⟨?_, ?_⟩
    · change jj s₁ (projIcc 0 1 zero_le_one (jj s₁ (y.1 0)) : ℝ) < 1
      rw [projIcc_of_mem _ (jj_mem ⟨y.2 0, hy.1.le⟩), jj_jj]
      exact hy.1
    · change jj s₂ (projIcc 0 1 zero_le_one (jj s₂ (y.1 1)) : ℝ) < 1
      rw [projIcc_of_mem _ (jj_mem ⟨y.2 1, hy.2.le⟩), jj_jj]
      exact hy.2
  left_inv' p _ := by
    refine Prod.ext ?_ ?_
    · change projIcc 0 1 zero_le_one (jj s₁ (jj s₁ p.1)) = p.1
      rw [jj_jj, projIcc_val]
    · change projIcc 0 1 zero_le_one (jj s₂ (jj s₂ p.2)) = p.2
      rw [jj_jj, projIcc_val]
  right_inv' y hy := by
    apply EuclideanQuadrant.ext
    change pt (jj s₁ (projIcc 0 1 zero_le_one (jj s₁ (y.1 0)) : ℝ))
      (jj s₂ (projIcc 0 1 zero_le_one (jj s₂ (y.1 1)) : ℝ)) = y.1
    rw [projIcc_of_mem _ (jj_mem ⟨y.2 0, hy.1.le⟩), projIcc_of_mem _ (jj_mem ⟨y.2 1, hy.2.le⟩),
      jj_jj, jj_jj]
    ext i
    fin_cases i <;> rfl
  open_source :=
    (isOpen_lt ((continuous_jj s₁).comp (continuous_subtype_val.comp continuous_fst))
      continuous_const).inter
    (isOpen_lt ((continuous_jj s₂).comp (continuous_subtype_val.comp continuous_snd))
      continuous_const)
  open_target := by
    have h0 : Continuous fun y : EuclideanQuadrant 2 => y.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    have h1 : Continuous fun y : EuclideanQuadrant 2 => y.1 1 :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    exact (isOpen_lt h0 continuous_const).inter (isOpen_lt h1 continuous_const)
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    exact continuous_pt ((continuous_jj s₁).comp (continuous_subtype_val.comp continuous_fst))
      ((continuous_jj s₂).comp (continuous_subtype_val.comp continuous_snd))
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.prodMk ?_ ?_)
    · exact continuous_projIcc.comp ((continuous_jj s₁).comp
        ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val))
    · exact continuous_projIcc.comp ((continuous_jj s₂).comp
        ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val))

/-- The square `I × I` charted on the quadrant `ℝ²₊`, one chart per corner. -/
@[reducible] def squareCharted : ChartedSpace (EuclideanQuadrant 2) (I × I) where
  atlas := {e | ∃ s₁ s₂, e = chartS s₁ s₂}
  chartAt p := chartS (side p.1) (side p.2)
  mem_chart_source p := ⟨jj_side_lt p.1, jj_side_lt p.2⟩
  chart_mem_atlas _ := ⟨_, _, rfl⟩

attribute [local instance] squareCharted

/-- Chart transitions of the square are, near a point, `(x, y) ↦ (jj x, jj y)`. -/
theorem transS_eventuallyEq (a₁ a₂ b₁ b₂ : Bool) {y : E2} (hy : y ∈ range Q2)
    (h₁ : Q2.symm y ∈ (chartS a₁ a₂).target) :
    (Q2 ∘ (chartS b₁ b₂) ∘ (chartS a₁ a₂).symm ∘ Q2.symm) =ᶠ[𝓝[range Q2] y]
      fun z => pt (jj b₁ (jj a₁ (z 0))) (jj b₂ (jj a₂ (z 1))) := by
  have hy0 : y 0 < 1 := by have := h₁.1; rwa [Q_symm_val hy] at this
  have hy1 : y 1 < 1 := by have := h₁.2; rwa [Q_symm_val hy] at this
  have h0 : ∀ᶠ z : E2 in 𝓝[range Q2] y, z 0 < 1 :=
    ((contDiff_coord 0).continuous.tendsto y).mono_left nhdsWithin_le_nhds (Iio_mem_nhds hy0)
  have h1 : ∀ᶠ z : E2 in 𝓝[range Q2] y, z 1 < 1 :=
    ((contDiff_coord 1).continuous.tendsto y).mono_left nhdsWithin_le_nhds (Iio_mem_nhds hy1)
  filter_upwards [h0, h1, self_mem_nhdsWithin] with z hz0 hz1 hzr
  have hz := mem_range_Q.1 hzr
  change pt (jj b₁ (projIcc 0 1 zero_le_one (jj a₁ ((Q2.symm z).1 0)) : ℝ))
    (jj b₂ (projIcc 0 1 zero_le_one (jj a₂ ((Q2.symm z).1 1)) : ℝ)) = _
  rw [Q_symm_val hzr, projIcc_of_mem _ (jj_mem ⟨hz 0, hz0.le⟩),
    projIcc_of_mem _ (jj_mem ⟨hz 1, hz1.le⟩)]

/-- A map that agrees near every point of `S` with a smooth map is smooth on `S`. -/
theorem contDiffOn_of_eventuallyEq {f : E2 → E2} {S : Set E2} (hS : S ⊆ range Q2)
    (h : ∀ y ∈ S, ∃ g : E2 → E2, ContDiff ℝ ∞ g ∧ f =ᶠ[𝓝[range Q2] y] g) :
    ContDiffOn ℝ ∞ f S := fun y hy => by
  obtain ⟨g, hg, hfg⟩ := h y hy
  exact hg.contDiffWithinAt.congr_of_eventuallyEq (nhdsWithin_mono _ hS hfg)
    (hfg.eq_of_nhdsWithin (hS hy))

/-- The square `I × I` is a smooth manifold with corners. -/
theorem squareIsManifold : IsManifold Q2 ∞ (I × I) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a₁, a₂, rfl⟩ ⟨b₁, b₂, rfl⟩
  refine contDiffOn_of_eventuallyEq inter_subset_right fun y hy => ?_
  rw [mem_inter_iff, mem_preimage, OpenPartialHomeomorph.trans_source, mem_inter_iff,
    mem_preimage] at hy
  exact ⟨_, contDiff_pt ((contDiff_jj_jj a₁ b₁).comp (contDiff_coord 0))
    ((contDiff_jj_jj a₂ b₂).comp (contDiff_coord 1)),
    transS_eventuallyEq a₁ a₂ b₁ b₂ hy.2 hy.1.1⟩

attribute [local instance] squareIsManifold

/-- `±1`, the sign `-` iff `a ≠ b`. -/
def sgn (a b : Bool) : ℝ := if a = b then 1 else -1

/-- The linear part of a chart transition of the square. -/
def DS (a₁ b₁ a₂ b₂ : Bool) : E2 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => pt (sgn a₁ b₁ * w 0) (sgn a₂ b₂ * w 1)
      map_add' := fun w w' => by
        ext i; fin_cases i <;> simp [pt] <;> ring
      map_smul' := fun r w => by
        ext i; fin_cases i <;> simp [pt] <;> ring }

/-- The linear part of a chart transition changes the sign of each coordinate or not. -/
theorem DS_apply (a₁ b₁ a₂ b₂ : Bool) (w : E2) :
    DS a₁ b₁ a₂ b₂ w = pt (sgn a₁ b₁ * w 0) (sgn a₂ b₂ * w 1) := rfl

/-- A composite of two maps `jj` is affine with slope `±1`. -/
theorem jj_jj_eq (a b : Bool) (t : ℝ) :
    jj b (jj a t) = sgn a b * t + (if a = b then 0 else 1) := by
  cases a <;> cases b <;> simp [jj, sgn] <;> ring

/-- The derivative of a chart transition of the square is `DS`. -/
theorem hasFDerivAt_transS (a₁ a₂ b₁ b₂ : Bool) (y : E2) :
    HasFDerivAt (fun z : E2 => pt (jj b₁ (jj a₁ (z 0))) (jj b₂ (jj a₂ (z 1))))
      (DS a₁ b₁ a₂ b₂) y := by
  have : (fun z : E2 => pt (jj b₁ (jj a₁ (z 0))) (jj b₂ (jj a₂ (z 1)))) =
      fun z => DS a₁ b₁ a₂ b₂ z + pt (if a₁ = b₁ then 0 else 1) (if a₂ = b₂ then 0 else 1) := by
    funext z
    ext i
    fin_cases i <;> simp [pt, DS_apply, jj_jj_eq]
  rw [this]
  exact (DS a₁ b₁ a₂ b₂).hasFDerivAt.add_const _

/-- The tangent coordinate change of the square between the charts at `x₀` and at `x` is `DS`. -/
theorem tangentCoordChange_S (x₀ x : I × I)
    (hx : x ∈ (chartAt (EuclideanQuadrant 2) x₀).source) :
    tangentCoordChange Q2 x₀ x x = DS (side x₀.1) (side x.1) (side x₀.2) (side x.2) := by
  rw [tangentCoordChange_def]
  set y := extChartAt Q2 x₀ x
  have hy : y ∈ range Q2 := mem_range_self _
  have e1 : Q2.symm y = chartS (side x₀.1) (side x₀.2) x := Q2.left_inv _
  have h₁ : Q2.symm y ∈ (chartS (side x₀.1) (side x₀.2)).target := by
    rw [e1]
    exact (chartS _ _).map_source hx
  have hc := transS_eventuallyEq (side x₀.1) (side x₀.2) (side x.1) (side x.2) hy h₁
  exact ((hasFDerivAt_transS _ _ _ _ y).hasFDerivWithinAt.congr_of_eventuallyEq hc
    (hc.eq_of_nhdsWithin hy)).fderivWithin (Q2.uniqueDiffOn _ hy)

/-- A vector fixed in the chart at `x₀` is a continuous section over that chart's source. -/
theorem continuousOn_frame (x₀ : I × I) (w : E2) :
    ContinuousOn (fun x => (⟨x, (trivializationAt E2 (TangentSpace Q2) x₀).symm x w⟩ :
      TangentBundle Q2 (I × I))) (chartAt (EuclideanQuadrant 2) x₀).source :=
  (trivializationAt E2 (TangentSpace Q2) x₀).continuousOn_symm.comp
    (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx, mem_univ _⟩

/-- The inverse trivialization at `x₀` is the tangent coordinate change to the chart at `x`. -/
theorem frame_apply {x₀ x : I × I} (hx : x ∈ (chartAt (EuclideanQuadrant 2) x₀).source)
    (w : E2) :
    (trivializationAt E2 (TangentSpace Q2) x₀).symm x w = tangentCoordChange Q2 x₀ x x w := by
  rw [← Bundle.Trivialization.symmL_apply (R := ℝ) _ hx,
    TangentBundle.symmL_trivializationAt_eq_core hx]
  rfl

/-- A point of the square in its own chart: `(jj t, jj s)`. -/
theorem extChartAt_square (y : I × I) :
    extChartAt Q2 y y = pt (jj (side y.1) y.1) (jj (side y.2) y.2) := rfl

/-- `∓1`: the sign of the global coordinate direction in a chart of side `b`. -/
def sg (b : Bool) : ℝ := if b then -1 else 1

/-- The framing `(f₁, f₂) = (∂s, ∂t)` of the square, in the chart at each point. -/
def squareFrame (j : Fin 2) (y : I × I) : E2 :=
  ![pt 0 (sg (side y.2)), pt (sg (side y.1)) 0] j

/-- Changing sides multiplies the sign `sg` by `sgn`. -/
theorem sgn_mul_sg (a b : Bool) : sgn a b * sg a = sg b := by
  cases a <;> cases b <;> norm_num [sgn, sg]

/-- The frame at `x₀`, carried to a nearby point `x` by the chart at `x₀`, is the frame at `x`. -/
theorem squareFrame_eq (x₀ : I × I) (j : Fin 2) {x : I × I}
    (hx : x ∈ (chartAt (EuclideanQuadrant 2) x₀).source) :
    (trivializationAt E2 (TangentSpace Q2) x₀).symm x (squareFrame j x₀) = squareFrame j x := by
  rw [frame_apply hx, tangentCoordChange_S x₀ x hx, DS_apply]
  refine PiLp.ext fun i => ?_
  fin_cases j <;> fin_cases i <;> simp [squareFrame, pt, sgn_mul_sg]

/-- Each frame vector of the square is a continuous section of its tangent bundle. -/
theorem continuous_squareFrame (j : Fin 2) :
    Continuous fun y => (⟨y, squareFrame j y⟩ : TangentBundle Q2 (I × I)) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have hs := (chartAt (EuclideanQuadrant 2) x₀).open_source
  refine ((continuousOn_frame x₀ (squareFrame j x₀)).congr fun x hx => ?_).continuousAt
    (hs.mem_nhds (mem_chart_source _ x₀))
  rw [squareFrame_eq x₀ j hx]

/-- The sign `sg b` is not zero. -/
theorem sg_ne_zero (b : Bool) : sg b ≠ 0 := by cases b <;> norm_num [sg]

/-- The two frame vectors of the square are linearly independent at every point. -/
theorem linearIndependent_squareFrame (y : I × I) :
    LinearIndependent ℝ fun j => squareFrame j y := by
  have : (fun j => squareFrame j y) = ![pt 0 (sg (side y.2)), pt (sg (side y.1)) 0] := by
    funext j; rfl
  rw [this, LinearIndependent.pair_iff]
  intro a b h
  have h0 := congrArg (fun v : E2 => v 0) h
  have h1 := congrArg (fun v : E2 => v 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, pt_zero, pt_one, smul_eq_mul, mul_zero,
    zero_add, add_zero, PiLp.zero_apply] at h0 h1
  exact ⟨(mul_eq_zero.1 h1).resolve_right (sg_ne_zero _),
    (mul_eq_zero.1 h0).resolve_right (sg_ne_zero _)⟩

/-- The corners of the square are the points with both chart coordinates zero. -/
theorem squareCorners_eq : {y : I × I | (y.1 = 0 ∨ y.1 = 1) ∧ (y.2 = 0 ∨ y.2 = 1)} =
    {y : I × I | ∀ k, (extChartAt Q2 y y : E2) k = 0} := by
  ext y
  simp only [mem_ofPred_eq, Fin.forall_fin_two, extChartAt_square, pt_zero, pt_one,
    jj_side_eq_zero_iff]

/-- The open edges of the square are the points with some chart coordinate zero, minus the
corners. -/
theorem squareEdges_eq :
    {y : I × I | y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 0 ∨ y.2 = 1} \
        {y : I × I | (y.1 = 0 ∨ y.1 = 1) ∧ (y.2 = 0 ∨ y.2 = 1)} =
      {y : I × I | ∃ k, (extChartAt Q2 y y : E2) k = 0} \
        {y : I × I | (y.1 = 0 ∨ y.1 = 1) ∧ (y.2 = 0 ∨ y.2 = 1)} := by
  ext y
  simp only [Set.mem_sdiff, Fin.exists_fin_two, mem_ofPred_eq, extChartAt_square, pt_zero,
    pt_one, jj_side_eq_zero_iff, or_assoc]

/-- On the edge `{0} × (0, 1)`, in the chart at the point, the first chart coordinate vanishes,
`f₁` has no component along it and `f₂` is the inward normal, in the field's own spelling. -/
theorem squareFrame_colored : ∀ y ∈ {y : I × I | y.1 = 0 ∧ y.2 ≠ 0 ∧ y.2 ≠ 1}, ∃ k,
    (extChartAt Q2 y y : E2) k = 0 ∧ squareFrame 0 y k = 0 ∧
      if (false : Bool) then squareFrame 1 y k < 0 else 0 < squareFrame 1 y k := by
  rintro y ⟨hy, -, -⟩
  refine ⟨0, ?_, ?_, ?_⟩
  · rw [extChartAt_square, pt_zero, hy, side_zero]
    rfl
  · rfl
  · simp [squareFrame, hy, side_zero, sg]

/-- On the edge `{0} × (0, 1)`, in the chart at the point: the edge is the line where the first
coordinate vanishes, `f₁ = (0, ±1)` is tangent to it and `f₂ = (1, 0)` is the unit inward
normal. -/
theorem squareFrame_colored_exact : ∀ y ∈ {y : I × I | y.1 = 0 ∧ y.2 ≠ 0 ∧ y.2 ≠ 1},
    (extChartAt Q2 y y : E2) 0 = 0 ∧ (extChartAt Q2 y y : E2) 1 ≠ 0 ∧
      squareFrame 0 y 0 = 0 ∧ squareFrame 0 y 1 ≠ 0 ∧
        squareFrame 1 y 0 = 1 ∧ squareFrame 1 y 1 = 0 := by
  rintro y ⟨hy, h0, h1⟩
  refine ⟨?_, ?_, rfl, sg_ne_zero _, ?_, rfl⟩
  · rw [extChartAt_square, pt_zero, hy, side_zero]
    rfl
  · rw [extChartAt_square, pt_one, Ne, jj_side_eq_zero_iff]
    exact fun h => h.elim h0 h1
  · simp [squareFrame, hy, side_zero, sg]

/-- On the edge `{0} × (0, 1)`, `f₂` is never the outward normal: at a vanishing chart
coordinate its component is not negative. -/
theorem squareFrame_not_outward : ∀ y ∈ {y : I × I | y.1 = 0 ∧ y.2 ≠ 0 ∧ y.2 ≠ 1}, ∀ k,
    (extChartAt Q2 y y : E2) k = 0 → ¬ squareFrame 1 y k < 0 := by
  intro y hy k hk
  obtain ⟨-, h1, -, -, h2, h3⟩ := squareFrame_colored_exact y hy
  fin_cases k
  · simp only [Fin.zero_eta] at hk ⊢
    rw [h2]
    norm_num
  · exact absurd hk h1

end ColoredSquareModel
