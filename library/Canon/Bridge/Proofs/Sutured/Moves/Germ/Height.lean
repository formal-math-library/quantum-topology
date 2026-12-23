/-
A height near the boundary that increases along every field with the boundary condition.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Germ.Collar

/-!
# A common height near the boundary

On a side collar the height is `rise t - t * x * exp (-κ t²)`, where `x` is the depth and `t` the
coordinate across the annuli.  Given a field with the boundary condition, it increases along the
field off the edges near the boundary when `κ` is large enough: at the edges the factor falls
faster across the annuli than the field can rise out of them.  So one `κ` serves any two fields.

## Main definitions

* `Sutured.Moves.SideCollar.height C κ`: the height.
* `Sutured.Moves.SideCollar.weightedDepth C κ`: the depth with the edgeWeight.
* `Sutured.Moves.SideCollar.IsSteep C w κ`: `κ` is large enough for the field.

## Main results

* `Sutured.Moves.SideCollar.eventually_isSteep`.
* `Sutured.Moves.SideCollar.IsSteep.eventually_rate_height_pos`,
  `eventually_coord_mul_rate_nonpos`, `exists_abs_rate_le`: the three consequences.
* `Sutured.Moves.SideCollar.abs_height_lt_one`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Moves

open Manifold (halfLineCoord halfLineMk)

attribute [local instance] boundaryCharts isManifold_boundaryCharts

/-- The edgeWeight `exp (-κ t²)`. -/
def edgeWeight (κ t : ℝ) : ℝ := Real.exp (-κ * t ^ 2)

/-- The height `rise t - t * x * exp (-κ t²)` of the two collar coordinates. -/
def steepHeight (κ : ℝ) (a : ℝ × ℝ) : ℝ := Profile.rise a.2 - a.1 * (a.2 * edgeWeight κ a.2)

theorem hasDerivAt_edgeWeight (κ t : ℝ) : HasDerivAt (edgeWeight κ) (-(2 * κ * t) * edgeWeight κ t) t := by
  refine (((hasDerivAt_pow 2 t).const_mul (-κ)).exp).congr_deriv ?_
  simp [edgeWeight]
  ring

theorem contDiff_edgeWeight (κ : ℝ) : ContDiff ℝ ∞ (edgeWeight κ) :=
  (contDiff_const.mul (contDiff_id.pow 2)).exp

theorem contDiff_steepHeight (κ : ℝ) : ContDiff ℝ ∞ (steepHeight κ) :=
  (Profile.contDiff_rise.comp contDiff_snd).sub
    (contDiff_fst.mul (contDiff_snd.mul ((contDiff_edgeWeight κ).comp contDiff_snd)))

/-- The derivative of the height in the two coordinates. -/
theorem fderiv_steepHeight_apply (κ : ℝ) (a u : ℝ × ℝ) :
    fderiv ℝ (steepHeight κ) a u = u.2 * deriv Profile.rise a.2 - edgeWeight κ a.2 *
      (u.1 * a.2 + a.1 * (u.2 * (1 - 2 * κ * a.2 ^ 2))) := by
  have hr : HasFDerivAt (fun b : ℝ × ℝ => Profile.rise b.2) _ a :=
    ((Profile.contDiff_rise.differentiable (by simp)) a.2).hasDerivAt.hasFDerivAt.comp a
      hasFDerivAt_snd
  have hs : HasFDerivAt (fun b : ℝ × ℝ => b.2 * edgeWeight κ b.2) _ a :=
    ((hasDerivAt_id a.2).mul (hasDerivAt_edgeWeight κ a.2)).hasFDerivAt.comp a hasFDerivAt_snd
  have h : HasFDerivAt (steepHeight κ) _ a := hr.sub ((hasFDerivAt_fst (p := a)).mul hs)
  rw [h.fderiv]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul,
    ContinuousLinearMap.toSpanSingleton_apply, id]
  ring

/-- The derivative of the weighted depth in the two coordinates. -/
theorem fderiv_weightedDepth_apply (κ : ℝ) (a u : ℝ × ℝ) :
    fderiv ℝ (fun b : ℝ × ℝ => b.1 * edgeWeight κ b.2) a u =
      edgeWeight κ a.2 * (u.1 - 2 * κ * a.1 * a.2 * u.2) := by
  have hs : HasFDerivAt (fun b : ℝ × ℝ => edgeWeight κ b.2) _ a :=
    (hasDerivAt_edgeWeight κ a.2).hasFDerivAt.comp a hasFDerivAt_snd
  have h : HasFDerivAt (fun b : ℝ × ℝ => b.1 * edgeWeight κ b.2) _ a :=
    (hasFDerivAt_fst (p := a)).mul hs
  rw [h.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul,
    ContinuousLinearMap.toSpanSingleton_apply]
  ring

/-- The rise has no derivative beyond the edges. -/
theorem deriv_rise_of_one_lt {t : ℝ} (h : 1 < |t|) : deriv Profile.rise t = 0 := by
  rcases lt_abs.1 h with h | h
  · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ))
      ((lt_mem_nhds h).mono fun u hu => Profile.rise_of_ge hu.le), deriv_const]
  · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (-1 : ℝ))
      ((gt_mem_nhds (show t < -1 by linarith)).mono fun u hu => Profile.rise_of_le hu.le),
      deriv_const]

theorem abs_mul_edgeWeight_le_one {κ : ℝ} (hκ : 1 ≤ κ) (t : ℝ) : |t * edgeWeight κ t| ≤ 1 := by
  have h := Real.add_one_le_exp (κ * t ^ 2)
  rw [abs_mul, edgeWeight, abs_of_pos (Real.exp_pos _), neg_mul, Real.exp_neg,
    ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  nlinarith [sq_abs t, sq_nonneg (|t| - 1 / 2), mul_le_mul_of_nonneg_right hκ (sq_nonneg t)]

/-- A little inside, the height lies strictly between `-1` and `1`. -/
theorem abs_steepHeight_lt_one {κ x t : ℝ} (hκ : 1 ≤ κ) (hx0 : 0 < x) (hx : x < 1) :
    |steepHeight κ (x, t)| < 1 := by
  obtain ⟨hs0, hs1⟩ := abs_le.1 (abs_mul_edgeWeight_le_one hκ t)
  obtain ⟨hr0, hr1⟩ := abs_le.1 (Profile.abs_rise_le t)
  have he : 0 < edgeWeight κ t := Real.exp_pos _
  rw [steepHeight, abs_lt]
  rcases lt_trichotomy t 0 with h | h | h
  · have hr := Profile.monotone_rise h.le
    rw [Profile.rise_zero] at hr
    constructor <;> nlinarith [mul_pos hx0 (neg_pos.2 (mul_neg_of_neg_of_pos h he))]
  · subst h
    simp [Profile.rise_zero]
  · have hr := Profile.monotone_rise h.le
    rw [Profile.rise_zero] at hr
    constructor <;> nlinarith [mul_pos hx0 (mul_pos h he)]

namespace SideCollar

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (C : SideCollar γ) {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {κ : ℝ}

/-- The height near the boundary, cut off below depth one. -/
def height (κ : ℝ) (q : M) : ℝ := C.cutoff 1 q * steepHeight κ (C.depth q, C.coord q)

/-- The depth times the edgeWeight of the coordinate. -/
def weightedDepth (κ : ℝ) (q : M) : ℝ := C.depth q * edgeWeight κ (C.coord q)

theorem contMDiff_height (κ : ℝ) : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (C.height κ) :=
  (C.contMDiff_cutoff one_pos).mul
    ((contDiff_steepHeight κ).contMDiff.comp (C.contMDiff_depth.prodMk_space C.contMDiff_coord))

theorem contMDiff_weightedDepth (κ : ℝ) : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (C.weightedDepth κ) :=
  C.contMDiff_depth.mul ((contDiff_edgeWeight κ).contMDiff.comp C.contMDiff_coord)

theorem height_apply (κ : ℝ) {p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M}
    (hp : halfLineCoord p.1 ≤ 2) : C.height κ (C.collar p) =
      depthBump 1 (halfLineCoord p.1) * steepHeight κ (halfLineCoord p.1, C.coordinate p.2) := by
  rw [height, C.depth_apply hp, C.coord_apply hp, cutoff, lift_apply]

/-- On the boundary the height is the profile of the coordinate. -/
theorem height_boundary (κ : ℝ) (y : (𝓡∂ 3).boundary M) :
    C.height κ y = Profile.rise (C.coordinate y) := by
  conv_lhs => rw [← C.apply_zero y]
  rw [C.height_apply κ (by simp), depthBump_eq_one one_pos (by simp)]
  simp [steepHeight]

theorem height_values (κ : ℝ) :
    (∀ q ∈ γ.rMinus, C.height κ q = -1) ∧ (∀ q ∈ γ.rPlus, C.height κ q = 1) ∧
      ∀ i z, C.height κ (γ.suture i z) = 0 := by
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun i z => ?_⟩
  · have hb : q ∈ (𝓡∂ 3).boundary M := γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hq)))
    rw [show C.height κ q = _ from C.height_boundary κ ⟨q, hb⟩,
      Profile.rise_of_le (C.le_neg_one ⟨q, hb⟩ hq)]
  · have hb : q ∈ (𝓡∂ 3).boundary M := γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hq)))
    rw [show C.height κ q = _ from C.height_boundary κ ⟨q, hb⟩,
      Profile.rise_of_ge (C.one_le ⟨q, hb⟩ hq)]
  · rw [show C.height κ (γ.suture i z) = _ from C.height_boundary κ (γ.collarToBoundary i (z, 0)),
      C.coordinate_collar, Profile.saturate_of_abs_le (by norm_num), Profile.rise_zero]

/-- The height is between `-1` and `1`, strictly in the interior. -/
theorem abs_height_lt_one (hκ : 1 ≤ κ) (q : M) :
    |C.height κ q| ≤ 1 ∧ (q ∈ (𝓡∂ 3).interior M → |C.height κ q| < 1) := by
  by_cases h : q ∈ range C.collar
  swap
  · rw [height, cutoff, lift_of_notMem C _ h, zero_mul, abs_zero]
    exact ⟨zero_le_one, fun _ => zero_lt_one⟩
  obtain ⟨⟨r, y⟩, rfl⟩ := h
  rcases le_or_gt 1 (halfLineCoord r) with hr | hr
  · rw [height, cutoff, lift_apply, depthBump_eq_zero one_pos hr, zero_mul, abs_zero]
    exact ⟨zero_le_one, fun _ => zero_lt_one⟩
  rw [C.height_apply κ (show halfLineCoord r ≤ 2 by linarith), abs_mul,
    abs_of_nonneg (depthBump_mem_Icc _ _).1]
  rcases (Manifold.halfLineCoord_nonneg r).eq_or_lt with h0 | h0
  · refine ⟨mul_le_one₀ (depthBump_mem_Icc _ _).2 (abs_nonneg _) ?_, fun hi => absurd ?_
      (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi)⟩
    · rw [← h0]
      simpa [steepHeight] using Profile.abs_rise_le _
    · obtain rfl : r = halfLineMk 0 := Manifold.halfLine_ext (by simpa using h0.symm)
      rw [C.apply_zero]
      exact y.2
  · have h1 := abs_steepHeight_lt_one (t := C.coordinate y) hκ h0 hr
    have h2 : depthBump 1 (halfLineCoord r) * |steepHeight κ (halfLineCoord r, C.coordinate y)| < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (depthBump_mem_Icc _ _).2) h1
    exact ⟨h2.le, fun _ => h2⟩

/-- The rate of the height near the boundary. -/
theorem rate_height (κ : ℝ) {q : M} (hq : q ∈ C.strip (1 / 2)) :
    rate w (C.height κ) q = rate w C.coord q * deriv Profile.rise (C.coord q) -
      edgeWeight κ (C.coord q) * (rate w C.depth q * C.coord q +
        C.depth q * (rate w C.coord q * (1 - 2 * κ * C.coord q ^ 2))) := by
  have he : C.height κ =ᶠ[𝓝 q] fun q => steepHeight κ (C.depth q, C.coord q) := by
    filter_upwards [C.cutoff_eventuallyEq_one one_pos hq] with r hr
    rw [height, hr, one_mul]
  rw [rate_congr he, rate_comp₂ (contDiff_steepHeight κ) C.contMDiff_depth C.contMDiff_coord,
    fderiv_steepHeight_apply]

/-- The rate of the weighted depth. -/
theorem rate_weightedDepth (κ : ℝ) (q : M) :
    rate w (C.weightedDepth κ) q = edgeWeight κ (C.coord q) *
      (rate w C.depth q - 2 * κ * C.depth q * C.coord q * rate w C.coord q) :=
  (rate_comp₂ (F := fun b => b.1 * edgeWeight κ b.2)
    (contDiff_fst.mul ((contDiff_edgeWeight κ).comp contDiff_snd)) C.contMDiff_depth
    C.contMDiff_coord).trans (fderiv_weightedDepth_apply κ _ _)

/-- The number `κ` is large enough for the field: a bound `L` on how the rate of depth changes
with depth is beaten by the rate of the coordinate on the annuli. -/
def IsSteep (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (κ : ℝ) : Prop :=
  1 ≤ κ ∧ ∃ L, 0 ≤ L ∧
    (∀ p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M, halfLineCoord p.1 ≤ 2 →
      |rate w C.depth (C.collar p) - rate w C.depth p.2| ≤ L * halfLineCoord p.1) ∧
    ∀ y : (𝓡∂ 3).boundary M, |C.coordinate y| ≤ 1 →
      2 * (L + rate w C.coord y) < κ * rate w C.coord y

variable (hT : γ.tori = ∅) (hbv : ∀ q, γ.IsBoundaryVector q (w q))
  (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))

include hT hbv hw

/-- All large numbers are steep enough for a field with the boundary condition. -/
theorem eventually_isSteep : ∀ᶠ κ in atTop, C.IsSteep w κ := by
  obtain ⟨L, hL0, hL⟩ := C.exists_bound (contMDiff_rate hw C.contMDiff_depth)
  have := compactSpace_boundary (M := M)
  set A : Set ((𝓡∂ 3).boundary M) := {y | |C.coordinate y| ≤ 1}
  have hA : IsCompact A :=
    (isClosed_le C.contMDiff_coordinate.continuous.abs continuous_const).isCompact
  have hβ : ∀ y ∈ A, 0 < rate w C.coord y := fun y (hy : |C.coordinate y| ≤ 1) => by
    rcases C.rate_cases hT hbv y with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
    · linarith [(abs_le.1 hy).2]
    · linarith [(abs_le.1 hy).1]
    · exact h
  have hc : ContinuousOn (fun y : (𝓡∂ 3).boundary M => 2 * (L + rate w C.coord y) /
      rate w C.coord y) A := by
    have : Continuous fun y : (𝓡∂ 3).boundary M => rate w C.coord y :=
      (contMDiff_rate hw C.contMDiff_coord).continuous.comp continuous_subtype_val
    exact ((continuous_const.mul (continuous_const.add this)).continuousOn).div this.continuousOn
      fun y hy => (hβ y hy).ne'
  obtain ⟨B, hB⟩ := hA.bddAbove_image hc
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop B] with κ h1 hκ
  refine ⟨h1, L, hL0, hL, fun y hy => ?_⟩
  exact (div_lt_iff₀ (hβ y hy)).1 (lt_of_le_of_lt (hB ⟨y, hy, rfl⟩) hκ)

/-- Near the boundary and off the edges the steep height increases along the field. -/
theorem IsSteep.eventually_rate_height_pos (hκ : C.IsSteep w κ) :
    ∀ᶠ q in 𝓝ˢ ((𝓡∂ 3).boundary M), q ∉ γ.edges → 0 < rate w (C.height κ) q := by
  obtain ⟨hκ1, L, hL0, hL, hsteep⟩ := hκ
  have hcW := (contDiff_edgeWeight κ).continuous
  have key : ∀ y : (𝓡∂ 3).boundary M, |C.coordinate y| ≠ 1 →
      0 < rate w (C.height κ) y := fun y hne => by
    rw [C.rate_height κ (C.boundary_subset_strip (by norm_num) y.2), C.depth_boundary,
      C.coord_boundary, zero_mul, add_zero]
    have hwt : 0 < edgeWeight κ (C.coordinate y) := Real.exp_pos _
    rcases C.rate_cases hT hbv y with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', hβ⟩
    · rw [deriv_rise_of_one_lt (lt_abs.2 (Or.inl h))]
      nlinarith [mul_pos hwt (mul_pos (neg_pos.2 h') (show (0 : ℝ) < C.coordinate y by linarith))]
    · rw [deriv_rise_of_one_lt (lt_abs.2 (Or.inr (by linarith)))]
      nlinarith [mul_pos hwt (mul_pos h' (show (0 : ℝ) < -C.coordinate y by linarith))]
    · rw [h', zero_mul, mul_zero, sub_zero]
      obtain ⟨h0, h1⟩ := abs_lt.1 (lt_of_le_of_ne h hne)
      exact mul_pos hβ (Profile.deriv_rise_pos h0 h1)
  refine eventually_nhdsSet_iff_forall.2 fun q hq => ?_
  obtain ⟨y, rfl⟩ : ∃ y : (𝓡∂ 3).boundary M, (y : M) = q := ⟨⟨q, hq⟩, rfl⟩
  by_cases hne : |C.coordinate y| = 1
  swap
  · exact ((contMDiff_rate hw (C.contMDiff_height κ)).continuous.continuousAt.eventually
      (lt_mem_nhds (key y hne))).mono fun q h _ => h
  have hβ : 0 < rate w C.coord y := by
    rcases C.rate_cases hT hbv y with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
    · linarith [(abs_le.1 hne.le).2]
    · linarith [(abs_le.1 hne.le).1]
    · exact h
  have hgap : L * |C.coord y| + rate w C.coord y * (1 - 2 * κ * C.coord y ^ 2) < 0 := by
    rw [C.coord_boundary, ← sq_abs (C.coordinate y), hne]
    nlinarith [hsteep y hne.le]
  have hcT := C.contMDiff_coord.continuous
  have hcβ := (contMDiff_rate hw C.contMDiff_coord).continuous
  filter_upwards [(C.isOpen_strip (1 / 2)).mem_nhds (C.boundary_subset_strip (by norm_num) y.2),
    hcβ.continuousAt.eventually (lt_mem_nhds hβ),
    ((continuous_const.mul hcT.abs).add (hcβ.mul (continuous_const.sub
      (continuous_const.mul (hcT.pow 2))))).continuousAt.eventually (gt_mem_nhds hgap)]
    with q hqs hβq hgq
  intro hedge
  obtain ⟨p, hp, rfl⟩ := hqs
  have hp2 : halfLineCoord p.1 ≤ 2 := by linarith [show halfLineCoord p.1 < 1 / 2 from hp]
  rw [C.rate_height κ ⟨p, hp, rfl⟩]
  rcases (Manifold.halfLineCoord_nonneg p.1).eq_or_lt with hx | hx
  · have hpy : C.collar p = p.2 := by
      rw [show p = (halfLineMk 0, p.2) from
        Prod.ext (Manifold.halfLine_ext (by simpa using hx.symm)) rfl]
      exact C.apply_zero _
    have hT1 : |C.coordinate p.2| ≠ 1 := fun h => hedge (hpy ▸ C.mem_edges p.2 h)
    have := key p.2 hT1
    rwa [← hpy, C.rate_height κ ⟨p, hp, rfl⟩] at this
  · have hwt : 0 < edgeWeight κ (C.coord (C.collar p)) := Real.exp_pos _
    have hsgn := C.coord_mul_rate_nonpos hT hbv p.2
    have hdif := hL p hp2
    have hR := mul_nonneg hβq.le (Profile.deriv_rise_nonneg (C.coord (C.collar p)))
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply] at hgq
    rw [C.depth_apply hp2, C.coord_apply hp2] at *
    set t := C.coordinate p.2
    set x := halfLineCoord p.1
    set a := rate w C.depth (C.collar p)
    set a₀ := rate w C.depth p.2
    set β := rate w C.coord (C.collar p)
    have hmul : a * t ≤ a₀ * t + L * x * |t| := by
      nlinarith [le_abs_self ((a - a₀) * t), abs_mul (a - a₀) t,
        mul_le_mul_of_nonneg_right hdif (abs_nonneg t)]
    have hin : a * t + x * (β * (1 - 2 * κ * t ^ 2)) < 0 := by
      nlinarith [mul_neg_of_pos_of_neg hx hgq]
    linarith [mul_neg_of_pos_of_neg hwt hin]

/-- Near the boundary and away from the middle of the annuli the weighted depth falls towards the
side of the coordinate. -/
theorem IsSteep.eventually_coord_mul_rate_nonpos (hκ : C.IsSteep w κ) :
    ∀ᶠ q in 𝓝ˢ ((𝓡∂ 3).boundary M), 1 / 2 ≤ |C.coord q| →
      C.coord q * rate w (C.weightedDepth κ) q ≤ 0 := by
  obtain ⟨hκ1, L, hL0, hL, hsteep⟩ := hκ
  have hcT := C.contMDiff_coord.continuous
  have hcβ := (contMDiff_rate hw C.contMDiff_coord).continuous
  refine eventually_nhdsSet_iff_forall.2 fun q hq => ?_
  obtain ⟨y, rfl⟩ : ∃ y : (𝓡∂ 3).boundary M, (y : M) = q := ⟨⟨q, hq⟩, rfl⟩
  rcases lt_or_ge |C.coordinate y| (1 / 2) with hlo | hlo
  · exact (hcT.abs.continuousAt.eventually (gt_mem_nhds
      (show |C.coord y| < 1 / 2 by rwa [C.coord_boundary]))).mono fun q h h' =>
        absurd h' (not_le.2 h)
  rcases le_or_gt |C.coordinate y| 1 with hhi | hhi
  · have hβ : 0 < rate w C.coord y := by
      rcases C.rate_cases hT hbv y with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
      · linarith [(abs_le.1 hhi).2]
      · linarith [(abs_le.1 hhi).1]
      · exact h
    have hgap : L - 2 * κ * (|C.coord y| * rate w C.coord y) < 0 := by
      rw [C.coord_boundary]
      nlinarith [hsteep y hhi, mul_le_mul_of_nonneg_right hlo hβ.le]
    filter_upwards [(C.isOpen_strip 2).mem_nhds (C.boundary_subset_strip (by norm_num) y.2),
      (continuous_const.sub (continuous_const.mul (hcT.abs.mul hcβ))).continuousAt.eventually
        (gt_mem_nhds hgap)] with q hqs hgq
    intro _
    obtain ⟨p, hp, rfl⟩ := hqs
    have hp2 : halfLineCoord p.1 ≤ 2 := le_of_lt hp
    have hwt : 0 < edgeWeight κ (C.coord (C.collar p)) := Real.exp_pos _
    have hsgn := C.coord_mul_rate_nonpos hT hbv p.2
    have hdif := hL p hp2
    simp only [Pi.mul_apply, Pi.sub_apply] at hgq
    rw [C.rate_weightedDepth, C.depth_apply hp2]
    rw [C.coord_apply hp2] at *
    set t := C.coordinate p.2
    set x := halfLineCoord p.1
    set a := rate w C.depth (C.collar p)
    set a₀ := rate w C.depth p.2
    set β := rate w C.coord (C.collar p)
    have hx : 0 ≤ x := Manifold.halfLineCoord_nonneg _
    have hmul : t * a ≤ t * a₀ + L * x * |t| := by
      nlinarith [le_abs_self (t * (a - a₀)), abs_mul t (a - a₀),
        mul_le_mul_of_nonneg_left hdif (abs_nonneg t)]
    have hin : t * (a - 2 * κ * x * t * β) ≤ 0 := by
      have h2 : x * |t| * (L - 2 * κ * (|t| * β)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx (abs_nonneg t)) hgq.le
      have h3 : x * |t| * (2 * κ * (|t| * β)) = t * (2 * κ * x * t * β) := by
        linear_combination (2 * κ * x * β) * abs_mul_abs_self t
      linarith
    rw [mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos hwt.le hin
  · have hneg : C.coord y * rate w (C.weightedDepth κ) y < 0 := by
      rw [C.rate_weightedDepth, C.depth_boundary, C.coord_boundary, mul_zero, zero_mul, zero_mul,
        sub_zero, mul_left_comm]
      refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
      rcases C.rate_cases hT hbv y with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, -, -⟩
      · exact mul_neg_of_pos_of_neg (by linarith) h'
      · exact mul_neg_of_neg_of_pos (by linarith) h'
      · exact absurd h (not_le.2 hhi)
    exact ((hcT.mul (contMDiff_rate hw (C.contMDiff_weightedDepth κ)).continuous).continuousAt.eventually
      (gt_mem_nhds hneg)).mono fun q h _ => h.le

/-- In the middle of the annuli the weighted depth changes at most in proportion to itself. -/
theorem IsSteep.exists_abs_rate_le (hκ : C.IsSteep w κ) :
    ∃ K, ∀ᶠ q in 𝓝ˢ ((𝓡∂ 3).boundary M), |C.coord q| ≤ 1 →
      |rate w (C.weightedDepth κ) q| ≤ K * C.weightedDepth κ q := by
  obtain ⟨hκ1, L, hL0, hL, -⟩ := hκ
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_rate hw C.contMDiff_coord).continuous.continuousOn
  refine ⟨L + 2 * κ * B, (C.eventually_mem_strip (δ := 2) (by norm_num)).mono ?_⟩
  rintro _ ⟨p, hp, rfl⟩ ht
  have hp2 : halfLineCoord p.1 ≤ 2 := le_of_lt hp
  have hdif := hL p hp2
  have hb : |rate w C.coord (C.collar p)| ≤ B := hB _ (mem_univ _)
  rw [C.coord_apply hp2] at ht
  have h0 : rate w C.depth p.2 = 0 := by
    rcases C.rate_cases hT hbv p.2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
    · linarith [(abs_le.1 ht).2]
    · linarith [(abs_le.1 ht).1]
    · exact h
  rw [h0, sub_zero] at hdif
  rw [C.rate_weightedDepth, weightedDepth, C.depth_apply hp2, C.coord_apply hp2, abs_mul,
    abs_of_pos (show 0 < edgeWeight κ (C.coordinate p.2) from Real.exp_pos _)]
  set x := halfLineCoord p.1
  have hx : 0 ≤ x := Manifold.halfLineCoord_nonneg _
  have hwt : 0 ≤ edgeWeight κ (C.coordinate p.2) := (Real.exp_pos _).le
  have htb : |C.coordinate p.2 * rate w C.coord (C.collar p)| ≤ B := by
    rw [abs_mul]
    calc _ ≤ 1 * B := mul_le_mul ht hb (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  have : |rate w C.depth (C.collar p) - 2 * κ * x * C.coordinate p.2 *
      rate w C.coord (C.collar p)| ≤ (L + 2 * κ * B) * x := by
    refine (abs_sub _ _).trans ?_
    rw [mul_assoc (2 * κ * x), abs_mul, abs_of_nonneg (show 0 ≤ 2 * κ * x by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left htb (show 0 ≤ 2 * κ * x by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left this hwt]

end SideCollar

end Sutured.Moves
