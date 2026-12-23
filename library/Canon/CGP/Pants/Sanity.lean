/-
Tests for the three-dimensional pants and the unit ball.
-/
import Canon.CGP.Pants
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.CGP.Pants.ClassUnique
import Canon.Lemmas.CGP.Pants.Existence
import Canon.Lemmas.CGP.Pants.ShiftedClass
import Canon.Lemmas.CGP.Pants.SigmaFigure
import Canon.Lemmas.CGP.Pants.Swap
import Canon.Lemmas.CGP.Pants.Unique
import Canon.Lemmas.CGP.UnitBall.ClassUnique
import Canon.Lemmas.CGP.UnitBall.Cobordism
import Canon.Lemmas.CGP.UnitBall.Unique
import Canon.Lemmas.CGP.UnitBall.Witness
import Canon.Lemmas.CGP.UnitValue.PantsValue
import Canon.Lemmas.QuantumGroup.TypicalDegree

/-!
# Tests for the three-dimensional pants and the unit ball

* The pieces of the two descriptions: the points of the spheres (`spherePoint_mem_sphere`,
  `spherePoint_poles`), the region of the pants (`mem_pantsRegion`, `notMem_pantsRegion`), the
  straight ribbon (`mem_planarRibbon_diameter`, `notMem_planarRibbon_diameter`,
  `notMem_planarRibbon_ends`, `mem_planarRibbon_coupon_end`) and the colour of the coupon
  (`pantsCoupon_zero_zero`, `pantsCoupon_zero`, `pantsCoupon_left_right`, `isIso_pantsCoupon`).
* The unit ball exists: over a model of the closed unit ball of space, the diameter coloured by
  `V_0` with the class of the longitude and the weight `0` is a unit ball
  (`isUnitBall_cobordism`, `exists_isUnitBall`), and with another weight it is not
  (`isUnitBall_cobordism_iff`).
* What a unit ball is: its manifold is a closed ball (`nonempty_homeomorph_of_isUnitBall`), its
  graph has no coupon and ribbons coloured by `V_0` (`coupons_eq_zero_of_isUnitBall`,
  `colour_eq_of_isUnitBall`), its class takes the value `1 - r` on the meridians of the ribbon
  (`evalLoop_meridian_of_isUnitBall`), and the notion is invariant under diffeomorphism
  (`isUnitBall_of_isDiffeomorphic`).  Any two are diffeomorphic
  (`isDiffeomorphic_of_isUnitBall`), so the arc is not knotted and its framing not twisted, and at
  an odd level every unit ball closes up to a value `η d(0)` of `Z`, that of the unknot coloured
  by `V_0` (`exists_isValue_of_isUnitBall`).
* The pants exists: over a model of the region between the three spheres, the three ribbons
  coloured by `V_0` on the first axis and the square coloured by the identity of the unit
  object, with the class of the longitude and the weight `0`, form a pants from `Ŝ_0 ⊔ Ŝ_0` to
  `Ŝ_0` (`pantsFigure_zero`, `isPants_cobordism`, `exists_isPants`); with another weight they
  do not (`isPants_cobordism_iff`), nor with the two incoming spheres exchanged
  (`not_isPants_swapCobordism`).  For all non-zero `k`, `l` and `k + l` there is a pants with
  the six ribbons and the coupon coloured by the isomorphism `σ^k ⊗ σ^l → σ^{k+l}`
  (`isPants_sigmaCobordism`, `exists_isPants_nonzero`, `not_isPants_sigmaCobordism`).  In fact
  there is one for every `k` and `l` (`exists_isPants_all`), and from `Ŝ_k ⊔ Ŝ_{-k}` to `Ŝ_0`
  with a coupon into the unit object (`exists_isPants_opposite`).
* The classes are determined: in a unit ball by the colour of the ribbon
  (`cohomologyClass_unique_of_isUnitBall`), in a pants by the colours and the condition below
  the first axis (`cohomologyClass_unique_of_isPants`), without which another compatible class
  would qualify (`not_isPants_shiftedCobordism`).
* A value: at an odd level two unit balls glued to a pants of `k = l = 0` close up to a value of
  `Z` which is not zero (`exists_isValue_pants`), and any two pants of the same degrees are
  diffeomorphic (`isDiffeomorphic_of_isPants`).
* What a pants is: its manifold is the region between the three spheres
  (`nonempty_homeomorph_of_isPants`), its weight is `0` (`weight_eq_zero_of_isPants`), its graph
  has a coupon and every coupon of it is coloured by `CGP.pantsCoupon` (`coupon_of_isPants`),
  and every ribbon of it is coloured by `V_0` or by one of `σ^k`, `σ^l`, `σ^j`
  (`colour_of_isPants`).
-/

namespace CGP.PantsSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set CategoryTheory
  MonoidalCategory

variable {r : ℕ} [NeZero r]

/-! ### The points of the spheres -/

/-- The coordinates of a point of the sphere of dimension `2` have squares of sum `1`. -/
theorem sphere_sq (x : (ClosedOrientedManifold.sphere 2).carrier) :
    x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have h := EuclideanSpace.real_norm_sq_eq x.1
  rw [hx, Fin.sum_univ_three] at h
  linarith

/-- The point `spherePoint c s x` lies on the sphere of radius `|s|` centred at `(c, 0, 0)`. -/
theorem spherePoint_mem_sphere (c s : ℝ) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    ((spherePoint c s x).1 - c) ^ 2 + (spherePoint c s x).2.1 ^ 2 +
      (spherePoint c s x).2.2 ^ 2 = s ^ 2 := by
  have h := sphere_sq x
  simp only [spherePoint]
  linear_combination s ^ 2 * h

/-- The values of `spherePoint` at the marked points and the base point of the spheres: on the
left sphere of the pants the points `(-3, 0, 0)`, `(-1, 0, 0)`, `(-2, 0, 1)` and `(-2, 0, -1)`,
and on the outer sphere the points `(-4, 0, 0)` and `(4, 0, 0)`. -/
theorem spherePoint_poles :
    spherePoint (-2) 1 leftPole = (-3, 0, 0) ∧ spherePoint (-2) 1 rightPole = (-1, 0, 0) ∧
      spherePoint (-2) 1 topPole = (-2, 0, 1) ∧ spherePoint (-2) 1 bottomPole = (-2, 0, -1) ∧
      spherePoint 0 4 leftPole = (-4, 0, 0) ∧ spherePoint 0 4 rightPole = (4, 0, 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [spherePoint, leftPole, rightPole, topPole, bottomPole] <;> norm_num

/-- The spheres of the pants lie in its region: the two inner spheres and the outer sphere. -/
theorem spherePoint_mem_pantsRegion (x : (ClosedOrientedManifold.sphere 2).carrier) :
    spherePoint (-2) 1 x ∈ pantsRegion ∧ spherePoint 2 1 x ∈ pantsRegion ∧
      spherePoint 0 4 x ∈ pantsRegion := by
  have h := sphere_sq x
  have h0 : x.1 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2)]
  have h1 : |x.1 0| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> simp only [spherePoint] <;> nlinarith

/-! ### The region of the pants -/

/-- The origin lies in the region of the pants, and so do the points `(-1, 0, 0)` and
`(4, 0, 0)` of its boundary. -/
theorem mem_pantsRegion :
    ((0, 0, 0) : ℝ × ℝ × ℝ) ∈ pantsRegion ∧ ((-1, 0, 0) : ℝ × ℝ × ℝ) ∈ pantsRegion ∧
      ((4, 0, 0) : ℝ × ℝ × ℝ) ∈ pantsRegion := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> norm_num

/-- The centres of the two holes, a point of the left hole, and the points `(5, 0, 0)` and
`(-5, 0, 0)` outside the ball of radius `4` are not in the region of the pants. -/
theorem notMem_pantsRegion :
    ((-2, 0, 0) : ℝ × ℝ × ℝ) ∉ pantsRegion ∧ ((2, 0, 0) : ℝ × ℝ × ℝ) ∉ pantsRegion ∧
      ((-3 / 2, 0, 0) : ℝ × ℝ × ℝ) ∉ pantsRegion ∧ ((5, 0, 0) : ℝ × ℝ × ℝ) ∉ pantsRegion ∧
      ((-5, 0, 0) : ℝ × ℝ × ℝ) ∉ pantsRegion := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h.2.1
    norm_num at this
  · have := h.2.2
    norm_num at this
  · have := h.2.1
    norm_num at this
  · have := h.1
    norm_num at this
  · have := h.1
    norm_num at this

/-! ### The ribbons -/

omit [NeZero r] in
/-- The points of the straight ribbon on the diameter: at the parameter `s`, the point
`(1 - 2 s, 0, 0)` with a tangent vector directed towards negative first coordinate and a
framing vector with negative second coordinate. -/
theorem mem_planarRibbon_diameter (V : WeightModuleB r)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r) :
    z ∈ planarRibbon (Ioo 0 1) (fun s => (1 - 2 * s, 0, 0)) V ↔
      ∃ s ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = ((1 - 2 * s, 0, 0), (-a, 0, 0), (c, -b, 0), V) := by
  have hd : ∀ s : ℝ, deriv (fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ)) s = (-2, 0, 0) := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).const_sub 1
    exact (h1.prodMk ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_const s (0 : ℝ)))).deriv
  constructor
  · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨s, hs, 2 * a, by positivity, b, hb, -2 * c, ?_⟩
    rw [hd]
    simp [mul_comm]
  · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨s, hs, a / 2, by positivity, b, hb, -c / 2, ?_⟩
    rw [hd]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> simp

omit [NeZero r] in
/-- A ribbon is framed on the side of the viewer only: the vector `(0, 1, 0)` is not a framing
vector of the straight ribbon on the diameter, and the ribbon is not directed towards positive
first coordinate. -/
theorem notMem_planarRibbon_diameter (V : WeightModuleB r) :
    (((0, 0, 0), (-1, 0, 0), (0, 1, 0), V) :
        (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r) ∉
        planarRibbon (Ioo 0 1) (fun s => (1 - 2 * s, 0, 0)) V ∧
      (((0, 0, 0), (1, 0, 0), (0, -1, 0), V) :
        (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r) ∉
        planarRibbon (Ioo 0 1) (fun s => (1 - 2 * s, 0, 0)) V := by
  constructor
  · rw [mem_planarRibbon_diameter]
    rintro ⟨s, -, a, -, b, hb, c, h⟩
    have h1 : (1 : ℝ) = -b := congrArg (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ×
      WeightModuleB r => z.2.2.1.2.1) h
    linarith
  · rw [mem_planarRibbon_diameter]
    rintro ⟨s, -, a, ha, b, -, c, h⟩
    have h1 : (1 : ℝ) = -a := congrArg (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ×
      WeightModuleB r => z.2.1.1) h
    linarith

omit [NeZero r] in
/-- The ends of the straight ribbon on the diameter, on the unit sphere, are not points of the
ribbon. -/
theorem notMem_planarRibbon_ends (V : WeightModuleB r) (u v : ℝ × ℝ × ℝ) :
    (((1, 0, 0), u, v, V) :
        (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r) ∉
        planarRibbon (Ioo 0 1) (fun s => (1 - 2 * s, 0, 0)) V ∧
      (((-1, 0, 0), u, v, V) :
        (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r) ∉
        planarRibbon (Ioo 0 1) (fun s => (1 - 2 * s, 0, 0)) V := by
  constructor
  · rw [mem_planarRibbon_diameter]
    rintro ⟨s, hs, a, -, b, -, c, h⟩
    have h1 : (1 : ℝ) = 1 - 2 * s := congrArg (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ×
      (ℝ × ℝ × ℝ) × WeightModuleB r => z.1.1) h
    linarith [hs.1]
  · rw [mem_planarRibbon_diameter]
    rintro ⟨s, hs, a, -, b, -, c, h⟩
    have h1 : (-1 : ℝ) = 1 - 2 * s := congrArg (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ×
      (ℝ × ℝ × ℝ) × WeightModuleB r => z.1.1) h
    linarith [hs.2]

omit [NeZero r] in
/-- The end of a ribbon on a coupon is a point of the ribbon: the lowest point `(0, 0, 3)` of the
vertical ribbon from the coupon of the pants to its outer sphere, with the upward tangent
vector and the framing vector `(0, -1, 0)`. -/
theorem mem_planarRibbon_coupon_end (V : WeightModuleB r) :
    (((0, 0, 3), (0, 0, 1), (0, -1, 0), V) :
        (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r) ∈
      planarRibbon (Ico 0 1) (fun s => (0, 0, 3 + s)) V := by
  have hd : deriv (fun s : ℝ => ((0, 0, 3 + s) : ℝ × ℝ × ℝ)) 0 = (0, 0, 1) := by
    have h1 : HasDerivAt (fun s : ℝ => 3 + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 3
    exact ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk h1)).deriv
  refine ⟨0, by norm_num, 1, one_pos, 1, one_pos, 0, ?_⟩
  rw [hd]
  simp

/-! ### The coupon of the pants -/

/-- The colour of the coupon of the pants from `Ŝ_0 ⊔ Ŝ_0` to `Ŝ_0` is the identity of the unit
object. -/
theorem pantsCoupon_zero_zero :
    pantsCoupon (r := r) 0 0 0 rfl = Arrow.mk (𝟙 (𝟙_ (WeightModuleB r))) := by
  simp [pantsCoupon]

/-- The colour of the coupon of the pants from `Ŝ_0 ⊔ Ŝ_l` to `Ŝ_l`, for `l ≠ 0`, is the
identity of `σ^l`, and likewise for the pants from `Ŝ_k ⊔ Ŝ_0` to `Ŝ_k`. -/
theorem pantsCoupon_zero {l : ℤ} (hl : l ≠ 0) :
    pantsCoupon (r := r) 0 l l (zero_add l).symm = Arrow.mk (𝟙 (sigmaModule r l)) ∧
      pantsCoupon (r := r) l 0 l (add_zero l).symm = Arrow.mk (𝟙 (sigmaModule r l)) := by
  simp [pantsCoupon, hl]

/-- The colour of the coupon of the pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_j`, for `k`, `l` and `j`
different from `0`, is a morphism from `σ^k ⊗ σ^l` to `σ^j`. -/
theorem pantsCoupon_left_right {k l j : ℤ} (h : j = k + l) (hk : k ≠ 0) (hl : l ≠ 0)
    (hj : j ≠ 0) :
    (pantsCoupon (r := r) k l j h).left = sigmaModule r k ⊗ sigmaModule r l ∧
      (pantsCoupon (r := r) k l j h).right = sigmaModule r j := by
  simp [pantsCoupon, hk, hl, hj]

/-- The colour of the coupon of the pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_0`, for `k` and `l` different
from `0`, is a morphism from `σ^k ⊗ σ^l` to the unit object. -/
theorem pantsCoupon_left_right_zero {k l : ℤ} (h : (0 : ℤ) = k + l) (hk : k ≠ 0) (hl : l ≠ 0) :
    (pantsCoupon (r := r) k l 0 h).left = sigmaModule r k ⊗ sigmaModule r l ∧
      (pantsCoupon (r := r) k l 0 h).right = 𝟙_ (WeightModuleB r) := by
  simp [pantsCoupon, hk, hl]

/-- The colour of the coupon of the pants is an isomorphism. -/
theorem isIso_pantsCoupon (k l j : ℤ) (h : j = k + l) :
    IsIso (pantsCoupon (r := r) k l j h).hom := by
  unfold pantsCoupon
  by_cases hk : k = 0
  · by_cases hl : l = 0
    · rw [if_pos hk, if_pos hl]
      exact IsIso.id _
    · rw [if_pos hk, if_neg hl]
      exact IsIso.id _
  · by_cases hl : l = 0
    · rw [if_neg hk, if_pos hl]
      exact IsIso.id _
    · by_cases hj : j = 0
      · rw [if_neg hk, if_neg hl, dif_pos hj]
        exact IsIso.comp_isIso
      · rw [if_neg hk, if_neg hl, dif_neg hj]
        exact Iso.isIso_hom _

/-- The coupon of the pants is the identity of `σ^(k + l)`, as the source says: in the bases of
the one-dimensional modules it carries `v ⊗ w` to `w₀ v` for `j ≠ 0`, and to the number `w₀ v₀`
for `j = 0`. -/
theorem exists_pantsCoupon_apply {k l j : ℤ} (h : j = k + l) (hk : k ≠ 0) (hl : l ≠ 0) :
    (j ≠ 0 → ∃ f : sigmaModule r k ⊗ sigmaModule r l ⟶ sigmaModule r j,
      pantsCoupon k l j h = Arrow.mk f ∧
        ∀ v w : Fin 1 → ℂ, f.hom.1 (v ⊗ₜ[ℂ] w) = w 0 • v) ∧
    (j = 0 → ∃ f : sigmaModule r k ⊗ sigmaModule r l ⟶ 𝟙_ (WeightModuleB r),
      pantsCoupon k l j h = Arrow.mk f ∧
        ∀ v w : Fin 1 → ℂ, f.hom.1 (v ⊗ₜ[ℂ] w) = w 0 * v 0) :=
  ⟨fun hj => ⟨_, by simp [pantsCoupon, hk, hl, hj],
      WeightModuleB.sigmaTensorIso_hom_apply k l j h⟩,
    fun hj => ⟨(WeightModuleB.sigmaTensorIso k l j h).hom ≫
        (WeightModuleB.sigmaUnitIso j hj).inv,
      by simp only [pantsCoupon, if_neg hk, if_neg hl, dif_pos hj], fun v w => by
      rw [WeightModuleB.comp_hom_val, LinearMap.comp_apply,
        WeightModuleB.sigmaTensorIso_hom_apply]
      rfl⟩⟩

/-! ### The unit ball -/

/-- Real example: the ball over a model of the closed unit ball of space, with the arc coloured
by `V_0` on its diameter, the class of the longitude and the weight `0`, is a unit ball. -/
theorem isUnitBall_cobordism (B : UnitBall.Model) : (B.cobordism r 0).IsUnitBall :=
  ⟨B.ι, B.isSpaceModel,
    ⟨1 / 8, by norm_num, fun u hu x => (B.ι_outCollar u hu x).trans (by
      rw [spherePoint, zero_add])⟩,
    B.image_figure_graph, rfl⟩

/-- Real example: there is a unit ball. -/
theorem exists_isUnitBall :
    ∃ M : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0), M.IsUnitBall := by
  obtain ⟨B⟩ := UnitBall.nonempty_model
  exact ⟨B.cobordism r 0, isUnitBall_cobordism B⟩

/-- The weight of a unit ball is `0`. -/
theorem weight_eq_zero_of_isUnitBall
    {M : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)} (h : M.IsUnitBall) :
    M.weight = 0 := by
  obtain ⟨ι, -, -, -, hw⟩ := h
  exact hw

/-- Non-example: the same ball with a weight `n` is a unit ball only for `n = 0`. -/
theorem isUnitBall_cobordism_iff (B : UnitBall.Model) (n : ℤ) :
    (B.cobordism r n).IsUnitBall ↔ n = 0 := by
  constructor
  · intro h
    exact weight_eq_zero_of_isUnitBall h
  · rintro rfl
    exact isUnitBall_cobordism B

omit [NeZero r] in
/-- The straight ribbon on the diameter has a point. -/
theorem planarRibbon_nonempty :
    (planarRibbon (Ioo 0 1) (fun s => (1 - 2 * s, 0, 0)) (typicalModule r 0)).Nonempty :=
  ⟨_, 1 / 2, by norm_num, 1, one_pos, 1, one_pos, 0, rfl⟩

/-- The graph of a unit ball is not empty: its embedding is defined. -/
theorem nhd_nonempty_of_isUnitBall
    {M : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)} (h : M.IsUnitBall) :
    M.graph.nhd.Nonempty := by
  obtain ⟨ι, -, -, hfig, -⟩ := h
  by_contra hne
  have h1 : M.graph.figure = ⊥ := iSup_neg hne
  have h2 : (M.graph.figure.image ι).1 = ∅ := by
    rw [h1]
    exact image_empty _
  rw [hfig] at h2
  exact (planarRibbon_nonempty (r := r)).ne_empty h2

/-- Every ribbon of the graph of a unit ball is coloured by `V_0`. -/
theorem colour_eq_of_isUnitBall
    {M : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)} (h : M.IsUnitBall)
    (ρ : Fin M.graph.diagram.graph.ribbons) :
    M.graph.diagram.colouring.ribbon ρ = typicalModule r 0 := by
  have hne := nhd_nonempty_of_isUnitBall h
  obtain ⟨ι, -, -, hfig, -⟩ := h
  have hmem : M.graph.diagram.strand ρ (1 / 2) ∈ openCube :=
    M.graph.diagram.strand_mem_openCube ρ (1 / 2) (by norm_num) fun e _ => by
      cases e <;> norm_num [level]
  have h2 : M.graph.figure = ManifoldFigure.ofChart (M.graph.chart hne)
      ({z ∈ M.graph.diagram.figure.1 | z.1 ∈ openCube}, M.graph.diagram.figure.2) :=
    iSup_pos (f := fun h' => ManifoldFigure.ofChart (M.graph.chart h')
      ({z ∈ M.graph.diagram.figure.1 | z.1 ∈ openCube}, M.graph.diagram.figure.2)) hne
  have h1 : ∃ z ∈ M.graph.figure.1, z.2.2.2 = M.graph.diagram.colouring.ribbon ρ := by
    rw [h2]
    exact ⟨_, ⟨_, ⟨⟨ρ, 1 / 2, by norm_num, 1, one_pos, 1, one_pos, 0, rfl⟩, hmem⟩, rfl⟩, rfl⟩
  obtain ⟨z, hz, hzc⟩ := h1
  have h3 : (ι z.1, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 z.2.2.1, z.2.2.2) ∈
      (M.graph.figure.image ι).1 := ⟨z, hz, rfl⟩
  rw [hfig] at h3
  obtain ⟨s, -, a, -, b, -, c, hs⟩ := h3
  rw [← hzc]
  exact congrArg (fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r =>
    w.2.2.2) hs

/-- The graph of a unit ball has no coupon. -/
theorem coupons_eq_zero_of_isUnitBall
    {M : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)} (h : M.IsUnitBall) :
    M.graph.diagram.graph.coupons = 0 := by
  have hne := nhd_nonempty_of_isUnitBall h
  obtain ⟨ι, -, -, hfig, -⟩ := h
  have h2 : M.graph.figure = ManifoldFigure.ofChart (M.graph.chart hne)
      ({z ∈ M.graph.diagram.figure.1 | z.1 ∈ openCube}, M.graph.diagram.figure.2) :=
    iSup_pos (f := fun h' => ManifoldFigure.ofChart (M.graph.chart h')
      ({z ∈ M.graph.diagram.figure.1 | z.1 ∈ openCube}, M.graph.diagram.figure.2)) hne
  have h3 : (M.graph.figure.image ι).2 = ∅ := by rw [hfig]
  have h4 : M.graph.figure.2 = ∅ := image_eq_empty.1 h3
  rw [h2] at h4
  have h5 : M.graph.diagram.figure.2 = ∅ := image_eq_empty.1 h4
  have h6 : IsEmpty (Fin M.graph.diagram.graph.coupons) := range_eq_empty_iff.1 h5
  exact Nat.eq_zero_of_not_pos fun hpos => h6.false ⟨0, hpos⟩

/-- The manifold of a unit ball is homeomorphic to the closed unit ball of space. -/
theorem nonempty_homeomorph_of_isUnitBall
    {M : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)} (h : M.IsUnitBall) :
    Nonempty (M.toBordismB.carrier ≃ₜ
      ↥{p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1}) := by
  obtain ⟨ι, ⟨hs, hinj, hrange, -⟩, -, -, -⟩ := h
  have e : M.toBordismB.carrier ≃ₜ ↥(range ι) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective ι hinj)
      (hs.continuous.subtype_mk _)
  exact ⟨e.trans (Homeomorph.setCongr hrange)⟩

/-- The class of a unit ball is forced on the meridians of its ribbon: on the boundary of a
meridian disc, which turns around the drawn ribbon by the right-hand rule, it takes the value
`1 - r` modulo `2`, minus the degree of `V_0`. -/
theorem evalLoop_meridian_of_isUnitBall
    {M : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)} (h : M.IsUnitBall)
    (ρ : Fin M.graph.diagram.graph.ribbons) :
    ∃ (hn : M.graph.nhd.Nonempty) (p u v : ℝ × ℝ × ℝ) (y : ↥(M.graph.support)ᶜ) (γ : Path y y),
      M.graph.diagram.IsMeridianDisc ρ p u v ∧
      (∀ t : unitInterval, (γ t : M.toBordismB.carrier) =
        M.graph.chart hn (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) ∧
      relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ M.cohomologyClass =
        ((1 - r : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  obtain ⟨hn, p, u, v, y, γ, hdisc, -, hγ, hdeg⟩ := M.compatible ρ
  refine ⟨hn, p, u, v, y, γ, hdisc, hγ, ?_⟩
  rw [colour_eq_of_isUnitBall h ρ, hasDegree_typicalModule_iff] at hdeg
  rw [neg_eq_iff_eq_neg] at hdeg
  rw [hdeg, ← QuotientAddGroup.mk_neg]
  congr 1
  ring

/-- A property: any two unit balls are diffeomorphic, so the ball, the position and framing of
the arc, the class and the weight are all fixed. -/
theorem isDiffeomorphic_of_isUnitBall
    {M M' : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)} (h : M.IsUnitBall)
    (h' : M'.IsUnitBall) : M.IsDiffeomorphic M' :=
  h.isDiffeomorphic h'

/-- A value: at an odd level `r ≥ 2` every unit ball is, up to diffeomorphism, one piece of a
closed decorated cobordism, the 3-sphere with the unknot coloured by `V_0`, on which `Z` takes
the value `η d(0)`, and this is not zero. -/
theorem exists_isValue_of_isUnitBall (hr : Odd r) (hr2 : 2 ≤ r)
    {M : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)} (h : M.IsUnitBall) :
    ∃ (M' : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0))
      (N : DecoratedCobordism (sphere r 0) (DecoratedSurface.empty r))
      (X : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)),
      M.IsDiffeomorphic M' ∧ M'.IsGluing N X ∧ X.IsValue (eta r * modifiedDim r 0) ∧
        eta r * modifiedDim r 0 ≠ 0 := by
  obtain ⟨B, hB⟩ := UnitBall.exists_isGluing_coCobordism hr
  exact ⟨_, _, _, h.isDiffeomorphic (isUnitBall_cobordism B), hB,
    UnitBall.isValue_circleCobordism hr hr2, mul_ne_zero (UnitBall.eta_ne_zero_of_two_le hr2)
      (ModifiedDim.ne_zero (by omega) (Or.inr ⟨0, by simp⟩))⟩

/-- A decorated cobordism diffeomorphic to a unit ball is a unit ball: the notion does not
depend on the representative of a diffeomorphism class. -/
theorem isUnitBall_of_isDiffeomorphic
    {M M' : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)} (h : M.IsUnitBall)
    (hd : M.IsDiffeomorphic M') : M'.IsUnitBall := by
  obtain ⟨ψ, hψ, hsame, -, hw⟩ := hd.symm
  obtain ⟨ι, ⟨hι, hinj, hrange, hor⟩, ⟨ε, hε, hcol⟩, hfig, hw0⟩ := h
  obtain ⟨hψo, -, ⟨ε₂, hε₂, hout⟩⟩ := hψ
  have hψd : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ x := fun x =>
    (ψ.contMDiff.mdifferentiable (by simp)) x
  have hιd : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι x := fun x =>
    (hι.mdifferentiable (by simp)) x
  refine ⟨ι ∘ ψ, ⟨hι.comp ψ.contMDiff, hinj.comp ψ.injective, ?_, ?_⟩,
    ⟨min ε ε₂, lt_min hε hε₂, fun u hu x => ?_⟩, ?_, ?_⟩
  · have hs : range (ψ : M'.toBordismB.carrier → M.toBordismB.carrier) = univ :=
      range_eq_univ.2 ψ.surjective
    rw [range_comp, hs, image_univ, hrange]
  · intro x
    exact (hor (ψ x)).comp (hψo x) (hιd _) (hψd x)
  · show ι (ψ (M'.toBordismB.outCollar (u, x))) = _
    rw [hout (u, x) (lt_of_lt_of_le hu (min_le_right _ _))]
    exact hcol u (lt_of_lt_of_le hu (min_le_left _ _)) x
  · have h1 : (M'.graph.figure.map ψ).1 = M.graph.figure.1 := hsame.1
    have h2 : M.graph.figure.2 = ∅ := by
      have h0 : (M.graph.figure.image ι).2 = ∅ := by rw [hfig]
      exact image_eq_empty.1 h0
    have h3 : M'.graph.figure.2 = ∅ := by
      by_contra hne
      obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.2 hne
      obtain ⟨w', hw', -⟩ := hsame.2.1 _ (Set.mem_image_of_mem _ hw)
      rw [h2] at hw'
      exact hw'
    rw [← hfig]
    refine Prod.ext ?_ ?_
    · change (fun z => _) '' M'.graph.figure.1 = (fun z => _) '' M.graph.figure.1
      rw [← h1]
      change _ = (fun z => _) '' ((fun z => _) '' M'.graph.figure.1)
      rw [Set.image_image]
      refine Set.image_congr fun z hz => ?_
      rw [mfderiv_comp z.1 (hιd _) (hψd _)]
      rfl
    · change (fun w => _) '' M'.graph.figure.2 = (fun w => _) '' M.graph.figure.2
      rw [h2, h3, image_empty, image_empty]
  · rw [hw, hw0]

/-! ### The pants -/

/-- For `k = l = 0` the figure of the pants has the three ribbons coloured by `V_0` on the first
axis and the square coloured by the identity of the unit object, and nothing else. -/
theorem pantsFigure_zero :
    pantsFigure (r := r) 0 0 0 rfl =
      (planarRibbon (Ioo 0 1) (fun s => (-3 - s, 0, 0)) (typicalModule r 0) ∪
          planarRibbon (Ioo 0 1) (fun s => (1 - 2 * s, 0, 0)) (typicalModule r 0) ∪
          planarRibbon (Ioo 0 1) (fun s => (4 - s, 0, 0)) (typicalModule r 0),
        {(unitSquare.domRestrict fun q => (-1 + 2 * q.1, 0, 2 + q.2),
          Arrow.mk (𝟙 (𝟙_ (WeightModuleB r))))}) := by
  have h0 : ∀ (V : WeightModuleB r) (J : Set ℝ) (γ : ℝ → ℝ × ℝ × ℝ),
      {z | (0 : ℤ) ≠ 0 ∧ z ∈ planarRibbon J γ V} = ∅ :=
    fun V J γ => eq_empty_of_forall_notMem fun z hz => hz.1 rfl
  rw [pantsFigure, h0, h0, h0, union_empty, union_empty, union_empty, pantsCoupon_zero_zero]

/-- Real example: the region of space between the three spheres, over a model of it, with the
three ribbons coloured by `V_0` on the first axis, the square coloured by the identity of the
unit object, the class of the longitude and the weight `0`, is a pants from `Ŝ_0 ⊔ Ŝ_0` to
`Ŝ_0`. -/
theorem isPants_cobordism (B : Pants.Model) :
    (B.cobordism r 0).IsPants 0 0 0 rfl :=
  ⟨B.ι, B.isSpaceModel,
    ⟨1 / 32, by norm_num, fun u hu x =>
      ⟨(B.ι_collar u hu x).1, (B.ι_collar u hu x).2.1, (B.ι_collar u hu x).2.2.trans (by
        rw [spherePoint, zero_add])⟩⟩,
    B.image_figure_graph.trans pantsFigure_zero.symm, B.evalPath_cohomologyClass, rfl⟩

/-- Real example: there is a pants from `Ŝ_0 ⊔ Ŝ_0` to `Ŝ_0`. -/
theorem exists_isPants :
    ∃ M : DecoratedCobordism ((sphere r 0).sum (sphere r 0)) (sphere r 0),
      M.IsPants 0 0 0 rfl := by
  obtain ⟨B⟩ := Pants.nonempty_model
  exact ⟨B.cobordism r 0, isPants_cobordism B⟩

/-- The weight of a pants is `0`. -/
theorem weight_eq_zero_of_isPants {k l j : ℤ} {h : j = k + l}
    {M : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)}
    (hM : M.IsPants k l j h) : M.weight = 0 := by
  obtain ⟨ι, -, -, -, -, hw⟩ := hM
  exact hw

/-- Non-example: the same region with a weight `n` is a pants only for `n = 0`. -/
theorem isPants_cobordism_iff (B : Pants.Model) (n : ℤ) :
    (B.cobordism r n).IsPants 0 0 0 rfl ↔ n = 0 := by
  constructor
  · intro h
    exact weight_eq_zero_of_isPants h
  · rintro rfl
    exact isPants_cobordism B

/-- The manifold of a pants is homeomorphic to the region of space between the three spheres:
the ball of radius `4` without the two open balls of radius `1`. -/
theorem nonempty_homeomorph_of_isPants {k l j : ℤ} {h : j = k + l}
    {M : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)}
    (hM : M.IsPants k l j h) : Nonempty (M.toBordismB.carrier ≃ₜ ↥pantsRegion) := by
  obtain ⟨ι, ⟨hs, hinj, hrange, -⟩, -, -, -, -⟩ := hM
  have e : M.toBordismB.carrier ≃ₜ ↥(range ι) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective ι hinj)
      (hs.continuous.subtype_mk _)
  exact ⟨e.trans (Homeomorph.setCongr hrange)⟩

/-- The graph of a pants is not empty: its embedding is defined. -/
theorem nhd_nonempty_of_isPants {k l j : ℤ} {h : j = k + l}
    {M : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)}
    (hM : M.IsPants k l j h) : M.graph.nhd.Nonempty := by
  obtain ⟨ι, -, -, hfig, -, -⟩ := hM
  by_contra hne
  have h1 : M.graph.figure = ⊥ := iSup_neg hne
  have h2 : (M.graph.figure.image ι).1 = ∅ := by
    rw [h1]
    exact image_empty _
  rw [hfig] at h2
  exact (planarRibbon_nonempty (r := r)).ne_empty
    (subset_eq_empty (fun z hz => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz))))) h2)

/-- The graph of a pants has one coupon at least, and every coupon of it is coloured by the
morphism `CGP.pantsCoupon`. -/
theorem coupon_of_isPants {k l j : ℤ} {h : j = k + l}
    {M : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)}
    (hM : M.IsPants k l j h) :
    0 < M.graph.diagram.graph.coupons ∧ ∀ c : Fin M.graph.diagram.graph.coupons,
      Arrow.mk (M.graph.diagram.colouring.coupon c) = pantsCoupon k l j h := by
  have hne := nhd_nonempty_of_isPants hM
  obtain ⟨ι, -, -, hfig, -, -⟩ := hM
  have h2 : M.graph.figure = ManifoldFigure.ofChart (M.graph.chart hne)
      ({z ∈ M.graph.diagram.figure.1 | z.1 ∈ openCube}, M.graph.diagram.figure.2) :=
    iSup_pos (f := fun h' => ManifoldFigure.ofChart (M.graph.chart h')
      ({z ∈ M.graph.diagram.figure.1 | z.1 ∈ openCube}, M.graph.diagram.figure.2)) hne
  have h3 : (M.graph.figure.image ι).2 =
      {(unitSquare.domRestrict fun q => (-1 + 2 * q.1, 0, 2 + q.2), pantsCoupon k l j h)} := by
    rw [hfig]
    rfl
  constructor
  · by_contra h0
    have h4 : M.graph.diagram.figure.2 = ∅ :=
      range_eq_empty_iff.2 ⟨fun c => h0 (lt_of_le_of_lt (Nat.zero_le _) c.2)⟩
    have h5 : (M.graph.figure.image ι).2 = ∅ := by
      rw [h2]
      change (fun w => _) '' ((fun w => _) '' M.graph.diagram.figure.2) = ∅
      rw [h4, image_empty, image_empty]
    rw [h3] at h5
    exact singleton_ne_empty _ h5
  · intro c
    have h4 : (ι ∘ (M.graph.chart hne ∘ unitSquare.domRestrict (M.graph.diagram.plaque c)),
        Arrow.mk (M.graph.diagram.colouring.coupon c)) ∈ (M.graph.figure.image ι).2 := by
      rw [h2]
      exact ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩
    rw [h3] at h4
    exact congrArg Prod.snd (mem_singleton_iff.1 h4)

/-- The coupons of the pants from `Ŝ_1 ⊔ Ŝ_2` to `Ŝ_3` send the tensor of two vectors `v`
and `w` to `w 0 • v`: they are coloured by the identity of `σ^3`, with no sign. -/
theorem isPants_one_two_coupon_apply :
    (∀ M : DecoratedCobordism ((sphere r 1).sum (sphere r 2)) (sphere r 3), M.IsPants 1 2 3 rfl →
        ∀ c : Fin M.graph.diagram.graph.coupons,
          Arrow.mk (M.graph.diagram.colouring.coupon c) = pantsCoupon 1 2 3 rfl) ∧
      ∃ f : sigmaModule r 1 ⊗ sigmaModule r 2 ⟶ sigmaModule r 3,
        pantsCoupon 1 2 3 rfl = Arrow.mk f ∧
          ∀ v w : Fin 1 → ℂ, f.hom.1 (v ⊗ₜ[ℂ] w) = w 0 • v :=
  ⟨fun _ hM => (coupon_of_isPants hM).2,
    (exists_pantsCoupon_apply rfl one_ne_zero two_ne_zero).1 (by norm_num)⟩

/-- Every ribbon of the graph of a pants is coloured by `V_0`, or by one of `σ^k`, `σ^l` and
`σ^j` with a non-zero exponent. -/
theorem colour_of_isPants {k l j : ℤ} {h : j = k + l}
    {M : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)}
    (hM : M.IsPants k l j h) (ρ : Fin M.graph.diagram.graph.ribbons) :
    M.graph.diagram.colouring.ribbon ρ = typicalModule r 0 ∨
      (k ≠ 0 ∧ M.graph.diagram.colouring.ribbon ρ = sigmaModule r k) ∨
      (l ≠ 0 ∧ M.graph.diagram.colouring.ribbon ρ = sigmaModule r l) ∨
      (j ≠ 0 ∧ M.graph.diagram.colouring.ribbon ρ = sigmaModule r j) := by
  have hne := nhd_nonempty_of_isPants hM
  obtain ⟨ι, -, -, hfig, -, -⟩ := hM
  have hmem : M.graph.diagram.strand ρ (1 / 2) ∈ openCube :=
    M.graph.diagram.strand_mem_openCube ρ (1 / 2) (by norm_num) fun e _ => by
      cases e <;> norm_num [level]
  have h2 : M.graph.figure = ManifoldFigure.ofChart (M.graph.chart hne)
      ({z ∈ M.graph.diagram.figure.1 | z.1 ∈ openCube}, M.graph.diagram.figure.2) :=
    iSup_pos (f := fun h' => ManifoldFigure.ofChart (M.graph.chart h')
      ({z ∈ M.graph.diagram.figure.1 | z.1 ∈ openCube}, M.graph.diagram.figure.2)) hne
  have h1 : ∃ z ∈ M.graph.figure.1, z.2.2.2 = M.graph.diagram.colouring.ribbon ρ := by
    rw [h2]
    exact ⟨_, ⟨_, ⟨⟨ρ, 1 / 2, by norm_num, 1, one_pos, 1, one_pos, 0, rfl⟩, hmem⟩, rfl⟩, rfl⟩
  obtain ⟨z, hz, hzc⟩ := h1
  have h3 : (ι z.1, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 z.2.2.1, z.2.2.2) ∈
      (M.graph.figure.image ι).1 := ⟨z, hz, rfl⟩
  rw [hfig] at h3
  have key : ∀ {J : Set ℝ} {γ : ℝ → ℝ × ℝ × ℝ} {V : WeightModuleB r}
      {w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r},
      w ∈ planarRibbon J γ V → w.2.2.2 = V := by
    rintro J γ V w ⟨s, -, a, -, b, -, c, rfl⟩
    rfl
  rw [← hzc]
  rcases h3 with ((((h3 | h3) | h3) | ⟨hk, h3⟩) | ⟨hl, h3⟩) | ⟨hj, h3⟩
  · exact Or.inl (key h3)
  · exact Or.inl (key h3)
  · exact Or.inl (key h3)
  · exact Or.inr (Or.inl ⟨hk, key h3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hl, key h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hj, key h3⟩))

/-- Non-example: the same region with its two incoming spheres exchanged is not a pants, since
the boundary of a pants is parametrised with the first incoming sphere around `(-2, 0, 0)` and
the second around `(2, 0, 0)`: the ribbon between the two incoming spheres would start on the
segment from `(-3, 0, 0)` to `(-4, 0, 0)` and end on the segment from `(3, 0, 0)` to
`(4, 0, 0)`. -/
theorem not_isPants_swapCobordism (B : Pants.Model) (n : ℤ) :
    ¬ (B.swapCobordism r n).IsPants 0 0 0 rfl := by
  rintro ⟨ι', ⟨hs, -, -, -⟩, ⟨ε, hε, hcol⟩, hfig, -, -⟩
  refine B.not_radial_swap ι' hs.continuous hε (fun u hu => ?_) (fun u hu => ?_) fun s hs' => ?_
  · refine ((hcol u hu leftPole).1).trans ?_
    simp only [spherePoint, leftPole, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> simp
    ring
  · refine ((hcol u hu rightPole).2.1).trans ?_
    simp only [spherePoint, rightPole, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> simp
    ring
  · obtain ⟨z, hz, hz1⟩ := B.exists_mem_figure_swapCobordism (r := r) n hs'
    have h3 : (ι' z.1, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι' z.1 z.2.1,
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι' z.1 z.2.2.1, z.2.2.2) ∈
        ((B.swapCobordism r n).graph.figure.image ι').1 := ⟨z, hz, rfl⟩
    rw [hfig, pantsFigure_zero] at h3
    rw [← hz1]
    rcases h3 with (⟨t, ht, a, -, b, -, c, h⟩ | ⟨t, ht, a, -, b, -, c, h⟩) |
      ⟨t, ht, a, -, b, -, c, h⟩
    · have h1 : ι' z.1 = (-3 - t, 0, 0) := congrArg Prod.fst h
      rw [h1]
      exact Or.inl (Or.inl ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    · have h1 : ι' z.1 = (1 - 2 * t, 0, 0) := congrArg Prod.fst h
      rw [h1]
      exact Or.inl (Or.inr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    · have h1 : ι' z.1 = (4 - t, 0, 0) := congrArg Prod.fst h
      rw [h1]
      exact Or.inr ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Real example with all six ribbons: for non-zero `k`, `l` and `j = k + l` the region between
the three spheres, over a model of it, with the three ribbons coloured by `V_0`, the three
ribbons coloured by `σ^k`, `σ^l`, `σ^j` which meet the coupon, the class of the longitude and
the weight `0`, is a pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_j`. -/
theorem isPants_sigmaCobordism (B : Pants.Model) {k l j : ℤ} (h : j = k + l) (hk : k ≠ 0)
    (hl : l ≠ 0) (hj : j ≠ 0) :
    (B.sigmaCobordism r k l j h hk hl hj 0).IsPants k l j h :=
  B.isPants_sigmaCobordism

/-- Real example: there is a pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_j` for all non-zero `k`, `l` and
`j = k + l`, for instance from `Ŝ_1 ⊔ Ŝ_2` to `Ŝ_3`. -/
theorem exists_isPants_nonzero {k l j : ℤ} (h : j = k + l) (hk : k ≠ 0) (hl : l ≠ 0)
    (hj : j ≠ 0) :
    (∃ M : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j), M.IsPants k l j h) ∧
      ∃ M : DecoratedCobordism ((sphere r 1).sum (sphere r 2)) (sphere r 3),
        M.IsPants 1 2 3 rfl := by
  obtain ⟨B⟩ := Pants.nonempty_model
  exact ⟨⟨_, isPants_sigmaCobordism B h hk hl hj⟩,
    ⟨_, isPants_sigmaCobordism B (k := 1) (l := 2) (j := 3) rfl one_ne_zero two_ne_zero
      (by norm_num)⟩⟩

/-- Real example: there is a pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_{k+l}` for all integers `k` and `l`. -/
theorem exists_isPants_all (k l : ℤ) :
    ∃ M : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r (k + l)),
      M.IsPants k l (k + l) rfl :=
  Pants.exists_isPants r k l (k + l) rfl

/-- Real example: for `k ≠ 0` there is a pants from `Ŝ_k ⊔ Ŝ_{-k}` to `Ŝ_0`; its coupon goes
from `σ^k ⊗ σ^{-k}` to the unit object and is an isomorphism. -/
theorem exists_isPants_opposite {k : ℤ} (hk : k ≠ 0) :
    ∃ M : DecoratedCobordism ((sphere r k).sum (sphere r (-k))) (sphere r 0),
      M.IsPants k (-k) 0 (add_neg_cancel k).symm ∧
        (pantsCoupon (r := r) k (-k) 0 (add_neg_cancel k).symm).left =
            sigmaModule r k ⊗ sigmaModule r (-k) ∧
        (pantsCoupon (r := r) k (-k) 0 (add_neg_cancel k).symm).right = 𝟙_ (WeightModuleB r) :=
  (Pants.exists_isPants r k (-k) 0 (add_neg_cancel k).symm).imp fun _ hM =>
    ⟨hM, pantsCoupon_left_right_zero (add_neg_cancel k).symm hk (neg_ne_zero.2 hk)⟩

/-- Non-example: the same with a weight other than `0`. -/
theorem not_isPants_sigmaCobordism (B : Pants.Model) {k l j : ℤ} (h : j = k + l) (hk : k ≠ 0)
    (hl : l ≠ 0) (hj : j ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    ¬ (B.sigmaCobordism r k l j h hk hl hj n).IsPants k l j h :=
  fun hM => hn (weight_eq_zero_of_isPants hM)

/-- The class of a unit ball is the only one for which the colour of its ribbon is compatible, as
the source says. -/
theorem cohomologyClass_unique_of_isUnitBall
    {M : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0)} (hM : M.IsUnitBall)
    (c : relativeCohomology ℤ ↥(M.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      M.graph.basePoints 1)
    (hc : ∀ ρ : Fin M.graph.diagram.graph.ribbons,
      ∃ (h : M.graph.nhd.Nonempty) (p u v : ℝ × ℝ × ℝ) (y : ↥(M.graph.support)ᶜ) (γ : Path y y),
        M.graph.diagram.IsMeridianDisc ρ p u v ∧
        (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ M.graph.nhd) ∧
        (∀ t : unitInterval, (γ t : M.toBordismB.carrier) =
          M.graph.chart h (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) ∧
        WeightModuleB.hasDegree r
          (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ c)
          (M.graph.diagram.colouring.ribbon ρ)) :
    c = M.cohomologyClass :=
  DecoratedCobordism.IsUnitBall.cohomologyClass_eq hM c hc

/-- The class of a pants is unique: relative to the identification of its manifold with the
region of space, it is the only class for which the colours of the ribbons are compatible and
which vanishes on the paths of negative height between base points. -/
theorem cohomologyClass_unique_of_isPants {k l j : ℤ} {h : j = k + l}
    {M : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)}
    (hM : M.IsPants k l j h) :
    ∃ ι : M.toBordismB.carrier → ℝ × ℝ × ℝ, IsSpaceModel M.toBordismB ι pantsRegion ∧
      M.graph.figure.image ι = pantsFigure k l j h ∧
      ∀ c : relativeCohomology ℤ ↥(M.graph.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        M.graph.basePoints 1,
        (∀ (y₀ y₁ : ↥(M.graph.support)ᶜ) (h₀ : y₀ ∈ M.graph.basePoints)
          (h₁ : y₁ ∈ M.graph.basePoints) (γ : Path y₀ y₁),
          (∀ t, (ι (γ t : M.toBordismB.carrier)).2.2 < 0) →
            relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ c = 0) →
        (∀ ρ : Fin M.graph.diagram.graph.ribbons,
          ∃ (hn : M.graph.nhd.Nonempty) (p u v : ℝ × ℝ × ℝ) (y : ↥(M.graph.support)ᶜ)
            (γ : Path y y),
            M.graph.diagram.IsMeridianDisc ρ p u v ∧
            (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ M.graph.nhd) ∧
            (∀ t : unitInterval, (γ t : M.toBordismB.carrier) = M.graph.chart hn
              (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) ∧
            WeightModuleB.hasDegree r
              (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ γ c)
              (M.graph.diagram.colouring.ribbon ρ)) →
        c = M.cohomologyClass := by
  obtain ⟨ι, hι, ⟨ε, hε, hcol⟩, hfig, hsouth, -⟩ := hM
  exact ⟨ι, hι, hfig, fun c hc hcomp =>
    DecoratedCobordism.cohomologyClass_eq_of_pants hι hε hcol hfig hsouth c hc hcomp⟩

/-- Non-example: the same region and graph with the class shifted by `1/2` at the base point of
the left inner sphere, for which the colours are still compatible, is not a pants, whatever map
to space is used: its value on a path below the first axis between the two inner base points is
not `0`. -/
theorem not_isPants_shiftedCobordism (B : Pants.Model) :
    ¬ (B.shiftedCobordism r ((1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))).IsPants
      0 0 0 rfl := by
  rintro ⟨ι, hι, ⟨ε, hε, hcol⟩, hfig, hsouth, -⟩
  have hoff : ∀ x : ((ClosedOrientedManifold.sphere 2).sum
      (ClosedOrientedManifold.sphere 2)).carrier, x = Sum.inl bottomPole ∨ x = Sum.inr bottomPole →
      B.W.inEnd x ∉ (B.graph r).support := by
    intro x hx
    refine B.inEnd_notMem_support ?_
    rcases hx with rfl | rfl
    · exact fun hm => (sphere r 0).base_notMem (0 : Fin 1)
        (((sphere r 0).inl_mem_pt_sumMarks (sphere r 0) _).1 hm)
    · exact fun hm => (sphere r 0).base_notMem (0 : Fin 1)
        (((sphere r 0).inr_mem_pt_sumMarks (sphere r 0) _).1 hm)
  let y₀ : ↥((B.graph r).support)ᶜ := ⟨_, hoff _ (Or.inl rfl)⟩
  let y₁ : ↥((B.graph r).support)ᶜ := ⟨_, hoff _ (Or.inr rfl)⟩
  have h₀ : y₀ ∈ (B.graph r).basePoints :=
    Or.inl ⟨Sum.inl bottomPole, ((sphere r 0).inl_mem_range_sumBase (sphere r 0) _).2
      ⟨(0 : Fin 1), rfl⟩, rfl⟩
  have h₁ : y₁ ∈ (B.graph r).basePoints :=
    Or.inl ⟨Sum.inr bottomPole, ((sphere r 0).inr_mem_range_sumBase (sphere r 0) _).2
      ⟨(0 : Fin 1), rfl⟩, rfl⟩
  obtain ⟨γ, hγ⟩ := DecoratedCobordism.exists_path_below_of_pants hι hε hcol hfig h₀ h₁
  obtain ⟨n, hn⟩ := B.evalPath_shiftedCobordism ((1 / 2 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    h₀ h₁ rfl rfl γ
  have h0 := hn.symm.trans (hsouth y₀ y₁ h₀ h₁ γ hγ)
  have hdeg : (sphereRightMark r).degree =
      (((r : ℂ) - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
    rw [← zero_add ((r : ℂ) - 1), ← add_sub_assoc]
    rfl
  rw [hdeg, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sub,
    QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h0
  obtain ⟨m, hm⟩ := h0
  rw [zsmul_eq_mul, zsmul_eq_mul] at hm
  have e : (((4 * m - 2 * (n * ((r : ℤ) - 1))) : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
    push_cast
    linear_combination 2 * hm
  have e' := Int.cast_injective e
  obtain ⟨q, hq⟩ : ∃ q, q = n * ((r : ℤ) - 1) := ⟨_, rfl⟩
  rw [← hq] at e'
  omega

/-- A property: any two pants of the same degrees are diffeomorphic. -/
theorem isDiffeomorphic_of_isPants {k l j : ℤ} {h : j = k + l}
    {M M' : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)}
    (hM : M.IsPants k l j h) (hM' : M'.IsPants k l j h) : M.IsDiffeomorphic M' :=
  hM.isDiffeomorphic hM'

/-- A value: at an odd level `r ≥ 2` there are two copies of a unit ball and a pants of
`k = l = 0` whose composite closes up to a decorated cobordism on which `Z` has a value which is
not zero. -/
theorem exists_isValue_pants (hr : Odd r) (hr2 : 2 ≤ r) :
    ∃ (B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0))
      (P : DecoratedCobordism ((sphere r 0).sum (sphere r 0)) (sphere r 0))
      (U : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
        ((sphere r 0).sum (sphere r 0)))
      (X : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
        (sphere r 0))
      (N : DecoratedCobordism (sphere r 0) (DecoratedSurface.empty r))
      (Z : DecoratedCobordism ((DecoratedSurface.empty r).sum (DecoratedSurface.empty r))
        (DecoratedSurface.empty r)) (v : ℂ),
      B.IsUnitBall ∧ P.IsPants 0 0 0 (add_zero 0).symm ∧ B.IsDisjointUnion B U ∧
        U.IsGluing P X ∧ X.IsGluing N Z ∧ Z.IsValue v ∧ v ≠ 0 := by
  obtain ⟨B, P, U, X, N, Z, v, hU, hX, hZ, hv, hv0⟩ :=
    UnitValue.exists_isGluing_isValue_pants hr hr2
  exact ⟨_, _, U, X, N, Z, v, isUnitBall_cobordism B, isPants_cobordism P, hU, hX, hZ, hv, hv0⟩

end CGP.PantsSanity
