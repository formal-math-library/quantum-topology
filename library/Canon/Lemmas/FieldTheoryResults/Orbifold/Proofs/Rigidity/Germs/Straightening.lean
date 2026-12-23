/-
The column of a straightening of the legs of a coupon.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.LegFunctions
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.Prism

/-!
# The column of a straightening

A straightening at a coupon has the feet and the functions of its legs, the targets, and the
sizes of the column, of the plateaus and of the windows.  When these fit, the column shows the
coupon and its legs along one profile, and on the other profile every leg is the straightened
one.

## Main definitions

* `FieldTheoryResults.Orbifold.Germs.Straightening`: the data.
* `FieldTheoryResults.Orbifold.Germs.Straightening.IsGood`: the conditions on them.
* `FieldTheoryResults.Orbifold.Germs.Straightening.inPrism`, `Straightening.oldProfile`,
  `Straightening.newProfile`: the column and the two profiles.

## Main results

* `FieldTheoryResults.Orbifold.Germs.Straightening.IsGood.isShown`: the column shows the legs.
* `FieldTheoryResults.Orbifold.Germs.Straightening.IsGood.newStrand_eq`: the new leg is the straightened
  one.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter DGGPR DGGPR.Spanning
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold.Germs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The map `T` reads the open neighbourhood `O` of the unit square in the plane as a
neighbourhood of the coupon `c` in the open cube. -/
structure IsPrismChart (D : Diagram A B) (c : Fin D.graph.coupons) (T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (O : Set (ℝ × ℝ × ℝ)) : Prop where
  smooth : ContDiff ℝ ∞ T
  isOpen : IsOpen O
  square_mem : ∀ q ∈ unitSquare, (q.1, q.2, (0 : ℝ)) ∈ O
  injOn : InjOn T O
  det_pos : ∀ x ∈ O,
    0 < det3 (fderiv ℝ T x (1, 0, 0)) (fderiv ℝ T x (0, 1, 0)) (fderiv ℝ T x (0, 0, 1))
  mem_openCube : ∀ x ∈ O, T x ∈ openCube
  plaque : ∀ q ∈ unitSquare, D.plaque c q = T (q.1, q.2, 0)

/-- The data of a straightening: at every place the foot, the distance along the leg, the leg and
its slope as functions of the distance, the target and the end of the window; the radius of the
plateaus, the width `ε` of the column, the distance `e` up to which the target is reached, the
range `l` of the data, the squeeze with an inverse, and the range `η₁` of the legs. -/
structure Straightening (Γ : RibbonGraphB) (c : Fin Γ.coupons) where
  foot : Place Γ c → ℝ
  dist : Place Γ c → ℝ → ℝ
  ordinate : Place Γ c → ℝ → ℝ
  height : Place Γ c → ℝ → ℝ
  slope : Place Γ c → ℝ → ℝ
  target : Place Γ c → ℝ → ℝ
  window : Place Γ c → ℝ
  radius : ℝ
  width : ℝ
  near : ℝ
  range : ℝ
  squeeze : ℝ → ℝ
  unsqueeze : ℝ → ℝ
  reach : ℝ

namespace Straightening

section Definitions

variable {Γ : RibbonGraphB} {c : Fin Γ.coupons} (s : Straightening Γ c)

/-- The shear of a straightening. -/
def shearMap : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  shear s.near s.radius (fun p : Place Γ c => p.1) s.foot
    (fun p t => smoothStep (-s.range) 0 t *
      ordinateShift s.near (s.foot p) (s.ordinate p) (s.height p) (s.slope p) t)
    (fun p t => smoothStep (-s.range) 0 t * s.slope p t)
    (fun p t => smoothStep (-s.range) 0 t * s.height p t)

/-- The column of a straightening, in the prism. -/
def inPrism : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  s.shearMap ∘ squeezeMap s.squeeze s.width

/-- The place in the column of a foot. -/
def place (p : Place Γ c) : ℝ :=
  placeOf (s.foot p)

/-- The distance from the base of the height `z` of the column. -/
def distAt (p : Place Γ c) (z : ℝ) : ℝ :=
  toEnd p.1 (s.squeeze z)

/-- The profile along which the column shows the legs. -/
def oldProfile (p : Place Γ c) (z : ℝ) : ℝ × ℝ × ℝ :=
  (hold s.near (s.distAt p z) * s.height p (s.distAt p z) / (2 * s.width),
    hold s.near (s.distAt p z) * (s.ordinate p (s.distAt p z) - s.foot p) / 2,
    s.width * (hold s.near (s.distAt p z) * s.slope p (s.distAt p z)))

/-- The profile of the straightened legs. -/
def newProfile (p : Place Γ c) (z : ℝ) : ℝ × ℝ × ℝ :=
  (0, hold s.near (s.distAt p z) * (s.target p (s.distAt p z) - s.foot p) / 2, 0)

/-- The height in the column of a parameter of a leg. -/
def param (p : Place Γ c) (u : ℝ) : ℝ :=
  s.unsqueeze (fromEnd p.1 (s.dist p u))

/-- The leg as a point of the prism. -/
def legPoint (p : Place Γ c) (u : ℝ) : ℝ × ℝ × ℝ :=
  (s.ordinate p (s.dist p u), fromEnd p.1 (s.dist p u), s.height p (s.dist p u))

/-- The straightened leg as a point of the prism. -/
def newPoint (p : Place Γ c) (u : ℝ) : ℝ × ℝ × ℝ :=
  straightLeg s.near p.1 (s.foot p) (s.target p) (s.ordinate p) (s.height p) (s.slope p)
    (s.dist p u)

end Definitions

variable {D : Diagram A B} {c : Fin D.graph.coupons}

/-- The data fit the diagram read by `T` on `O`. -/
structure IsGood (s : Straightening D.graph c) (T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (O : Set (ℝ × ℝ × ℝ)) : Prop where
  chart : IsPrismChart D c T O
  smooth : ∀ p, ContDiff ℝ ∞ (s.dist p) ∧ ContDiff ℝ ∞ (s.ordinate p) ∧
    ContDiff ℝ ∞ (s.height p) ∧ ContDiff ℝ ∞ (s.slope p) ∧ ContDiff ℝ ∞ (s.target p)
  start : ∀ p, s.dist p 0 = 0 ∧ s.ordinate p 0 = s.foot p ∧ s.target p 0 = s.foot p ∧
    s.height p 0 = 0 ∧ deriv (s.height p) 0 = 0
  radius_pos : 0 < s.radius
  foot_mem : ∀ p, s.radius ≤ s.foot p ∧ s.radius ≤ 1 - s.foot p
  foot_gap : ∀ top (j j' : Fin (D.graph.legs c top).length), j < j' →
    s.foot ⟨top, j⟩ + 3 * s.radius ≤ s.foot ⟨top, j'⟩
  width_mem : s.width ∈ Ioo (0 : ℝ) 1
  range_pos : 0 < s.range
  squeeze_smooth : ContDiff ℝ ∞ s.squeeze
  squeeze_deriv : ∀ x, 0 < deriv s.squeeze x
  squeeze_square : ∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), s.squeeze x = 2 * x - 1 / 2
  squeeze_ends : s.squeeze (-1) = -(s.width / 2) ∧ s.squeeze 2 = 1 + s.width / 2
  unsqueeze_smooth : ContDiff ℝ ∞ s.unsqueeze
  unsqueeze_deriv : ∀ x, 0 < deriv s.unsqueeze x
  unsqueeze_eq : ∀ x ∈ Icc (-1 : ℝ) 2, s.unsqueeze (s.squeeze x) = x
  near_pos : 0 < s.near
  near_small : 2 * s.near ≤ s.squeeze (9 / 10) - 1 ∧ 2 * s.near ≤ -s.squeeze (1 / 10)
  near_bound : ∀ p t, |t| ≤ 2 * s.near → |s.height p t| < s.width ∧
    |s.ordinate p t - s.foot p| < s.radius / 2 ∧ |s.target p t - s.foot p| < s.radius / 2
  reach_mem : s.reach ∈ Ioo (0 : ℝ) (1 / 2)
  window_mem : ∀ p, s.window p ∈ Ioc (0 : ℝ) s.reach
  window_eq : ∀ p, s.dist p (s.window p) = s.width / 2
  dist_deriv : ∀ p, ∀ u ∈ Icc 0 s.reach, 0 < deriv (s.dist p) u
  legPoint_mem : ∀ p, ∀ u ∈ Icc 0 s.reach, s.legPoint p u ∈ O
  curve_eq : ∀ p, ∀ u ∈ Icc 0 s.reach,
    D.strand (legAt p).1 (before (legAt p).2 u) = T (s.legPoint p u)
  framing_eq : ∀ p, ∀ u ∈ Icc 0 s.reach, ∃ β > (0 : ℝ), ∃ κ : ℝ,
    D.framing (legAt p).1 (before (legAt p).2 u) =
      β • fderiv ℝ T (s.legPoint p u) (s.slope p (s.dist p u), 0, 1) +
        κ • deriv (D.strand (legAt p).1) (before (legAt p).2 u)
  clean : ∀ x ∈ column, s.inPrism x ∈ O ∧
    (∀ c', c' ≠ c → ∀ q ∈ unitSquare, D.plaque c' q ≠ T (s.inPrism x)) ∧
    ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, D.strand r t = T (s.inPrism x) →
      ∃ p : Place D.graph c, (legAt p).1 = r ∧ -toEnd (legAt p).2 t < s.reach
  small : ∃ μ M, IsSmallShear s.radius
    (fun p t => smoothStep (-s.range) 0 t *
      ordinateShift s.near (s.foot p) (s.ordinate p) (s.height p) (s.slope p) t)
    (fun p t => smoothStep (-s.range) 0 t * s.slope p t)
    (fun p t => smoothStep (-s.range) 0 t * s.height p t) s.width (2 * s.width) μ M

namespace IsGood

variable {s : Straightening D.graph c} {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {O : Set (ℝ × ℝ × ℝ)}

/-- The coefficients of the shear are smooth. -/
theorem contDiff_shearMap (h : IsGood s T O) : ContDiff ℝ ∞ s.shearMap :=
  contDiff_shear
    (fun p => (contDiff_smoothStep _ _).mul (contDiff_ordinateShift (h.smooth p).2.1
      (h.smooth p).2.2.1 (h.smooth p).2.2.2.1))
    (fun p => (contDiff_smoothStep _ _).mul (h.smooth p).2.2.2.1)
    (fun p => (contDiff_smoothStep _ _).mul (h.smooth p).2.2.1)

/-- The column in the prism is smooth. -/
theorem contDiff_inPrism (h : IsGood s T O) : ContDiff ℝ ∞ s.inPrism :=
  h.contDiff_shearMap.comp (contDiff_squeezeMap h.squeeze_smooth _)

/-- The squeeze increases. -/
theorem strictMono_squeeze (h : IsGood s T O) : StrictMono s.squeeze :=
  strictMono_of_deriv_pos h.squeeze_deriv

/-- The bases of the upright square go to the bases of the square. -/
theorem squeeze_base (h : IsGood s T O) (top : Bool) :
    s.squeeze (baseHeight top) = level top := by
  rw [h.squeeze_square _ (by cases top <;> norm_num [baseHeight])]
  cases top <;> norm_num [baseHeight, level]

/-- The ends of the column go to the distance of half the width. -/
theorem squeeze_exit (h : IsGood s T O) (top : Bool) :
    s.squeeze (exitHeight top) = fromEnd top (s.width / 2) := by
  cases top <;> simp [exitHeight, h.squeeze_ends, fromEnd, level, outward]

/-- Feet on one side are apart. -/
theorem sep (h : IsGood s T O) (p p' : Place D.graph c) (hne : p ≠ p') (hside : p.1 = p'.1) :
    3 * s.radius ≤ |s.foot p - s.foot p'| := by
  obtain ⟨top, j⟩ := p
  obtain ⟨top', j'⟩ := p'
  obtain rfl : top = top' := hside
  rcases lt_trichotomy j j' with hj | hj | hj
  · exact le_abs.2 (Or.inr (by linarith [h.foot_gap top j j' hj]))
  · exact absurd (by rw [hj]) hne
  · exact le_abs.2 (Or.inl (by linarith [h.foot_gap top j' j hj]))

/-- The places in the column are spread. -/
theorem isSpread (h : IsGood s T O) : IsSpread s.place (s.radius / 4) where
  pos := by linarith [h.radius_pos]
  room p := by
    obtain ⟨h1, h2⟩ := h.foot_mem p
    have := h.radius_pos
    constructor <;> simp only [place, placeOf] <;> linarith
  gap top j j' hj := by
    have := h.foot_gap top j j' hj
    have := h.radius_pos
    simp only [place, placeOf]
    linarith

/-- Off the middle of the column the targets have no weight. -/
theorem hold_eq_zero (h : IsGood s T O) (p : Place D.graph c) {z : ℝ}
    (hz : (2 / 5 : ℝ) ≤ |z - 1 / 2|) : hold s.near (s.distAt p z) = 0 := by
  refine hold_of_ge h.near_pos ?_
  obtain ⟨n1, n2⟩ := h.near_small
  have := h.near_pos
  rcases le_abs.1 hz with hz | hz
  · have := h.strictMono_squeeze.monotone (show (9 / 10 : ℝ) ≤ z by linarith)
    cases hp : p.1 <;> simp only [distAt, toEnd, hp, level, outward, Bool.false_eq_true, if_false,
      if_true, le_abs] <;> first | (left; linarith) | (right; linarith)
  · have := h.strictMono_squeeze.monotone (show z ≤ (1 / 10 : ℝ) by linarith)
    cases hp : p.1 <;> simp only [distAt, toEnd, hp, level, outward, Bool.false_eq_true, if_false,
      if_true, le_abs] <;> first | (left; linarith) | (right; linarith)

/-- A weighted deviation is small. -/
theorem abs_hold_mul_lt (h : IsGood s T O) {F : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (t : ℝ)
    (hF : |t| ≤ 2 * s.near → |F t| < b) : |hold s.near t * F t| < b := by
  rcases le_total (|t|) (2 * s.near) with ht | ht
  · refine lt_of_le_of_lt ?_ (hF ht)
    rw [abs_mul, abs_of_nonneg (hold_mem _ _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hold_mem _ _).2
  · simpa [hold_of_ge h.near_pos ht] using hb

/-- At the bases the distance is zero. -/
theorem distAt_base (h : IsGood s T O) (p : Place D.graph c) :
    s.distAt p (baseHeight p.1) = 0 := by
  simp [distAt, h.squeeze_base, toEnd]

/-- The distance is smooth in the height. -/
theorem contDiff_distAt (h : IsGood s T O) (p : Place D.graph c) : ContDiff ℝ ∞ (s.distAt p) :=
  (contDiff_toEnd _).comp h.squeeze_smooth

/-- The old legs form a profile. -/
theorem isProfile_old (h : IsGood s T O) : IsProfile (s.radius / 4) s.oldProfile where
  smooth p := by
    obtain ⟨-, hY, hX, hρ, -⟩ := h.smooth p
    exact ((((contDiff_hold _).mul hX).comp (h.contDiff_distAt p)).div_const _).prodMk
      (((((contDiff_hold _).mul (hY.sub contDiff_const)).comp
        (h.contDiff_distAt p)).div_const _).prodMk (contDiff_const.mul
          (((contDiff_hold _).mul hρ).comp (h.contDiff_distAt p))))
  small p z := by
    have hw := h.width_mem.1
    constructor
    · have := h.abs_hold_mul_lt hw (s.distAt p z) fun ht => (h.near_bound p _ ht).1
      simp only [oldProfile, abs_div, abs_of_pos (show (0 : ℝ) < 2 * s.width by linarith)]
      rw [div_lt_iff₀ (by linarith)]
      linarith
    · have := h.abs_hold_mul_lt (F := fun t => s.ordinate p t - s.foot p)
        (half_pos h.radius_pos) (s.distAt p z) fun ht => (h.near_bound p _ ht).2.1
      simp only [oldProfile, abs_div, Nat.abs_ofNat]
      linarith
  eq_zero p z hz := by simp [oldProfile, h.hold_eq_zero p hz]
  base p := by
    obtain ⟨-, hY0, -, hX0, hX'⟩ := h.start p
    refine ⟨by simp [oldProfile, h.distAt_base, hX0],
      by simp [oldProfile, h.distAt_base, hY0], ?_⟩
    have h1 : HasDerivAt (fun t => hold s.near t * s.height p t / (2 * s.width)) 0
        (s.distAt p (baseHeight p.1)) := by
      rw [h.distAt_base]
      simpa [hX0, hX'] using ((((contDiff_hold s.near).differentiable (by simp) 0).hasDerivAt.mul
        (((h.smooth p).2.2.1).differentiable (by simp) 0).hasDerivAt).div_const (2 * s.width))
    exact (h1.comp _ ((h.contDiff_distAt p).differentiable (by simp) _).hasDerivAt).deriv.trans
      (zero_mul _)

/-- The straightened legs form a profile. -/
theorem isProfile_new (h : IsGood s T O) : IsProfile (s.radius / 4) s.newProfile where
  smooth p := contDiff_const.prodMk (((((contDiff_hold _).mul
    ((h.smooth p).2.2.2.2.sub contDiff_const)).comp (h.contDiff_distAt p)).div_const _).prodMk
      contDiff_const)
  small p z := by
    refine ⟨by simp [newProfile], ?_⟩
    have := h.abs_hold_mul_lt (F := fun t => s.target p t - s.foot p) (half_pos h.radius_pos)
      (s.distAt p z) fun ht => (h.near_bound p _ ht).2.2
    simp only [newProfile, abs_div, Nat.abs_ofNat]
    linarith
  eq_zero p z hz := by simp [newProfile, h.hold_eq_zero p hz]
  base p := ⟨rfl, by simp [newProfile, h.distAt_base, (h.start p).2.2.1], deriv_const _ _⟩

/-- The distance along a leg increases up to the reach. -/
theorem strictMonoOn_dist (h : IsGood s T O) (p : Place D.graph c) :
    StrictMonoOn (s.dist p) (Icc 0 s.reach) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (h.smooth p).1.continuous.continuousOn
    fun u hu => h.dist_deriv p u (interior_subset hu)

/-- In a window the distance is at most half the width. -/
theorem dist_mem (h : IsGood s T O) {p : Place D.graph c} {u : ℝ} (hu : u ∈ Icc 0 (s.window p)) :
    u ∈ Icc 0 s.reach ∧ s.dist p u ∈ Icc 0 (s.width / 2) := by
  have hu' : u ∈ Icc 0 s.reach := ⟨hu.1, hu.2.trans (h.window_mem p).2⟩
  have hm := (h.strictMonoOn_dist p).monotoneOn
  refine ⟨hu', ?_, ?_⟩
  · rw [← (h.start p).1]
    exact hm ⟨le_rfl, h.reach_mem.1.le⟩ hu' hu.1
  · rw [← h.window_eq p]
    exact hm hu' ⟨(h.window_mem p).1.le, (h.window_mem p).2⟩ hu.2

/-- In a window the squeeze undoes the parameter. -/
theorem squeeze_param (h : IsGood s T O) {p : Place D.graph c} {u : ℝ}
    (hu : u ∈ Icc 0 (s.window p)) : s.squeeze (s.param p u) = fromEnd p.1 (s.dist p u) := by
  obtain ⟨-, s0, s1⟩ := h.dist_mem hu
  obtain ⟨z, hz, e⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 2 by norm_num)
    h.squeeze_smooth.continuous.continuousOn
    (show fromEnd p.1 (s.dist p u) ∈ Icc (s.squeeze (-1)) (s.squeeze 2) by
      obtain ⟨hw, -⟩ := h.width_mem
      cases hp : p.1 <;> simp [fromEnd, level, outward, h.squeeze_ends] <;> constructor <;>
        linarith)
  simp only [param]
  rw [← e, h.unsqueeze_eq z hz]

/-- A deviation of a profile stays over the open segment of the square. -/
theorem deviation_mem (h : IsGood s T O) {R : Place D.graph c → ℝ → ℝ × ℝ × ℝ}
    (hR : IsProfile (s.radius / 4) R) (p : Place D.graph c) (z : ℝ) :
    |2 * (R p z).2.1| < s.radius ∧
      placeOf (s.foot p) + (R p z).2.1 ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨h1, h2⟩ := h.isSpread.room p
  have h3 := abs_lt.1 (hR.small p z).2
  simp only [place] at h1 h2
  exact ⟨abs_lt.2 ⟨by linarith [h.radius_pos], by linarith [h.radius_pos]⟩,
    by linarith, by linarith⟩

/-- The old profile is the leg. -/
theorem inPrism_old (h : IsGood s T O) {p : Place D.graph c} {u : ℝ}
    (hu : u ∈ Icc 0 (s.window p)) :
    s.inPrism (profilePoint s.place s.oldProfile p (s.param p u)) = s.legPoint p u := by
  obtain ⟨-, s0, -⟩ := h.dist_mem hu
  have hg := h.squeeze_param hu
  obtain ⟨h1, h2⟩ := h.deviation_mem h.isProfile_old p (s.param p u)
  simp only [inPrism, shearMap, Function.comp_apply, profilePoint, place]
  refine Eq.trans (shear_squeeze (dX := (s.oldProfile p (s.param p u)).1) h.squeeze_square h.near_pos
    h.radius_pos h.sep (by rw [hg, toEnd_fromEnd]; linarith) h1.le
    (Ioo_subset_Icc_self h2)) ?_
  have hl : -s.range < 0 := by linarith [h.range_pos]
  have hw := h.width_mem.1
  simp only [oldProfile, distAt, hg, toEnd_fromEnd, legPoint, smoothStep_of_ge hl s0, one_mul,
    ordinateShift, hold_eq h.near_pos (show -s.near ≤ s.dist p u by linarith [h.near_pos]),
    Prod.mk.injEq, true_and]
  constructor <;> field_simp <;> ring

/-- The new profile is the straightened leg. -/
theorem inPrism_new (h : IsGood s T O) {p : Place D.graph c} {u : ℝ}
    (hu : u ∈ Icc 0 (s.window p)) :
    s.inPrism (profilePoint s.place s.newProfile p (s.param p u)) = s.newPoint p u := by
  obtain ⟨-, s0, -⟩ := h.dist_mem hu
  have hg := h.squeeze_param hu
  obtain ⟨h1, h2⟩ := h.deviation_mem h.isProfile_new p (s.param p u)
  simp only [inPrism, shearMap, Function.comp_apply, profilePoint, place]
  refine Eq.trans (shear_squeeze (dX := (s.newProfile p (s.param p u)).1) h.squeeze_square h.near_pos
    h.radius_pos h.sep (by rw [hg, toEnd_fromEnd]; linarith) h1.le
    (Ioo_subset_Icc_self h2)) ?_
  have hl : -s.range < 0 := by linarith [h.range_pos]
  simp only [newProfile, distAt, hg, toEnd_fromEnd, newPoint, straightLeg,
    smoothStep_of_ge hl s0, one_mul, mul_zero, add_zero, zero_add, Prod.mk.injEq, true_and,
    and_true]
  ring

/-- The fronts of a profile in the prism. -/
theorem fderiv_inPrism (h : IsGood s T O) {R : Place D.graph c → ℝ → ℝ × ℝ × ℝ}
    (hR : IsProfile (s.radius / 4) R) {p : Place D.graph c} {u : ℝ}
    (hu : u ∈ Icc 0 (s.window p)) :
    fderiv ℝ s.inPrism (profilePoint s.place R p (s.param p u))
        (profileFront R p (s.param p u)) =
      (2 * (R p (s.param p u)).2.2 +
        gate s.near (s.dist p u) * s.slope p (s.dist p u) * (2 * s.width), 0, 2 * s.width) := by
  obtain ⟨-, s0, -⟩ := h.dist_mem hu
  have hg := h.squeeze_param hu
  obtain ⟨h1, h2⟩ := h.deviation_mem hR p (s.param p u)
  refine (fderiv_shear_squeeze
    (fun p => (contDiff_smoothStep _ _).mul (contDiff_ordinateShift (h.smooth p).2.1
      (h.smooth p).2.2.1 (h.smooth p).2.2.2.1))
    (fun p => (contDiff_smoothStep _ _).mul (h.smooth p).2.2.2.1)
    (fun p => (contDiff_smoothStep _ _).mul (h.smooth p).2.2.1)
    h.squeeze_smooth h.squeeze_square h.near_pos h.radius_pos h.sep
    (by rw [hg, toEnd_fromEnd]; linarith) h1 h2 (R p (s.param p u)).2.2).trans ?_
  simp only [hg, toEnd_fromEnd, smoothStep_of_ge (by linarith [h.range_pos] : -s.range < 0) s0,
    one_mul]

/-- The front of the new profile in the prism. -/
theorem fderiv_inPrism_new (h : IsGood s T O) {p : Place D.graph c} {u : ℝ}
    (hu : u ∈ Icc 0 (s.window p)) :
    fderiv ℝ s.inPrism (profilePoint s.place s.newProfile p (s.param p u))
        (profileFront s.newProfile p (s.param p u)) =
      (2 * s.width) • (gate s.near (s.dist p u) * s.slope p (s.dist p u), (0 : ℝ), (1 : ℝ)) := by
  rw [h.fderiv_inPrism h.isProfile_new hu]
  simp only [newProfile, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, zero_add, Prod.mk.injEq,
    and_true]
  ring

/-- The front of the old profile in the prism. -/
theorem fderiv_inPrism_old (h : IsGood s T O) {p : Place D.graph c} {u : ℝ}
    (hu : u ∈ Icc 0 (s.window p)) :
    fderiv ℝ s.inPrism (profilePoint s.place s.oldProfile p (s.param p u))
        (profileFront s.oldProfile p (s.param p u)) =
      (2 * s.width) • (s.slope p (s.dist p u), (0 : ℝ), (1 : ℝ)) := by
  obtain ⟨-, s0, -⟩ := h.dist_mem hu
  rw [h.fderiv_inPrism h.isProfile_old hu]
  simp only [oldProfile, distAt, h.squeeze_param hu, toEnd_fromEnd,
    hold_eq h.near_pos (show -s.near ≤ s.dist p u by linarith [h.near_pos]), Prod.smul_mk,
    smul_eq_mul, mul_zero, mul_one, Prod.mk.injEq, and_true]
  ring

/-- The open set on which the column is embedded. -/
def domain (_h : IsGood s T O) : Set (ℝ × ℝ × ℝ) :=
  squeezeMap s.squeeze s.width ⁻¹' (univ ×ˢ Ioo (-s.width) (1 + s.width) ×ˢ
    Ioo (-(2 * s.width)) (2 * s.width)) ∩ s.inPrism ⁻¹' O

/-- The domain lies in the box of the shear. -/
theorem mem_shearBox (h : IsGood s T O) {x : ℝ × ℝ × ℝ} (hx : x ∈ h.domain) :
    squeezeMap s.squeeze s.width x ∈
      shearBox (fun p : Place D.graph c => p.1) s.width (2 * s.width) := by
  obtain ⟨⟨-, ⟨t0, t1⟩, u0, u1⟩, -⟩ := hx
  obtain ⟨hw, hw1⟩ := h.width_mem
  refine ⟨abs_le.2 ⟨u0.le, u1.le⟩, fun p => ?_⟩
  cases hp : p.1 <;> simp [hp, toEnd, level, outward] <;> constructor <;> linarith

/-- **The column of a straightening is embedded.** -/
theorem isColumnMap (h : IsGood s T O) : IsColumnMap (T ∘ s.inPrism) h.domain where
  isOpen := ((isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage
    (contDiff_squeezeMap h.squeeze_smooth _).continuous).inter
      (h.chart.isOpen.preimage h.contDiff_inPrism.continuous)
  column_subset x hx := by
    refine ⟨?_, (h.clean x hx).1⟩
    obtain ⟨⟨⟨x0, x1⟩, -⟩, z0, z1⟩ := hx
    obtain ⟨hw, -⟩ := h.width_mem
    obtain ⟨e1, e2⟩ := h.squeeze_ends
    simp only at x0 x1
    refine ⟨mem_univ _, ⟨?_, ?_⟩, ?_, ?_⟩
    · show -s.width < s.squeeze x.2.2
      linarith [h.strictMono_squeeze.monotone z0]
    · show s.squeeze x.2.2 < 1 + s.width
      linarith [h.strictMono_squeeze.monotone z1]
    · show -(2 * s.width) < s.width * (2 * x.1 - 1)
      nlinarith
    · show s.width * (2 * x.1 - 1) < 2 * s.width
      nlinarith
  smooth := h.chart.smooth.comp h.contDiff_inPrism
  injOn x hx x' hx' he := by
    obtain ⟨μ, M, hs⟩ := h.small
    exact injective_squeezeMap h.strictMono_squeeze h.width_mem.1
      (hs.injOn (h.mem_shearBox hx) (h.mem_shearBox hx') (h.chart.injOn hx.2 hx'.2 he))
  det_pos x hx := by
    obtain ⟨μ, M, hs⟩ := h.small
    set E := squeezeMap s.squeeze s.width
    have hd : ∀ v, fderiv ℝ (T ∘ s.inPrism) x v =
        fderiv ℝ T (s.inPrism x) (fderiv ℝ s.shearMap (E x) (fderiv ℝ E x v)) := fun v => by
      have h' := ((h.chart.smooth.differentiable (by simp) (s.inPrism x)).hasFDerivAt.comp x
        ((h.contDiff_shearMap.differentiable (by simp) (E x)).hasFDerivAt.comp x
          ((contDiff_squeezeMap h.squeeze_smooth s.width).differentiable (by simp)
            x).hasFDerivAt)).fderiv
      exact DFunLike.congr_fun h' v
    rw [hd, hd, hd]
    have hS : 0 < det3 (fderiv ℝ s.shearMap (E x) (1, 0, 0))
        (fderiv ℝ s.shearMap (E x) (0, 1, 0)) (fderiv ℝ s.shearMap (E x) (0, 0, 1)) :=
      hs.det_pos
        (fun p => (contDiff_smoothStep _ _).mul (contDiff_ordinateShift (h.smooth p).2.1
          (h.smooth p).2.2.1 (h.smooth p).2.2.2.1))
        (fun p => (contDiff_smoothStep _ _).mul (h.smooth p).2.2.2.1)
        (fun p => (contDiff_smoothStep _ _).mul (h.smooth p).2.2.1) (h.mem_shearBox hx)
    exact det3_pos_comp (L := fderiv ℝ T (s.inPrism x))
      (M := (fderiv ℝ s.shearMap (E x)).comp (fderiv ℝ E x)) (h.chart.det_pos _ hx.2)
      (det3_pos_comp hS
        (det_squeezeMap_pos h.squeeze_smooth h.squeeze_deriv h.width_mem.1 x))
  mem_openCube x hx := h.chart.mem_openCube _ (h.clean x hx).1

/-- The differential of the column. -/
theorem fderiv_column (h : IsGood s T O) (x v : ℝ × ℝ × ℝ) :
    fderiv ℝ (T ∘ s.inPrism) x v = fderiv ℝ T (s.inPrism x) (fderiv ℝ s.inPrism x v) :=
  DFunLike.congr_fun ((h.chart.smooth.differentiable (by simp) (s.inPrism x)).hasFDerivAt.comp x
    (h.contDiff_inPrism.differentiable (by simp) x).hasFDerivAt).fderiv v

/-- The upright square is the coupon. -/
theorem plaque_eq (h : IsGood s T O) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    D.plaque c q = T (s.inPrism (upright q)) := by
  simp only [inPrism, Function.comp_apply]
  rw [h.chart.plaque q hq, squeezeMap_upright h.squeeze_square hq]
  refine congrArg T (shear_eq_self h.near_pos fun p => ?_).symm
  obtain ⟨-, q0, q1⟩ := hq
  show toEnd p.1 q.2 ≤ s.near
  have := h.near_pos
  cases p.1 <;> simp [toEnd, level, outward] <;> linarith

/-- The parameter runs outwards. -/
theorem param_away (h : IsGood s T O) {p : Place D.graph c} {u : ℝ}
    (hu : u ∈ Icc 0 (s.window p)) : 0 < outward p.1 * deriv (s.param p) u := by
  have hd := ((h.unsqueeze_smooth.differentiable (by simp) _).hasDerivAt.comp u
    ((hasDerivAt_fromEnd p.1 (s.dist p u)).comp u
      ((h.smooth p).1.differentiable (by simp) u).hasDerivAt)).deriv
  rw [show deriv (s.param p) u = _ from hd]
  rw [mul_left_comm, ← mul_assoc (outward p.1), outward_mul_self, one_mul]
  exact mul_pos (h.unsqueeze_deriv (fromEnd p.1 (s.dist p u)))
    (h.dist_deriv p u (h.dist_mem hu).1)

/-- **The column shows the legs along the old profile.** -/
theorem isShown (h : IsGood s T O) :
    IsShown D c (T ∘ s.inPrism) s.place s.oldProfile s.param s.window where
  plaque _ hq := h.plaque_eq hq
  other c' hc q hq := by
    rintro ⟨x, hx, e⟩
    exact (h.clean x hx).2.1 c' hc q hq e.symm
  window p := ⟨(h.window_mem p).1, (h.window_mem p).2.trans_lt h.reach_mem.2⟩
  param_smooth p := h.unsqueeze_smooth.comp ((contDiff_fromEnd _).comp (h.smooth p).1)
  param_zero p := by
    rw [param, (h.start p).1, show fromEnd p.1 0 = s.squeeze (baseHeight p.1) by
      rw [h.squeeze_base]; simp [fromEnd]]
    exact h.unsqueeze_eq _ (by cases p.1 <;> norm_num [baseHeight])
  param_exit p := by
    rw [param, h.window_eq, ← h.squeeze_exit]
    exact h.unsqueeze_eq _ (by cases p.1 <;> norm_num [exitHeight])
  param_away _ _ hu := h.param_away hu
  strand_eq p u hu :=
    (h.curve_eq p u (h.dist_mem hu).1).trans (congrArg T (h.inPrism_old hu).symm)
  framing_eq p u hu := by
    obtain ⟨β, hβ, κ, hν⟩ := h.framing_eq p u (h.dist_mem hu).1
    have hw := h.width_mem.1
    refine ⟨β / (2 * s.width), by positivity, κ, ?_⟩
    rw [h.fderiv_column, h.inPrism_old hu, h.fderiv_inPrism_old hu, map_smul, smul_smul,
      div_mul_cancel₀ β (by positivity)]
    exact hν
  clean r t ht hm := by
    obtain ⟨x, hx, e⟩ := hm
    obtain ⟨p, hp, hlt⟩ := (h.clean x hx).2.2 r t ht e.symm
    set u := -toEnd (legAt p).2 t with hu_def
    have hu : u ∈ Icc 0 s.reach := ⟨by linarith [(toEnd_mem (e := (legAt p).2) ht).2], hlt.le⟩
    refine ⟨p, hp, u, ⟨hu.1, ?_⟩, (before_toEnd _ _).symm⟩
    have hcu := h.curve_eq p u hu
    rw [hp, hu_def, before_toEnd, ← hu_def] at hcu
    have heq := h.chart.injOn (h.legPoint_mem p u hu) (h.clean x hx).1 (hcu.symm.trans e.symm)
    have hq : fromEnd p.1 (s.dist p u) = s.squeeze x.2.2 :=
      congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) heq
    obtain ⟨z0, z1⟩ := hx.2
    refine ((h.strictMonoOn_dist p).le_iff_le hu
      ⟨(h.window_mem p).1.le, (h.window_mem p).2⟩).1 ?_
    rw [h.window_eq]
    obtain ⟨e1, e2⟩ := h.squeeze_ends
    have := h.strictMono_squeeze.monotone z0
    have := h.strictMono_squeeze.monotone z1
    cases ht : p.1 <;> simp [ht, fromEnd, level, outward] at hq <;> linarith

/-- In a window the new curve is the straightened leg. -/
theorem newStrand_eq (h : IsGood s T O) {p : Place D.graph c} {u : ℝ}
    (hu : u ∈ Icc 0 (s.window p)) :
    newStrand D (T ∘ s.inPrism) s.place s.newProfile s.param s.window (legAt p).1
      (before (legAt p).2 u) = T (s.newPoint p u) :=
  (h.isShown.newStrand_window h.isProfile_old h.isProfile_new p hu).trans
    (congrArg T (h.inPrism_new hu))

/-- The straightened leg lies in the domain of the chart. -/
theorem newPoint_mem (h : IsGood s T O) {p : Place D.graph c} {u : ℝ}
    (hu : u ∈ Icc 0 (s.window p)) : s.newPoint p u ∈ O := by
  rw [← h.inPrism_new hu]
  exact (h.clean _ (h.isShown.point_mem_column h.isSpread h.isProfile_new p hu)).1

/-- The straightened leg is smooth. -/
theorem contDiff_newPoint (h : IsGood s T O) (p : Place D.graph c) :
    ContDiff ℝ ∞ (s.newPoint p) := by
  obtain ⟨hσ, hY, hX, hρ, hH⟩ := h.smooth p
  exact (contDiff_straightLeg hH hY hX hρ).comp hσ

/-- In a window the new framing is the front turned to the old slope with the shear, up to a
positive factor and the velocity. -/
theorem newFraming_eq (h : IsGood s T O) {p : Place D.graph c} {u : ℝ}
    (hu : u ∈ Icc 0 (s.window p)) : ∃ β > (0 : ℝ), ∃ κ : ℝ,
      newFraming D (T ∘ s.inPrism) s.place s.newProfile s.param s.window (legAt p).1
          (before (legAt p).2 u) =
        β • fderiv ℝ T (s.newPoint p u)
            (gate s.near (s.dist p u) * s.slope p (s.dist p u), 0, 1) +
          κ • fderiv ℝ T (s.newPoint p u) (deriv (s.newPoint p) u) := by
  obtain ⟨β, hβ, κ, hν⟩ :=
    h.isShown.newFraming_window h.isColumnMap h.isProfile_old h.isProfile_new p hu
  have hs := ((h.isShown.reshaped h.isColumnMap h.isSpread h.isProfile_old
    h.isProfile_new).strand_contDiff (legAt p).1)
  have h1 := (hs.differentiable (by simp) (before (legAt p).2 u)).hasDerivAt.scomp u
    (hasDerivAt_before (legAt p).2 u)
  have h2 : HasDerivAt (fun x => T (s.newPoint p x))
      (fderiv ℝ T (s.newPoint p u) (deriv (s.newPoint p) u)) u :=
    (h.chart.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      ((h.contDiff_newPoint p).differentiable (by simp) u).hasDerivAt
  have hvv := (uniqueDiffOn_Icc (h.window_mem p).1 u hu).eq_deriv _ h1.hasDerivWithinAt
    (h2.hasDerivWithinAt.congr (fun x hx => h.newStrand_eq hx) (h.newStrand_eq hu))
  rw [h.isShown.deriv_newStrand h.isColumnMap h.isProfile_old h.isProfile_new p hu, smul_smul,
    ← mul_assoc, neg_mul_neg, outward_mul_self, one_mul] at hvv
  have hψ : deriv (s.param p) u ≠ 0 := right_ne_zero_of_mul (h.param_away hu).ne'
  have hw := h.width_mem.1
  refine ⟨β * (2 * s.width), by positivity, κ / deriv (s.param p) u, ?_⟩
  rw [hν, ← hvv, smul_smul (κ / deriv (s.param p) u), div_mul_cancel₀ κ hψ, h.fderiv_column,
    h.inPrism_new hu, h.fderiv_inPrism_new hu, map_smul, smul_smul]

/-- Near the port the new framing is the front times twice the width. -/
theorem exists_front (h : IsGood s T O) (p : Place D.graph c) :
    ∃ d > (0 : ℝ), d ≤ s.window p ∧ ∀ u ∈ Icc 0 d, s.dist p u ∈ Icc 0 s.near ∧
      newFraming D (T ∘ s.inPrism) s.place s.newProfile s.param s.window (legAt p).1
          (before (legAt p).2 u) = (2 * s.width) • fderiv ℝ T (s.newPoint p u) (0, 0, 1) := by
  have hw := (h.window_mem p).1
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), s.dist p u < s.near ∧ u < s.window p ∧
      |s.param p u - 1 / 2| < 1 / 2 := by
    refine ((h.smooth p).1.continuous.continuousAt.eventually_lt_const ?_).and
      ((eventually_lt_nhds hw).and (((h.isShown.param_smooth p).continuous.sub
        continuous_const).abs.continuousAt.eventually_lt_const ?_))
    · rw [(h.start p).1]
      exact h.near_pos
    · show |s.param p 0 - 1 / 2| < 1 / 2
      rw [h.isShown.param_zero]
      cases p.1 <;> norm_num [baseHeight, abs_of_nonneg, abs_of_neg]
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (d / 2) (s.window p), lt_min (half_pos hd) hw, min_le_right _ _, fun u hu => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hball (y := u) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    linarith [hu.2, min_le_left (d / 2) (s.window p)])
  have hu' : u ∈ Icc 0 (s.window p) := ⟨hu.1, h2.le⟩
  refine ⟨⟨(h.dist_mem hu').2.1, h1.le⟩, ?_⟩
  rw [newFraming, h.isShown.patched_eq _ _ p h2, coreWeight_eq_one h3.le, one_smul, sub_self,
    zero_smul, add_zero, h.fderiv_column, h.inPrism_new hu', h.fderiv_inPrism_new hu',
    gate_of_le h.near_pos h1.le, zero_mul, map_smul]

end IsGood

end Straightening

end FieldTheoryResults.Orbifold.Germs

end
