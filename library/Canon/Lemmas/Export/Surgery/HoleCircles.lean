/-
The hole circles of the standard surface as a cut system.
-/
import Canon.Lemmas.Surface.GenusReduction
import Canon.Lemmas.Surface.StandardHole
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Surface.Curve
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cutting the standard surface along its hole circles

Off the boundary circles of the holes, dividing the height by the square root of the product of
the hole factors carries the standard surface of genus `g` onto the unit sphere without `2 g`
closed caps, two over each hole. Each cap shrinks to a point, so the cut surface is a sphere with
`2 g` holes. Round each hole circle lies an open annulus, mapped to the region over a slightly
larger disc; with those annuli taken out, a sphere without `2 g` open caps remains.

## Main results

* `Export.HoleCircles.circle_eq_range`: the hole circle is the image of `Surface.holeLoop`.
* `Export.HoleCircles.isOfType_compl_iUnion`: the cut surface has type `(0, 0, 2 g)`.
* `Export.HoleCircles.exists_annuli`: the annuli, whose complement has type `(0, 2 g, 0)`.
* `Export.HoleCircles.exists_isSmoothEmbedding`: a hole circle is a smoothly embedded circle.
-/

open Set Metric Topology Surface Surface.StandardModel
open scoped Manifold ContDiff

noncomputable section

namespace Export.HoleCircles

variable {g : ℕ}

/-- The boundary circle of a hole, given by its equations. -/
def circle (g : ℕ) (i : Fin g) : Set (standard g) :=
  {q | q.1 2 = 0 ∧ hole g i (q.1 0) (q.1 1) = 0}

/-- A point of the standard surface lies over the unit disc and outside the open holes. -/
theorem bounds (q : standard g) :
    0 ≤ 1 - q.1 0 ^ 2 - q.1 1 ^ 2 ∧ ∀ i, 0 ≤ hole g i (q.1 0) (q.1 1) :=
  profile_nonneg_iff.1 (le_of_le_of_eq (sq_nonneg _) q.2)

/-- The hole circle is the image of the loop round the hole. -/
theorem circle_eq_range (i : Fin g) : circle g i = range (holeLoop g i) := by
  have hr := holeRadius_pos i
  ext q
  constructor
  · rintro ⟨h2, hi⟩
    have hi' : (q.1 0 - holeCentre g i) ^ 2 + q.1 1 ^ 2 = holeRadius g ^ 2 := sub_eq_zero.1 hi
    let w : ℂ := ⟨(q.1 0 - holeCentre g i) / holeRadius g, q.1 1 / holeRadius g⟩
    have hw : w ∈ Submonoid.unitSphere ℂ := by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
        Complex.normSq_apply]
      simp only [w]
      field_simp
      linear_combination hi'
    refine ⟨⟨w, hw⟩, Subtype.ext (PiLp.ext fun k => ?_)⟩
    show holeParam g i ⟨w, hw⟩ k = q.1 k
    fin_cases k <;> simp [holeParam, w, h2] <;> field_simp
    ring
  · rintro ⟨z, rfl⟩
    refine ⟨rfl, ?_⟩
    have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have h := Circle.normSq_coe z
      rw [Complex.normSq_apply] at h
      linear_combination h
    show (holeCentre g i + holeRadius g * (z : ℂ).re - holeCentre g i) ^ 2 +
      (holeRadius g * (z : ℂ).im) ^ 2 - holeRadius g ^ 2 = 0
    linear_combination holeRadius g ^ 2 * hz

/-- A hole circle is a simple closed curve. -/
theorem isSimpleClosedCurve_circle (i : Fin g) : IsSimpleClosedCurve (circle g i) :=
  ⟨holeLoop g i, isEmbedding_holeLoop g i, (circle_eq_range i).symm⟩

/-- Different hole circles are disjoint. -/
theorem pairwise_disjoint : Pairwise fun i j => Disjoint (circle g i) (circle g j) :=
  fun _ _ hij => disjoint_left.2 fun _ hi hj =>
    (hole_pos_of_hole_nonpos hij hi.2.le).ne' hj.2

/-- The cut surface lies strictly outside the holes. -/
theorem mem_compl_iUnion {q : standard g} :
    q ∈ (⋃ i, circle g i)ᶜ ↔ ∀ i, 0 < hole g i (q.1 0) (q.1 1) := by
  simp only [mem_compl_iff, mem_iUnion, not_exists]
  refine ⟨fun h i => ((bounds q).2 i).lt_of_ne fun he => h i ⟨?_, he.symm⟩,
    fun h i hi => (h i).ne' hi.2⟩
  have : q.1 2 ^ 2 = profile g (q.1 0) (q.1 1) := q.2
  rw [profile_eq_zero_iff.2 (.inr ⟨i, he.symm⟩)] at this
  exact pow_eq_zero_iff two_ne_zero |>.1 this

/-- Membership in the unit sphere, as the standard surface of genus zero. -/
theorem mem_standard_zero {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ standard 0 ↔ q 2 ^ 2 = 1 - q 0 ^ 2 - q 1 ^ 2 := by
  simp [standard]

/-- The points of a surface in space over a set of the plane, given by its equation. -/
def lying (g : ℕ) (P : ℝ → ℝ → Prop) : Set (standard g) := {q | P (q.1 0) (q.1 1)}

/-- The product of the hole factors. -/
def holes (g : ℕ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ := ∏ i, hole g i (q 0) (q 1)

/-- The product of the hole factors is continuous. -/
theorem continuous_holes (g : ℕ) : Continuous (holes g) := by
  unfold holes hole
  fun_prop

/-- Over a region of the plane off the closed holes, the surface is the sphere. -/
theorem nonempty_homeomorph_lying (g : ℕ) {P : ℝ → ℝ → Prop}
    (hPh : ∀ x y, P x y → ∀ i, 0 < hole g i x y) :
    Nonempty (↥(lying g P) ≃ₜ ↥(lying 0 P)) := by
  have hP : ∀ q : EuclideanSpace ℝ (Fin 3), (∀ i, 0 < hole g i (q 0) (q 1)) → 0 < holes g q :=
    fun q h => Finset.prod_pos fun i _ => h i
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    !₂[q 0, q 1, q 2 / Real.sqrt (holes g q)]
  let k : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    !₂[q 0, q 1, q 2 * Real.sqrt (holes g q)]
  have hf : ∀ q : ↥(lying g P), f q.1.1 ∈ standard 0 := by
    rintro ⟨q, hq⟩
    have h := hP _ (hPh _ _ hq)
    have he : q.1 2 ^ 2 = profile g (q.1 0) (q.1 1) := q.2
    rw [profile_eq] at he
    rw [mem_standard_zero]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, div_pow, Real.sq_sqrt h.le]
    rw [div_eq_iff h.ne', he]
    rfl
  have hk : ∀ p : ↥(lying 0 P), k p.1.1 ∈ standard g := by
    rintro ⟨p, hp⟩
    show (k p.1) 2 ^ 2 = profile g ((k p.1) 0) ((k p.1) 1)
    rw [profile_eq]
    simp only [k, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_pow, Real.sq_sqrt (hP _ (hPh _ _ hp)).le,
      mem_standard_zero.1 p.2]
    rfl
  have hrt : ∀ q : EuclideanSpace ℝ (Fin 3), (∀ i, 0 < hole g i (q 0) (q 1)) →
      f (k q) = q ∧ k (f q) = q := fun q hq => by
    have h0 : Real.sqrt (holes g q) ≠ 0 := (Real.sqrt_pos.2 (hP q hq)).ne'
    have e1 : holes g (k q) = holes g q := rfl
    have e2 : holes g (f q) = holes g q := rfl
    constructor <;> refine PiLp.ext fun j => ?_ <;> fin_cases j <;> simp [f, k, e1, e2] <;>
      field_simp
  have hcf : Continuous fun q : ↥(lying g P) => f q.1.1 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    have hn : ∀ q : ↥(lying g P), Real.sqrt (holes g q.1.1) ≠ 0 := fun q =>
      (Real.sqrt_pos.2 (hP _ (hPh _ _ q.2))).ne'
    fin_cases j <;> simp
    · fun_prop
    · fun_prop
    · exact Continuous.div (by fun_prop) (Real.continuous_sqrt.comp
        ((continuous_holes g).comp (by fun_prop))) hn
  have hck : Continuous fun p : ↥(lying 0 P) => k p.1.1 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    fin_cases j <;> simp
    · fun_prop
    · fun_prop
    · exact Continuous.mul (by fun_prop) (Real.continuous_sqrt.comp
        ((continuous_holes g).comp (by fun_prop)))
  exact ⟨{
    toFun := fun q => ⟨⟨f q.1.1, hf q⟩, q.2⟩
    invFun := fun p => ⟨⟨k p.1.1, hk p⟩, p.2⟩
    left_inv := fun q => Subtype.ext (Subtype.ext (hrt _ (hPh _ _ q.2)).2)
    right_inv := fun p => Subtype.ext (Subtype.ext (hrt _ (hPh _ _ p.2)).1)
    continuous_toFun := (hcf.subtype_mk _).subtype_mk _
    continuous_invFun := (hck.subtype_mk _).subtype_mk _ }⟩

/-- The sign of the hemisphere of a cap. -/
def sign (b : Bool) : ℝ := cond b 1 (-1)

/-- The sign of a hemisphere squares to one. -/
theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> simp [sign]

/-- The projection of space to the horizontal plane. -/
def shadow (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) := !₂[q 0, q 1]

/-- The projection is continuous. -/
theorem continuous_shadow : Continuous shadow := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j <;> simp <;> fun_prop

/-- A cap over a hole, as a subset of the sphere, with its radius and its rim prescribed. -/
def cap (a : Fin g × Bool) (rel : ℝ → ℝ → Prop) (e : ℝ) : Set (standard 0) :=
  {p | 0 < sign a.2 * p.1 2 ∧ rel (hole g a.1 (p.1 0) (p.1 1)) (e * holeRadius g ^ 2)}

/-- The centre of a hole in the plane. -/
def planeCentre (i : Fin g) : EuclideanSpace ℝ (Fin 2) := !₂[holeCentre g i, 0]

/-- The squared distance from the centre of a hole. -/
theorem norm_sub_planeCentre_sq (i : Fin g) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v - planeCentre i‖ ^ 2 = (v 0 - holeCentre g i) ^ 2 + v 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, planeCentre, sq_abs]

/-- The disc of radius `√3` times that of a hole lies inside the open unit disc. -/
theorem disc_pos_of_mem_ball (i : Fin g) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ ball (planeCentre i) (Real.sqrt 3 * holeRadius g)) :
    0 < 1 - v 0 ^ 2 - v 1 ^ 2 := by
  have hr := holeRadius_pos i
  rw [mem_ball, dist_eq_norm] at hv
  have hg : (1 : ℝ) ≤ g := by exact_mod_cast (Nat.one_le_of_lt i.isLt)
  have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  set x := (g : ℝ)⁻¹ with hx
  have hx0 : 0 < x := by positivity
  have hgx : (g : ℝ) * x = 1 := mul_inv_cancel₀ (by positivity)
  have hc1 : holeCentre g i ≤ 1 - x := by
    have : (2 * ((i : ℕ) : ℝ) + 1) * x ≤ (2 * g - 1) * x :=
      mul_le_mul_of_nonneg_right (by linarith) hx0.le
    simp only [holeCentre, div_eq_mul_inv, ← hx]
    linarith
  have hc2 : -(1 - x) ≤ holeCentre g i := by
    have : 0 ≤ 2 * ((i : ℕ) : ℝ) * x := by positivity
    simp only [holeCentre, div_eq_mul_inv, ← hx]
    linarith
  have hs : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hR : Real.sqrt 3 * holeRadius g ≤ 2 * x / 3 := by
    have : holeRadius g = x / 3 := by simp [holeRadius, hx, div_eq_mul_inv, mul_comm]
    rw [this] at hr ⊢
    nlinarith
  have hn := norm_sub_planeCentre_sq i v
  have hb : ‖v - planeCentre i‖ ≤ 2 * x / 3 := (hv.trans_le hR).le
  have hc : |holeCentre g i| ≤ 1 - x := abs_le.2 ⟨hc2, hc1⟩
  have hvn : ‖v‖ < 1 := by
    have h1 : ‖planeCentre i‖ = |holeCentre g i| := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq_eq_abs]
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, planeCentre]
    have := norm_le_norm_sub_add v (planeCentre i)
    linarith
  have h2 := EuclideanSpace.norm_sq_eq v
  simp [Fin.sum_univ_two] at h2
  nlinarith [norm_nonneg v]

/-- The radius of the chart about a hole whose closed disc is the cap of level `e`. -/
def chartRadius (g : ℕ) (e : ℝ) : ℝ := Real.sqrt (2 * (1 + e)) * holeRadius g

/-- The plane, embedded in the open unit disc round a hole. -/
def discMap (i : Fin g) (e : ℝ) : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2)) :=
  OpenPartialHomeomorph.univBall (planeCentre i) (chartRadius g e)

/-- The radius of a chart is positive. -/
theorem chartRadius_pos (i : Fin g) {e : ℝ} (he : 0 ≤ e) : 0 < chartRadius g e :=
  mul_pos (Real.sqrt_pos.2 (by linarith)) (holeRadius_pos i)

/-- The chart about a hole lands in the ball of its radius. -/
theorem discMap_mem_ball (i : Fin g) {e : ℝ} (he : 0 ≤ e) (u : EuclideanSpace ℝ (Fin 2)) :
    discMap i e u ∈ ball (planeCentre i) (chartRadius g e) := by
  rw [← OpenPartialHomeomorph.univBall_target (planeCentre i) (chartRadius_pos i he)]
  exact (discMap i e).map_source (by simp [discMap])

/-- The unit circle goes onto the rim of the cap, the open disc onto its interior. -/
theorem hole_discMap (i : Fin g) {e : ℝ} (he : 0 ≤ e) (u : EuclideanSpace ℝ (Fin 2)) :
    hole g i (discMap i e u 0) (discMap i e u 1) - e * holeRadius g ^ 2 =
      (1 + e) * holeRadius g ^ 2 / (1 + ‖u‖ ^ 2) * (‖u‖ ^ 2 - 1) := by
  have heq : discMap i e u = planeCentre i +
      (chartRadius g e * (Real.sqrt (1 + ‖u‖ ^ 2))⁻¹) • u := by
    rw [discMap, OpenPartialHomeomorph.univBall, dif_pos (chartRadius_pos i he)]
    simp [OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.univUnitBall, smul_smul,
      add_comm]
  have hh : hole g i (discMap i e u 0) (discMap i e u 1) =
      ‖discMap i e u - planeCentre i‖ ^ 2 - holeRadius g ^ 2 := by
    rw [norm_sub_planeCentre_sq]
    rfl
  have hp : (0 : ℝ) < 1 + ‖u‖ ^ 2 := by positivity
  rw [hh, heq, add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow,
    chartRadius, mul_pow, inv_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hp.le]
  field_simp
  ring

/-- Near one hole one is far from the others. -/
theorem hole_lt_of_ne {i j : Fin g} (hij : i ≠ j) {x y : ℝ}
    (h : hole g i x y < holeRadius g ^ 2) : holeRadius g ^ 2 < hole g j x y := by
  have hr := holeRadius_pos i
  have h3 := three_radius_lt_abs_centre_sub hij
  simp only [hole] at h ⊢
  unfold holeRadius at *
  set r := 1 / (3 * (g : ℝ))
  set c := -1 + (2 * (i : ℝ) + 1) / g
  set c' := -1 + (2 * (j : ℝ) + 1) / g
  have hx : |x - c| < 3 / 2 * r := abs_lt_of_sq_lt_sq (by nlinarith) (by positivity)
  have h6 : 3 / 2 * r < |x - c'| := by
    have := abs_sub_le c x c'
    rw [abs_sub_comm c x] at this
    linarith
  have : (3 / 2 * r) ^ 2 < (x - c') ^ 2 := by
    rw [← sq_abs (x - c')]
    exact pow_lt_pow_left₀ h6 (by positivity) two_ne_zero
  nlinarith

/-- Near one hole the other hole factors are positive. -/
theorem hole_pos_of_lt {i j : Fin g} (hij : i ≠ j) {x y : ℝ}
    (h : hole g i x y < holeRadius g ^ 2) : 0 < hole g j x y :=
  (sq_nonneg _).trans_lt (hole_lt_of_ne hij h)

/-- Caps of different holes are disjoint. -/
theorem level_lt_hole {i j : Fin g} (hij : i ≠ j) {e x y : ℝ} (he : e ≤ 1 / 2)
    (h : hole g i x y ≤ e * holeRadius g ^ 2) : e * holeRadius g ^ 2 < hole g j x y := by
  have hr := sq_pos_of_pos (holeRadius_pos i)
  exact lt_trans (by nlinarith) (hole_lt_of_ne hij (lt_of_le_of_lt h (by nlinarith)))

/-- Each cap is a closed disc of a chart of the sphere. -/
theorem exists_capChart {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1 / 2) (a : Fin g × Bool) :
    ∃ D : EuclideanSpace ℝ (Fin 2) → standard 0, IsOpenEmbedding D ∧
      D '' closedBall 0 1 = cap a (· ≤ ·) e ∧ D '' ball 0 1 = cap a (· < ·) e := by
  obtain ⟨i, b⟩ := a
  have hb := sign_sq b
  let v := discMap i e
  have hrad : chartRadius g e ≤ Real.sqrt 3 * holeRadius g :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (holeRadius_pos i).le
  have hv : IsOpenEmbedding v := v.isOpenEmbedding (by simp [v, discMap])
  have hpos : ∀ u, 0 < 1 - v u 0 ^ 2 - v u 1 ^ 2 := fun u =>
    disc_pos_of_mem_ball i (ball_subset_ball hrad (discMap_mem_ball i he u))
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun u =>
    !₂[v u 0, v u 1, sign b * Real.sqrt (1 - v u 0 ^ 2 - v u 1 ^ 2)]
  have hF : ∀ u, F u ∈ standard 0 := fun u => by
    rw [mem_standard_zero]
    simp [F, mul_pow, hb, Real.sq_sqrt (hpos u).le]
  let D : EuclideanSpace ℝ (Fin 2) → standard 0 := fun u => ⟨F u, hF u⟩
  have hproj : ∀ u, shadow (D u).1 = v u := fun u => by
    ext j; fin_cases j <;> simp [shadow, D, F]
  have hsgn : ∀ u, 0 < sign b * (D u).1 2 := fun u => by
    simp only [D, F, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      ← mul_assoc, ← sq, hb, one_mul]
    exact Real.sqrt_pos.2 (hpos u)
  have hlift : ∀ (p : standard 0) u, 0 < sign b * p.1 2 → v u = shadow p.1 → D u = p := by
    intro p u hp hu
    have h0 : v u 0 = p.1 0 := by simp [hu, shadow]
    have h1 : v u 1 = p.1 1 := by simp [hu, shadow]
    have h2 : sign b * Real.sqrt (1 - v u 0 ^ 2 - v u 1 ^ 2) = p.1 2 := by
      rw [h0, h1, ← mem_standard_zero.1 p.2, Real.sqrt_sq_eq_abs]
      cases b <;> simp [sign] at hp ⊢
      · rw [abs_of_neg hp, neg_neg]
      · exact hp.le
    refine Subtype.ext (PiLp.ext fun j => ?_)
    fin_cases j <;> simp [D, F, h0, h1]
    simpa [h0, h1] using h2
  have hcD : Continuous D := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)) _
    have := hv.continuous
    fin_cases j <;> simp <;> fun_prop
  have hcs : Continuous fun p : standard 0 => shadow p.1 :=
    continuous_shadow.comp continuous_subtype_val
  refine ⟨D, .of_continuous_injective_isOpenMap hcD
    (fun u u' h => hv.injective (by rw [← hproj, h, hproj])) (fun U hU => ?_), ?_⟩
  · have : D '' U = {p | 0 < sign b * p.1 2} ∩ (fun p : standard 0 => shadow p.1) ⁻¹' (v '' U) := by
      ext p
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hsgn u, u, hu, (hproj u).symm⟩
      · rintro ⟨hp, u, hu, hu'⟩
        exact ⟨u, hu, hlift p u hp hu'⟩
    rw [this]
    exact (isOpen_lt continuous_const (by fun_prop)).inter ((hv.isOpenMap U hU).preimage hcs)
  · have key : ∀ p : standard 0, 0 < sign b * p.1 2 →
        hole g i (p.1 0) (p.1 1) ≤ e * holeRadius g ^ 2 →
        ∃ u, D u = p := by
      intro p hp hpi
      have hb' : shadow p.1 ∈ ball (planeCentre i) (chartRadius g e) := by
        have hpi' : ‖shadow p.1 - planeCentre i‖ ^ 2 ≤ (1 + e) * holeRadius g ^ 2 := by
          rw [norm_sub_planeCentre_sq]
          simp only [shadow, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          unfold hole at hpi
          unfold holeCentre holeRadius at *
          linarith
        rw [mem_ball, dist_eq_norm]
        refine lt_of_pow_lt_pow_left₀ 2 (chartRadius_pos i he).le (hpi'.trans_lt ?_)
        rw [chartRadius, mul_pow, Real.sq_sqrt (by linarith)]
        nlinarith [sq_pos_of_pos (holeRadius_pos i)]
      rw [← OpenPartialHomeomorph.univBall_target (planeCentre i) (chartRadius_pos i he)] at hb'
      exact ⟨v.symm (shadow p.1), hlift p _ hp (v.right_inv hb')⟩
    have hiff : ∀ u, (hole g i ((D u).1 0) ((D u).1 1) ≤ e * holeRadius g ^ 2 ↔
        ‖u‖ ≤ 1) ∧
        (hole g i ((D u).1 0) ((D u).1 1) < e * holeRadius g ^ 2 ↔ ‖u‖ < 1) := fun u => by
      have h : hole g i ((D u).1 0) ((D u).1 1) - e * holeRadius g ^ 2 =
          (1 + e) * holeRadius g ^ 2 / (1 + ‖u‖ ^ 2) * (‖u‖ ^ 2 - 1) := by
        simpa [D, F, v] using hole_discMap i he u
      have hK : 0 < (1 + e) * holeRadius g ^ 2 / (1 + ‖u‖ ^ 2) := by
        have := holeRadius_pos i
        positivity
      rw [← sub_nonpos, ← sub_neg (a := hole g i _ _), h, ← sq_le_one_iff₀ (norm_nonneg u),
        ← sq_lt_one_iff₀ (norm_nonneg u)]
      exact ⟨⟨fun h' => sub_nonpos.1 (nonpos_of_mul_nonpos_right h' hK),
        fun h' => mul_nonpos_of_nonneg_of_nonpos hK.le (sub_nonpos.2 h')⟩,
        ⟨fun h' => sub_neg.1 (neg_of_mul_neg_right h' hK.le),
          fun h' => mul_neg_of_pos_of_neg hK (sub_neg.2 h')⟩⟩
    constructor <;> ext p <;> constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hsgn u, (hiff u).1.2 (mem_closedBall_zero_iff.1 hu)⟩
    · rintro ⟨hp, hpi⟩
      obtain ⟨u, rfl⟩ := key p hp hpi
      exact ⟨u, mem_closedBall_zero_iff.2 ((hiff u).1.1 hpi), rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hsgn u, (hiff u).2.2 (mem_ball_zero_iff.1 hu)⟩
    · rintro ⟨hp, hpi⟩
      obtain ⟨u, rfl⟩ := key p hp hpi.le
      exact ⟨u, mem_ball_zero_iff.2 ((hiff u).2.1 hpi), rfl⟩

/-- A point of the sphere over a disc round a hole is off the equator. -/
theorem apply_two_ne_zero {i : Fin g} (p : standard 0)
    (h : hole g i (p.1 0) (p.1 1) ≤ holeRadius g ^ 2 / 2) : p.1 2 ≠ 0 := fun h0 => by
  have hd : 0 < 1 - p.1 0 ^ 2 - p.1 1 ^ 2 := by
    refine disc_pos_of_mem_ball (v := shadow p.1) i ?_
    rw [mem_ball, dist_eq_norm]
    have hr := holeRadius_pos i
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [norm_sub_planeCentre_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    simp only [shadow, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold hole at h
    unfold holeCentre holeRadius at *
    nlinarith
  have := mem_standard_zero.1 p.2
  rw [h0] at this
  linarith

/-- The caps of one level are the closed discs of disjoint charts, and what they miss lies off
the closed holes. -/
theorem exists_caps (g : ℕ) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1 / 2) :
    ∃ D : Fin g × Bool → EuclideanSpace ℝ (Fin 2) → standard 0,
      (∀ a, IsOpenEmbedding (D a)) ∧
      Pairwise (fun a a' => Disjoint (D a '' closedBall 0 1) (D a' '' closedBall 0 1)) ∧
      (lying 0 fun x y => ∀ i, e * holeRadius g ^ 2 < hole g i x y) =
        (⋃ a, D a '' closedBall 0 1)ᶜ ∧
      (lying 0 fun x y => ∀ i, e * holeRadius g ^ 2 ≤ hole g i x y) =
        (⋃ a, D a '' ball 0 1)ᶜ := by
  choose D hD hcap hcap' using exists_capChart (g := g) he he'
  have hne : ∀ (p : standard 0) (i : Fin g),
      hole g i (p.1 0) (p.1 1) ≤ e * holeRadius g ^ 2 → ∃ b, 0 < sign b * p.1 2 := fun p i h => by
    have : p.1 2 ≠ 0 := apply_two_ne_zero p (h.trans (by nlinarith [sq_nonneg (holeRadius g)]))
    rcases this.lt_or_gt with hz | hz
    · exact ⟨false, by simpa [sign] using hz⟩
    · exact ⟨true, by simpa [sign] using hz⟩
  refine ⟨D, hD, ?_, ?_, ?_⟩
  · rintro ⟨i, b⟩ ⟨j, c⟩ hne'
    rw [hcap, hcap, disjoint_left]
    rintro p ⟨hpb, hpi⟩ ⟨hpc, hpj⟩
    rcases eq_or_ne i j with rfl | hij
    · cases b <;> cases c <;> simp [sign] at hpb hpc hne' <;> linarith
    · exact absurd hpj (not_le.2 (level_lt_hole hij he' hpi))
  · ext p
    simp only [lying, hcap, cap, mem_compl_iff, mem_iUnion, not_exists, mem_ofPred_eq, not_and,
      not_le]
    refine ⟨fun h a _ => h a.1, fun h i => lt_of_not_ge fun hle => ?_⟩
    obtain ⟨b, hb⟩ := hne p i hle
    exact (h (i, b) hb).not_ge hle
  · ext p
    simp only [lying, hcap', cap, mem_compl_iff, mem_iUnion, not_exists, mem_ofPred_eq, not_and,
      not_lt]
    refine ⟨fun h a _ => h a.1, fun h i => le_of_not_gt fun hlt => ?_⟩
    obtain ⟨b, hb⟩ := hne p i hlt.le
    exact (h (i, b) hb).not_gt hlt

/-- The surface cut along the hole circles is a sphere with `2 g` holes. -/
theorem isOfType_compl_iUnion (g : ℕ) : IsOfType ↥(⋃ i, circle g i)ᶜ 0 0 (2 * g) := by
  classical
  obtain ⟨D, hD, hdisj, hopen, -⟩ := exists_caps g le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simp only [zero_mul] at hopen
  obtain ⟨e⟩ := nonempty_homeomorph_lying g (P := fun x y => ∀ i, 0 < hole g i x y)
    fun _ _ h => h
  have hcut : (⋃ i, circle g i)ᶜ = lying g fun x y => ∀ i, 0 < hole g i x y :=
    Set.ext fun q => mem_compl_iUnion
  obtain ⟨e'⟩ := nonempty_homeomorph_compl_closedDiscs D ∅ hD hdisj finite_empty
    fun _ => disjoint_empty _
  have hinj : Function.Injective fun a => D a 0 := fun a a' h => by
    by_contra hne
    exact (hdisj hne).le_bot ⟨mem_image_of_mem _ (mem_closedBall_self zero_le_one),
      ⟨0, mem_closedBall_self zero_le_one, h.symm⟩⟩
  refine ⟨Fin.elim0, Finset.univ.image fun a => D a 0, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, ?_, ⟨(((Homeomorph.setCongr hcut).trans e).trans
      (Homeomorph.setCongr (hopen.trans (by simp)))).trans
      (e'.trans (Homeomorph.setCongr ?_))⟩⟩
  · simp [Finset.card_image_of_injective _ hinj, mul_comm]
  · simp

/-- The surface without the points over the open discs about the holes of level one half is a
sphere with `2 g` boundary circles. -/
theorem isOfType_lying (g : ℕ) :
    IsOfType ↥(lying g fun x y => ∀ i, 1 / 2 * holeRadius g ^ 2 ≤ hole g i x y)
      0 (2 * g) 0 := by
  obtain ⟨D, hD, hdisj, -, hclosed⟩ := exists_caps g (by norm_num) (le_refl (1 / 2 : ℝ))
  obtain ⟨e⟩ := nonempty_homeomorph_lying g
    (P := fun x y => ∀ i, 1 / 2 * holeRadius g ^ 2 ≤ hole g i x y)
    fun x y h i => lt_of_lt_of_le (by have := holeRadius_pos i; positivity) (h i)
  let idx : Fin (2 * g) ≃ Fin g × Bool := Fintype.equivOfCardEq (by simp [mul_comm])
  refine ⟨fun j => D (idx j), ∅, fun j => hD _, fun i j hij => hdisj (idx.injective.ne hij),
    fun j => by simp, rfl, ⟨e.trans (Homeomorph.setCongr ?_)⟩⟩
  rw [hclosed]
  simp [idx.surjective.iUnion_comp (fun a => D a '' ball 0 1)]

/-- The product of the factor of the disc and of the factors of the holes other than one. -/
def rest (g : ℕ) (i : Fin g) (x y : ℝ) : ℝ :=
  (1 - x ^ 2 - y ^ 2) * ∏ j ∈ Finset.univ.erase i, hole g j x y

/-- The profile is one hole factor times the others. -/
theorem profile_eq_hole_mul_rest (i : Fin g) (x y : ℝ) :
    profile g x y = hole g i x y * rest g i x y := by
  rw [profile_eq, rest, ← Finset.mul_prod_erase _ (fun j => hole g j x y) (Finset.mem_univ i)]
  ring

/-- Near one hole the other factors are positive. -/
theorem rest_pos (i : Fin g) {x y : ℝ} (h : hole g i x y < holeRadius g ^ 2) :
    0 < rest g i x y := by
  refine mul_pos ?_ (Finset.prod_pos fun j hj =>
    hole_pos_of_lt (Finset.ne_of_mem_erase hj).symm h)
  have := disc_pos_of_mem_ball i (v := !₂[x, y]) (by
    rw [mem_ball, dist_eq_norm]
    have hr := holeRadius_pos i
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [norm_sub_planeCentre_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold hole at h
    unfold holeCentre holeRadius at *
    nlinarith)
  simpa using this

/-- The annulus round a hole: the points over the disc about it whose squared radius is twice
that of the hole. -/
theorem exists_annulus (i : Fin g) :
    ∃ A : Circle × ℝ → standard g, IsOpenEmbedding A ∧ A '' (univ ×ˢ {0}) = circle g i ∧
      range A ⊆ {q | hole g i (q.1 0) (q.1 1) < holeRadius g ^ 2} ∧
      A '' (univ ×ˢ Ioo (-1 : ℝ) 1) =
        {q | hole g i (q.1 0) (q.1 1) < 1 / 2 * holeRadius g ^ 2} := by
  have hr := holeRadius_pos i
  have hr2 := sq_pos_of_pos hr
  set N : Set (standard g) := {q | hole g i (q.1 0) (q.1 1) < holeRadius g ^ 2} with hN
  let m : ℝ → ℝ := fun t => holeRadius g * Real.sqrt (1 + t ^ 2 / (1 + t ^ 2))
  let X : Circle × ℝ → ℝ := fun p => holeCentre g i + m p.2 * (p.1 : ℂ).re
  let Y : Circle × ℝ → ℝ := fun p => m p.2 * (p.1 : ℂ).im
  have hm : ∀ t, 0 < m t := fun t => mul_pos hr (Real.sqrt_pos.2 (by positivity))
  have hhole : ∀ p : Circle × ℝ, hole g i (X p) (Y p) =
      holeRadius g ^ 2 * (p.2 ^ 2 / (1 + p.2 ^ 2)) := fun p => by
    have hz : (p.1 : ℂ).re ^ 2 + (p.1 : ℂ).im ^ 2 = 1 := by
      have h := Circle.normSq_coe p.1
      rw [Complex.normSq_apply] at h
      linear_combination h
    have hsq : Real.sqrt (1 + p.2 ^ 2 / (1 + p.2 ^ 2)) ^ 2 = 1 + p.2 ^ 2 / (1 + p.2 ^ 2) :=
      Real.sq_sqrt (by positivity)
    show (X p - holeCentre g i) ^ 2 + Y p ^ 2 - holeRadius g ^ 2 = _
    simp only [X, Y, m]
    linear_combination holeRadius g ^ 2 * Real.sqrt (1 + p.2 ^ 2 / (1 + p.2 ^ 2)) ^ 2 * hz +
      holeRadius g ^ 2 * hsq
  have hlt : ∀ p : Circle × ℝ, hole g i (X p) (Y p) < holeRadius g ^ 2 := fun p => by
    rw [hhole]
    exact mul_lt_of_lt_one_right hr2 ((div_lt_one (by positivity)).2 (by linarith))
  let F : Circle × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => !₂[X p, Y p,
    p.2 * holeRadius g * Real.sqrt (rest g i (X p) (Y p) / (1 + p.2 ^ 2))]
  have hF : ∀ p, F p ∈ standard g := fun p => by
    show (F p) 2 ^ 2 = profile g ((F p) 0) ((F p) 1)
    simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [profile_eq_hole_mul_rest i, hhole, mul_pow, mul_pow,
      Real.sq_sqrt (div_nonneg (rest_pos i (hlt p)).le (by positivity))]
    ring
  let A : Circle × ℝ → standard g := fun p => ⟨F p, hF p⟩
  let inv : standard g → Circle × ℝ := fun q => (holeAngle g i q,
    q.1 2 / (Real.sqrt (rest g i (q.1 0) (q.1 1)) *
      Real.sqrt (holeRadius g ^ 2 - hole g i (q.1 0) (q.1 1))))
  have hAN : ∀ p, A p ∈ N := fun p => by
    rw [hN, mem_ofPred_eq]
    simpa [A, F] using hlt p
  have hvec : ∀ p, holeVector g i (A p) = (m p.2 : ℂ) * (p.1 : ℂ) := fun p => by
    apply Complex.ext <;> simp [holeVector, A, F, X, Y]
  have hleft : ∀ p, inv (A p) = p := fun p => by
    refine Prod.ext (Circle.ext ?_) ?_
    · show holeVector g i (A p) / (‖holeVector g i (A p)‖ : ℂ) = p.1
      rw [hvec, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (hm _).le, mul_div_cancel_left₀ _ (by exact_mod_cast (hm _).ne')]
    · have hR := rest_pos i (hlt p)
      have h1 : Real.sqrt (holeRadius g ^ 2 - hole g i (X p) (Y p)) =
          holeRadius g / Real.sqrt (1 + p.2 ^ 2) := by
        rw [hhole, Real.sqrt_eq_iff_eq_sq (by have := hlt p; rw [hhole] at this; linarith)
          (by positivity), div_pow, Real.sq_sqrt (by positivity)]
        field_simp
        ring
      simp only [inv, A, F, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [h1, Real.sqrt_div hR.le]
      have := Real.sqrt_pos.2 hR
      have : 0 < Real.sqrt (1 + p.2 ^ 2) := Real.sqrt_pos.2 (by positivity)
      field_simp
  have hsurj : ∀ q ∈ N, A (inv q) = q := by
    intro q hq
    obtain ⟨h, hdef⟩ : ∃ h, hole g i (q.1 0) (q.1 1) = h := ⟨_, rfl⟩
    obtain ⟨R, hRdef⟩ : ∃ R, rest g i (q.1 0) (q.1 1) = R := ⟨_, rfl⟩
    have hh : h < holeRadius g ^ 2 := hdef ▸ hq
    have hR : 0 < R := hRdef ▸ rest_pos i hq
    have hd : 0 < holeRadius g ^ 2 - h := sub_pos.2 hh
    have hzz : q.1 2 ^ 2 = h * R := by
      have he : q.1 2 ^ 2 = profile g (q.1 0) (q.1 1) := q.2
      rw [he, profile_eq_hole_mul_rest i, hdef, hRdef]
    obtain ⟨t, htdef⟩ : ∃ t, (inv q).2 = t := ⟨_, rfl⟩
    have ht : t = q.1 2 / (Real.sqrt R * Real.sqrt (holeRadius g ^ 2 - h)) := by
      rw [← htdef, ← hRdef, ← hdef]
    have ht2 : t ^ 2 = h / (holeRadius g ^ 2 - h) := by
      rw [ht, div_pow, mul_pow, hzz, Real.sq_sqrt hR.le, Real.sq_sqrt hd.le]
      field_simp
    have hs : t ^ 2 / (1 + t ^ 2) = h / holeRadius g ^ 2 := by
      rw [ht2]
      field_simp
      ring
    have hmv : m t = ‖holeVector g i q‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm]
      show holeRadius g * Real.sqrt (1 + t ^ 2 / (1 + t ^ 2)) = _
      rw [hs, ← Real.sqrt_sq hr.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]
      refine congrArg Real.sqrt ?_
      rw [Complex.normSq_apply, ← hdef]
      field_simp
      simp only [hole, holeVector, holeCentre, holeRadius]
      ring
    have hv : (m t : ℂ) * ((inv q).1 : ℂ) = holeVector g i q := by
      rw [hmv]
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2
        (holeVector_ne_zero g i q)))
    have hX : X (inv q) = q.1 0 := by
      have := congrArg Complex.re hv
      simp [holeVector] at this
      simp only [X, htdef]
      linarith
    have hY : Y (inv q) = q.1 1 := by
      have := congrArg Complex.im hv
      simp [holeVector] at this
      simp only [Y, htdef]
      linarith
    have hZ : t * holeRadius g * Real.sqrt (R / (1 + t ^ 2)) = q.1 2 := by
      have h1 : R / (1 + t ^ 2) = R * (holeRadius g ^ 2 - h) / holeRadius g ^ 2 := by
        rw [ht2]
        field_simp
        ring
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_mul hR.le, Real.sqrt_sq hr.le, ht]
      have := Real.sqrt_pos.2 hR
      have := Real.sqrt_pos.2 hd
      field_simp
    refine Subtype.ext (PiLp.ext fun k => ?_)
    fin_cases k <;> simp [A, F, hX, hY, htdef, hRdef, hZ]
  have hcA : Continuous A := by
    have hc : Continuous fun t : ℝ => 1 + t ^ 2 / (1 + t ^ 2) :=
      continuous_const.add (Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity)
    have hm' : Continuous m := continuous_const.mul (Real.continuous_sqrt.comp hc)
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
    have hX' : Continuous X := continuous_const.add
      ((hm'.comp continuous_snd).mul (by fun_prop))
    have hY' : Continuous Y := (hm'.comp continuous_snd).mul (by fun_prop)
    fin_cases k <;> simp
    · exact hX'
    · exact hY'
    · refine ((by fun_prop : Continuous fun p : Circle × ℝ => p.2 * holeRadius g)).mul
        (Real.continuous_sqrt.comp (Continuous.div ?_ (by fun_prop) fun p => by positivity))
      unfold rest hole
      fun_prop
  have hNo : IsOpen N := isOpen_lt (by unfold hole; fun_prop) continuous_const
  have hinv : ContinuousOn inv N := by
    refine (holeAngle g i).continuous.continuousOn.prodMk (ContinuousOn.div (by fun_prop) ?_ ?_)
    · unfold rest hole
      fun_prop
    · intro q hq
      exact mul_ne_zero (Real.sqrt_pos.2 (rest_pos i hq)).ne'
        (Real.sqrt_pos.2 (sub_pos.2 hq)).ne'
  refine ⟨A, .of_continuous_injective_isOpenMap hcA
    (Function.LeftInverse.injective hleft) (fun U hU => ?_), ?_,
    range_subset_iff.2 hAN, ?_⟩
  · have : A '' U = N ∩ inv ⁻¹' U := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨hAN p, by rwa [mem_preimage, hleft]⟩
      · rintro ⟨hq, hq'⟩
        exact ⟨inv q, hq', hsurj q hq⟩
    rw [this]
    exact hinv.isOpen_inter_preimage hNo hU
  · ext q
    constructor
    · rintro ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩
      obtain rfl : t = 0 := ht
      refine ⟨by simp [A, F], ?_⟩
      simpa [A, F] using hhole (z, 0)
    · rintro ⟨h2, hq⟩
      exact ⟨inv q, ⟨mem_univ _, by simp [inv, h2]⟩,
        hsurj q (by rw [hN, mem_ofPred_eq, hq]; exact hr2)⟩
  · have key : ∀ p : Circle × ℝ, p.2 ∈ Ioo (-1 : ℝ) 1 ↔
        hole g i (X p) (Y p) < 1 / 2 * holeRadius g ^ 2 := fun p => by
      rw [hhole, mul_comm (1 / 2 : ℝ), mul_lt_mul_iff_right₀ hr2,
        div_lt_div_iff₀ (by positivity) two_pos, mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        nlinarith
      · intro h
        constructor <;> nlinarith
    ext q
    constructor
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      rw [mem_ofPred_eq]
      simpa [A, F] using (key p).1 hp
    · intro hq
      have hqN : q ∈ N := by
        rw [mem_ofPred_eq] at hq
        rw [hN, mem_ofPred_eq]
        linarith
      have h := hsurj q hqN
      have e0 : X (inv q) = q.1 0 := by simpa [A, F] using congrArg (fun w => w.1 0) h
      have e1 : Y (inv q) = q.1 1 := by simpa [A, F] using congrArg (fun w => w.1 1) h
      exact ⟨inv q, ⟨mem_univ _, (key _).2 (by rw [e0, e1]; exact hq)⟩, h⟩

/-- Disjoint annuli round the hole circles, which leave a sphere without `2 g` open discs. -/
theorem exists_annuli (g : ℕ) :
    ∃ A : Fin g → Circle × ℝ → standard g,
      (∀ i, IsOpenEmbedding (A i)) ∧ (∀ i, A i '' (univ ×ˢ {0}) = circle g i) ∧
      Pairwise (fun i j => Disjoint (range (A i)) (range (A j))) ∧
      IsOfType ↥(⋃ i, A i '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ 0 (2 * g) 0 := by
  choose A hA hcore hrange hband using exists_annulus (g := g)
  refine ⟨A, hA, hcore, fun i j hij => disjoint_left.2 fun q hi hj => ?_, ?_⟩
  · exact (hole_lt_of_ne hij (hrange i hi)).not_ge (hrange j hj).le
  · have hset : (⋃ i, A i '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ =
        lying g fun x y => ∀ i, 1 / 2 * holeRadius g ^ 2 ≤ hole g i x y := by
      ext q
      simp [hband, lying]
    rw [hset]
    exact isOfType_lying g

/-- A hole circle is the image of a smooth embedding of the circle in space. -/
theorem exists_isSmoothEmbedding (i : Fin g) :
    ∃ γ : Circle → EuclideanSpace ℝ (Fin 3),
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ γ ∧ range γ = Subtype.val '' circle g i := by
  have hr := holeRadius_pos i
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => holeParam g i (Circle.exp t)
  let e := fun j : Fin 3 => EuclideanSpace.single (𝕜 := ℝ) j 1
  have hγ : ∀ t, γ t = holeCentre g i • e 0 + (holeRadius g * Real.cos t) • e 0 +
      (holeRadius g * Real.sin t) • e 1 := fun t => by
    ext j
    fin_cases j <;> simp [γ, e, holeParam, Circle.coe_exp, Complex.exp_re, Complex.exp_im]
  have hd : ∀ t, HasDerivAt γ ((holeRadius g * -Real.sin t) • e 0 +
      (holeRadius g * Real.cos t) • e 1) t := fun t => by
    rw [funext hγ]
    exact (((Real.hasDerivAt_cos t).const_mul (holeRadius g)).smul_const (e 0) |>.const_add
      (holeCentre g i • e 0)).add (((Real.hasDerivAt_sin t).const_mul _).smul_const (e 1))
  refine ⟨Manifold.circleDescent γ, Manifold.isSmoothEmbedding_circleDescent (by simp) ?_
    (fun t => by simp [γ, Circle.periodic_exp t]) (fun t => ?_) (fun s t h => ?_), ?_⟩
  · rw [contMDiff_iff_contDiff, funext hγ]
    fun_prop
  · rw [mfderiv_eq_fderiv, (hd t).hasFDerivAt.fderiv]
    intro h0
    have h1 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) h0
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
    replace h1 : (holeRadius g * -Real.sin t) • e 0 + (holeRadius g * Real.cos t) • e 1 = 0 :=
      h1.trans rfl
    have a0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h1
    have a1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h1
    simp [e] at a0 a1
    rcases a0 with a0 | a0 <;> rcases a1 with a1 | a1 <;> nlinarith [Real.sin_sq_add_cos_sq t]
  · have hz : Circle.exp s = Circle.exp t := holeLoop_injective g i (Subtype.ext h)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hz
    exact ⟨k, by linarith⟩
  · have hφ : Manifold.circleDescent γ = holeParam g i := funext fun z => by
      rw [← Circle.exp_arg z,
        Manifold.circleDescent_exp fun t => by simp [γ, Circle.periodic_exp t]]
    rw [hφ, circle_eq_range, ← range_comp]
    rfl

end Export.HoleCircles
