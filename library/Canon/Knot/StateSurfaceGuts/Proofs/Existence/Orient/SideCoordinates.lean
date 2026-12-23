/-
Coordinates beside an arc on the rim of a block, and their signs.
-/
import Canon.Bridge.Proofs.KneserMilnor.TopSigns
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Basic

/-!
# Coordinates beside an arc

Space is the inside of a block: the plane shrunk into the open disc, the line squashed into the
open interval.  Read in these coordinates, a collar of an arc on the rim is the image of a half
space.  Whether it keeps the orientation of space depends on nothing but whether the angle grows
along the arc: turns of the disc and stretches along the arc are squares.

## Main results

* `SkeinStructure.Guts.sidePoint_eq_spacePoint`: the collar of an arc in the coordinates.
* `SkeinStructure.Guts.exists_carries_sideMap`: its sign.
-/

open Set Topology Metric Filter KneserMilnor DoubleModels
open scoped unitInterval Real

noncomputable section

universe u

namespace SkeinStructure.Guts

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Space as a plane and a line. -/
def planeLine (w : ℂ) (s : ℝ) : E3 :=
  !₂[w.re, w.im, s]

/-- The plane coordinate of a point of space. -/
def planePart (v : E3) : ℂ :=
  ⟨v 0, v 1⟩

@[simp] theorem planePart_planeLine (w : ℂ) (s : ℝ) : planePart (planeLine w s) = w := by
  simp [planePart, planeLine]

@[simp] theorem planeLine_two (w : ℂ) (s : ℝ) : planeLine w s 2 = s := by
  simp [planeLine]

theorem planeLine_planePart (v : E3) : planeLine (planePart v) (v 2) = v := by
  ext i
  fin_cases i <;> simp [planePart, planeLine]

theorem planeLine_inj {w w' : ℂ} {s s' : ℝ} :
    planeLine w s = planeLine w' s' ↔ w = w' ∧ s = s' :=
  ⟨fun h => ⟨by simpa using congrArg planePart h, by simpa using congrArg (fun v => v 2) h⟩,
    fun h => by rw [h.1, h.2]⟩

theorem continuous_planePart : Continuous planePart := by
  have : planePart = fun v : E3 => Complex.equivRealProdCLM.symm (v 0, v 1) :=
    funext fun v => Complex.ext (by simp [planePart]) (by simp [planePart])
  rw [this]
  fun_prop

theorem continuous_planeLine : Continuous fun p : ℂ × ℝ => planeLine p.1 p.2 := by
  unfold planeLine
  fun_prop

/-- The line squashed into an interval of length one about zero. -/
def squash (y : ℝ) : ℝ :=
  Real.arctan y / π

theorem continuous_squash : Continuous squash :=
  Real.continuous_arctan.div_const _

theorem squash_injective : Function.Injective squash := fun _ _ h =>
  Real.arctan_injective ((div_left_inj' Real.pi_ne_zero).1 h)

theorem squash_neg (y : ℝ) : squash (-y) = -squash y := by
  simp [squash, Real.arctan_neg, neg_div]

theorem squash_mem (y : ℝ) : squash y ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
  have h := Real.arctan_mem_Ioo y
  rw [squash, mem_Ioo, lt_div_iff₀ Real.pi_pos, div_lt_iff₀ Real.pi_pos]
  constructor <;> linarith [h.1, h.2]

/-- The line squashed into the open unit interval. -/
def lineHeight (y : ℝ) : I :=
  ⟨1 / 2 + squash y, by linarith [(squash_mem y).1], by linarith [(squash_mem y).2]⟩

theorem continuous_lineHeight : Continuous lineHeight :=
  (continuous_const.add continuous_squash).subtype_mk _

theorem lineHeight_injective : Function.Injective lineHeight := fun a b h =>
  squash_injective (by simpa [lineHeight] using congrArg Subtype.val h)

theorem turnHeight_lineHeight (f : Bool) (y : ℝ) :
    turnHeight f (lineHeight y) = lineHeight (bif f then -y else y) := by
  cases f
  · rfl
  · refine Subtype.ext ?_
    simp [turnHeight, lineHeight, squash_neg]
    ring

/-- The plane shrunk into the open disc. -/
def shrink (w : ℂ) : closedBall (0 : ℂ) 1 :=
  ⟨(1 + ‖w‖)⁻¹ • w, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_one₀ (by positivity)]
    linarith⟩

theorem continuous_shrink : Continuous shrink :=
  (((continuous_const.add continuous_norm).inv₀ fun w =>
    (add_pos_of_pos_of_nonneg one_pos (norm_nonneg w)).ne').smul
    continuous_id).subtype_mk _

theorem norm_shrink (w : ℂ) : ‖(shrink w : ℂ)‖ = (1 + ‖w‖)⁻¹ * ‖w‖ := by
  change ‖(1 + ‖w‖)⁻¹ • w‖ = _
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖w‖)]

theorem norm_shrink_lt (w : ℂ) : ‖(shrink w : ℂ)‖ < 1 := by
  rw [norm_shrink, inv_mul_lt_one₀ (by positivity)]
  linarith

theorem shrink_injective : Function.Injective shrink := by
  intro a b h
  have hn : (1 + ‖a‖)⁻¹ * ‖a‖ = (1 + ‖b‖)⁻¹ * ‖b‖ := by rw [← norm_shrink, ← norm_shrink, h]
  have hab : ‖a‖ = ‖b‖ := by
    field_simp at hn
    linarith
  have : (1 + ‖a‖)⁻¹ • a = (1 + ‖b‖)⁻¹ • b := congrArg Subtype.val h
  rw [hab] at this
  exact smul_right_injective ℂ (by positivity) this

/-- Space as the inside of a block. -/
def spacePoint (v : E3) : closedBall (0 : ℂ) 1 × I :=
  (shrink (planePart v), lineHeight (v 2))

theorem continuous_spacePoint : Continuous spacePoint :=
  (continuous_shrink.comp continuous_planePart).prodMk
    (continuous_lineHeight.comp (by fun_prop))

theorem spacePoint_injective : Function.Injective spacePoint := fun a b h => by
  have h1 := shrink_injective (congrArg Prod.fst h)
  have h2 := lineHeight_injective (congrArg Prod.snd h)
  rw [← planeLine_planePart a, ← planeLine_planePart b, h1, h2]

/-- The point at depth `|x|` below the point of angle `θ` of the rim. -/
def radial (x θ : ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨(1 + |x|)⁻¹ • (Circle.exp θ : ℂ), by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      Circle.norm_coe, mul_one]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg x))⟩

theorem radial_zero (θ : ℝ) : radial 0 θ = anglePoint θ :=
  Subtype.ext (by simp [radial, anglePoint])

theorem norm_radial (x θ : ℝ) : ‖(radial x θ : ℂ)‖ = (1 + |x|)⁻¹ := by
  change ‖(1 + |x|)⁻¹ • (Circle.exp θ : ℂ)‖ = _
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |x|),
    Circle.norm_coe, mul_one]

theorem norm_radial_lt {x : ℝ} (hx : x ≠ 0) (θ : ℝ) : ‖(radial x θ : ℂ)‖ < 1 := by
  rw [norm_radial]
  exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (abs_pos.2 hx))

theorem radial_inj {x x' θ θ' : ℝ} (h : radial x θ = radial x' θ') :
    |x| = |x'| ∧ anglePoint θ = anglePoint θ' := by
  have hn : (1 + |x|)⁻¹ = (1 + |x'|)⁻¹ := by rw [← norm_radial x θ, ← norm_radial x' θ', h]
  have hx : |x| = |x'| := add_left_cancel (inv_injective hn)
  have : (1 + |x|)⁻¹ • (Circle.exp θ : ℂ) = (1 + |x'|)⁻¹ • (Circle.exp θ' : ℂ) :=
    congrArg Subtype.val h
  rw [hx] at this
  exact ⟨hx, Subtype.ext (smul_right_injective ℂ (by positivity) this :)⟩

theorem continuous_radial : Continuous fun p : ℝ × ℝ => radial p.1 p.2 :=
  (((continuous_const.add continuous_fst.abs).inv₀ fun p =>
    (add_pos_of_pos_of_nonneg one_pos (abs_nonneg p.1)).ne').smul
    (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_snd))).subtype_mk _

/-- The collar of the arc of mid angle `a` and length `c`, read on all of space. -/
def sidePoint (a c : ℝ) (v : E3) : closedBall (0 : ℂ) 1 × I :=
  (radial (v 0) (a + c * squash (v 1)), lineHeight (v 2))

theorem continuous_sidePoint (a c : ℝ) : Continuous (sidePoint a c) :=
  (continuous_radial.comp ((show Continuous fun v : E3 => v 0 by fun_prop).prodMk
    (continuous_const.add (continuous_const.mul (continuous_squash.comp (by fun_prop)))))).prodMk
    (continuous_lineHeight.comp (by fun_prop))

/-- On the rim the collar is the arc. -/
theorem sidePoint_of_eq_zero {a b : ℝ} {v : E3} (hv : v 0 = 0) :
    sidePoint ((a + b) / 2) (b - a) v =
      (rimArc a b (lineHeight (v 1)), lineHeight (v 2)) := by
  refine Prod.ext ?_ rfl
  rw [sidePoint, hv, radial_zero]
  exact congrArg anglePoint (by simp only [lineHeight]; ring)

/-- The collar in the coordinates of the inside. -/
def sideMap (a c : ℝ) (v : E3) : E3 :=
  planeLine ((v 0)⁻¹ • (Circle.exp (a + c * squash (v 1)) : ℂ)) (v 2)

/-- The collar in the coordinates of the inside. -/
theorem sidePoint_eq_spacePoint (a c : ℝ) {v : E3} (hv : 0 < v 0) :
    sidePoint a c v = spacePoint (sideMap a c v) := by
  refine Prod.ext (Subtype.ext ?_) (by simp [sidePoint, spacePoint, sideMap])
  simp only [sidePoint, spacePoint, sideMap, planePart_planeLine, shrink, radial, smul_smul]
  congr 1
  rw [norm_smul, norm_inv, Circle.norm_coe, mul_one, Real.norm_of_nonneg hv.le, abs_of_pos hv]
  field_simp
  ring

/-- A sign put before a family. -/
def signed {Y : Type u} [TopologicalSpace Y] (s : Bool) (ν : ClassFamily 3 Y) : ClassFamily 3 Y :=
  bif s then ν else -ν

theorem signed_signed {Y : Type u} [TopologicalSpace Y] (a b : Bool) (ν : ClassFamily 3 Y) :
    signed a (signed b ν) = signed (a == b) ν := by
  cases a <;> cases b <;> simp [signed]

/-- Signs multiply under composition. -/
theorem carries_signed_comp {X Y Z : Type u} [TopologicalSpace X] [T1Space X] [TopologicalSpace Y]
    [T1Space Y] [TopologicalSpace Z] {μ : ClassFamily 3 X} {ν : ClassFamily 3 Y}
    {κ : ClassFamily 3 Z} {f : X → Y} {g : Y → Z} {x : X} {a b : Bool}
    (hf : Carries μ (signed a ν) f x) (hg : Carries ν (signed b κ) g (f x)) :
    Carries μ (signed (a == b) κ) (g ∘ f) x := by
  rw [← signed_signed]
  cases a
  · exact hf.comp hg.neg
  · exact hf.comp hg

/-- A map continuous and injective on an open preconnected set of space has one sign there. -/
theorem exists_carries_of_injOn {U : Set E3} (hU : IsOpen U) (hUc : IsPreconnected U)
    {g : E3 → E3} (hc : ContinuousOn g U) (hi : InjOn g U) :
    ∃ s, ∀ x : Space3.{u}, x.down ∈ U →
      Carries stdClass (signed s stdClass) (liftMap g) x := by
  have hemb : IsOpenEmbedding (U.domRestrict g) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc.domRestrict hi.injective
      fun V hV => ?_
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    rw [show U.domRestrict g '' (Subtype.val ⁻¹' W) = g '' (U ∩ W) by
      ext y; simp [Set.domRestrict, and_assoc, and_left_comm]]
    exact Brouwer.isOpen_image_of_injOn (hU.inter hW) (hc.mono inter_subset_left)
      (hi.mono inter_subset_left)
  rcases carries_or_carries_neg (isFamilyOn_stdClass_of_isOpen
      (hU.preimage continuous_uliftDown)) isFamilyOn_stdClass (isPreconnected_preimage_down hUc)
    (f := liftMap.{u} g) (Homeomorph.ulift.symm.isOpenEmbedding.comp
      (isOpenEmbedding_domRestrict_down hemb)) (mapsTo_univ _ _) with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

/-- An injective continuous map of space is an open embedding. -/
theorem isOpenEmbedding_of_injective {g : E3 → E3} (hc : Continuous g)
    (hi : Function.Injective g) : IsOpenEmbedding g :=
  .of_continuous_injective_isOpenMap hc hi fun _ hV =>
    Brouwer.isOpen_image_of_injOn hV hc.continuousOn hi.injOn

/-- A map whose square is the identity keeps or reverses, and conjugation by it keeps a
reversal. -/
theorem carries_conj {τ g : E3 → E3} (hτc : Continuous τ) (hτ : ∀ v, τ (τ v) = v)
    (hg : ∀ x : Space3.{u}, Carries stdClass (signed false stdClass) (liftMap g) x)
    (x : Space3.{u}) : Carries stdClass (signed false stdClass) (liftMap (τ ∘ g ∘ τ)) x := by
  obtain ⟨s, hs⟩ := exists_carries_of_injOn.{u} isOpen_univ isPreconnected_univ
    hτc.continuousOn (Function.LeftInverse.injective hτ).injOn
  have := carries_signed_comp (carries_signed_comp (hs x (mem_univ _)) (hg (liftMap τ x)))
    (hs (liftMap g (liftMap τ x)) (mem_univ _))
  rwa [show ((s == false) == s) = false by cases s <;> rfl] at this

/-- The coordinate `i` negated. -/
def flipCoord (i : Fin 3) (v : E3) : E3 :=
  WithLp.toLp 2 fun j => if j = i then -v j else v j

/-- Negating a coordinate reverses space. -/
theorem carries_flipCoord (i : Fin 3) (x : Space3.{u}) :
    Carries stdClass (signed false stdClass) (liftMap (flipCoord i)) x := by
  have h := carries_conj (τ := fun v : E3 => WithLp.toLp 2 fun j => v (Equiv.swap 0 i j))
    (g := reflect 3) (by fun_prop) (fun v => by ext j; simp) carries_reflect x
  convert h using 2
  funext v
  ext j
  simp only [Function.comp_apply, flipCoord]
  rcases eq_or_ne j i with rfl | hj
  · simp [reflect_apply_zero]
  · rcases eq_or_ne j 0 with rfl | hj0
    · simp [hj, reflect_apply_of_ne _ _ hj.symm]
    · simp [hj, Equiv.swap_apply_of_ne_of_ne hj0 hj, reflect_apply_of_ne _ _ hj0]

/-- The second coordinate stretched, linearly once squashed. -/
def axisStretch (t : ℝ) (v : E3) : E3 :=
  planeLine ⟨v 0, Real.tan (t * Real.arctan (v 1))⟩ (v 2)

theorem mul_arctan_mem {t : ℝ} (ht : |t| ≤ 1) (y : ℝ) :
    t * Real.arctan y ∈ Ioo (-(π / 2)) (π / 2) := by
  rw [mem_Ioo, ← abs_lt, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans_lt (abs_lt.2 (Real.arctan_mem_Ioo y))

theorem arctan_tan_mul {t : ℝ} (ht : |t| ≤ 1) (y : ℝ) :
    Real.arctan (Real.tan (t * Real.arctan y)) = t * Real.arctan y :=
  Real.arctan_tan (mul_arctan_mem ht y).1 (mul_arctan_mem ht y).2

theorem continuous_axisStretch {t : ℝ} (ht : |t| ≤ 1) : Continuous (axisStretch t) := by
  have h1 : Continuous fun v : E3 => Real.tan (t * Real.arctan (v 1)) :=
    Real.continuousOn_tan_Ioo.comp_continuous (by fun_prop) fun v => mul_arctan_mem ht (v 1)
  exact continuous_planeLine.comp ((show Continuous fun v : E3 =>
    (⟨v 0, Real.tan (t * Real.arctan (v 1))⟩ : ℂ) from
      (Complex.equivRealProdCLM.symm.continuous.comp
        ((show Continuous fun v : E3 => v 0 by fun_prop).prodMk h1)).congr fun v =>
          Complex.ext (by simp) (by simp)).prodMk (by fun_prop))

theorem axisStretch_injective {t : ℝ} (ht : |t| ≤ 1) (h0 : t ≠ 0) :
    Function.Injective (axisStretch t) := fun a b h => by
  obtain ⟨h1, h2⟩ := planeLine_inj.1 h
  have h3 : Real.arctan (a 1) = Real.arctan (b 1) := mul_left_cancel₀ h0 <| by
    have h4 := congrArg (fun w : ℂ => Real.arctan w.im) h1
    simpa only [arctan_tan_mul ht] using h4
  ext i
  fin_cases i
  · exact congrArg Complex.re h1
  · exact Real.arctan_injective h3
  · exact h2

/-- Stretches compose. -/
theorem axisStretch_axisStretch (t : ℝ) {t' : ℝ} (ht : |t'| ≤ 1) (v : E3) :
    axisStretch t (axisStretch t' v) = axisStretch (t * t') v := by
  simp [axisStretch, planeLine, arctan_tan_mul ht, mul_assoc]

/-- A stretch reverses space exactly when it turns the line over. -/
theorem carries_axisStretch {t : ℝ} (ht : |t| ≤ 1) (h0 : t ≠ 0) (x : Space3.{u}) :
    Carries stdClass (signed (decide (0 < t)) stdClass) (liftMap (axisStretch t)) x := by
  have hpos : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : Space3.{u},
      Carries stdClass (signed true stdClass) (liftMap (axisStretch t)) x := by
    intro t ht0 ht1 x
    have hr : |√t| ≤ 1 := by rw [abs_of_nonneg (Real.sqrt_nonneg t)]; exact Real.sqrt_le_one.2 ht1
    have h := carries_liftMap_comp_self.{u} (isOpenEmbedding_of_injective
      (continuous_axisStretch hr) (axisStretch_injective hr (Real.sqrt_ne_zero'.2 ht0))) x
    rwa [show axisStretch √t ∘ axisStretch √t = axisStretch t from funext fun v => by
      rw [Function.comp_apply, axisStretch_axisStretch _ hr, Real.mul_self_sqrt ht0.le]] at h
  rcases lt_or_gt_of_ne h0 with hlt | hgt
  · rw [decide_eq_false hlt.not_gt]
    have h := carries_signed_comp (carries_flipCoord 1 x)
      (hpos (-t) (neg_pos.2 hlt) (neg_le_abs t |>.trans ht) (liftMap (flipCoord 1) x))
    rwa [show liftMap.{u} (axisStretch (-t)) ∘ liftMap (flipCoord 1) = liftMap (axisStretch t) from
      funext fun v => congrArg ULift.up (by
        simp [axisStretch, flipCoord, liftMap, planeLine, Real.arctan_neg])] at h
  · rw [decide_eq_true hgt]
    exact hpos t hgt (le_of_abs_le ht) x

/-- The disc turned. -/
def turnPlane (a : ℝ) (v : E3) : E3 :=
  planeLine (Circle.exp a * planePart v) (v 2)

/-- A turn keeps space. -/
theorem carries_turnPlane (a : ℝ) (x : Space3.{u}) :
    Carries stdClass (signed true stdClass) (liftMap (turnPlane a)) x := by
  have hc : Continuous (turnPlane (a / 2)) := continuous_planeLine.comp
    ((continuous_const.mul continuous_planePart).prodMk (by fun_prop))
  have hi : Function.Injective (turnPlane (a / 2)) := fun v w h => by
    obtain ⟨h1, h2⟩ := planeLine_inj.1 h
    rw [← planeLine_planePart v, ← planeLine_planePart w, h2,
      mul_left_cancel₀ (Circle.coe_ne_zero _) h1]
  have h := carries_liftMap_comp_self.{u} (isOpenEmbedding_of_injective hc hi) x
  rwa [show turnPlane (a / 2) ∘ turnPlane (a / 2) = turnPlane a from funext fun v => by
    simp only [Function.comp_apply, turnPlane, planePart_planeLine, planeLine_two, ← mul_assoc,
      ← Circle.coe_mul, ← Circle.exp_add, add_halves]] at h

/-- The half space. -/
theorem isOpen_halfSpace : IsOpen {v : E3 | 0 < v 0} :=
  isOpen_lt continuous_const (show Continuous fun v : E3 => v 0 by fun_prop)

/-- The collar of the standard arc is continuous and injective on the half space. -/
theorem continuousOn_sideMap_and_injOn :
    ContinuousOn (sideMap 0 (2 * π)) {v | 0 < v 0} ∧
      InjOn (sideMap 0 (2 * π)) {v | 0 < v 0} := by
  constructor
  · refine continuous_planeLine.comp_continuousOn
      (ContinuousOn.prodMk ?_ (show Continuous fun v : E3 => v 2 by fun_prop).continuousOn)
    exact (ContinuousOn.inv₀ (show Continuous fun v : E3 => v 0 by fun_prop).continuousOn
      fun v hv => (ne_of_gt hv)).smul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_const.add
        (continuous_const.mul (continuous_squash.comp (by fun_prop)))))).continuousOn
  · intro v hv w hw h
    obtain ⟨h1, h2⟩ := planeLine_inj.1 h
    have hn := congrArg (‖·‖) h1
    simp only [norm_smul, Circle.norm_coe, mul_one, norm_inv, inv_inj,
      Real.norm_of_nonneg (le_of_lt (show (0 : ℝ) < v 0 from hv)),
      Real.norm_of_nonneg (le_of_lt (show (0 : ℝ) < w 0 from hw))] at hn
    rw [hn, smul_right_inj (inv_ne_zero (ne_of_gt hw))] at h1
    have h3 : squash (v 1) = squash (w 1) := by
      have := injOn_anglePoint (-π) ?_ ?_ (Subtype.ext h1)
      · exact mul_left_cancel₀ Real.two_pi_pos.ne' (by simpa using this)
      all_goals
        constructor <;>
          nlinarith [squash_mem (v 1) |>.1, squash_mem (v 1) |>.2, squash_mem (w 1) |>.1,
            squash_mem (w 1) |>.2, Real.pi_pos]
    ext i
    fin_cases i
    · exact hn
    · exact squash_injective h3
    · exact h2

/-- **The sign of the collar of an arc**: it is that of the standard collar, turned over when the
angle falls along the arc. -/
theorem exists_carries_sideMap :
    ∃ s₀ : Bool, ∀ a c : ℝ, c ≠ 0 → |c| < 2 * π → ∀ x : Space3.{u}, 0 < x.down 0 →
      Carries stdClass (signed (s₀ == decide (0 < c)) stdClass) (liftMap (sideMap a c)) x := by
  obtain ⟨s₀, hs⟩ := exists_carries_of_injOn.{u} isOpen_halfSpace
    (show Convex ℝ {v : E3 | 0 < v 0} from
      (convex_Ioi (0 : ℝ)).linear_preimage (EuclideanSpace.proj (0 : Fin 3)).toLinearMap
      ).isPreconnected continuousOn_sideMap_and_injOn.1 continuousOn_sideMap_and_injOn.2
  refine ⟨s₀, fun a c hc hlt x hx => ?_⟩
  set t := c / (2 * π) with htdef
  have ht : |t| ≤ 1 := by
    rw [htdef, abs_div, abs_of_pos Real.two_pi_pos, div_le_one Real.two_pi_pos]
    exact hlt.le
  have hpos : (0 < t) ↔ (0 < c) := div_pos_iff_of_pos_right Real.two_pi_pos
  have h := carries_signed_comp (carries_signed_comp
    (carries_axisStretch ht (div_ne_zero hc Real.two_pi_pos.ne') x)
    (hs (liftMap (axisStretch t) x) (show 0 < (axisStretch t x.down) 0 by
      simpa [axisStretch, planeLine])))
    (carries_turnPlane a _)
  rw [show decide (0 < t) = decide (0 < c) from decide_eq_decide.2 hpos,
    show (((decide (0 < c)) == s₀) == true) = (s₀ == decide (0 < c)) by
      cases s₀ <;> cases decide (0 < c) <;> rfl] at h
  convert h using 1
  refine funext fun v => congrArg ULift.up ?_
  simp only [sideMap, turnPlane, Circle.exp_add, Circle.coe_mul]
  refine congrArg₂ planeLine ?_ rfl
  have h0 : axisStretch t v.down 0 = v.down 0 := by simp [axisStretch, planeLine]
  have h1 : 0 + 2 * π * squash (axisStretch t v.down 1) = c * squash (v.down 1) := by
    have : axisStretch t v.down 1 = Real.tan (t * Real.arctan (v.down 1)) := by
      simp [axisStretch, planeLine]
    rw [this, squash, squash, arctan_tan_mul ht, htdef, zero_add]
    field_simp
  change _ = (Circle.exp a : ℂ) * planePart (sideMap 0 (2 * π) (axisStretch t v.down))
  rw [sideMap, planePart_planeLine, h0, h1, mul_smul_comm]

end SkeinStructure.Guts

end
