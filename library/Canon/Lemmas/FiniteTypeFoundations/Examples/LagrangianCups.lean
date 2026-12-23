/-
Lagrangian cobordisms with one end of genus one.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.NotLagrangian

/-!
# Lagrangian cobordisms between the square and the torus

The identity of the handlebody of genus one is homotopic to a map to a circle on its surface: the
longer loop over the handle, closed up on the square.  So the handlebody is a Lagrangian cobordism
from `F₁` to `F₀`, and, turned over with its surface parametrised by the turn of the band, one from
`F₀` to `F₁` which carries the Lagrangian of `F₁` onto its first homology.

## Main results

* `FiniteTypeFoundations.exists_circle_handlebody_one`.
* `FiniteTypeFoundations.exists_lagrangian_cap`, `FiniteTypeFoundations.exists_lagrangian_cup`.
-/

open Set Topology SingularHomology

noncomputable section

namespace FiniteTypeFoundations

open HandleTwist Windings

/-- The plane coordinates of the map to the loop: the point pushed to height at least zero and to
first coordinate at most `1/3`, then outwards to radius at most `1/3`. -/
def cupRadial (q : Space) : ℝ × ℝ :=
  let x := max (-(1 / 3)) (min (1 / 3) (q 0))
  let z := max 0 (q 2)
  let R := max (√(x ^ 2 + z ^ 2)) (1 / 6)
  (x / (3 * R), z / (3 * R))

/-- The depth at which the map to the loop meets the square. -/
def cupDepth (q : Space) : ℝ :=
  -√(1 / 9 - (cupRadial q).1 ^ 2 - (cupRadial q).2 ^ 2)

/-- A map of the handlebody of genus one to the longer loop on its surface, homotopic to the
identity of the handlebody.  It is no retraction: it moves points of the loop on the square. -/
def toCupLoop (q : Space) : Space :=
  !₂[(cupRadial q).1, cupDepth q, (cupRadial q).2]

theorem continuous_toCupLoop : Continuous toCupLoop := by
  have h : Continuous cupRadial := by
    unfold cupRadial
    exact Continuous.prodMk (Continuous.div (by fun_prop) (by fun_prop) fun q => by positivity)
      (Continuous.div (by fun_prop) (by fun_prop) fun q => by positivity)
  unfold toCupLoop cupDepth
  fun_prop

theorem handleCoord_one (i : Fin 1) (q : Space) : handleCoord 1 i q = q 0 := by
  rw [Subsingleton.elim i 0]
  simp [handleCoord]

theorem coreDistSq_one (i : Fin 1) (q : Space) :
    coreDistSq 1 i q = (√(q 0 ^ 2 + q 2 ^ 2) - 1 / 4) ^ 2 + q 1 ^ 2 := by
  rw [coreDistSq, handleCoord_one]

theorem cupRadial_spec (q : Space) :
    (cupRadial q).1 ^ 2 + (cupRadial q).2 ^ 2 ≤ 1 / 9 ∧ 0 ≤ (cupRadial q).2 := by
  unfold cupRadial
  simp only
  generalize max (-(1 / 3)) (min (1 / 3) (q 0)) = x
  have hz : 0 ≤ max 0 (q 2) := le_max_left _ _
  generalize max 0 (q 2) = z at hz
  have hR : 0 < max (√(x ^ 2 + z ^ 2)) (1 / 6) := lt_max_of_lt_right (by norm_num)
  refine ⟨?_, div_nonneg hz (by positivity)⟩
  rw [div_pow, div_pow, ← add_div, div_le_iff₀ (by positivity)]
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left (√(x ^ 2 + z ^ 2)) (1 / 6)) 2
  rw [Real.sq_sqrt (by positivity)] at h
  linarith

theorem cupRadial_tube {q : Space} (hz : 0 ≤ q 2) (i : Fin 1)
    (hq : coreDistSq 1 i q ≤ (1 / 12) ^ 2) :
    1 / 6 ≤ √(q 0 ^ 2 + q 2 ^ 2) ∧
      cupRadial q = (q 0 / (3 * √(q 0 ^ 2 + q 2 ^ 2)), q 2 / (3 * √(q 0 ^ 2 + q 2 ^ 2))) := by
  rw [coreDistSq_one] at hq
  set r := √(q 0 ^ 2 + q 2 ^ 2) with hr
  have h := abs_le.1 (abs_le_of_sq_le_sq (le_of_add_le_of_nonneg_left hq (sq_nonneg _))
    (by norm_num : (0 : ℝ) ≤ 1 / 12))
  have hx : |q 0| ≤ r := hr ▸ Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hx' := abs_le.1 hx
  refine ⟨by linarith, ?_⟩
  unfold cupRadial
  simp only
  rw [min_eq_right (by linarith), max_eq_right (by linarith : -(1 / 3) ≤ q 0), max_eq_right hz,
    ← hr, max_eq_left (by linarith : 1 / 6 ≤ r)]

/-- A point of the handlebody above the square lies in the tube. -/
theorem exists_tube_of_pos {q : Space} (hq : q ∈ standardHandlebody 1) (h : 0 < q 2) :
    ∃ i : Fin 1, coreDistSq 1 i q ≤ (1 / 12) ^ 2 := by
  rcases hq.2.2 with h' | ⟨-, h'⟩
  · exact absurd h'.2 (not_le.2 h)
  · exact h'

theorem cupRadial_of_nonpos {q : Space} (h : q 2 ≤ 0) : (cupRadial q).2 = 0 := by
  simp [cupRadial, max_eq_left h]

theorem cupRadial_of_pos {q : Space} (hq : q ∈ standardHandlebody 1) (h : 0 < q 2) :
    1 / 6 ≤ √(q 0 ^ 2 + q 2 ^ 2) ∧ (cupRadial q).1 ^ 2 + (cupRadial q).2 ^ 2 = 1 / 9 := by
  obtain ⟨i, hi⟩ := exists_tube_of_pos hq h
  obtain ⟨h6, e⟩ := cupRadial_tube h.le i hi
  refine ⟨h6, ?_⟩
  rw [e]
  simp only
  rw [div_pow, div_pow, ← add_div, div_eq_iff (by positivity), mul_pow,
    Real.sq_sqrt (by positivity)]
  ring

theorem toCupLoop_mem {q : Space} (hq : q ∈ standardHandlebody 1) :
    toCupLoop q ∈ standardSurface 1 := by
  obtain ⟨h, hz⟩ := cupRadial_spec q
  set a := (cupRadial q).1 with ha
  set b := (cupRadial q).2 with hb
  have hd : cupDepth q ^ 2 = 1 / 9 - a ^ 2 - b ^ 2 := by
    rw [cupDepth, neg_sq, Real.sq_sqrt (by linarith)]
  have hs : (toCupLoop q) 0 = a ∧ (toCupLoop q) 1 = cupDepth q ∧ (toCupLoop q) 2 = b :=
    ⟨rfl, rfl, rfl⟩
  refine ⟨?_, ?_, by rw [hs.2.2]; exact hz, ?_⟩
  · rw [hs.1]; exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · rw [hs.2.1]; exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · rcases le_or_gt (q 2) 0 with h2 | h2
    · have hb0 : b = 0 := cupRadial_of_nonpos h2
      refine Or.inl ⟨by rw [hs.2.2, hb0], fun i => ?_⟩
      rw [coreDistSq_one, hs.1, hs.2.1, hs.2.2, hd, hb0, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq_eq_abs]
      have ha' : |a| ≤ 1 / 3 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
      nlinarith [sq_abs a]
    · refine Or.inr ⟨0, ?_⟩
      have key := (cupRadial_of_pos hq h2).2
      rw [coreDistSq_one, hs.1, hs.2.1, hs.2.2, hd, key,
        show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith

/-- The straight homotopy to the map to the loop stays in the handlebody. -/
theorem lineMap_mem {q : Space} (hq : q ∈ standardHandlebody 1) (t : unitInterval) :
    (1 - (t : ℝ)) • q + (t : ℝ) • toCupLoop q ∈ standardHandlebody 1 := by
  have hF := toCupLoop_mem hq
  have h0 := t.2.1
  have h1 := t.2.2
  set p := toCupLoop q with hp
  have hab : ∀ l, |((1 - (t : ℝ)) • q + (t : ℝ) • p) l| ≤ (1 - t) * |q l| + t * |p l| := fun l => by
    refine le_of_eq_of_le ?_ ((abs_add_le ((1 - (t : ℝ)) * q l) ((t : ℝ) * p l)).trans_eq ?_)
    · simp
    · rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)]
  refine ⟨(hab 0).trans (by nlinarith [hq.1, hF.1]), (hab 1).trans (by nlinarith [hq.2.1, hF.2.1]), ?_⟩
  rcases le_or_gt (q 2) 0 with h2 | h2
  · have hb0 : p 2 = 0 := cupRadial_of_nonpos h2
    have hlow : -2 ≤ q 2 := by
      rcases hq.2.2 with h | ⟨h, -⟩
      · exact h.1
      · linarith
    refine Or.inl ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb0, mul_zero, add_zero, mem_Icc]
    constructor <;> nlinarith
  · obtain ⟨i, hi⟩ := exists_tube_of_pos hq h2
    obtain ⟨h6, e⟩ := cupRadial_tube h2.le i hi
    have hd : p 1 = 0 := by
      show -√(1 / 9 - (cupRadial q).1 ^ 2 - (cupRadial q).2 ^ 2) = 0
      rw [neg_eq_zero, Real.sqrt_eq_zero']
      linarith [(cupRadial_of_pos hq h2).2]
    set r := √(q 0 ^ 2 + q 2 ^ 2) with hr
    set l := (1 - (t : ℝ)) + t / (3 * r) with hl
    have hl0 : 0 ≤ l := by
      have : 0 ≤ (t : ℝ) / (3 * r) := div_nonneg h0 (by linarith)
      linarith
    have e0 : ((1 - (t : ℝ)) • q + (t : ℝ) • p) 0 = l * q 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show p 0 = q 0 / (3 * r) from congrArg Prod.fst e, hl]
      ring
    have e1 : ((1 - (t : ℝ)) • q + (t : ℝ) • p) 1 = (1 - t) * q 1 := by
      simp [hd]
    have e2 : ((1 - (t : ℝ)) • q + (t : ℝ) • p) 2 = l * q 2 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show p 2 = q 2 / (3 * r) from congrArg Prod.snd e, hl]
      ring
    have er : √((l * q 0) ^ 2 + (l * q 2) ^ 2) = (1 - t) * r + t / 3 := by
      rw [show (l * q 0) ^ 2 + (l * q 2) ^ 2 = l ^ 2 * (q 0 ^ 2 + q 2 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl0, ← hr, hl, add_mul]
      congr 1
      field_simp
    refine Or.inr ⟨by rw [e2]; positivity, i, ?_⟩
    rw [coreDistSq_one, e0, e1, e2, er]
    rw [coreDistSq_one, ← hr] at hi
    nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (r - 1 / 3)),
      mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (q 1))]

/-- The loop over the handle, closed up on the square, at a point of the circle. -/
def cupLoop (ζ : Circle) : Space :=
  !₂[(ζ : ℂ).re / 3, min 0 ((ζ : ℂ).im / 3), max 0 ((ζ : ℂ).im / 3)]

theorem cupLoop_mem (ζ : Circle) : cupLoop ζ ∈ standardSurface 1 := by
  have h : (ζ : ℂ).re ^ 2 + (ζ : ℂ).im ^ 2 = 1 := by
    rw [← Circle.normSq_coe ζ, Complex.normSq_apply]
    ring
  set a := (ζ : ℂ).re with ha
  set b := (ζ : ℂ).im with hb
  have e0 : cupLoop ζ 0 = a / 3 := rfl
  have e1 : cupLoop ζ 1 = min 0 (b / 3) := rfl
  have e2 : cupLoop ζ 2 = max 0 (b / 3) := rfl
  have ha' : |a| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hb' : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  refine ⟨?_, ?_, by rw [e2]; exact le_max_left _ _, ?_⟩
  · rw [e0, abs_div]; norm_num; linarith
  · rw [e1]
    exact abs_le.2 ⟨le_min (by norm_num) (by linarith [hb'.1]), (min_le_left _ _).trans zero_le_one⟩
  · rcases le_or_gt b 0 with h2 | h2
    · refine Or.inl ⟨by rw [e2]; exact max_eq_left (by linarith), fun i => ?_⟩
      rw [coreDistSq_one, e0, e1, e2, max_eq_left (by linarith), min_eq_right (by linarith),
        zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      nlinarith [sq_abs a]
    · refine Or.inr ⟨0, ?_⟩
      rw [coreDistSq_one, e0, e1, e2, max_eq_right (by linarith), min_eq_left (by linarith),
        show (a / 3) ^ 2 + (b / 3) ^ 2 = (1 / 3) ^ 2 by linear_combination (1 / 9 : ℝ) * h,
        Real.sqrt_sq (by norm_num)]
      norm_num

/-- Where the map to the loop has positive height it has no depth. -/
theorem cupDepth_eq_zero {q : Space} (hq : q ∈ standardHandlebody 1) :
    (cupRadial q).2 = 0 ∨ cupDepth q = 0 := by
  rcases le_or_gt (q 2) 0 with h | h
  · exact Or.inl (cupRadial_of_nonpos h)
  · refine Or.inr ?_
    rw [cupDepth, neg_eq_zero, Real.sqrt_eq_zero']
    linarith [(cupRadial_of_pos hq h).2]

/-- The point of the circle over which the map to the loop lies. -/
def cupAngle (q : Space) : ℂ :=
  (3 * (cupRadial q).1 : ℝ) + (3 * ((cupRadial q).2 + cupDepth q) : ℝ) * Complex.I

theorem cupAngle_norm {q : Space} (hq : q ∈ standardHandlebody 1) : ‖cupAngle q‖ = 1 := by
  have hd : cupDepth q ^ 2 = 1 / 9 - (cupRadial q).1 ^ 2 - (cupRadial q).2 ^ 2 := by
    rw [cupDepth, neg_sq, Real.sq_sqrt (by linarith [(cupRadial_spec q).1])]
  have h0 : (cupRadial q).2 * cupDepth q = 0 := by
    rcases cupDepth_eq_zero hq with h | h <;> simp [h]
  rw [cupAngle, Complex.norm_add_mul_I, Real.sqrt_eq_one]
  linear_combination (9 : ℝ) * hd + (18 : ℝ) * h0

/-- **The identity of the handlebody of genus one passes through a circle on its surface**, up to
homotopy. -/
theorem exists_circle_handlebody_one :
    ∃ (σ : C(Circle, standardSurface 1)) (ρ : C(standardHandlebody 1, Circle)),
      (((handlebodyInclusion 1).comp σ).comp ρ).Homotopic (ContinuousMap.id _) := by
  have hc := continuous_toCupLoop
  have hsc : Continuous cupLoop := by unfold cupLoop; fun_prop
  let σ : C(Circle, standardSurface 1) :=
    ⟨fun ζ => ⟨cupLoop ζ, cupLoop_mem ζ⟩, hsc.subtype_mk _⟩
  have hw : Continuous cupAngle := by
    have h0 : Continuous fun q => toCupLoop q 0 := (PiLp.continuous_apply 2 _ 0).comp hc
    have h1 : Continuous fun q => toCupLoop q 1 := (PiLp.continuous_apply 2 _ 1).comp hc
    have h2 : Continuous fun q => toCupLoop q 2 := (PiLp.continuous_apply 2 _ 2).comp hc
    exact (Complex.continuous_ofReal.comp (continuous_const.mul h0)).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul (h2.add h1))).mul continuous_const)
  let ρ : C(standardHandlebody 1, Circle) :=
    ⟨fun q => ⟨cupAngle q, mem_sphere_zero_iff_norm.2 (cupAngle_norm q.2)⟩,
      (hw.comp continuous_subtype_val).subtype_mk _⟩
  have hσρ : ∀ q : standardHandlebody 1, (σ (ρ q) : Space) = toCupLoop q := fun q => by
    have hd : cupDepth (q : Space) ≤ 0 := neg_nonpos.2 (Real.sqrt_nonneg _)
    have hb := (cupRadial_spec (q : Space)).2
    show cupLoop (ρ q) = _
    ext l
    have hre : ((ρ q : Circle) : ℂ).re = 3 * (cupRadial (q : Space)).1 := by
      show (cupAngle (q : Space)).re = _
      simp [cupAngle]
    have him : ((ρ q : Circle) : ℂ).im = 3 * ((cupRadial (q : Space)).2 + cupDepth (q : Space)) := by
      show (cupAngle (q : Space)).im = _
      simp [cupAngle]
    rcases cupDepth_eq_zero q.2 with h | h <;> fin_cases l <;>
      simp [cupLoop, toCupLoop, hre, him, h, hd, hb]
  refine ⟨σ, ρ, ContinuousMap.Homotopic.symm ⟨⟨⟨fun p =>
    ⟨(1 - (p.1 : ℝ)) • (p.2 : Space) + (p.1 : ℝ) • toCupLoop p.2, lineMap_mem p.2.2 p.1⟩,
      by fun_prop⟩, fun q => Subtype.ext (by simp), fun q => Subtype.ext ?_⟩⟩⟩
  simp [← hσρ]
  rfl

/-- The map of a composite in first homology, at a class. -/
theorem firstHomologyMap_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (u : C(Y, Z)) (v : C(X, Y)) (x : firstHomology X) :
    firstHomologyMap (u.comp v) x = firstHomologyMap u (firstHomologyMap v x) :=
  integralH1.map_comp_apply u v x

/-- Homotopic maps agree in first homology. -/
theorem firstHomologyMap_eq_of_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {u v : C(X, Y)} (h : u.Homotopic v) : firstHomologyMap u = firstHomologyMap v :=
  integralH1.map_eq_of_homotopic h

/-- A winding which extends over the handlebody factors through its first homology. -/
theorem exists_winding_factor {g : ℕ} (G : C(standardHandlebody g, Circle)) :
    ∃ W : firstHomology (standardHandlebody g) →ₗ[ℤ] ℤ,
      ∀ x, winding (G.comp (handlebodyInclusion g)) x =
        W (firstHomologyMap (handlebodyInclusion g) x) := by
  refine ⟨(Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))).toLinearMap ∘ₗ
    firstHomologyMap G, fun x => ?_⟩
  show (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ)))
      (firstHomologyMap (G.comp (handlebodyInclusion g)) x) =
    (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ)))
      (firstHomologyMap G (firstHomologyMap (handlebodyInclusion g) x))
  rw [firstHomologyMap_comp_apply]

/-- The identity acts as the identity in first homology. -/
theorem firstHomologyMap_id {X : Type} [TopologicalSpace X] :
    firstHomologyMap (ContinuousMap.id X) = LinearMap.id :=
  integralH1.map_id

/-- The first homology of the handlebody of genus one comes from its surface, and is the multiples
of one class. -/
theorem exists_generator_handlebody_one :
    ∃ a : firstHomology (standardSurface 1), ∀ y : firstHomology (standardHandlebody 1),
      ∃ n : ℤ, n • firstHomologyMap (handlebodyInclusion 1) a = y := by
  obtain ⟨σ, ρ, hh⟩ := exists_circle_handlebody_one
  let e : firstHomology Circle ≃ₗ[ℤ] ℤ :=
    Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))
  refine ⟨firstHomologyMap σ (e.symm 1), fun y => ⟨e (firstHomologyMap ρ y), ?_⟩⟩
  have h := LinearMap.congr_fun (firstHomologyMap_eq_of_homotopic hh) y
  rw [firstHomologyMap_comp_apply, firstHomologyMap_comp_apply, firstHomologyMap_id] at h
  refine Eq.trans ?_ h
  show e (firstHomologyMap ρ y) •
      firstHomologyMap (handlebodyInclusion 1) (firstHomologyMap σ (e.symm 1)) = _
  rw [← map_zsmul, ← map_zsmul, ← map_zsmul, smul_eq_mul, mul_one]
  exact congrArg (fun z => firstHomologyMap (handlebodyInclusion 1) (firstHomologyMap σ z))
    (e.symm_apply_apply _)

/-- **The handlebody of genus one is a Lagrangian cobordism** from `F₁` to `F₀`, in which the two
ends do not play the same part: the bottom and the top Lagrangian do not fill the homology. -/
theorem exists_lagrangian_cap :
    ∃ M : Cobordism 1 0, M.IsLagrangian ∧
      LinearMap.range (firstHomologyMap M.bottom) ⊔
        (surfaceLagrangian 1).map (firstHomologyMap M.top) ≠ ⊤ := by
  obtain ⟨M, e, he⟩ := exists_capCobordism 1
  have h0 := subsingleton_firstHomology_surface_zero
  obtain ⟨a, ha⟩ := exists_generator_handlebody_one
  let E : C(M.carrier, standardHandlebody 1) := ⟨e, e.continuous⟩
  have hE : Function.Bijective (firstHomologyMap E) :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso
      (AlgebraicTopology.singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 e).hom
  have ht : ∀ x, firstHomologyMap E (firstHomologyMap M.top x) =
      firstHomologyMap (handlebodyInclusion 1) x := fun x => by
    rw [← firstHomologyMap_comp_apply,
      show E.comp M.top = handlebodyInclusion 1 from ContinuousMap.ext fun p =>
        Subtype.ext ((he _).trans (add_sub_cancel_right (p : Space) vertical))]
  have hA : (surfaceLagrangian 1).map (firstHomologyMap M.top) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hE.1 ((ht x).trans (Eq.trans hx (map_zero _).symm))
  have hbot : LinearMap.range (firstHomologyMap M.bottom) = ⊥ :=
    LinearMap.range_eq_bot.2 (LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero]; rfl)
  refine ⟨M, ⟨?_, hA.trans_le bot_le⟩, ?_⟩
  · refine eq_top_iff.2 fun y _ => Submodule.mem_sup_right ?_
    obtain ⟨n, hn⟩ := ha (firstHomologyMap E y)
    refine ⟨n • a, hE.1 ((ht _).trans (Eq.trans ?_ hn))⟩
    exact map_zsmul _ n a
  · rw [hbot, hA, bot_sup_eq]
    intro h
    obtain ⟨G, hG⟩ := exists_extension_alongMap (0 : Fin 1)
    have hp : firstHomologyMap M.top (parallelClass (0 : Fin 1)) = 0 :=
      (Submodule.eq_bot_iff _).1 h.symm _ trivial
    have hp' : parallelClass (0 : Fin 1) ∈ surfaceLagrangian 1 :=
      (ht _).symm.trans ((congrArg _ hp).trans (map_zero _))
    have h1 := winding_alongMap_eq_zero 0 hp'
    rw [along_parallelClass, if_pos rfl] at h1
    norm_num at h1

/-- **A Lagrangian cobordism from `F₀` to `F₁`**: the handlebody turned over, its surface
parametrised by the turn of the band.  The Lagrangian at the bottom is not killed. -/
theorem exists_lagrangian_cup :
    ∃ M : Cobordism 0 1, M.IsLagrangian ∧
      ¬ (surfaceLagrangian 1).map (firstHomologyMap M.bottom) ≤
        (surfaceLagrangian 0).map (firstHomologyMap M.top) := by
  obtain ⟨N, e, he⟩ := exists_capCobordism 1
  obtain ⟨B, hoff, hband⟩ := exists_bandTurn 1
  obtain ⟨N', e', ht', -⟩ := exists_reparametrised N B fun x hx => hoff x (rim_mem_offBand hx)
  obtain ⟨M, e'', -, hb⟩ := exists_turnedOver N'
  have h0 := subsingleton_firstHomology_surface_zero
  let φ : C(standardSurface 1, standardSurface 1) := ⟨B, B.continuous⟩
  let k : M.carrier ≃ₜ standardHandlebody 1 := e''.symm.trans (e'.symm.trans e)
  let K : C(M.carrier, standardHandlebody 1) := ⟨k, k.continuous⟩
  have hK : Function.Bijective (firstHomologyMap K) :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso
      (AlgebraicTopology.singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 k).hom
  have hKb : K.comp M.bottom = (handlebodyInclusion 1).comp φ :=
    ContinuousMap.ext fun x => Subtype.ext (by
      show (e (e'.symm (e''.symm (M.bottom x))) : Space) = B x
      rw [hb, e''.symm_apply_apply, ht', e'.symm_apply_apply]
      exact (he _).trans (add_sub_cancel_right _ vertical))
  set α := meridianClass (0 : Fin 1)
  have hα : α ∈ surfaceLagrangian 1 := firstHomologyMap_handlebodyInclusion_meridianClass 0
  obtain ⟨a, ha⟩ := exists_generator_handlebody_one
  set L := firstHomologyMap (handlebodyInclusion 1) a with hL
  obtain ⟨m, hm⟩ := ha (firstHomologyMap ((handlebodyInclusion 1).comp φ) α)
  obtain ⟨G, hG⟩ := exists_extension_alongMap (0 : Fin 1)
  obtain ⟨W, hW⟩ := exists_winding_factor G
  rw [hG] at hW
  have hwm : m * winding (alongMap (0 : Fin 1)) a = 1 := by
    rw [hW, ← smul_eq_mul, ← map_zsmul W, hm, firstHomologyMap_comp_apply, ← hW,
      ← winding_comp_apply]
    exact winding_bandTurn_meridianClass (0 : Fin 1) hoff hband
  have hmm : m * m = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hwm with h | h <;> rw [h] <;> norm_num
  have hz : ∀ y, y ∈ (surfaceLagrangian 1).map (firstHomologyMap M.bottom) := fun y => by
    obtain ⟨n, hn⟩ := ha (firstHomologyMap K y)
    refine ⟨(n * m) • α, zsmul_mem hα (n * m), hK.1 ?_⟩
    show firstHomologyMap K (firstHomologyMap M.bottom ((n * m) • α)) = _
    rw [← firstHomologyMap_comp_apply, hKb, map_zsmul, ← hm, ← hn, ← mul_smul, mul_assoc, hmm,
      mul_one]
  refine ⟨M, ⟨eq_top_iff.2 fun y _ => Submodule.mem_sup_left (hz y), ?_⟩, fun h => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  · obtain ⟨x, -, hx⟩ := h ⟨α, hα, rfl⟩
    rw [Subsingleton.elim x 0, map_zero] at hx
    have hz0 : firstHomologyMap ((handlebodyInclusion 1).comp φ) α = 0 := by
      rw [← hKb, firstHomologyMap_comp_apply]
      exact (congrArg _ hx.symm).trans (map_zero _)
    have hL0 : m • L = 0 := hm.trans hz0
    have h1 : (m * winding (alongMap (0 : Fin 1)) a) = 0 := by
      rw [hW, ← smul_eq_mul, ← map_zsmul W]
      exact (congrArg W hL0).trans (map_zero W)
    omega

end FiniteTypeFoundations

end
