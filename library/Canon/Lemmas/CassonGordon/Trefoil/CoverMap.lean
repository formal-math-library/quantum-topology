/-
The torus bundle maps onto the double branched cover of the trefoil.
-/
import Canon.Lemmas.CassonGordon.BranchedCover.RootCoverSmooth
import Canon.Lemmas.CassonGordon.Trefoil.FlatQuotients
import Canon.Lemmas.CassonGordon.Trefoil.KnotModel
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The bundle and the double branched cover

With `p` three times divided by `1 - ω` and `ζ` the time, the triples `(ζ³, b ζ³ ℘′ p, a ζ² ℘ p)`
solve `X² + z² + w³ = 0` and are invariant under the deck transformations.  Scaled onto the
sphere they identify the bundle off the circle over the origin with the double cover of the
sphere branched along the trefoil, off the branch circle.

## Main definitions

* `Knot.CassonGordon.Hex.Cover`, `Knot.CassonGordon.Hex.isogeny`, `Knot.CassonGordon.Hex.core`,
  `Knot.CassonGordon.Hex.coverPoint`.

## Main results

* `Knot.CassonGordon.Hex.exists_coverDiffeomorph`: the identification.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff PeriodPair Real
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj proj_surjective matrixMap latticeMap contMDiff_of_comp_proj)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The double cover of the sphere branched along the trefoil. -/
abbrev Cover : Type := cutOut.rootCover 2

/-- The matrix of multiplication by `1 - ω`. -/
def isogenyMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; -1, 2]

/-- Multiplication by `1 - ω` on the torus. -/
def isogeny (q : FlatTorus 2) : FlatTorus 2 := matrixMap isogenyMatrix q

theorem toComplex_isogenyMatrix (x : Plane) :
    toComplex (latticeMap isogenyMatrix x) = (1 - omega) * toComplex x := by
  simp only [toComplex_apply, Manifold.FlatTorus.latticeMap_apply, isogenyMatrix, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  push_cast
  linear_combination ((x 1 : ℂ)) * omega_sq

theorem one_sub_omega_ne_zero : (1 : ℂ) - omega ≠ 0 := sub_ne_zero.2 omega_ne_one.symm

theorem isogeny_proj (x : Plane) : isogeny (proj x) = proj (latticeMap isogenyMatrix x) :=
  Manifold.FlatTorus.matrixMap_proj _ x

theorem isogeny_add (p q : FlatTorus 2) : isogeny (p + q) = isogeny p + isogeny q := by
  obtain ⟨x, rfl⟩ := proj_surjective p
  obtain ⟨y, rfl⟩ := proj_surjective q
  rw [← Manifold.FlatTorus.proj_add, isogeny_proj, isogeny_proj, isogeny_proj, map_add,
    Manifold.FlatTorus.proj_add]

theorem isogeny_zero : isogeny 0 = 0 := by
  rw [← Manifold.FlatTorus.proj_zero, isogeny_proj, map_zero, Manifold.FlatTorus.proj_zero]

theorem isogeny_cusp : isogeny cusp = 0 := by
  rw [cusp, isogeny_proj, proj_eq_zero_iff, toComplex_isogenyMatrix, toComplex_cusp]
  exact mem_lattice_iff.2 ⟨1, 0, by simp⟩

theorem isogeny_nsmul_cusp (k : ℕ) : isogeny (k • cusp) = 0 := by
  induction k with
  | zero => rw [zero_nsmul, isogeny_zero]
  | succ k ih => rw [succ_nsmul, isogeny_add, ih, isogeny_cusp, add_zero]

theorem isogeny_turn (q : FlatTorus 2) : isogeny (turn q) = turn (isogeny q) := by
  rw [isogeny, isogeny, turn, turn, ← Manifold.FlatTorus.matrixMap_mul,
    ← Manifold.FlatTorus.matrixMap_mul]
  congr 1
  decide

theorem isogeny_turn_iterate (k : ℕ) (q : FlatTorus 2) :
    isogeny (turn^[k] q) = turn^[k] (isogeny q) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', isogeny_turn, ih]

theorem isogeny_deck (g : Deck) (q : FlatTorus 2) :
    isogeny (deck g q) = turn^[g.2.val] (isogeny q) := by
  rw [deck, isogeny_add, isogeny_nsmul_cusp, add_zero, isogeny_turn_iterate]

theorem isogeny_surjective : Function.Surjective isogeny := fun p => by
  obtain ⟨x, rfl⟩ := proj_surjective p
  refine ⟨proj (toComplex.symm (toComplex x / (1 - omega))), ?_⟩
  rw [isogeny_proj]
  refine congrArg proj (toComplex.injective ?_)
  rw [toComplex_isogenyMatrix, ContinuousLinearEquiv.apply_symm_apply,
    mul_div_cancel₀ _ one_sub_omega_ne_zero]

/-- The kernel of the isogeny. -/
theorem exists_eq_nsmul_cusp {q : FlatTorus 2} (h : isogeny q = 0) :
    ∃ k : ZMod 3, q = k.val • cusp := by
  have hfix : turn q = q := by
    obtain ⟨x, rfl⟩ := proj_surjective q
    rw [isogeny_proj, proj_eq_zero_iff, toComplex_isogenyMatrix] at h
    rw [turn_proj, proj_eq_proj_iff, toComplex_latticeMap_turnMatrix]
    rwa [← one_sub_mul]
  rcases turn_eq_self_iff.1 hfix with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [ZMod.val_one]⟩
  · exact ⟨2, (two_nsmul cusp).symm ▸ two_nsmul_cusp.symm⟩

/-- Equal images differ by a translation of the deck. -/
theorem exists_deck_of_isogeny_eq {p q : FlatTorus 2} (h : isogeny p = isogeny q) :
    ∃ k : ZMod 3, deck (k, 0) q = p := by
  have h0 : isogeny (p - q) = 0 := by
    have h1 := isogeny_add (p - q) q
    rwa [sub_add_cancel, h, eq_comm, add_eq_right] at h1
  obtain ⟨k, hk⟩ := exists_eq_nsmul_cusp h0
  exact ⟨k, by simp [deck, ← hk]⟩

theorem exists_coefficients : ∃ a b : ℂ, b ^ 2 * periods.g₃ = 1 ∧ a ^ 3 = -4 * b ^ 2 := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (periods.g₃⁻¹) two_pos
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-4 * b ^ 2) three_pos
  exact ⟨a, b, by rw [hb, inv_mul_cancel₀ g₃_ne_zero], ha⟩

/-- The factor of the second coordinate. -/
def coefW : ℂ := exists_coefficients.choose

/-- The factor of the first coordinate. -/
def coefZ : ℂ := exists_coefficients.choose_spec.choose

theorem coefZ_sq : coefZ ^ 2 * periods.g₃ = 1 :=
  exists_coefficients.choose_spec.choose_spec.1

theorem coefW_pow_three : coefW ^ 3 = -4 * coefZ ^ 2 :=
  exists_coefficients.choose_spec.choose_spec.2

theorem coefZ_ne_zero : coefZ ≠ 0 := fun h => by simpa [h] using coefZ_sq

theorem coefW_ne_zero : coefW ≠ 0 := fun h => by simpa [h, coefZ_ne_zero] using coefW_pow_three

/-- The point of the torus below a point of the 3-torus. -/
def torusPoint (q : FlatTorus 3) : FlatTorus 2 := isogeny (fibre (d := 1) q)

/-- The time on the circle. -/
def timePoint (q : FlatTorus 3) : ℂ := (AddCircle.toCircle (q 2) : ℂ)

theorem torusPoint_deck₃ (g : Deck) (q : FlatTorus 3) :
    torusPoint (deck₃ g q) = turn^[g.2.val] (torusPoint q) := by
  rw [torusPoint, torusPoint, deck₃, fibre_join₃, isogeny_deck]

theorem timePoint_deck₃ (g : Deck) (q : FlatTorus 3) :
    timePoint (deck₃ g q) = timePoint q * omega ^ g.2.val := by
  rw [timePoint, timePoint, deck₃, join₃_time, AddCircle.toCircle_add, Circle.coe_mul,
    ← coe_phase, AddCircle.toCircle_apply_mk, phase]
  congr 2
  congr 1
  ring

theorem norm_timePoint (q : FlatTorus 3) : ‖timePoint q‖ = 1 := Circle.norm_coe _

theorem timePoint_ne_zero (q : FlatTorus 3) : timePoint q ≠ 0 := Circle.coe_ne_zero _

theorem timePoint_proj (x : EuclideanSpace ℝ (Fin 3)) :
    timePoint (proj x) = Complex.exp ((2 * π * x 2 : ℝ) * Complex.I) := by
  rw [timePoint, show proj x 2 = ((x 2 : ℝ) : AddCircle (1 : ℝ)) from rfl,
    AddCircle.toCircle_apply_mk, Circle.coe_exp]
  norm_num

/-- The first coordinate of the triple. -/
def tripleZ (q : FlatTorus 3) : ℂ := timePoint q ^ 3 * coefZ * wpd (torusPoint q)

/-- The second coordinate of the triple. -/
def tripleW (q : FlatTorus 3) : ℂ := timePoint q ^ 2 * coefW * wp (torusPoint q)

/-- **The triple solves the equation.** -/
theorem triple_equation {q : FlatTorus 3} (hq : torusPoint q ≠ 0) :
    (timePoint q ^ 3) ^ 2 + tripleZ q ^ 2 + tripleW q ^ 3 = 0 := by
  have h := wpd_sq hq
  rw [tripleZ, tripleW]
  linear_combination (timePoint q ^ 6 * coefZ ^ 2) * h +
    (timePoint q ^ 6 * wp (torusPoint q) ^ 3) * coefW_pow_three - timePoint q ^ 6 * coefZ_sq

theorem triple_ne_zero {q : FlatTorus 3} (hq : torusPoint q ≠ 0) :
    tripleZ q ≠ 0 ∨ tripleW q ≠ 0 := by
  by_contra h
  push Not at h
  have := triple_equation hq
  rw [h.1, h.2] at this
  simp [timePoint_ne_zero] at this

theorem tripleZ_deck₃ (g : Deck) (q : FlatTorus 3) : tripleZ (deck₃ g q) = tripleZ q := by
  have h3 : (omega ^ g.2.val) ^ 3 = 1 := by rw [pow_right_comm, omega_pow_three, one_pow]
  have hd : ∀ k p, wpd (turn^[k] p) = wpd p := fun k p => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', wpd_turn, ih]
  rw [tripleZ, tripleZ, torusPoint_deck₃, timePoint_deck₃, hd, mul_pow, h3, mul_one]

theorem tripleW_deck₃ (g : Deck) (q : FlatTorus 3) : tripleW (deck₃ g q) = tripleW q := by
  have h3 : (omega ^ g.2.val) ^ 3 = 1 := by rw [pow_right_comm, omega_pow_three, one_pow]
  rw [tripleW, tripleW, torusPoint_deck₃, timePoint_deck₃, wp_turn_iterate]
  linear_combination (timePoint q ^ 2 * coefW * wp (torusPoint q)) * h3

theorem timePoint_pow_three_deck₃ (g : Deck) (q : FlatTorus 3) :
    timePoint (deck₃ g q) ^ 3 = timePoint q ^ 3 := by
  rw [timePoint_deck₃, mul_pow, pow_right_comm omega, omega_pow_three, one_pow, mul_one]

/-- The root over the point of the sphere. -/
def coverRoot (q : FlatTorus 3) : ℂ :=
  (√(weight (unitPoint (tripleZ q) (tripleW q))) * scale (tripleZ q) (tripleW q) ^ 3 : ℝ) *
    timePoint q ^ 3

/-- The point of four-space and root of a point of the 3-torus. -/
def coverVal (q : FlatTorus 3) : EuclideanSpace ℝ (Fin 4) × ℂ :=
  (unitPoint (tripleZ q) (tripleW q), coverRoot q)

theorem coverVal_mem {q : FlatTorus 3} (hq : torusPoint q ≠ 0) :
    coverVal q ∈ cutOut.rootCover 2 := by
  refine (cutOut.mem_rootCover 2).2 ⟨unitPoint_mem (triple_ne_zero hq), ?_⟩
  show coverRoot q ^ 2 = definingFunction _
  have hs : ((√(weight (unitPoint (tripleZ q) (tripleW q))) : ℝ) : ℂ) ^ 2 =
      (weight (unitPoint (tripleZ q) (tripleW q)) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (weight_pos _).le]
  rw [coverRoot, definingFunction]
  simp only [cusped, coverVal, unitPoint, fstC_point, sndC_point] at hs ⊢
  push_cast
  linear_combination ((scale (tripleZ q) (tripleW q) : ℂ) ^ 6 * timePoint q ^ 6) * hs +
    ((weight (point ((scale (tripleZ q) (tripleW q) : ℂ) ^ 3 * tripleZ q)
      ((scale (tripleZ q) (tripleW q) : ℂ) ^ 2 * tripleW q)) : ℂ) *
        (scale (tripleZ q) (tripleW q) : ℂ) ^ 6) * triple_equation hq

theorem coverRoot_ne_zero {q : FlatTorus 3} (hq : torusPoint q ≠ 0) : coverRoot q ≠ 0 := by
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_pos (Real.sqrt_pos.2 (weight_pos _))
    (pow_pos (scale_pos (triple_ne_zero hq)) 3)).ne') (pow_ne_zero _ (timePoint_ne_zero q))

theorem coverVal_deck₃ (g : Deck) (q : FlatTorus 3) : coverVal (deck₃ g q) = coverVal q := by
  simp only [coverVal, coverRoot, tripleZ_deck₃, tripleW_deck₃, timePoint_pow_three_deck₃]

theorem torusPoint_deck₃_eq_zero_iff (g : Deck) (q : FlatTorus 3) :
    torusPoint (deck₃ g q) = 0 ↔ torusPoint q = 0 := by
  have hz : ∀ k p, turn^[k] p = (0 : FlatTorus 2) ↔ p = 0 := fun k p => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', turn_eq_zero_iff, ih]
  rw [torusPoint_deck₃, hz]

/-- The circle of the bundle over the origin. -/
def core : Set Bundle := toBundle '' {q | torusPoint q = 0}

theorem toBundle_mem_core {q : FlatTorus 3} : toBundle q ∈ core ↔ torusPoint q = 0 := by
  refine ⟨fun ⟨q', h', e⟩ => ?_, fun h => ⟨q, h, rfl⟩⟩
  obtain ⟨g, rfl⟩ := toBundle_eq_iff.1 e
  exact (torusPoint_deck₃_eq_zero_iff g q).1 h'

theorem toBundle_surjective : Function.Surjective toBundle := Quotient.mk_surjective

theorem continuous_torusPoint : Continuous torusPoint :=
  (Manifold.FlatTorus.continuous_matrixMap _).comp continuous_fibre

theorem isClosed_core : IsClosed core :=
  ((isClosed_singleton.preimage continuous_torusPoint).isCompact.image
    contMDiff_toBundle.continuous).isClosed

/-- The point of the cover, with a point of the branch circle as junk value. -/
def coverLift (q : FlatTorus 3) : Cover :=
  haveI := Classical.propDecidable (torusPoint q = 0)
  if h : torusPoint q = 0 then
    ⟨(tubeVal (0, 0), 0), (cutOut.mem_rootCover 2).2 ⟨tubeVal_mem _, by
      show (0 : ℂ) ^ 2 = definingFunction (tubeMap (0, 0) : EuclideanSpace ℝ (Fin 4))
      obtain ⟨c, -, -, hc⟩ := exists_definingFunction_tube 0 0
      rw [hc]; simp⟩⟩
  else ⟨coverVal q, coverVal_mem h⟩

theorem coe_coverLift {q : FlatTorus 3} (hq : torusPoint q ≠ 0) :
    (coverLift q : EuclideanSpace ℝ (Fin 4) × ℂ) = coverVal q := by
  rw [coverLift, dif_neg hq]

/-- The map of the bundle onto the cover. -/
def coverPoint : Bundle → Cover :=
  Quotient.lift coverLift fun q q' h => by
    obtain ⟨g, rfl⟩ := toBundle_eq_iff.1 (Quotient.sound h)
    refine Subtype.ext ?_
    by_cases hq : torusPoint q' = 0
    · rw [coverLift, coverLift, dif_pos hq, dif_pos ((torusPoint_deck₃_eq_zero_iff g q').2 hq)]
    · rw [coe_coverLift hq, coe_coverLift fun h' => hq ((torusPoint_deck₃_eq_zero_iff g q').1 h'),
        coverVal_deck₃]

theorem coverPoint_toBundle (q : FlatTorus 3) : coverPoint (toBundle q) = coverLift q := rfl

theorem coverPoint_snd_ne_zero {y : Bundle} (hy : y ∉ core) :
    (coverPoint y : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0 := by
  obtain ⟨q, rfl⟩ := toBundle_surjective y
  rw [toBundle_mem_core] at hy
  rw [coverPoint_toBundle, coe_coverLift hy]
  exact coverRoot_ne_zero hy

/-- **The map is injective off the core.** -/
theorem injOn_coverPoint : InjOn coverPoint coreᶜ := by
  intro y hy y' hy' he
  obtain ⟨q, rfl⟩ := toBundle_surjective y
  obtain ⟨q', rfl⟩ := toBundle_surjective y'
  rw [mem_compl_iff, toBundle_mem_core] at hy hy'
  rw [coverPoint_toBundle, coverPoint_toBundle] at he
  have he' := congrArg Subtype.val he
  rw [coe_coverLift hy, coe_coverLift hy'] at he'
  obtain ⟨h1, h2⟩ := Prod.mk.inj he'
  have hz := congrArg fstC h1
  have hw := congrArg sndC h1
  simp only [unitPoint, fstC_point, sndC_point] at hz hw
  have hroot : coverRoot q = coverRoot q' := h2
  rw [coverRoot, coverRoot, h1] at hroot
  set c := √(weight (unitPoint (tripleZ q') (tripleW q')))
  have hc : 0 < c := Real.sqrt_pos.2 (weight_pos _)
  set μ := scale (tripleZ q) (tripleW q)
  set μ' := scale (tripleZ q') (tripleW q')
  have hμ : 0 < μ := scale_pos (triple_ne_zero hy)
  have hμ' : 0 < μ' := scale_pos (triple_ne_zero hy')
  have hn : c * μ ^ 3 = c * μ' ^ 3 := by
    have h' := congrArg norm hroot
    simpa [norm_timePoint, abs_of_pos hc, abs_of_pos hμ, abs_of_pos hμ'] using h'
  have hμe : μ = μ' :=
    (pow_left_inj₀ hμ.le hμ'.le (by norm_num)).1 (mul_left_cancel₀ hc.ne' hn)
  rw [← hμe] at hroot hz hw
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ.ne'
  have ht : timePoint q ^ 3 = timePoint q' ^ 3 :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (mul_pos hc (pow_pos hμ 3)).ne') hroot
  -- correct the time by a deck transformation
  obtain ⟨j, hj⟩ : ∃ j : ZMod 3, timePoint q = timePoint q' * omega ^ j.val := by
    set r := timePoint q / timePoint q'
    have hr : r ^ 3 = 1 := by rw [div_pow, ht, div_self (pow_ne_zero _ (timePoint_ne_zero q'))]
    have hmul : (r - 1) * ((r - omega) * (r - omega ^ 2)) = 0 := by
      linear_combination hr + (-(r ^ 2) + r) * omega_sq + (r - 1) * omega_pow_three
    have hq : timePoint q = timePoint q' * r := by
      rw [mul_div_cancel₀ _ (timePoint_ne_zero q')]
    rcases mul_eq_zero.1 hmul with h | h
    · exact ⟨0, by rw [hq, sub_eq_zero.1 h]; simp⟩
    rcases mul_eq_zero.1 h with h | h
    · exact ⟨1, by rw [hq, sub_eq_zero.1 h]; simp [ZMod.val_one]⟩
    · exact ⟨2, by rw [hq, sub_eq_zero.1 h]; rfl⟩
  set q'' := deck₃ (0, j) q'
  have ht' : timePoint q = timePoint q'' := by rw [timePoint_deck₃]; exact hj
  have hy'' : torusPoint q'' ≠ 0 := fun h => hy' ((torusPoint_deck₃_eq_zero_iff _ _).1 h)
  have hz' : tripleZ q = tripleZ q'' := by
    rw [tripleZ_deck₃]
    exact mul_left_cancel₀ (pow_ne_zero 3 hμc) hz
  have hw' : tripleW q = tripleW q'' := by
    rw [tripleW_deck₃]
    exact mul_left_cancel₀ (pow_ne_zero 2 hμc) hw
  rw [tripleZ, tripleZ, ← ht'] at hz'
  rw [tripleW, tripleW, ← ht'] at hw'
  have hp : torusPoint q = torusPoint q'' := eq_of_wp_eq hy hy''
    (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (timePoint_ne_zero q)) coefW_ne_zero) hw')
    (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (timePoint_ne_zero q)) coefZ_ne_zero) hz')
  obtain ⟨k, hk⟩ := exists_deck_of_isogeny_eq hp
  refine toBundle_eq_iff.2 ⟨(k, 0) + (0, j), ?_⟩
  have h2' : q 2 = q'' 2 := AddCircle.injective_toCircle one_ne_zero (Circle.ext ht')
  have hsum : deck₃ ((k, 0) + (0, j)) q' = deck₃ (k, 0) q'' :=
    mul_smul (Multiplicative.ofAdd ((k, 0) : Deck)) (Multiplicative.ofAdd ((0, j) : Deck)) q'
  rw [hsum, deck₃, hk, ← h2']
  simp

/-- **Every point off the branch circle is covered.** -/
theorem exists_coverPoint_eq {x : Cover} (hx : (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0) :
    ∃ y ∉ core, coverPoint y = x := by
  obtain ⟨hmem, heq⟩ := (cutOut.mem_rootCover 2).1 x.2
  set v := (x : EuclideanSpace ℝ (Fin 4) × ℂ).1
  set y := (x : EuclideanSpace ℝ (Fin 4) × ℂ).2
  set z := fstC v
  set w := sndC v
  set c := √(weight v)
  have hc : 0 < c := Real.sqrt_pos.2 (weight_pos _)
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  set X := y / (c : ℂ)
  have hX : X ≠ 0 := div_ne_zero hx hcc
  have hX2 : X ^ 2 + z ^ 2 + w ^ 3 = 0 := by
    have h1 : ((c : ℂ)) ^ 2 = (weight v : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (weight_pos _).le]
    have h2 : y ^ 2 = (c : ℂ) ^ 2 * -(z ^ 2 + w ^ 3) := by
      rw [h1]
      exact heq
    simp only [X, div_pow, h2]
    field_simp
    ring
  -- a cube root of `X`
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq X three_pos
  have hl0 : l ≠ 0 := fun h => hX (by rw [← hl, h]; simp)
  obtain ⟨p, hp0, hpw, hpd⟩ := exists_of_sq_eq (P := w / (l ^ 2 * coefW)) (Q := z / (X * coefZ))
    (by
      have := coefW_ne_zero
      have := coefZ_ne_zero
      field_simp
      rw [← hl]
      linear_combination (l ^ 6 * coefW ^ 3) * hX2 -
        w ^ 3 * l ^ 6 * coefW_pow_three + (l ^ 12 * coefW ^ 3) * coefZ_sq +
        (coefW ^ 3 * (X + l ^ 3) * l ^ 6) * hl)
  obtain ⟨f, hf⟩ := isogeny_surjective p
  set s : AddCircle (1 : ℝ) := ((Complex.arg l / (2 * π) : ℝ) : AddCircle (1 : ℝ))
  set q := join₃ f s
  have hq : torusPoint q = p := by rw [torusPoint, fibre_join₃, hf]
  have hq0 : torusPoint q ≠ 0 := hq ▸ hp0
  have ht : timePoint q = l / (‖l‖ : ℂ) := by
    show (AddCircle.toCircle s : ℂ) = _
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp,
      eq_div_iff (by simpa using hl0)]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I l]
    rw [mul_comm]
    congr 2
    field_simp
  have hn : 0 < ‖l‖ := norm_pos_iff.2 hl0
  have hnc : (‖l‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
  have hzq : z = (‖l‖ : ℂ) ^ 3 * tripleZ q := by
    rw [tripleZ, hq, hpd, ht, ← hl]
    field_simp [coefZ_ne_zero]
  have hwq : w = (‖l‖ : ℂ) ^ 2 * tripleW q := by
    rw [tripleW, hq, hpw, ht]
    field_simp [coefW_ne_zero]
  have hsc : scale (tripleZ q) (tripleW q) = ‖l‖ := by
    refine scale_eq hn ?_
    have h1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hmem
    have h2 := norm_sq_weighted ‖l‖ (tripleZ q) (tripleW q)
    rw [← hzq, ← hwq, point_fstC_sndC, h1, one_pow] at h2
    exact h2.symm
  refine ⟨toBundle q, fun h => hq0 (toBundle_mem_core.1 h), Subtype.ext ?_⟩
  rw [coverPoint_toBundle, coe_coverLift hq0]
  have hv : unitPoint (tripleZ q) (tripleW q) = v := by
    rw [unitPoint, hsc, ← hzq, ← hwq, point_fstC_sndC]
  refine Prod.ext hv ?_
  show coverRoot q = y
  rw [coverRoot, hv, hsc, ht]
  push_cast
  field_simp
  rw [hl]
  simp only [X]
  field_simp
  rfl

/-- The time read back from the cover, near a given time. -/
def timeBack (τ : ℝ) (v : EuclideanSpace ℝ (Fin 4) × ℂ) : ℂ :=
  Complex.log (v.2 / (√(weight v.1) : ℂ) / Complex.exp ((3 * (2 * π * τ) : ℝ) * Complex.I))

/-- The value of `℘′` read back from the cover. -/
def derivBack (v : EuclideanSpace ℝ (Fin 4) × ℂ) : ℂ :=
  fstC v.1 / (v.2 / (√(weight v.1) : ℂ)) / coefZ

/-- The value of `℘` read back from the cover, near a given time. -/
def valueBack (τ : ℝ) (v : EuclideanSpace ℝ (Fin 4) × ℂ) : ℂ :=
  sndC v.1 / (Complex.exp ((2 * (2 * π * τ) : ℝ) * Complex.I) *
    Complex.exp (2 / 3 * timeBack τ v)) / coefW

/-- A lift of the map to coordinates. -/
def coverChart (x : EuclideanSpace ℝ (Fin 3)) : Cover := coverPoint (toBundle (proj x))

theorem coe_coverChart {x : EuclideanSpace ℝ (Fin 3)} (hx : torusPoint (proj x) ≠ 0) :
    (coverChart x : EuclideanSpace ℝ (Fin 4) × ℂ) = coverVal (proj x) :=
  coe_coverLift hx

theorem continuous_torusPoint_proj :
    Continuous fun x : EuclideanSpace ℝ (Fin 3) => torusPoint (proj x) :=
  continuous_torusPoint.comp Manifold.FlatTorus.continuous_proj

/-- The complex coordinate of the torus point of a coordinate triple. -/
def torusCoord (x : EuclideanSpace ℝ (Fin 3)) : ℂ := (1 - omega) * toComplex (pick 0 1 x)

theorem torusPoint_proj (x : EuclideanSpace ℝ (Fin 3)) :
    torusPoint (proj x) = proj (toComplex.symm (torusCoord x)) := by
  rw [torusPoint, fibre_proj₃, isogeny_proj]
  refine congrArg proj (toComplex.injective ?_)
  rw [toComplex_isogenyMatrix, ContinuousLinearEquiv.apply_symm_apply, torusCoord]

theorem torusCoord_notMem {x : EuclideanSpace ℝ (Fin 3)} (hx : torusPoint (proj x) ≠ 0) :
    torusCoord x ∉ hexLattice := fun h => hx (by
  rw [torusPoint_proj, proj_eq_zero_iff, ContinuousLinearEquiv.apply_symm_apply]
  exact h)

theorem contDiff_torusCoord : ContDiff ℝ ∞ torusCoord :=
  contDiff_const.mul (toComplex.contDiff.comp (contDiff_pick 0 1))

theorem contDiffAt_coverVal {x : EuclideanSpace ℝ (Fin 3)} (hx : torusPoint (proj x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => coverVal (proj y)) x := by
  have hΛ := torusCoord_notMem hx
  have hP : ContDiffAt ℝ ∞ (fun y => ℘[periods] (torusCoord y)) x :=
    ((periods.analyticOnNhd_weierstrassP _ hΛ).contDiffAt.restrict_scalars ℝ).comp x
      contDiff_torusCoord.contDiffAt
  have hQ : ContDiffAt ℝ ∞ (fun y => periods.derivWeierstrassP (torusCoord y)) x :=
    ((periods.analyticOnNhd_derivWeierstrassP _ hΛ).contDiffAt.restrict_scalars ℝ).comp x
      contDiff_torusCoord.contDiffAt
  have hT : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => timePoint (proj y) := by
    simp only [timePoint_proj]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (by fun_prop))).mul
      contDiff_const).cexp
  have hz : ContDiffAt ℝ ∞ (fun y => tripleZ (proj y)) x := by
    simp only [tripleZ, torusPoint_proj, wpd_proj, ContinuousLinearEquiv.apply_symm_apply]
    exact ((hT.contDiffAt.pow 3).mul contDiffAt_const).mul hQ
  have hw : ContDiffAt ℝ ∞ (fun y => tripleW (proj y)) x := by
    simp only [tripleW, torusPoint_proj, wp_proj, ContinuousLinearEquiv.apply_symm_apply]
    exact ((hT.contDiffAt.pow 2).mul contDiffAt_const).mul hP
  have hu : ContDiffAt ℝ ∞ (fun y => unitPoint (tripleZ (proj y)) (tripleW (proj y))) x :=
    (contDiffAt_unitPoint (triple_ne_zero hx)).comp
      (f := fun y => (tripleZ (proj y), tripleW (proj y))) x (hz.prodMk hw)
  have hs : ContDiffAt ℝ ∞ (fun y => scale (tripleZ (proj y)) (tripleW (proj y))) x :=
    (contDiffAt_scale (triple_ne_zero hx)).comp
      (f := fun y => (tripleZ (proj y), tripleW (proj y))) x (hz.prodMk hw)
  exact hu.prodMk ((Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((((contDiff_weight.contDiffAt).comp x hu).sqrt (weight_pos _).ne').mul (hs.pow 3))).mul
      (hT.contDiffAt.pow 3))

theorem contMDiffAt_coverChart {x : EuclideanSpace ℝ (Fin 3)} (hx : torusPoint (proj x) ≠ 0) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ coverChart x := by
  have hev : ∀ᶠ y in 𝓝 x, (coverChart y : EuclideanSpace ℝ (Fin 4) × ℂ) = coverVal (proj y) := by
    filter_upwards [(isOpen_ne.preimage continuous_torusPoint_proj).mem_nhds hx] with y hy
    exact coe_coverChart hy
  have h := contDiffAt_coverVal hx
  refine Manifold.IsSubmersiveLevelSet.contMDiffAt_of_val (cutOut.isSubmersiveLevelSet_rootCover 2)
    CutOut.finrank_rootEq ?_ (h.contMDiffAt.congr_of_eventuallyEq hev)
  exact tendsto_subtype_rng.2 ((h.continuousAt.congr
    (hev.mono fun y hy => hy.symm)).tendsto)

theorem back_coverChart {x y : EuclideanSpace ℝ (Fin 3)} (hy : torusPoint (proj y) ≠ 0)
    (hnear : |3 * (2 * π * (y 2 - x 2))| < π) :
    (timeBack (x 2) (coverVal (proj y))).im = 3 * (2 * π * (y 2 - x 2)) ∧
      derivBack (coverVal (proj y)) = periods.derivWeierstrassP (torusCoord y) ∧
      valueBack (x 2) (coverVal (proj y)) = ℘[periods] (torusCoord y) := by
  set μ := scale (tripleZ (proj y)) (tripleW (proj y)) with hμdef
  have hμ : 0 < μ := scale_pos (triple_ne_zero hy)
  set c := √(weight (unitPoint (tripleZ (proj y)) (tripleW (proj y)))) with hcdef
  have hc : 0 < c := Real.sqrt_pos.2 (weight_pos _)
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ.ne'
  have hX : (coverVal (proj y)).2 / (√(weight (coverVal (proj y)).1) : ℂ) =
      (μ : ℂ) ^ 3 * timePoint (proj y) ^ 3 := by
    simp only [coverVal, coverRoot, ← hμdef, ← hcdef]
    push_cast
    field_simp
  set θ := 3 * (2 * π * (y 2 - x 2))
  have hlog : timeBack (x 2) (coverVal (proj y)) = (Real.log (μ ^ 3) : ℂ) + θ * Complex.I := by
    have h3 : timePoint (proj y) ^ 3 / Complex.exp ((3 * (2 * π * x 2) : ℝ) * Complex.I) =
        Complex.exp (θ * Complex.I) := by
      rw [timePoint_proj, ← Complex.exp_nat_mul, ← Complex.exp_sub]
      congr 1
      simp only [θ]
      push_cast
      ring
    rw [timeBack, hX, mul_div_assoc, h3, ← Complex.ofReal_pow, ← Real.exp_log (pow_pos hμ 3),
      Complex.ofReal_exp, ← Complex.exp_add, Real.log_exp,
      Complex.log_exp (by simp; linarith [(abs_lt.1 hnear).1])
        (by simp; linarith [(abs_lt.1 hnear).2])]
  refine ⟨by simp [hlog], ?_, ?_⟩
  · rw [derivBack, hX]
    simp only [coverVal, unitPoint, fstC_point]
    rw [← hμdef, tripleZ, torusPoint_proj, wpd_proj, ContinuousLinearEquiv.apply_symm_apply]
    field_simp [coefZ_ne_zero, timePoint_ne_zero]
  · have he : Complex.exp ((2 * (2 * π * x 2) : ℝ) * Complex.I) *
        Complex.exp (2 / 3 * timeBack (x 2) (coverVal (proj y))) =
          (μ : ℂ) ^ 2 * timePoint (proj y) ^ 2 := by
      have hμe : (μ : ℂ) = Complex.exp (Real.log μ : ℂ) := by
        rw [← Complex.ofReal_exp, Real.exp_log hμ]
      rw [hlog, hμe, timePoint_proj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← Complex.exp_add, ← Complex.exp_add, Real.log_pow]
      congr 1
      simp only [θ]
      push_cast
      ring
    rw [valueBack, he]
    simp only [coverVal, unitPoint, sndC_point]
    rw [← hμdef, tripleW, torusPoint_proj, wp_proj, ContinuousLinearEquiv.apply_symm_apply]
    field_simp [coefW_ne_zero, timePoint_ne_zero]

theorem differentiableAt_timeBack {x : EuclideanSpace ℝ (Fin 3)}
    (hx : torusPoint (proj x) ≠ 0) :
    ContDiffAt ℝ ∞ (timeBack (x 2)) (coverVal (proj x)) := by
  have hr : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 4) × ℂ => (√(weight v.1) : ℂ))
      (coverVal (proj x)) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (((contDiff_weight.contDiffAt).comp _ contDiffAt_fst).sqrt (weight_pos _).ne')
  have hq : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 4) × ℂ =>
      v.2 / (√(weight v.1) : ℂ) / Complex.exp ((3 * (2 * π * x 2) : ℝ) * Complex.I))
      (coverVal (proj x)) := by
    simp only [div_eq_mul_inv]
    exact (contDiffAt_snd.mul (hr.inv
      (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (weight_pos _)).ne'))).mul contDiffAt_const
  refine (((analyticAt_clog ?_).contDiffAt).restrict_scalars ℝ).comp _ hq
  set μ := scale (tripleZ (proj x)) (tripleW (proj x)) with hμdef
  have hμ : 0 < μ := scale_pos (triple_ne_zero hx)
  have hc : 0 < √(weight (unitPoint (tripleZ (proj x)) (tripleW (proj x)))) :=
    Real.sqrt_pos.2 (weight_pos _)
  suffices h : (coverVal (proj x)).2 / (√(weight (coverVal (proj x)).1) : ℂ) /
      Complex.exp ((3 * (2 * π * x 2) : ℝ) * Complex.I) = ((μ ^ 3 : ℝ) : ℂ) by
    rw [h]
    exact Complex.ofReal_mem_slitPlane.2 (pow_pos hμ 3)
  simp only [coverVal, coverRoot, ← hμdef, timePoint_proj, ← Complex.exp_nat_mul]
  rw [show ((3 : ℕ) : ℂ) * ((2 * π * x 2 : ℝ) * Complex.I) =
    ((3 * (2 * π * x 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  push_cast
  have hcc := Complex.ofReal_ne_zero.2 hc.ne'
  field_simp

theorem injective_fderiv_coverVal {x : EuclideanSpace ℝ (Fin 3)}
    (hx : torusPoint (proj x) ≠ 0) :
    Function.Injective (fderiv ℝ (fun y => coverVal (proj y)) x) := by
  set F := fun y : EuclideanSpace ℝ (Fin 3) => coverVal (proj y)
  have hF : DifferentiableAt ℝ F x := (contDiffAt_coverVal hx).differentiableAt (by simp)
  have hev : ∀ᶠ y in 𝓝 x, torusPoint (proj y) ≠ 0 ∧ |3 * (2 * π * (y 2 - x 2))| < π := by
    have hc : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) => |3 * (2 * π * (y 2 - x 2))|) x := by
      fun_prop
    exact Filter.Eventually.and ((isOpen_ne.preimage continuous_torusPoint_proj).mem_nhds hx)
      (hc.tendsto.eventually (gt_mem_nhds (by simpa using Real.pi_pos)))
  have hT : DifferentiableAt ℝ (fun v => (timeBack (x 2) v).im) (F x) :=
    DifferentiableAt.comp (g := Complex.imCLM) _ Complex.imCLM.differentiableAt
      ((differentiableAt_timeBack hx).differentiableAt (by simp))
  -- the velocity has no time part
  have htime : ∀ v, fderiv ℝ F x v = 0 → v 2 = 0 := fun v hv => by
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      (6 * π) • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => 3 * (2 * π * (y 2 - x 2))) L x := by
      have : (fun y : EuclideanSpace ℝ (Fin 3) => 3 * (2 * π * (y 2 - x 2))) =
          fun y => L y - 6 * π * x 2 := funext fun y => by simp [L]; ring
      rw [this]
      exact L.hasFDerivAt.sub_const _
    have h2 := (hT.hasFDerivAt.comp x hF.hasFDerivAt).unique (h1.congr_of_eventuallyEq
      (hev.mono fun y hy => (back_coverChart hy.1 hy.2).1))
    have h3 := DFunLike.congr_fun h2 v
    rw [ContinuousLinearMap.comp_apply, hv, map_zero] at h3
    simp [L, Real.pi_ne_zero] at h3
    exact h3
  have hΛ := torusCoord_notMem hx
  have hL : ∀ v, fderiv ℝ torusCoord x v = (1 - omega) * toComplex (pick 0 1 v) := fun v => by
    let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℂ :=
      { toFun := torusCoord
        map_add' := fun a b => by
          simp [torusCoord, pick, toComplex_apply]; ring
        map_smul' := fun c a => by
          simp [torusCoord, pick, toComplex_apply, Complex.real_smul]; ring }
    rw [show torusCoord = ⇑(LinearMap.toContinuousLinearMap L) from rfl,
      ContinuousLinearMap.fderiv]
    rfl
  -- and no torus part, as `℘` or `℘′` is regular
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have htorus : fderiv ℝ torusCoord x v = 0 := by
    have hd := (contDiff_torusCoord.differentiable (by simp) x).hasFDerivAt
    rcases deriv_ne_zero_or hΛ with hreg | hreg
    · have hV : DifferentiableAt ℝ (valueBack (x 2)) (F x) := by
        have hlog := differentiableAt_timeBack hx
        have : ContDiffAt ℝ ∞ (valueBack (x 2)) (F x) := by
          unfold valueBack
          simp only [div_eq_mul_inv]
          exact ((contDiff_sndC.contDiffAt.comp _ contDiffAt_fst).mul
            ((contDiffAt_const.mul (contDiffAt_const.mul hlog).cexp).inv
              (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)))).mul contDiffAt_const
        exact this.differentiableAt (by simp)
      have h2 := (hV.hasFDerivAt.comp x hF.hasFDerivAt).unique
        ((((hasDerivAt hΛ).hasFDerivAt.restrictScalars ℝ).comp x hd).congr_of_eventuallyEq
          (hev.mono fun y hy => (back_coverChart hy.1 hy.2).2.2))
      have h3 := DFunLike.congr_fun h2 v
      rw [ContinuousLinearMap.comp_apply, hv, map_zero] at h3
      simpa [hreg, eq_comm] using h3
    · have hD : DifferentiableAt ℝ derivBack (F x) := by
        have : ContDiffAt ℝ ∞ derivBack (F x) := by
          have hc : (√(weight (F x).1) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (weight_pos _)).ne'
          unfold derivBack
          simp only [div_eq_mul_inv]
          exact ((contDiff_fstC.contDiffAt.comp _ contDiffAt_fst).mul
            ((contDiffAt_snd.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
              (((contDiff_weight.contDiffAt).comp _ contDiffAt_fst).sqrt
                (weight_pos _).ne')).inv hc)).inv
              (mul_ne_zero (coverRoot_ne_zero hx) (inv_ne_zero hc)))).mul contDiffAt_const
        exact this.differentiableAt (by simp)
      have h2 := (hD.hasFDerivAt.comp x hF.hasFDerivAt).unique
        ((((differentiableAt_deriv hΛ).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp x
          hd).congr_of_eventuallyEq (hev.mono fun y hy => (back_coverChart hy.1 hy.2).2.1))
      have h3 := DFunLike.congr_fun h2 v
      rw [ContinuousLinearMap.comp_apply, hv, map_zero] at h3
      simpa [hreg, eq_comm] using h3
  rw [hL, mul_eq_zero, or_iff_right one_sub_omega_ne_zero, map_eq_zero_iff _ toComplex.injective]
    at htorus
  ext i
  fin_cases i
  · exact congrFun (congrArg WithLp.ofLp htorus) 0
  · exact congrFun (congrArg WithLp.ofLp htorus) 1
  · exact htime v hv

theorem isLocalDiffeomorphAt_coverChart {x : EuclideanSpace ℝ (Fin 3)}
    (hx : torusPoint (proj x) ≠ 0) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ coverChart x := by
  have hev : ∀ᶠ y in 𝓝 x, torusPoint (proj y) ≠ 0 :=
    (isOpen_ne.preimage continuous_torusPoint_proj).mem_nhds hx
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint' x) (hev.mono fun y hy => contMDiffAt_coverChart hy) ?_
  have hm := (contMDiffAt_coverChart hx).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp x ((cutOut.contMDiff_val 2).mdifferentiableAt (by simp)
    (x := coverChart x)) hm
  have he : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × ℂ)
      ((Subtype.val : Cover → _) ∘ coverChart) x = fderiv ℝ (fun y => coverVal (proj y)) x := by
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := (Subtype.val : Cover → _) ∘ coverChart)
      (f := fun y => coverVal (proj y)) (hev.mono fun y hy => coe_coverChart hy),
      mfderiv_eq_fderiv]
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) coverChart x
  have hA : Function.Injective A := fun v v' h => by
    refine injective_fderiv_coverVal hx ?_
    rw [← he, hcomp]
    exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × ℂ)
      (Subtype.val : Cover → _) (coverChart x)) h
  exact ⟨hA, (LinearMap.injective_iff_surjective
    (f := (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))).1 hA⟩

/-- **The map is a local diffeomorphism off the core.** -/
theorem isLocalDiffeomorphAt_coverPoint {y : Bundle} (hy : y ∉ core) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ coverPoint y := by
  obtain ⟨q, rfl⟩ := toBundle_surjective y
  obtain ⟨x, rfl⟩ := proj_surjective q
  have hj : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (toBundle ∘ proj) x :=
    IsLocalDiffeomorphAt.comp _ _ (Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ x)
      (isLocalDiffeomorph_toBundle _)
  exact Manifold.isLocalDiffeomorphAt_of_comp_right (j := toBundle ∘ proj) (ψ := coverPoint) hj
    (isLocalDiffeomorphAt_coverChart fun h => hy (toBundle_mem_core.2 h))

/-- **The identification.** -/
theorem exists_coverDiffeomorph : ∃ Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) Bundle Cover ∞,
    Φ.source = coreᶜ ∧ Φ.target = {x : Cover | (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0} ∧
      (Φ : Bundle → Cover) = coverPoint := by
  have hne : Nonempty Bundle := ⟨toBundle 0⟩
  refine ⟨{ toFun := coverPoint
            invFun := Function.invFunOn coverPoint coreᶜ
            source := coreᶜ
            target := {x : Cover | (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0}
            map_source' := fun y hy => coverPoint_snd_ne_zero hy
            map_target' := fun x hx => Function.invFunOn_mem (exists_coverPoint_eq hx)
            left_inv' := fun y hy => injOn_coverPoint.leftInvOn_invFunOn hy
            right_inv' := fun x hx => Function.invFunOn_eq (exists_coverPoint_eq hx)
            open_source := isClosed_core.isOpen_compl
            open_target := isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val)
            contMDiffOn_toFun := fun y hy =>
              (isLocalDiffeomorphAt_coverPoint hy).contMDiffAt.contMDiffWithinAt
            contMDiffOn_invFun := ?_ }, rfl, rfl, rfl⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := exists_coverPoint_eq hx
  have hd := isLocalDiffeomorphAt_coverPoint hy
  refine (hd.localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have h0 : hd.localInverse (coverPoint y) = y :=
    hd.localInverse_left_inv hd.localInverse_mem_target
  filter_upwards [hd.localInverse.open_source.mem_nhds hd.localInverse_mem_source,
    hd.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
      (show coreᶜ ∈ 𝓝 (hd.localInverse (coverPoint y)) by
        rw [h0]; exact isClosed_core.isOpen_compl.mem_nhds hy)] with x' hx1 hx2
  conv_lhs => rw [← hd.localInverse_right_inv hx1]
  exact injOn_coverPoint.leftInvOn_invFunOn hx2

end Knot.CassonGordon.Hex

end
