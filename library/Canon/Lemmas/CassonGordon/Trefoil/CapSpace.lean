/-
The caps, and the part of the four-torus off the poles of the slope, with the two actions.
-/
import Canon.Lemmas.CassonGordon.Trefoil.CapCoordinates
import Canon.Lemmas.Manifold.GluedManifold

/-!
# The pieces of the filling

`Hex.SlopeDomain` is the part of the 4-torus where the slope of the second pair has no pole; the
group of order nine acts on it by `deck₄`.  `Hex.Cap` consists of three discs times tori; the
group acts on it by translations, which permute the discs by the second residue.

## Main definitions

* `Knot.CassonGordon.Hex.SlopeDomain`, `Knot.CassonGordon.Hex.Cap`.
* `Knot.CassonGordon.Hex.capOffset`: the position in the disc.

## Main results

* `Knot.CassonGordon.Hex.exists_capPoint`: the coordinates cover the caps off their centres.
* `Knot.CassonGordon.Hex.isCompact_capCore`, `Knot.CassonGordon.Hex.isCompact_slope_le`: compact
  cores of the two pieces.
-/

open Set Filter Topology Complex Function Metric
open scoped Real PeriodPair Manifold ContDiff
open Manifold (FlatTorus polar)
open Manifold.FlatTorus (proj)

noncomputable section

namespace Knot.CassonGordon.Hex

/-! ### The part of the torus off the poles -/

theorem isClosed_poleSet : IsClosed {p : FlatTorus 2 | p ≠ 0 ∧ wpd p = 0} := by
  have h : {p : FlatTorus 2 | p ≠ 0 ∧ wpd p = 0} ⊆
      {halfPoint, turn halfPoint, turn (turn halfPoint)} := fun p hp => by
    simpa using (wpd_eq_zero_iff hp.1).1 hp.2
  exact ((Set.toFinite _).subset h).isClosed

/-- The part of the 4-torus where the slope of the second pair has no pole. -/
def SlopeDomain : TopologicalSpace.Opens (FlatTorus 4) :=
  ⟨{q | base q ∉ {p : FlatTorus 2 | p ≠ 0 ∧ wpd p = 0}},
    isClosed_poleSet.isOpen_compl.preimage continuous_base⟩

theorem mem_slopeDomain {q : FlatTorus 4} :
    q ∈ SlopeDomain ↔ base q = 0 ∨ wpd (base q) ≠ 0 := by
  change ¬(base q ≠ 0 ∧ wpd (base q) = 0) ↔ _
  tauto

theorem mem_slopeDomain_of_slope_ne_zero {q : FlatTorus 4} (h : slope (base q) ≠ 0) :
    q ∈ SlopeDomain :=
  mem_slopeDomain.2 (.inr (slope_ne_zero_iff.1 h).2.2)

theorem upper_le_slopeDomain : Upper ≤ SlopeDomain := fun _ h =>
  mem_slopeDomain_of_slope_ne_zero h

/-- The slope is smooth off its poles. -/
theorem contMDiffAt_slope_of_noPole {p : FlatTorus 2} (hp : p = 0 ∨ wpd p ≠ 0) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ slope p := by
  obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective p
  exact contMDiffAt_of_analytic slope_proj (analyticAt_ratio
    (hp.imp proj_eq_zero_iff.1 fun h => by simpa using h))

theorem contMDiff_base : ContMDiff (𝓡 4) (𝓡 2) ∞ base :=
  Manifold.FlatTorus.contMDiff_of_comp_proj (by
    rw [show base ∘ proj = proj ∘ pick 2 3 from funext base_proj]
    exact (Manifold.FlatTorus.contMDiff_proj ∞).comp (contDiff_pick 2 3).contMDiff)

theorem contMDiff_slope_base :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ fun a : SlopeDomain => slope (base (a : FlatTorus 4)) := fun a =>
  (contMDiffAt_slope_of_noPole (mem_slopeDomain.1 a.2)).comp a
    (contMDiff_base.comp contMDiff_subtype_val a)

theorem deck₄_mem_slopeDomain (g : Deck) {q : FlatTorus 4} (hq : q ∈ SlopeDomain) :
    deck₄ g q ∈ SlopeDomain := by
  have hw : ∀ k : ℕ, ∀ p, wpd (turn^[k] p) = wpd p := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro p; rw [iterate_succ_apply', wpd_turn, ih]
  have hb : base (deck₄ g q) = turn^[g.2.val] (base q) := by simp [deck₄, deck]
  rw [mem_slopeDomain, hb, hw]
  exact (mem_slopeDomain.1 hq).imp_left fun h => by rw [h, iterate_fixed turn_zero]

instance : MulAction (Multiplicative Deck) SlopeDomain where
  smul g q := ⟨deck₄ g.toAdd q, deck₄_mem_slopeDomain _ q.2⟩
  one_smul q := Subtype.ext (deck₄_zero q)
  mul_smul g h q := Subtype.ext (deck₄_deck₄ g.toAdd h.toAdd q).symm

theorem coe_smul_slopeDomain (g : Multiplicative Deck) (q : SlopeDomain) :
    ((g • q : SlopeDomain) : FlatTorus 4) = deck₄ g.toAdd q := rfl

theorem contMDiff_smul_slopeDomain (g : Multiplicative Deck) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : SlopeDomain → SlopeDomain) :=
  (ContMDiff.subtypeVal_comp_iff SlopeDomain _).1
    ((contMDiff_deck₄ g.toAdd).comp contMDiff_subtype_val)

instance : ContinuousConstSMul (Multiplicative Deck) SlopeDomain :=
  ⟨fun g => (contMDiff_smul_slopeDomain g).continuous⟩

/-- The parts where the slope is bounded are compact. -/
theorem isCompact_slope_le (b : ℝ) :
    IsCompact {a : SlopeDomain | ‖slope (base (a : FlatTorus 4))‖ ≤ b} := by
  rw [Subtype.isCompact_iff]
  refine (IsClosed.isCompact ?_)
  refine isClosed_of_closure_subset fun q hq => ?_
  by_cases hD : q ∈ SlopeDomain
  · refine ⟨⟨q, hD⟩, show ‖slope (base q)‖ ≤ b from le_of_not_gt fun h => ?_, rfl⟩
    have hc : ContinuousAt (fun x => ‖slope (base x)‖) q :=
      ((contMDiffAt_slope_of_noPole (mem_slopeDomain.1 hD)).continuousAt.comp
        continuous_base.continuousAt).norm
    obtain ⟨x, hx, a, ha, rfl⟩ := mem_closure_iff_nhds.1 hq _ (hc.eventually (lt_mem_nhds h))
    exact (show ‖slope (base (a : FlatTorus 4))‖ ≤ b from ha).not_gt hx
  · rw [mem_slopeDomain, not_or, not_not] at hD
    obtain ⟨h0, hd⟩ := hD
    have hp : wp (base q) ≠ 0 := fun h => g₃_ne_zero (by
      have := wpd_sq h0
      rw [hd, h] at this
      simpa using this.symm)
    have hm : (0 : ℝ) < max b 1 := lt_max_of_lt_right one_pos
    have hr : ContinuousAt (fun x => wpd (base x) / wp (base x)) q :=
      ((continuousAt_wp h0).2.comp continuous_base.continuousAt).div
        ((continuousAt_wp h0).1.comp continuous_base.continuousAt) hp
    obtain ⟨x, ⟨hx, hx0, hxp⟩, a, ha, rfl⟩ := mem_closure_iff_nhds.1 hq _
      ((hr.norm.eventually (gt_mem_nhds (show ‖wpd (base q) / wp (base q)‖ < (max b 1)⁻¹ by
          rw [hd, zero_div, norm_zero]; positivity))).and
        ((continuous_base.continuousAt.eventually_ne h0).and
          (((continuousAt_wp h0).1.comp continuous_base.continuousAt).eventually_ne hp)))
    have hw : wpd (base (a : FlatTorus 4)) ≠ 0 := (mem_slopeDomain.1 a.2).resolve_left hx0
    have hs : 0 < ‖slope (base (a : FlatTorus 4))‖ := norm_pos_iff.2 (div_ne_zero hxp hw)
    rw [← inv_div, norm_inv] at hx
    exact absurd ((inv_lt_inv₀ hs hm).1 hx) (not_lt.2 (ha.trans (le_max_left b 1)))

/-! ### The caps -/

/-- The position of a point of `ℝ⁴` with respect to the centre of the disc `j`. -/
def offset (j : ZMod 3) (x : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨x 0 - (j.val : ℝ) / 3, x 1⟩

theorem continuous_offset (j : ZMod 3) : Continuous (offset j) := by
  have h : offset j = fun x => ((x 0 - (j.val : ℝ) / 3 : ℝ) : ℂ) + (x 1 : ℂ) * I :=
    funext fun x => (Complex.ext (by simp [offset]) (by simp [offset]))
  rw [h]
  fun_prop

theorem contDiff_offset (j : ZMod 3) : ContDiff ℝ ∞ (offset j) := by
  have h : offset j = fun x => ((x 0 - (j.val : ℝ) / 3 : ℝ) : ℂ) + (x 1 : ℂ) * I :=
    funext fun x => (Complex.ext (by simp [offset]) (by simp [offset]))
  rw [h]
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x 0 - (j.val : ℝ) / 3 :=
    (contDiff_euclidean.1 contDiff_id 0).sub contDiff_const
  exact (ofRealCLM.contDiff.comp h0).add
    ((ofRealCLM.contDiff.comp (by fun_prop)).mul contDiff_const)

/-- Two nearby lifts in the discs of the same point have the same position. -/
theorem offset_eq {j j' : ZMod 3} {x x' : EuclideanSpace ℝ (Fin 4)} (h : proj x = proj x')
    (hx : ‖offset j x‖ < 1 / 8) (hx' : ‖offset j' x'‖ < 1 / 8) :
    j = j' ∧ offset j x = offset j' x' := by
  obtain ⟨a, ha⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 h 0
  obtain ⟨b, hb⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 h 1
  have hre := (abs_re_le_norm (offset j x)).trans_lt hx
  have hre' := (abs_re_le_norm (offset j' x')).trans_lt hx'
  have him := (abs_im_le_norm (offset j x)).trans_lt hx
  have him' := (abs_im_le_norm (offset j' x')).trans_lt hx'
  simp only [offset, abs_lt] at hre hre' him him'
  obtain rfl : b = 0 := by
    have h1 : (b : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < b := by linarith
    have : b < 1 := by exact_mod_cast h1
    have : -1 < b := by exact_mod_cast h2
    omega
  have hj : 3 * a = (j'.val : ℤ) - j.val := by
    have h1 : ((3 * a - ((j'.val : ℤ) - j.val) : ℤ) : ℝ) < 1 := by push_cast; linarith
    have h2 : (-1 : ℝ) < ((3 * a - ((j'.val : ℤ) - j.val) : ℤ) : ℝ) := by push_cast; linarith
    have : 3 * a - ((j'.val : ℤ) - j.val) < 1 := by exact_mod_cast h1
    have : -1 < 3 * a - ((j'.val : ℤ) - j.val) := by exact_mod_cast h2
    omega
  have := ZMod.val_lt j
  have := ZMod.val_lt j'
  obtain rfl : j = j' := ZMod.val_injective 3 (by omega)
  obtain rfl : a = 0 := by omega
  refine ⟨rfl, Complex.ext ?_ ?_⟩ <;> push_cast at ha hb <;> simp only [offset] <;> linarith

/-- **The caps**: three discs times tori. -/
def Cap : TopologicalSpace.Opens (FlatTorus 4) :=
  ⟨proj '' {x | ∃ j, ‖offset j x‖ < 1 / 8}, by
    refine Manifold.FlatTorus.isOpenMap_proj _ ?_
    simp only [ofPred_exists]
    exact isOpen_iUnion fun j => isOpen_lt (continuous_offset j).norm continuous_const⟩

theorem mem_cap {q : FlatTorus 4} :
    q ∈ Cap ↔ ∃ x j, ‖offset j x‖ < 1 / 8 ∧ proj x = q :=
  ⟨fun ⟨x, ⟨j, hj⟩, h⟩ => ⟨x, j, hj, h⟩, fun ⟨x, j, hj, h⟩ => ⟨x, ⟨j, hj⟩, h⟩⟩

theorem exists_capVector_lift (g : Deck) (j : ZMod 3) (x : EuclideanSpace ℝ (Fin 4)) :
    ∃ x', proj x' = proj (capVector g) + proj x ∧ offset (j + g.2) x' = offset j x := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ,
      (j.val : ℝ) / 3 + (g.2.val : ℝ) / 3 - ((j + g.2).val : ℝ) / 3 = n := by
    rcases coe_third_add j g.2 with h | h
    · exact ⟨0, by push_cast; linarith⟩
    · exact ⟨1, by push_cast; linarith⟩
  refine ⟨capVector g + x - (n : ℝ) • EuclideanSpace.single 0 1, ?_, ?_⟩
  · rw [← Manifold.FlatTorus.proj_add, Manifold.FlatTorus.proj_eq_proj_iff]
    intro i
    fin_cases i
    · exact ⟨n, by simp⟩
    all_goals exact ⟨0, by simp⟩
  · refine Complex.ext ?_ ?_
    · simp [offset, capVector, -ZMod.natCast_val]
      linarith
    · simp [offset, capVector]

theorem capAct_mem (g : Deck) {q : FlatTorus 4} (hq : q ∈ Cap) : capAct g q ∈ Cap := by
  obtain ⟨x, j, hj, rfl⟩ := mem_cap.1 hq
  obtain ⟨x', hp, ho⟩ := exists_capVector_lift g j x
  exact mem_cap.2 ⟨x', j + g.2, ho ▸ hj, hp⟩

instance : MulAction (Multiplicative Deck) Cap where
  smul g q := ⟨capAct g.toAdd q, capAct_mem _ q.2⟩
  one_smul q := Subtype.ext (capAct_zero q)
  mul_smul g h q := Subtype.ext (capAct_capAct g.toAdd h.toAdd q).symm

theorem coe_smul_cap (g : Multiplicative Deck) (q : Cap) :
    ((g • q : Cap) : FlatTorus 4) = capAct g.toAdd q := rfl

theorem contMDiff_smul_cap (g : Multiplicative Deck) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : Cap → Cap) :=
  (ContMDiff.subtypeVal_comp_iff Cap _).1
    ((contMDiff_capAct g.toAdd).comp contMDiff_subtype_val)

instance : ContinuousConstSMul (Multiplicative Deck) Cap :=
  ⟨fun g => (contMDiff_smul_cap g).continuous⟩

/-- The translations are free. -/
theorem capAct_eq_self {g : Deck} {q : FlatTorus 4} (h : capAct g q = q) : g = 0 := by
  rw [capAct, Manifold.FlatTorus.addDiffeo_apply, add_eq_right,
    ← Manifold.FlatTorus.proj_zero (d := 4), Manifold.FlatTorus.proj_eq_proj_iff] at h
  have key : ∀ i : ZMod 3, ∀ n : ℤ, 0 - (i.val : ℝ) / 3 = n → i = 0 := fun i n hn => by
    have h3 : ((3 * n : ℤ) : ℝ) = ((-(i.val : ℤ) : ℤ) : ℝ) := by push_cast; linarith
    have h4 := Int.cast_injective h3
    have := ZMod.val_lt i
    exact (ZMod.val_eq_zero i).1 (by omega)
  obtain ⟨a, ha⟩ := h 0
  obtain ⟨b, hb⟩ := h 2
  simp [capVector, -ZMod.natCast_val] at ha hb
  exact Prod.ext (key _ b (by linarith)) (key _ a (by linarith))

/-- The position in the disc. -/
def capOffset (q : Cap) : ℂ :=
  let x := Classical.choose (mem_cap.1 q.2)
  offset (Classical.choose (Classical.choose_spec (mem_cap.1 q.2))) x

theorem capOffset_eq {q : Cap} {j : ZMod 3} {x : EuclideanSpace ℝ (Fin 4)}
    (hj : ‖offset j x‖ < 1 / 8) (h : proj x = (q : FlatTorus 4)) : capOffset q = offset j x := by
  obtain ⟨h1, h2⟩ := Classical.choose_spec (Classical.choose_spec (mem_cap.1 q.2))
  exact ((offset_eq (h.trans h2.symm) hj h1).2).symm

theorem norm_capOffset_lt (q : Cap) : ‖capOffset q‖ < 1 / 8 :=
  (Classical.choose_spec (Classical.choose_spec (mem_cap.1 q.2))).1

theorem capOffset_smul (g : Multiplicative Deck) (q : Cap) : capOffset (g • q) = capOffset q := by
  obtain ⟨x, j, hj, hx⟩ := mem_cap.1 q.2
  obtain ⟨x', hp, ho⟩ := exists_capVector_lift g.toAdd j x
  rw [capOffset_eq (q := g • q) (j := j + g.toAdd.2) (x := x') (ho ▸ hj)
    (by rw [hp, hx]; rfl), capOffset_eq hj hx, ho]

theorem contMDiff_capOffset : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ capOffset := by
  intro q
  obtain ⟨x, j, hj, hx⟩ := mem_cap.1 q.2
  let O : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) :=
    ⟨{y | ‖offset j y‖ < 1 / 8}, isOpen_lt (continuous_offset j).norm continuous_const⟩
  let P : O → Cap := fun y => ⟨proj y, mem_cap.2 ⟨y, j, y.2, rfl⟩⟩
  have hP : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ P ⟨x, hj⟩ := by
    refine Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val Cap _) ?_
    exact IsLocalDiffeomorphAt.comp (𝓡 4) (FlatTorus 4)
      (Manifold.isLocalDiffeomorph_subtype_val O ⟨x, hj⟩)
      (Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ _)
  have hq : P ⟨x, hj⟩ = q := Subtype.ext hx
  rw [← hq]
  exact Manifold.contMDiffAt_of_eventually_comp_eq hP
    ((contDiff_offset j).contMDiff.comp contMDiff_subtype_val _)
    (Eventually.of_forall fun y => capOffset_eq y.2 rfl)

theorem offset_capLift (j : ZMod 3) (y : EuclideanSpace ℝ (Fin 4)) :
    offset j (capLift j y) = polar (2 * π) (y 0, y 1) :=
  Complex.ext (by simp [offset, capLift]) (by simp [offset, capLift])

theorem capPoint_mem (j : ZMod 3) {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ Param) :
    capPoint j y ∈ Cap :=
  mem_cap.2 ⟨capLift j y, j, by rw [offset_capLift, Manifold.norm_polar _ hy.1.le]; exact hy.2,
    rfl⟩

theorem capOffset_capPoint (j : ZMod 3) {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ Param) :
    capOffset ⟨capPoint j y, capPoint_mem j hy⟩ = polar (2 * π) (y 0, y 1) :=
  (capOffset_eq (j := j) (x := capLift j y)
    (by rw [offset_capLift, Manifold.norm_polar _ hy.1.le]; exact hy.2) rfl).trans
    (offset_capLift j y)

/-- **The coordinates cover the caps off their centres.** -/
theorem exists_capPoint {q : Cap} (hq : capOffset q ≠ 0) :
    ∃ j, ∃ y ∈ Param, capPoint j y = q := by
  obtain ⟨x, j, hj, hx⟩ := mem_cap.1 q.2
  rw [capOffset_eq hj hx] at hq
  refine ⟨j, !₂[‖offset j x‖, arg (offset j x) / (2 * π), x 2, x 3],
    ⟨norm_pos_iff.2 hq, hj⟩, ?_⟩
  rw [← hx, capPoint]
  refine congrArg proj (PiLp.ext fun i => ?_)
  have h : polar (2 * π) (‖offset j x‖, arg (offset j x) / (2 * π)) = offset j x := by
    rw [polar, mul_div_cancel₀ _ (by positivity)]
    exact Complex.norm_mul_exp_arg_mul_I _
  fin_cases i
  · show (j.val : ℝ) / 3 + (polar (2 * π) (‖offset j x‖, arg (offset j x) / (2 * π))).re = x 0
    rw [h]
    exact add_sub_cancel _ _
  · show (polar (2 * π) (‖offset j x‖, arg (offset j x) / (2 * π))).im = x 1
    rw [h]
    rfl
  · rfl
  · rfl

/-- The closed smaller discs are compact. -/
theorem isCompact_capCore {ρ : ℝ} (hρ : ρ < 1 / 8) :
    IsCompact {q : Cap | ‖capOffset q‖ ≤ ρ} := by
  rw [Subtype.isCompact_iff]
  let B : Set (EuclideanSpace ℝ (Fin 4)) := {x | ∀ i, |x i| ≤ 2}
  have hB : IsCompact B := by
    have h := (isCompact_univ_pi (ι := Fin 4) (s := fun _ => Icc (-2 : ℝ) 2)
      fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
    convert h using 1
    ext x
    simp only [B, mem_ofPred_eq, mem_image, mem_univ_pi, mem_Icc, abs_le]
    exact ⟨fun h => ⟨fun i => x i, h, rfl⟩, by rintro ⟨f, hf, rfl⟩; exact hf⟩
  have hK : IsCompact (⋃ j : ZMod 3, B ∩ {x | ‖offset j x‖ ≤ ρ}) :=
    isCompact_iUnion fun j =>
      hB.inter_right (isClosed_le (continuous_offset j).norm continuous_const)
  convert hK.image (Manifold.FlatTorus.continuous_proj (d := 4)) using 1
  ext p
  simp only [mem_image, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, j, hj, hx⟩ := mem_cap.1 q.2
    rw [capOffset_eq hj hx] at hq
    refine ⟨!₂[x 0, x 1, Int.fract (x 2), Int.fract (x 3)], ⟨j, fun i => ?_, hq⟩, ?_⟩
    · have hre := (abs_re_le_norm (offset j x)).trans_lt hj
      have him := (abs_im_le_norm (offset j x)).trans_lt hj
      have := ZMod.val_lt j
      have h3 : (j.val : ℝ) ≤ 2 := by exact_mod_cast (by omega : j.val ≤ 2)
      have h0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
      simp only [offset, abs_lt] at hre him
      rw [abs_le]
      fin_cases i <;> simp <;>
        constructor <;> linarith [Int.fract_nonneg (x 2), Int.fract_lt_one (x 2),
          Int.fract_nonneg (x 3), Int.fract_lt_one (x 3)]
    · rw [← hx, Manifold.FlatTorus.proj_eq_proj_iff]
      intro i
      fin_cases i
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨⌊x 2⌋, by simp⟩
      · exact ⟨⌊x 3⌋, by simp⟩
  · rintro ⟨x, ⟨j, -, hx⟩, rfl⟩
    refine ⟨⟨proj x, mem_cap.2 ⟨x, j, hx.trans_lt hρ, rfl⟩⟩, ?_, rfl⟩
    rwa [capOffset_eq (hx.trans_lt hρ) rfl]

end Knot.CassonGordon.Hex

end
