import Canon.Lemmas.Braid.Homological.Lift
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.Topology.DiscTwist
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Instances.Int

/-!
# The Lawrence–Krammer cover of the disc without marked points

When the set of marked points is empty, the product function of the configuration space is
constantly `1`, so the first logarithm of a point of the cover `Braid.LKCover ∅` is an integer
multiple of `2 π i`; this integer is the *sheet* of the point.  The points of one sheet form a
contractible space: a point `({x, y}, u, v)` is determined by `u`, the midpoint `(x + y) / 2`
and `v`, since `x - y = ± exp (v / 2)`, and the midpoint and `v` can be moved to `0` without
leaving the cover.  Hence the cover is homotopy equivalent to the discrete space of its sheets.

## Main results

* `Braid.LKCover.sheet`: the sheet of a point, a continuous function with integer values.
* `Braid.LKCover.homotopyEquivInt`: the homotopy equivalence between `LKCover ∅` and `ℤ`.
* `Braid.LKCover.homotopic_id_of_sheet`: a continuous self-map of `LKCover ∅` that preserves
  the sheets is homotopic to the identity.
* `Braid.LKCover.subsingleton_singularHomology_empty`: the homology of `LKCover ∅` vanishes in
  positive degrees.
* `Braid.LKCover.singularHomologyZeroEquivEmpty`: its homology of degree `0` is the free abelian
  group on the sheets.
* `Braid.LKCover.singularHomology_zero_map_deck_ne`: a covering transformation that moves the
  sheets does not act as the identity on the homology of degree `0`.
* `Braid.discTwist a`: the twist of the disc by the angle `a`, which rotates the disc of radius
  `1 / 2` and fixes the boundary circle.
* `Braid.LKCover.logs_centre_of_twist`: the lift of the twist by the angle `a` adds `2 a i` to
  the second logarithm of the centre of each sheet; so the half turn that exchanges the points
  `1 / 2` and `-1 / 2` lifts there to the covering transformation `(0, 1)`
  (`Braid.LKCover.eq_deck_centre_of_twist_pi`), and the full turn to `(0, 2)`
  (`Braid.LKCover.eq_deck_centre_of_twist_two_pi`).

The file begins with a general fact on singular homology: two continuous maps that induce the
same map on the homology of degree `0` send every point into the same path component
(`AlgebraicTopology.joined_of_singularHomologyFunctor_zero_map_eq`).
-/

universe w v u

open CategoryTheory Limits Simplicial

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C]

/-- A map of simplicial sets sends the class of a vertex in the zeroth homology to the class of
its image. -/
theorem liftCycles_ιChainComplex_homologyπ_homologyMap {X Y : SSet.{w}} (f : X ⟶ Y) (R : C)
    (x : X _⦋0⦌) :
    (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
        (X.chainComplex R).homologyπ 0 ≫ SSet.homologyMap f R 0 =
      (Y.chainComplex R).liftCycles (Y.ιChainComplex (f.app _ x)) 0 (by simp) (by simp) ≫
        (Y.chainComplex R).homologyπ 0 := by
  dsimp only [SSet.homologyMap]
  rw [HomologicalComplex.homologyπ_naturality, HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  simp only [ι_chainComplexMap_f]

/-- Two maps of simplicial sets that induce the same map on the zeroth homology with
coefficients in a non-zero object send every vertex into the same connected component. -/
theorem π₀_mk_eq_of_homologyMap_eq {X Y : SSet.{w}} {f g : X ⟶ Y} (R : C) (hR : 𝟙 R ≠ 0)
    (h : SSet.homologyMap f R 0 = SSet.homologyMap g R 0) (x : X _⦋0⦌) :
    π₀.mk (f.app _ x) = π₀.mk (g.app _ x) := by
  by_contra hne
  have h1 := liftCycles_ιChainComplex_homologyπ_homologyMap f R x
  have h2 := liftCycles_ιChainComplex_homologyπ_homologyMap g R x
  rw [h] at h1
  have h3 := congrArg (· ≫ (Y.homology₀Iso R).hom) (h1.symm.trans h2)
  simp only [Category.assoc, liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom] at h3
  classical
  have h4 := congrArg
    (· ≫ Sigma.desc (fun j : π₀ Y => if j = π₀.mk (f.app _ x) then 𝟙 R else 0)) h3
  simp only [colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app, if_true] at h4
  rw [if_neg (fun e => hne e.symm)] at h4
  exact hR h4

end SSet

namespace AlgebraicTopology

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C]

/-- Two continuous maps that induce the same map on the zeroth singular homology with
coefficients in a non-zero object send every point into the same path component. -/
theorem joined_of_singularHomologyFunctor_zero_map_eq {X Y : TopCat.{w}} {f g : X ⟶ Y} (R : C)
    (hR : 𝟙 R ≠ 0)
    (h : ((singularHomologyFunctor C 0).obj R).map f = ((singularHomologyFunctor C 0).obj R).map g)
    (x : X) : Joined (f x) (g x) := by
  have h1 := SSet.π₀_mk_eq_of_homologyMap_eq (f := TopCat.toSSet.map f) (g := TopCat.toSSet.map g)
    R hR h (TopCat.toSSetObj₀Equiv.symm x)
  have h2 := congrArg TopCat.zerothHomotopyEquiv.symm h1
  rw [TopCat.zerothHomotopyEquiv_symm_mk, TopCat.zerothHomotopyEquiv_symm_mk] at h2
  exact Quotient.exact h2

end AlgebraicTopology

open Set Metric

namespace Braid

namespace PairConfig

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The midpoint `(x + y) / 2` of a configuration `{x, y}`. -/
noncomputable def mid : PairConfig P → ℂ :=
  Quotient.lift (fun w : orderedConfig P => ((w.1.1 : ℂ) + (w.1.2 : ℂ)) / 2)
    (by
      rintro a b (hab | hab)
      · simp only [hab]
      · simp only [hab, Prod.fst_swap, Prod.snd_swap, add_comm])

/-- The midpoint is a continuous function on the configuration space. -/
theorem continuous_mid : Continuous (mid P) := by
  unfold mid
  refine Continuous.quotient_lift ?_ _
  fun_prop

/-- Without marked points the product function is constantly `1`. -/
theorem punctureProd_empty (c : PairConfig (∅ : Finset (Metric.ball (0 : ℂ) 1))) :
    punctureProd ∅ c = 1 := by
  induction c using Quotient.inductionOn with
  | _ w => exact Finset.prod_empty

end PairConfig

namespace LKCover

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- Half of the square root `exp (v / 2)` of the squared difference that the second logarithm
`v` of a point of the cover singles out. -/
noncomputable def halfDiff (x : LKCover P) : ℂ :=
  Complex.exp (x.1.2.2 / 2) / 2

/-- The two points of the configuration under a point of the cover are its midpoint plus and
minus `halfDiff`. -/
theorem exists_rep (x : LKCover P) : ∃ w : orderedConfig P,
    Quotient.mk (swapSetoid P) w = proj P x ∧
      PairConfig.mid P (proj P x) + halfDiff P x = w.1.1 ∧
      PairConfig.mid P (proj P x) - halfDiff P x = w.1.2 := by
  obtain ⟨⟨c, u, v⟩, hu, hv⟩ := x
  induction c using Quotient.inductionOn with
  | _ w =>
    have h1 : Complex.exp (v / 2) ^ 2 = Complex.exp v := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h2 : Complex.exp v = ((w.1.1 : ℂ) - (w.1.2 : ℂ)) ^ 2 := hv
    have hsq : (Complex.exp (v / 2) / 2) ^ 2 = (((w.1.1 : ℂ) - (w.1.2 : ℂ)) / 2) ^ 2 := by
      rw [div_pow, h1, h2, div_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · refine ⟨w, rfl, ?_, ?_⟩
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ)) / 2 + Complex.exp (v / 2) / 2 = _
        rw [h]
        ring
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ)) / 2 - Complex.exp (v / 2) / 2 = _
        rw [h]
        ring
    · refine ⟨⟨Prod.swap w.1, w.2.2.1, w.2.1, fun e => w.2.2.2 e.symm⟩,
        Quotient.sound (Or.inr rfl), ?_, ?_⟩
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ)) / 2 + Complex.exp (v / 2) / 2 = (w.1.2 : ℂ)
        rw [h]
        ring
      · show ((w.1.1 : ℂ) + (w.1.2 : ℂ)) / 2 - Complex.exp (v / 2) / 2 = (w.1.1 : ℂ)
        rw [h]
        ring

/-- The midpoint plus `halfDiff` lies in the closed unit disc. -/
theorem norm_mid_add_halfDiff_le (x : LKCover P) :
    ‖PairConfig.mid P (proj P x) + halfDiff P x‖ ≤ 1 := by
  obtain ⟨w, -, h, -⟩ := exists_rep P x
  rw [h]
  exact mem_closedBall_zero_iff.1 w.1.1.2

/-- The midpoint minus `halfDiff` lies in the closed unit disc. -/
theorem norm_mid_sub_halfDiff_le (x : LKCover P) :
    ‖PairConfig.mid P (proj P x) - halfDiff P x‖ ≤ 1 := by
  obtain ⟨w, -, -, h⟩ := exists_rep P x
  rw [h]
  exact mem_closedBall_zero_iff.1 w.1.2.2

/-- The number `halfDiff` has norm at most `1`. -/
theorem norm_halfDiff_le (x : LKCover P) : ‖halfDiff P x‖ ≤ 1 := by
  have e : halfDiff P x = (1 / 2 : ℝ) • (PairConfig.mid P (proj P x) + halfDiff P x) -
      (1 / 2 : ℝ) • (PairConfig.mid P (proj P x) - halfDiff P x) := by
    simp only [Complex.real_smul]
    push_cast
    ring
  have h1 := norm_mid_add_halfDiff_le P x
  have h2 := norm_mid_sub_halfDiff_le P x
  calc ‖halfDiff P x‖ ≤ ‖(1 / 2 : ℝ) • (PairConfig.mid P (proj P x) + halfDiff P x)‖ +
        ‖(1 / 2 : ℝ) • (PairConfig.mid P (proj P x) - halfDiff P x)‖ :=
        (congrArg norm e).le.trans (norm_sub_le _ _)
    _ = 1 / 2 * ‖PairConfig.mid P (proj P x) + halfDiff P x‖ +
        1 / 2 * ‖PairConfig.mid P (proj P x) - halfDiff P x‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ 1 := by linarith

/-! ### The contraction of the sheets -/

/-- The factor of the midpoint at the time `s` of the contraction: `1 - 2 s`, cut off at `0`. -/
noncomputable def shrinkMid (s : unitInterval) : ℝ :=
  max 0 (1 - 2 * (s : ℝ))

/-- The factor of the second logarithm at the time `s` of the contraction: `2 - 2 s`, cut off
at `1`. -/
noncomputable def shrinkLog (s : unitInterval) : ℝ :=
  min 1 (2 - 2 * (s : ℝ))

theorem continuous_shrinkMid : Continuous shrinkMid := by
  unfold shrinkMid
  fun_prop

theorem continuous_shrinkLog : Continuous shrinkLog := by
  unfold shrinkLog
  fun_prop

theorem shrinkMid_nonneg (s : unitInterval) : 0 ≤ shrinkMid s :=
  le_max_left _ _

theorem shrinkMid_le_one (s : unitInterval) : shrinkMid s ≤ 1 :=
  max_le zero_le_one (by linarith [s.2.1])

theorem shrinkLog_nonneg (s : unitInterval) : 0 ≤ shrinkLog s :=
  le_min zero_le_one (by linarith [s.2.2])

theorem shrinkLog_le_one (s : unitInterval) : shrinkLog s ≤ 1 :=
  min_le_left _ _

/-- At each time the second logarithm is still untouched or the midpoint has reached `0`. -/
theorem shrinkLog_eq_one_or_shrinkMid_eq_zero (s : unitInterval) :
    shrinkLog s = 1 ∨ shrinkMid s = 0 := by
  rcases le_total (s : ℝ) (1 / 2) with h | h
  · exact Or.inl (min_eq_left (by linarith))
  · exact Or.inr (max_eq_left (by linarith))

theorem shrinkMid_zero : shrinkMid 0 = 1 := by
  simp [shrinkMid]

theorem shrinkLog_zero : shrinkLog 0 = 1 := by
  simp [shrinkLog]

theorem shrinkMid_one : shrinkMid 1 = 0 := by
  simp [shrinkMid]

theorem shrinkLog_one : shrinkLog 1 = 0 := by
  simp [shrinkLog]

/-- The midpoint at a stage of the contraction. -/
noncomputable def movedMid (p : unitInterval × LKCover ∅) : ℂ :=
  (shrinkMid p.1 : ℂ) * PairConfig.mid ∅ (proj ∅ p.2)

/-- The second logarithm at a stage of the contraction. -/
noncomputable def movedLog (p : unitInterval × LKCover ∅) : ℂ :=
  (shrinkLog p.1 : ℂ) * p.2.1.2.2

/-- Half of the difference of the two points at a stage of the contraction. -/
noncomputable def movedHalf (p : unitInterval × LKCover ∅) : ℂ :=
  Complex.exp (movedLog p / 2) / 2

theorem continuous_movedMid : Continuous movedMid := by
  unfold movedMid
  exact (Complex.continuous_ofReal.comp (continuous_shrinkMid.comp continuous_fst)).mul
    ((PairConfig.continuous_mid ∅).comp ((continuous_proj ∅).comp continuous_snd))

theorem continuous_movedLog : Continuous movedLog := by
  unfold movedLog
  exact (Complex.continuous_ofReal.comp (continuous_shrinkLog.comp continuous_fst)).mul
    ((continuous_logSep ∅).comp continuous_snd)

theorem continuous_movedHalf : Continuous movedHalf := by
  unfold movedHalf
  exact (Complex.continuous_exp.comp (continuous_movedLog.div_const 2)).div_const 2

theorem movedHalf_ne_zero (p : unitInterval × LKCover ∅) : movedHalf p ≠ 0 :=
  div_ne_zero (Complex.exp_ne_zero _) two_ne_zero

/-- The norm of `movedHalf` once the midpoint has reached `0`. -/
theorem norm_movedHalf_le (p : unitInterval × LKCover ∅) : ‖movedHalf p‖ ≤ 1 := by
  have h := norm_halfDiff_le ∅ p.2
  unfold halfDiff at h
  unfold movedHalf movedLog
  rw [norm_div, Complex.norm_exp] at h ⊢
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2] at h ⊢
  have hre : ((shrinkLog p.1 : ℂ) * p.2.1.2.2 / 2).re = shrinkLog p.1 * (p.2.1.2.2 / 2).re := by
    rw [mul_div_assoc, Complex.re_ofReal_mul]
  rw [hre]
  have hb0 := shrinkLog_nonneg p.1
  have hb1 := shrinkLog_le_one p.1
  have key : Real.exp (shrinkLog p.1 * (p.2.1.2.2 / 2).re) ≤ 2 := by
    rcases le_total (p.2.1.2.2 / 2).re 0 with hr | hr
    · calc Real.exp (shrinkLog p.1 * (p.2.1.2.2 / 2).re) ≤ Real.exp 0 :=
          Real.exp_le_exp.2 (mul_nonpos_of_nonneg_of_nonpos hb0 hr)
        _ ≤ 2 := by rw [Real.exp_zero]; norm_num
    · calc Real.exp (shrinkLog p.1 * (p.2.1.2.2 / 2).re) ≤ Real.exp ((p.2.1.2.2 / 2).re) :=
          Real.exp_le_exp.2 (mul_le_of_le_one_left hr hb1)
        _ ≤ 2 := by
          have := (div_le_one (by norm_num : (0 : ℝ) < 2)).1 h
          exact this
  exact (div_le_one (by norm_num : (0 : ℝ) < 2)).2 key

/-- The first point of the moved configuration lies in the closed unit disc. -/
theorem norm_movedMid_add_le (p : unitInterval × LKCover ∅) :
    ‖movedMid p + movedHalf p‖ ≤ 1 := by
  rcases shrinkLog_eq_one_or_shrinkMid_eq_zero p.1 with h | h
  · have hh : movedHalf p = halfDiff ∅ p.2 := by
      unfold movedHalf movedLog halfDiff
      rw [h, Complex.ofReal_one, one_mul]
    have ha0 := shrinkMid_nonneg p.1
    have ha1 := shrinkMid_le_one p.1
    have h1 := norm_mid_add_halfDiff_le ∅ p.2
    have h2 := norm_mid_sub_halfDiff_le ∅ p.2
    have e : movedMid p + movedHalf p =
        ((1 + shrinkMid p.1) / 2 : ℝ) • (PairConfig.mid ∅ (proj ∅ p.2) + halfDiff ∅ p.2) -
          ((1 - shrinkMid p.1) / 2 : ℝ) • (PairConfig.mid ∅ (proj ∅ p.2) - halfDiff ∅ p.2) := by
      rw [hh]
      unfold movedMid
      simp only [Complex.real_smul]
      push_cast
      ring
    calc ‖movedMid p + movedHalf p‖
        ≤ ‖((1 + shrinkMid p.1) / 2 : ℝ) • (PairConfig.mid ∅ (proj ∅ p.2) + halfDiff ∅ p.2)‖ +
          ‖((1 - shrinkMid p.1) / 2 : ℝ) • (PairConfig.mid ∅ (proj ∅ p.2) - halfDiff ∅ p.2)‖ := by
          rw [e]
          exact norm_sub_le _ _
      _ = (1 + shrinkMid p.1) / 2 * ‖PairConfig.mid ∅ (proj ∅ p.2) + halfDiff ∅ p.2‖ +
          (1 - shrinkMid p.1) / 2 * ‖PairConfig.mid ∅ (proj ∅ p.2) - halfDiff ∅ p.2‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg (by linarith)]
      _ ≤ (1 + shrinkMid p.1) / 2 * 1 + (1 - shrinkMid p.1) / 2 * 1 := by
          gcongr
      _ = 1 := by ring
  · have hm : movedMid p = 0 := by
      unfold movedMid
      rw [h, Complex.ofReal_zero, zero_mul]
    rw [hm, zero_add]
    exact norm_movedHalf_le p

/-- The second point of the moved configuration lies in the closed unit disc. -/
theorem norm_movedMid_sub_le (p : unitInterval × LKCover ∅) :
    ‖movedMid p - movedHalf p‖ ≤ 1 := by
  rcases shrinkLog_eq_one_or_shrinkMid_eq_zero p.1 with h | h
  · have hh : movedHalf p = halfDiff ∅ p.2 := by
      unfold movedHalf movedLog halfDiff
      rw [h, Complex.ofReal_one, one_mul]
    have ha0 := shrinkMid_nonneg p.1
    have ha1 := shrinkMid_le_one p.1
    have h1 := norm_mid_add_halfDiff_le ∅ p.2
    have h2 := norm_mid_sub_halfDiff_le ∅ p.2
    have e : movedMid p - movedHalf p =
        ((1 + shrinkMid p.1) / 2 : ℝ) • (PairConfig.mid ∅ (proj ∅ p.2) - halfDiff ∅ p.2) -
          ((1 - shrinkMid p.1) / 2 : ℝ) • (PairConfig.mid ∅ (proj ∅ p.2) + halfDiff ∅ p.2) := by
      rw [hh]
      unfold movedMid
      simp only [Complex.real_smul]
      push_cast
      ring
    calc ‖movedMid p - movedHalf p‖
        ≤ ‖((1 + shrinkMid p.1) / 2 : ℝ) • (PairConfig.mid ∅ (proj ∅ p.2) - halfDiff ∅ p.2)‖ +
          ‖((1 - shrinkMid p.1) / 2 : ℝ) • (PairConfig.mid ∅ (proj ∅ p.2) + halfDiff ∅ p.2)‖ := by
          rw [e]
          exact norm_sub_le _ _
      _ = (1 + shrinkMid p.1) / 2 * ‖PairConfig.mid ∅ (proj ∅ p.2) - halfDiff ∅ p.2‖ +
          (1 - shrinkMid p.1) / 2 * ‖PairConfig.mid ∅ (proj ∅ p.2) + halfDiff ∅ p.2‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg (by linarith)]
      _ ≤ (1 + shrinkMid p.1) / 2 * 1 + (1 - shrinkMid p.1) / 2 * 1 := by
          gcongr
      _ = 1 := by ring
  · have hm : movedMid p = 0 := by
      unfold movedMid
      rw [h, Complex.ofReal_zero, zero_mul]
    rw [hm, zero_sub, norm_neg]
    exact norm_movedHalf_le p

/-- The ordered pair of the two points at a stage of the contraction. -/
noncomputable def movedPair (p : unitInterval × LKCover ∅) : orderedConfig ∅ :=
  ⟨(⟨movedMid p + movedHalf p, mem_closedBall_zero_iff.2 (norm_movedMid_add_le p)⟩,
    ⟨movedMid p - movedHalf p, mem_closedBall_zero_iff.2 (norm_movedMid_sub_le p)⟩),
    by simp [punctures], by simp [punctures], fun e => movedHalf_ne_zero p (by
      have h : movedMid p + movedHalf p = movedMid p - movedHalf p := congrArg Subtype.val e
      linear_combination h / 2)⟩

theorem continuous_movedPair : Continuous movedPair := by
  unfold movedPair
  exact Continuous.subtype_mk
    (((continuous_movedMid.add continuous_movedHalf).subtype_mk _).prodMk
      ((continuous_movedMid.sub continuous_movedHalf).subtype_mk _)) _

/-- The contraction of the sheets of the cover of the disc without marked points: at the time
`s` the point `({x, y}, u, v)` has moved to the point with the same `u` whose midpoint is
`shrinkMid s` times the old one and whose second logarithm is `shrinkLog s` times `v`. -/
noncomputable def contract (p : unitInterval × LKCover ∅) : LKCover ∅ :=
  ⟨(Quotient.mk (swapSetoid ∅) (movedPair p), p.2.1.2.1, movedLog p),
    (p.2.2.1.trans (PairConfig.punctureProd_empty _)).trans
      (PairConfig.punctureProd_empty _).symm,
    by
      show Complex.exp (movedLog p) =
        ((movedMid p + movedHalf p) - (movedMid p - movedHalf p)) ^ 2
      have h1 : Complex.exp (movedLog p / 2) ^ 2 = Complex.exp (movedLog p) := by
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      unfold movedHalf
      rw [← h1]
      ring⟩

theorem continuous_contract : Continuous contract := by
  unfold contract
  refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ continuous_movedLog)) _
  · exact continuous_quotient_mk'.comp continuous_movedPair
  · exact (continuous_logProd ∅).comp continuous_snd

/-- The contraction starts at the identity. -/
theorem contract_zero (x : LKCover ∅) : contract (0, x) = x := by
  obtain ⟨w, hw, h1, h2⟩ := exists_rep ∅ x
  have hm : movedMid (0, x) = PairConfig.mid ∅ (proj ∅ x) := by
    unfold movedMid
    rw [shrinkMid_zero, Complex.ofReal_one, one_mul]
  have hl : movedLog (0, x) = x.1.2.2 := by
    unfold movedLog
    rw [shrinkLog_zero, Complex.ofReal_one, one_mul]
  have hh : movedHalf (0, x) = halfDiff ∅ x := by
    unfold movedHalf halfDiff
    rw [hl]
  have hp : movedPair (0, x) = w := by
    apply Subtype.ext
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show movedMid (0, x) + movedHalf (0, x) = _
      rw [hm, hh, h1]
    · show movedMid (0, x) - movedHalf (0, x) = _
      rw [hm, hh, h2]
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext rfl hl)
  show Quotient.mk (swapSetoid ∅) (movedPair (0, x)) = proj ∅ x
  rw [hp, hw]

/-! ### The sheets -/

/-- The first logarithm of a point of the cover of the disc without marked points is an integer
multiple of `2 π i`. -/
theorem exists_int_logProd (x : LKCover ∅) : ∃ n : ℤ, x.1.2.1 = n * (2 * Real.pi * Complex.I) :=
  Complex.exp_eq_one_iff.1 (x.2.1.trans (PairConfig.punctureProd_empty _))

/-- The sheet of a point of the cover of the disc without marked points: the integer `n` such
that its first logarithm is `2 π i n`. -/
noncomputable def sheet (x : LKCover ∅) : ℤ :=
  Classical.choose (exists_int_logProd x)

theorem logProd_eq_sheet (x : LKCover ∅) :
    x.1.2.1 = (sheet x : ℂ) * (2 * Real.pi * Complex.I) :=
  Classical.choose_spec (exists_int_logProd x)

/-- A point whose first logarithm is `2 π i n` lies in the sheet `n`. -/
theorem sheet_eq_of_logProd {x : LKCover ∅} {n : ℤ}
    (h : x.1.2.1 = n * (2 * Real.pi * Complex.I)) : sheet x = n := by
  have h1 := logProd_eq_sheet x
  rw [h] at h1
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact_mod_cast (mul_right_cancel₀ h2 h1).symm

/-- The sheet is a continuous function. -/
theorem continuous_sheet : Continuous sheet := by
  rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
  have h : ((↑) : ℤ → ℝ) ∘ sheet = fun x : LKCover ∅ => x.1.2.1.im / (2 * Real.pi) := by
    funext x
    have h1 := congrArg Complex.im (logProd_eq_sheet x)
    have h2 : ((sheet x : ℂ) * (2 * Real.pi * Complex.I)).im = sheet x * (2 * Real.pi) := by
      simp
    rw [h2] at h1
    show ((sheet x : ℤ) : ℝ) = _
    rw [h1]
    field_simp
  rw [h]
  exact (Complex.continuous_im.comp (continuous_logProd ∅)).div_const _

/-- The centre of the sheet `n`: the point `({1/2, -1/2}, 2 π i n, 0)`. -/
noncomputable def centre (n : ℤ) : LKCover ∅ :=
  ⟨(PairConfig.mk ∅ ⟨1 / 2, by simp; norm_num⟩ ⟨-(1 / 2), by simp; norm_num⟩
      (by simp [punctures]) (by simp [punctures])
      (fun e => by
        have h : (1 / 2 : ℂ) = -(1 / 2) := congrArg Subtype.val e
        norm_num at h),
    (n : ℂ) * (2 * Real.pi * Complex.I), 0),
    (Complex.exp_int_mul_two_pi_mul_I n).trans (PairConfig.punctureProd_empty _).symm,
    by
      show Complex.exp 0 = ((1 / 2 : ℂ) - -(1 / 2)) ^ 2
      rw [Complex.exp_zero]
      norm_num⟩

theorem sheet_centre (n : ℤ) : sheet (centre n) = n :=
  sheet_eq_of_logProd rfl

/-- The contraction ends at the centre of the sheet. -/
theorem contract_one (x : LKCover ∅) : contract (1, x) = centre (sheet x) := by
  have hm : movedMid (1, x) = 0 := by
    unfold movedMid
    rw [shrinkMid_one, Complex.ofReal_zero, zero_mul]
  have hl : movedLog (1, x) = 0 := by
    unfold movedLog
    rw [shrinkLog_one, Complex.ofReal_zero, zero_mul]
  have hh : movedHalf (1, x) = 1 / 2 := by
    unfold movedHalf
    rw [hl, zero_div, Complex.exp_zero]
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext (logProd_eq_sheet x) hl)
  show Quotient.mk (swapSetoid ∅) (movedPair (1, x)) = _
  apply congrArg
  apply Subtype.ext
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show movedMid (1, x) + movedHalf (1, x) = 1 / 2
    rw [hm, hh, zero_add]
  · show movedMid (1, x) - movedHalf (1, x) = -(1 / 2)
    rw [hm, hh, zero_sub]

/-- The cover of the configuration space of the disc without marked points is homotopy
equivalent to the discrete space of its sheets. -/
noncomputable def homotopyEquivInt : ContinuousMap.HomotopyEquiv (LKCover ∅) ℤ where
  toFun := ⟨sheet, continuous_sheet⟩
  invFun := ⟨centre, continuous_of_discreteTopology⟩
  left_inv := ContinuousMap.Homotopic.symm
    ⟨{ toFun := contract
       continuous_toFun := continuous_contract
       map_zero_left := contract_zero
       map_one_left := contract_one }⟩
  right_inv := by
    have h : (⟨sheet, continuous_sheet⟩ : C(LKCover ∅, ℤ)).comp
        ⟨centre, continuous_of_discreteTopology⟩ = ContinuousMap.id ℤ :=
      ContinuousMap.ext sheet_centre
    rw [h]

/-- A continuous self-map of the cover of the disc without marked points that preserves the
sheets is homotopic to the identity. -/
theorem homotopic_id_of_sheet (f : C(LKCover ∅, LKCover ∅)) (hf : ∀ x, sheet (f x) = sheet x) :
    f.Homotopic (ContinuousMap.id (LKCover ∅)) := by
  have h1 : ((⟨centre, continuous_of_discreteTopology⟩ : C(ℤ, LKCover ∅)).comp
      ⟨sheet, continuous_sheet⟩).Homotopic (ContinuousMap.id (LKCover ∅)) :=
    homotopyEquivInt.left_inv
  have h2 := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.symm h1)
    (ContinuousMap.Homotopic.refl f)
  have h3 : (((⟨centre, continuous_of_discreteTopology⟩ : C(ℤ, LKCover ∅)).comp
      ⟨sheet, continuous_sheet⟩).comp f) = (⟨centre, continuous_of_discreteTopology⟩ :
        C(ℤ, LKCover ∅)).comp ⟨sheet, continuous_sheet⟩ :=
    ContinuousMap.ext fun x => congrArg centre (hf x)
  rw [ContinuousMap.id_comp, h3] at h2
  exact ContinuousMap.Homotopic.trans h2 h1

/-- A covering transformation moves the sheets by its first exponent. -/
theorem sheet_deck (g : Multiplicative (ℤ × ℤ)) (x : LKCover ∅) :
    sheet (deck ∅ g x) = sheet x + (Multiplicative.toAdd g).1 := by
  apply sheet_eq_of_logProd
  rw [deck_logProd, logProd_eq_sheet x]
  push_cast
  ring

/-! ### Homology -/

/-- The singular homology of the cover of the disc without marked points vanishes in positive
degrees. -/
theorem subsingleton_singularHomology_empty {k : ℕ} (hk : k ≠ 0) :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (LKCover ∅))) :=
  haveI := AlgebraicTopology.subsingleton_singularHomology_of_totallyDisconnectedSpace
    (ModuleCat.of ℤ ℤ) hk ℤ
  (AlgebraicTopology.singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ ℤ) k
    homotopyEquivInt).toEquiv.subsingleton

/-- The singular homology of degree `0` of the cover of the disc without marked points is the
free abelian group on the sheets. -/
noncomputable def singularHomologyZeroEquivEmpty :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (LKCover ∅))) ≃ₗ[ℤ] (ℤ →₀ ℤ) :=
  (AlgebraicTopology.singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ ℤ) 0
    homotopyEquivInt).trans
    (AlgebraicTopology.singularHomologyZeroLinearEquivOfTotallyDisconnected (ModuleCat.of ℤ ℤ) ℤ)

/-- Points of the cover of the disc without marked points that are joined by a path lie in the
same sheet. -/
theorem sheet_eq_of_joined {x y : LKCover ∅} (h : Joined x y) : sheet x = sheet y := by
  obtain ⟨p⟩ := h
  have hp := isPreconnected_range (p.map continuous_sheet).continuous
  exact hp.subsingleton ⟨0, (p.map continuous_sheet).source⟩ ⟨1, (p.map continuous_sheet).target⟩

/-- A covering transformation that moves the sheets does not induce the identity on the zeroth
homology of the cover of the disc without marked points. -/
theorem singularHomology_zero_map_deck_ne {g : Multiplicative (ℤ × ℤ)}
    (hg : (Multiplicative.toAdd g).1 ≠ 0) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom ((deck ∅ g : LKCover ∅ ≃ₜ LKCover ∅) : C(LKCover ∅, LKCover ∅)))).hom ≠
      LinearMap.id := by
  intro h
  have hR : CategoryTheory.CategoryStruct.id (ModuleCat.of ℤ ℤ) ≠ 0 := fun h0 => by
    have h1 := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => f.hom (1 : ℤ)) h0
    simp at h1
  have h' : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom ((deck ∅ g : LKCover ∅ ≃ₜ LKCover ∅) : C(LKCover ∅, LKCover ∅))) =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map
        (CategoryTheory.CategoryStruct.id (TopCat.of (LKCover ∅))) := by
    rw [CategoryTheory.Functor.map_id]
    exact ModuleCat.hom_ext h
  have hj : Joined (deck ∅ g (centre 0)) (centre 0) :=
    AlgebraicTopology.joined_of_singularHomologyFunctor_zero_map_eq (ModuleCat.of ℤ ℤ) hR h'
      (centre 0)
  have hs := sheet_eq_of_joined hj
  rw [sheet_deck] at hs
  exact hg (by linarith)

end LKCover

/-! ### Twists of the disc without marked points and their lifts -/

/-- The twist of the closed unit disc by the angle `a`, as a member of `discHomeoGroup ∅`: the
disc of radius `1 / 2` about the origin is rotated counterclockwise by the angle `a`, the
boundary circle is fixed, and the angle of rotation decreases in between. -/
noncomputable def discTwist (a : ℝ) : discHomeoGroup ∅ :=
  ⟨DiscTwist.homeo 0 1 one_pos (by simp) a,
    fun z hz => Subtype.ext (by
      rw [DiscTwist.homeo_apply]
      exact DiscTwist.rotate_of_norm_eq_one one_pos (by simp) a hz),
    fun z => by simp [punctures]⟩

theorem discTwist_apply (a : ℝ) (z : Metric.closedBall (0 : ℂ) 1) :
    (((discTwist a).1 z : Metric.closedBall (0 : ℂ) 1) : ℂ) = DiscTwist.rotate 0 1 a z :=
  rfl

/-- The twist by the angle `a` rotates the points of norm at most `1 / 2` by the angle `a`. -/
theorem discTwist_apply_of_le_half (a : ℝ) (z : Metric.closedBall (0 : ℂ) 1)
    (hz : ‖(z : ℂ)‖ ≤ 1 / 2) :
    (((discTwist a).1 z : Metric.closedBall (0 : ℂ) 1) : ℂ) = z * Complex.exp (a * Complex.I) := by
  rw [discTwist_apply, DiscTwist.rotate_of_le_half one_pos a (by simpa using hz)]
  simp

/-- Without marked points the moved product is constantly `1`. -/
theorem movedProd_empty (J : unitInterval × Metric.closedBall (0 : ℂ) 1 → ℂ)
    (q : unitInterval × PairConfig ∅) : movedProd ∅ J q = 1 := by
  obtain ⟨s, c⟩ := q
  induction c using Quotient.inductionOn with
  | _ w => exact Finset.prod_empty

namespace LKCover

/-- The family of twists of angles `s a`, for `s` in the unit interval. -/
noncomputable def twistFamily (a : ℝ) (q : unitInterval × Metric.closedBall (0 : ℂ) 1) : ℂ :=
  DiscTwist.rotate 0 1 (q.1 * a) q.2

theorem continuous_twistFamily (a : ℝ) : Continuous (twistFamily a) := by
  unfold twistFamily DiscTwist.rotate DiscTwist.profile
  fun_prop

theorem twistFamily_injective (a : ℝ) (s : unitInterval) :
    Function.Injective fun z => twistFamily a (s, z) := fun z z' h =>
  (DiscTwist.homeo 0 1 one_pos (by simp) (s * a)).injective (Subtype.ext h)

theorem twistFamily_zero (a : ℝ) (z : Metric.closedBall (0 : ℂ) 1) : twistFamily a (0, z) = z := by
  simp [twistFamily, DiscTwist.rotate_zero]

theorem twistFamily_one (a : ℝ) (z : Metric.closedBall (0 : ℂ) 1) :
    twistFamily a (1, z) = (discTwist a).1 z := by
  simp [twistFamily, discTwist_apply]

theorem twistFamily_of_norm_eq_one (a : ℝ) (s : unitInterval) (z : Metric.closedBall (0 : ℂ) 1)
    (hz : ‖(z : ℂ)‖ = 1) : twistFamily a (s, z) = z :=
  DiscTwist.rotate_of_norm_eq_one one_pos (by simp) _ hz

theorem twistFamily_of_le_half (a : ℝ) (s : unitInterval) (z : Metric.closedBall (0 : ℂ) 1)
    (hz : ‖(z : ℂ)‖ ≤ 1 / 2) :
    twistFamily a (s, z) = z * Complex.exp ((s * a : ℝ) * Complex.I) := by
  unfold twistFamily
  rw [DiscTwist.rotate_of_le_half one_pos _ (by simpa using hz)]
  simp

/-- **The lift of a twist at the centre of a sheet.**  A continuous self-map of the cover of the
disc without marked points that lies above the action of the twist by the angle `a`, commutes
with the covering transformations and fixes the base point sends the centre
`({1/2, -1/2}, 2 π i n, 0)` of the sheet `n` to the point with logarithms `2 π i n` and
`2 a i`. -/
theorem logs_centre_of_twist (a : ℝ) {F : LKCover ∅ → LKCover ∅} (hF : Continuous F)
    (hproj : ∀ x, proj ∅ (F x) = PairConfig.map ∅ (discTwist a) (proj ∅ x))
    (hdeck : ∀ g x, F (deck ∅ g x) = deck ∅ g (F x)) (hbase : F (base ∅) = base ∅) (n : ℤ) :
    (F (centre n)).1.2.1 = n * (2 * Real.pi * Complex.I) ∧
      (F (centre n)).1.2.2 = 2 * a * Complex.I := by
  obtain ⟨U, V, hU, hV, hUexp, hVexp, hU0, hV0, hUdeck, hVdeck⟩ :=
    exists_logs_of_family (P := ∅) (continuous_twistFamily a) (twistFamily_injective a)
      (twistFamily_zero a)
  have hUexp' : ∀ x, Complex.exp (U (1, x)) =
      PairConfig.punctureProd ∅ (PairConfig.map ∅ (discTwist a) (proj ∅ x)) := fun x => by
    rw [hUexp, movedProd_eq_of_mem 1 (discTwist a) (twistFamily_one a)]
    rfl
  have hVexp' : ∀ x, Complex.exp (V (1, x)) =
      PairConfig.sepSq ∅ (PairConfig.map ∅ (discTwist a) (proj ∅ x)) := fun x => by
    rw [hVexp, movedSep_eq_of_mem 1 (discTwist a) (twistFamily_one a)]
    rfl
  -- the first logarithm does not move
  have hUconst : ∀ (s : unitInterval) (x : LKCover ∅), U (s, x) = x.1.2.1 := by
    intro s x
    have hg : Continuous fun r : unitInterval => U (r, x) - x.1.2.1 :=
      (hU.comp (continuous_id.prodMk continuous_const)).sub continuous_const
    have hint : ∀ r : unitInterval, ∃ m : ℤ, U (r, x) - x.1.2.1 =
        m * (2 * Real.pi * Complex.I) := by
      intro r
      have h1 : Complex.exp (U (r, x)) = Complex.exp x.1.2.1 := by
        rw [hUexp, x.2.1, PairConfig.punctureProd_empty, movedProd_empty]
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      exact ⟨m, by rw [hm]; ring⟩
    have h := Complex.eq_of_continuous_of_forall_exists_int_mul hg hint s 0
    simp only [hU0, sub_self] at h
    exact sub_eq_zero.1 h
  -- the second logarithm of the base point does not move
  have hVbase : V (1, base ∅) = (base ∅).1.2.2 := by
    have hg : Continuous fun r : unitInterval => V (r, base ∅) - (base ∅).1.2.2 :=
      (hV.comp (continuous_id.prodMk continuous_const)).sub continuous_const
    have hint : ∀ r : unitInterval, ∃ m : ℤ, V (r, base ∅) - (base ∅).1.2.2 =
        m * (2 * Real.pi * Complex.I) := by
      intro r
      have h1 : Complex.exp (V (r, base ∅)) = Complex.exp (base ∅).1.2.2 := by
        rw [hVexp, (base ∅).2.2]
        show (twistFamily a (r, _) - twistFamily a (r, _)) ^ 2 = (baseWest - baseEast) ^ 2
        rw [twistFamily_of_norm_eq_one a r _ norm_baseWest,
          twistFamily_of_norm_eq_one a r _ norm_baseEast]
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      exact ⟨m, by rw [hm]; ring⟩
    have h := Complex.eq_of_continuous_of_forall_exists_int_mul hg hint 1 0
    simp only [hV0, sub_self] at h
    exact sub_eq_zero.1 h
  -- the second logarithm of the centre of a sheet turns with the twist
  have hVcentre : V (1, centre n) = 2 * a * Complex.I := by
    have hg : Continuous fun r : unitInterval =>
        V (r, centre n) - 2 * ((r : ℝ) * a : ℝ) * Complex.I := by
      refine (hV.comp (continuous_id.prodMk continuous_const)).sub ?_
      fun_prop
    have hint : ∀ r : unitInterval, ∃ m : ℤ,
        V (r, centre n) - 2 * ((r : ℝ) * a : ℝ) * Complex.I = m * (2 * Real.pi * Complex.I) := by
      intro r
      have h1 : Complex.exp (V (r, centre n)) =
          Complex.exp (2 * ((r : ℝ) * a : ℝ) * Complex.I) := by
        rw [hVexp]
        show (twistFamily a (r, _) - twistFamily a (r, _)) ^ 2 = _
        rw [twistFamily_of_le_half a r _ (by simp), twistFamily_of_le_half a r _ (by simp)]
        rw [← sub_mul]
        show (((1 / 2 : ℂ) - -(1 / 2)) * Complex.exp (((r : ℝ) * a : ℝ) * Complex.I)) ^ 2 = _
        rw [mul_pow, ← Complex.exp_nat_mul]
        norm_num
        congr 1
        ring
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      exact ⟨m, by rw [hm]; ring⟩
    have h := Complex.eq_of_continuous_of_forall_exists_int_mul hg hint 1 0
    simp only [hV0] at h
    have hc : (centre n).1.2.2 = 0 := rfl
    rw [hc] at h
    simp at h
    linear_combination h
  -- the candidate lift
  let G : LKCover ∅ → LKCover ∅ := fun x =>
    ⟨(PairConfig.map ∅ (discTwist a) (proj ∅ x), U (1, x), V (1, x)), hUexp' x, hVexp' x⟩
  have hG : Continuous G := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun x : LKCover ∅ => ((1 : unitInterval), x) :=
      continuous_const.prodMk continuous_id
    exact (((PairConfig.map ∅ (discTwist a)).continuous.comp (continuous_proj ∅)).prodMk
      ((hU.comp hc).prodMk (hV.comp hc)))
  have hGdeck : ∀ g x, G (deck ∅ g x) = deck ∅ g (G x) := by
    intro g x
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact hUdeck 1 g x
    · exact hVdeck 1 g x
  have hGbase : G (base ∅) = base ∅ := by
    apply Subtype.ext
    refine Prod.ext (PairConfig.map_base ∅ (discTwist a)) (Prod.ext ?_ ?_)
    · exact hUconst 1 (base ∅)
    · exact hVbase
  have hFG : F = G := eq_of_proj_eq ∅ hF hG (fun x => hproj x) hdeck hGdeck
    (hbase.trans hGbase.symm)
  rw [hFG]
  exact ⟨(hUconst 1 (centre n)).trans rfl, hVcentre⟩

/-- The half turn exchanges the two points `1 / 2` and `-1 / 2` of the centre of a sheet. -/
theorem map_discTwist_pi_centre (n : ℤ) :
    PairConfig.map ∅ (discTwist Real.pi) (proj ∅ (centre n)) = proj ∅ (centre n) := by
  refine Quotient.sound (Or.inr ?_)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show (((discTwist Real.pi).1 ⟨1 / 2, _⟩ : Metric.closedBall (0 : ℂ) 1) : ℂ) = -(1 / 2)
    rw [discTwist_apply_of_le_half _ _ (by simp), Complex.exp_pi_mul_I]
    simp
  · show (((discTwist Real.pi).1 ⟨-(1 / 2), _⟩ : Metric.closedBall (0 : ℂ) 1) : ℂ) = 1 / 2
    rw [discTwist_apply_of_le_half _ _ (by simp), Complex.exp_pi_mul_I]
    simp

/-- The full turn fixes the two points `1 / 2` and `-1 / 2` of the centre of a sheet. -/
theorem map_discTwist_two_pi_centre (n : ℤ) :
    PairConfig.map ∅ (discTwist (2 * Real.pi)) (proj ∅ (centre n)) = proj ∅ (centre n) := by
  refine Quotient.sound (Or.inl ?_)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show (((discTwist (2 * Real.pi)).1 ⟨1 / 2, _⟩ : Metric.closedBall (0 : ℂ) 1) : ℂ) = 1 / 2
    rw [discTwist_apply_of_le_half _ _ (by simp)]
    push_cast
    rw [Complex.exp_two_pi_mul_I]
    simp
  · show (((discTwist (2 * Real.pi)).1 ⟨-(1 / 2), _⟩ : Metric.closedBall (0 : ℂ) 1) : ℂ) =
      -(1 / 2)
    rw [discTwist_apply_of_le_half _ _ (by simp)]
    push_cast
    rw [Complex.exp_two_pi_mul_I]
    simp

/-- **The half turn lifts to `t`.**  A continuous self-map of the cover of the disc without
marked points that lies above the action of the half turn, commutes with the covering
transformations and fixes the base point sends the centre of every sheet to its translate by
the covering transformation `(0, 1)`. -/
theorem eq_deck_centre_of_twist_pi {F : LKCover ∅ → LKCover ∅} (hF : Continuous F)
    (hproj : ∀ x, proj ∅ (F x) = PairConfig.map ∅ (discTwist Real.pi) (proj ∅ x))
    (hdeck : ∀ g x, F (deck ∅ g x) = deck ∅ g (F x)) (hbase : F (base ∅) = base ∅) (n : ℤ) :
    F (centre n) = deck ∅ (Multiplicative.ofAdd (0, 1)) (centre n) := by
  obtain ⟨h1, h2⟩ := logs_centre_of_twist Real.pi hF hproj hdeck hbase n
  apply Subtype.ext
  refine Prod.ext ((hproj (centre n)).trans (map_discTwist_pi_centre n)) (Prod.ext ?_ ?_)
  · rw [h1]
    show _ = (n : ℂ) * (2 * Real.pi * Complex.I) + ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
    push_cast
    ring
  · rw [h2]
    show _ = (0 : ℂ) + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
    push_cast
    ring

/-- **The full turn lifts to `t ^ 2`.**  A continuous self-map of the cover of the disc without
marked points that lies above the action of the full turn, commutes with the covering
transformations and fixes the base point sends the centre of every sheet to its translate by
the covering transformation `(0, 2)`. -/
theorem eq_deck_centre_of_twist_two_pi {F : LKCover ∅ → LKCover ∅} (hF : Continuous F)
    (hproj : ∀ x, proj ∅ (F x) = PairConfig.map ∅ (discTwist (2 * Real.pi)) (proj ∅ x))
    (hdeck : ∀ g x, F (deck ∅ g x) = deck ∅ g (F x)) (hbase : F (base ∅) = base ∅) (n : ℤ) :
    F (centre n) = deck ∅ (Multiplicative.ofAdd (0, 2)) (centre n) := by
  obtain ⟨h1, h2⟩ := logs_centre_of_twist (2 * Real.pi) hF hproj hdeck hbase n
  apply Subtype.ext
  refine Prod.ext ((hproj (centre n)).trans (map_discTwist_two_pi_centre n)) (Prod.ext ?_ ?_)
  · rw [h1]
    show _ = (n : ℂ) * (2 * Real.pi * Complex.I) + ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
    push_cast
    ring
  · rw [h2]
    show _ = (0 : ℂ) + ((2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
    push_cast
    ring

end LKCover

end Braid
