/-
The twist about a gap oval extends over the handlebody.
-/
import Canon.Bridge.Proofs.Surface.ModelCurves
import Canon.DefectTQFT.Proofs.RT.Handlebody.GapNearGraph
import Canon.DefectTQFT.Proofs.RT.Handlebody.SliceOrientation
import Canon.DefectTQFT.Proofs.RT.Handlebody.TwistUnique

/-!
# The twist about a gap oval extends over the handlebody

The turn in the slices about a gap is a diffeomorphism of the handlebody which is the full turn
of the two feet at the gap near the graph, and whose restriction to the surface is the twist
about the oval over the gap.

## Main results

* `DefectTQFT.HandlebodyModel.exists_gapTurnDiffeo`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Canon (openUnitInterval)
open Canon.HandlebodyProfile (factor profile edge rounded)
open Canon.RegularFunction (incl)
open Canon.StandardSurface (gap gapOval)
open DGGPR.StateSpace.Handlebody (toSpace openSolid)

noncomputable section

namespace DefectTQFT.HandlebodyModel

variable {g : ℕ}

theorem gapDiscs_rim (g : ℕ) :
    ∀ t ∈ Icc (-(1 / 8) : ℝ) (1 / 8), ∀ w, Complex.normSq w = gapRimSq g →
    (t, w) ∈ gapDiscs g := fun _ ht _ hw => Or.inl ⟨ht, hw.le⟩

/-- The point of the flat part above the line of a gap, over a rim point near the top. -/
theorem unround_rim_gap (j : Fin g) (u : ℝ × ℝ) (hτ : u.2 ∈ Icc (0 : ℝ) 1) (hs : 0 < Real.sin u.1)
    (hc : |turnRatio * √(edge - Canon.StandardCollar.level (g + 1) / 2) *
      Real.cos u.1 / Real.sin u.1| < 1 / 4) :
    (gapSlices g j).place ((gapSlices g j).unround ((gapSlices g j).rim (-(1 / 8)) (1 / 8)
      (Circle.exp u.1, Set.projIcc 0 1 zero_le_one u.2))) =
    (gapMiddle j - turnRatio * √(edge - Canon.StandardCollar.level (g + 1) / 2) *
        Real.cos u.1 / Real.sin u.1,
      -(1 / 8) + (1 / 8 - -(1 / 8)) * u.2,
      √(edge - Canon.StandardCollar.level (g + 1) / 2)) := by
  set S := gapSlices g j
  set ℓ := Canon.StandardCollar.level (g + 1) / 2 with hℓ
  have hE := Canon.HandlebodyProfile.edge_pos
  have hℓE : ℓ ≤ edge / 2 := middle_le_half_edge g
  have hR : 0 < √(edge - ℓ) := Real.sqrt_pos.2 (by linarith)
  set c := turnRatio * √(edge - ℓ) with hc0
  have hcpos : 0 < c := mul_pos turnRatio_pos hR
  have hc2 : c ^ 2 * (4 * edge) = edge - ℓ := by
    have h := sq_div_turnRatio c
    rw [hc0, mul_div_cancel_left₀ _ turnRatio_pos.ne', Real.sq_sqrt (by linarith)] at h
    linarith
  have hc1 : c < 1 := by
    have : c ^ 2 ≤ 1 / 4 := by nlinarith [(Canon.StandardCollar.level_spec (g + 1)).1]
    nlinarith
  set t := -(1 / 8 : ℝ) + (1 / 8 - -(1 / 8)) * u.2 with ht
  have htb : |t| ≤ 1 / 8 := abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  set z : ℂ := ⟨c * Real.cos u.1 / Real.sin u.1, c⟩
  have hdom : (t, z) ∈ S.domain :=
    Or.inl ⟨lt_of_le_of_lt htb (by norm_num), lt_trans hc (by norm_num),
      by rw [show z.im = c from rfl, abs_of_pos hcpos]; exact hc1⟩
  have hfield : S.field (t, z) = ℓ := by
    have hp : profile (g + 1) (Skein.ofCoords3 (gapPlace j (t, z))) = edge :=
      Canon.HandlebodyProfile.profile_eq_edge fun k =>
        (half_lt_factor_gapPlace j (by nlinarith [abs_le.1 htb]) hc k).le
    show rounded (g + 1) (Skein.ofCoords3 (gapPlace j (t, z))) = ℓ
    rw [rounded, hp]
    have e : Skein.ofCoords3 (gapPlace j (t, z)) 2 = c / turnRatio := by
      simp [gapPlace, Skein.ofCoords3_apply, z]
    rw [e, sq_div_turnRatio]
    linarith
  have hround : S.roundCoord (t, z) = S.rim (-(1 / 8)) (1 / 8)
      (Circle.exp u.1, Set.projIcc 0 1 zero_le_one u.2) := by
    have hlow : S.field (t, z) ≤ S.low := hfield.le.trans S.middle_lt_low.le
    have htop : ¬ S.top ≤ S.field (t, z) := by
      have := S.middle_lt_low
      linarith [S.low_lt_top]
    have hst : √(S.stretchSq (t, z)) = √S.rimSq * Real.sin u.1 / c := by
      have e : S.stretchSq (t, z) = (√S.rimSq * Real.sin u.1 / c) ^ 2 := by
        rw [SliceField.stretchSq, if_neg htop, SliceField.gauge, S.weight_of_le hlow, hfield,
          div_pow, mul_pow, Real.sq_sqrt S.rimSq_pos.le]
        show (0 * _ + (1 - 0) * (edge - ℓ)) / (edge / 16 * Complex.normSq z) =
          (edge - ℓ) / (edge / 16) * Real.sin u.1 ^ 2 / c ^ 2
        have hn : Complex.normSq z * Real.sin u.1 ^ 2 = c ^ 2 := by
          simp only [z, Complex.normSq_mk]
          field_simp
          linear_combination Real.sin_sq_add_cos_sq u.1
        have hz : 0 < Complex.normSq z := Complex.normSq_pos.2 fun h => hcpos.ne'
          (by simpa [z] using congrArg Complex.im h)
        field_simp
        linear_combination (-(edge - ℓ)) * hn
      rw [e, Real.sqrt_sq (by positivity)]
    refine Prod.ext ?_ ?_
    · show t = _
      simp [SliceTurn.rim, ht, Set.projIcc_of_mem _ hτ]
    · show √(S.stretchSq (t, z)) • z = √S.rimSq • ((Circle.exp u.1 : ℂ))
      rw [hst]
      refine Complex.ext ?_ ?_ <;>
        simp [z, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          Complex.sin_ofReal_re] <;>
        field_simp
  rw [← hround, SliceField.unround_roundCoord hdom]
  show gapPlace j (t, z) = _
  simp [gapPlace, z, hc0, mul_div_cancel_left₀ _ turnRatio_pos.ne']

/-- The annulus about a gap is positive. -/
theorem preservesAt_gapAnnulus (j : Fin g) :
    (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt
      (DGGPR.StateSpace.Handlebody.surface g).orientation
      ((gapSlices g j).annulus (-(1 / 8)) (1 / 8))
      (Circle.exp (Real.pi / 2), Set.projIcc 0 1 zero_le_one (1 / 2)) := by
  set c := turnRatio * √(edge - Canon.StandardCollar.level (g + 1) / 2) with hc
  have hR : 0 < √(edge - Canon.StandardCollar.level (g + 1) / 2) :=
    Real.sqrt_pos.2 (by linarith [middle_le_half_edge g, Canon.HandlebodyProfile.edge_pos])
  have hcpos : 0 < c := mul_pos turnRatio_pos hR
  have h0 := unround_rim_gap j (Real.pi / 2, 1 / 2) ⟨by norm_num, by norm_num⟩ (by simp) (by simp)
  have hev : ∀ᶠ u in 𝓝 ((Real.pi / 2, 1 / 2) : ℝ × ℝ), u.2 ∈ Icc (0 : ℝ) 1 ∧ 0 < Real.sin u.1 ∧
      |c * Real.cos u.1 / Real.sin u.1| < 1 / 4 := by
    have hs : ContinuousAt (fun u : ℝ × ℝ => Real.sin u.1) (Real.pi / 2, 1 / 2) := by fun_prop
    refine (continuousAt_snd.eventually_mem (Icc_mem_nhds (by norm_num) (by norm_num))).and
      ((hs.eventually (eventually_gt_nhds (by simp))).and ?_)
    have hq : ContinuousAt (fun u : ℝ × ℝ => |c * Real.cos u.1 / Real.sin u.1|)
        (Real.pi / 2, 1 / 2) := (ContinuousAt.div (by fun_prop) hs (by simp)).abs
    exact hq.eventually (eventually_lt_nhds (by simp))
  refine (gapSlices g j).preservesAt_annulus (gapDiscs_rim g) (by norm_num)
    (P := fun u => (gapMiddle j - c * Real.cos u.1 / Real.sin u.1,
      -(1 / 8) + (1 / 8 - -(1 / 8)) * u.2))
    (D := (c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((1 / 8 - -(1 / 8) : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) ?_ ?_ ?_ ?_ ?_
  · rw [h0]; exact hR
  · rw [h0]
    have hflat : ∀ k, 1 / 2 < factor (g + 1) k (Skein.ofCoords3 ((gapMiddle j : ℝ),
        (-(1 / 8) + (1 / 8 - -(1 / 8)) * (1 / 2) : ℝ),
        √(edge - Canon.StandardCollar.level (g + 1) / 2))) := fun k => by
      have h := half_lt_factor_gapPlace (g := g) j (p := ((0 : ℝ), (0 : ℂ))) (by norm_num)
        (by simp) k
      rw [show (-(1 / 8) + (1 / 8 - -(1 / 8)) * (1 / 2) : ℝ) = 0 by norm_num]
      cases k <;> simpa [factor, gapPlace, Skein.ofCoords3_apply] using h
    simp only [Real.cos_pi_div_two, mul_zero, zero_div, sub_zero]
    filter_upwards [eventually_all.2 fun k =>
      ((Canon.HandlebodyProfile.contDiff_factor (g + 1) k).continuous.continuousAt).eventually
        (eventually_gt_nhds (hflat k))] with x hx
    exact Canon.HandlebodyProfile.profile_eq_edge fun k => (hx k).le
  · filter_upwards [hev] with u hu
    rw [unround_rim_gap j u hu.1 hu.2.1 hu.2.2]
  · have hcot :
        HasDerivAt (fun θ => gapMiddle j - c * Real.cos θ / Real.sin θ) c (Real.pi / 2) := by
      have h := (((Real.hasDerivAt_cos (Real.pi / 2)).const_mul c).div
        (Real.hasDerivAt_sin (Real.pi / 2)) (by simp)).const_sub (gapMiddle j)
      simpa using h
    have h1 := hcot.comp_hasFDerivAt (f := Prod.fst) ((Real.pi / 2, 1 / 2) : ℝ × ℝ)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := ((Real.pi / 2, 1 / 2) : ℝ × ℝ)))
    have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((Real.pi / 2, 1 / 2) : ℝ × ℝ))).const_mul
      (1 / 8 - -(1 / 8) : ℝ)).const_add (-(1 / 8) : ℝ)
    exact h1.prodMk h2
  · have e : ((((c • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((1 / 8 - -(1 / 8) : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
        ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
          (c • LinearMap.id).prodMap ((1 / 8 - -(1 / 8) : ℝ) • LinearMap.id) := by
      refine LinearMap.ext fun v => ?_
      simp
    rw [e, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id,
      Module.finrank_self]
    norm_num
    exact hcpos

/-- The middle circle of the annulus is the oval over the gap. -/
theorem gapAnnulus_core (j : Fin g) :
    (gapSlices g j).annulus (-(1 / 8)) (1 / 8) '' {p | (p.2 : ℝ) = 1 / 2} =
      gapOval (g + 1) (j + 1) := by
  set S := gapSlices g j
  have hj : (j : ℕ) + 1 < g + 1 := by omega
  have ht : ∀ p : Circle × Icc (0 : ℝ) 1, (p.2 : ℝ) = 1 / 2 →
      (S.rim (-(1 / 8)) (1 / 8) p).1 = 0 := fun p hp => by
    show -(1 / 8) + (1 / 8 - -(1 / 8)) * (p.2 : ℝ) = 0
    rw [hp]; norm_num
  have hab : (-(1 / 8) : ℝ) ≤ 1 / 8 := by norm_num
  ext a
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨e1, e2⟩ := S.unround_mem (S.rim_mem_discs (gapDiscs_rim g) hab p)
    have hround := S.rounded_place_rim (gapDiscs_rim g) hab p
    obtain ⟨h2, -⟩ := toSpace_outEnd_collarCoord hround
    have hn := spaceCollar_collarCoord (g := g) (p := S.place (S.unround (S.rim _ _ p)))
      (by rw [hround]; linarith [(Canon.StandardCollar.level_spec (g + 1)).1])
      (by rw [hround]; linarith [(Canon.StandardCollar.level_spec (g + 1)).1])
    rw [show collarCoord g (S.place (S.unround (S.rim (-(1 / 8)) (1 / 8) p))) =
      (S.annulus (-(1 / 8)) (1 / 8) p, 0) from Prod.ext rfl h2] at hn
    set x := S.unround (S.rim (-(1 / 8)) (1 / 8) p)
    have hx1 : x.1 = 0 := (congrArg Prod.fst e1 : (S.roundCoord x).1 = _).trans (ht p hp)
    have hn1 : Canon.DoubleModel.spaceCollar (g + 1) (S.annulus (-(1 / 8)) (1 / 8) p, 0) 1 = 0 := by
      rw [hn]; simp [S, gapSlices, gapPlace, Skein.ofCoords3_apply, hx1]
    have ha1 := (spaceCollar_axis_iff _).1 hn1
    have hn0 : Canon.DoubleModel.spaceCollar (g + 1) (S.annulus (-(1 / 8)) (1 / 8) p, 0) 0 =
        gapMiddle j - x.2.re := by
      rw [hn]; simp [S, gapSlices, gapPlace, Skein.ofCoords3_apply]
    obtain ⟨hr1, hr2⟩ := abs_lt.1 (re_bound e2).1
    have hlo := lt_hole_iff_of_axis ha1 ⟨j, by omega⟩
    have hhi := lt_hole_iff_of_axis ha1 ⟨(j : ℕ) + 1, hj⟩
    simp only [hn0, gapMiddle] at hlo hhi
    push_cast at hlo hhi
    refine ⟨Canon.StandardSurface.mem_gap hj.le (by rw [ha1]; norm_num) (fun _ => ?_) fun _ => ?_,
      ha1⟩
    · push_cast
      exact not_lt.1 fun h => absurd (hlo.1 h) (by linarith)
    · push_cast
      linarith [hhi.2 (by linarith)]
  · rintro ⟨hg, ha1 : incl a 1 = 0⟩
    set n := Canon.DoubleModel.spaceCollar (g + 1) (a, 0) with hn
    set q := Knot.coords3 n with hq
    have hq' : Skein.ofCoords3 q = n := Skein.ofCoords3_coords3 n
    have hround : rounded (g + 1) (Skein.ofCoords3 q) =
        Canon.StandardCollar.level (g + 1) / 2 := by
      rw [hq', hn, Canon.DoubleModel.rounded_spaceCollar, Canon.DoubleModel.collarLevel_zero]
    have hn1 : n 1 = 0 := (spaceCollar_axis_iff a).2 ha1
    have hlo := lt_hole_iff_of_axis ha1 ⟨j, by omega⟩
    have hhi := lt_hole_iff_of_axis ha1 ⟨(j : ℕ) + 1, hj⟩
    rw [← hn] at hlo hhi
    have hg1 := hg.2.1 (Nat.succ_ne_zero _)
    have hg2 := hg.2.2 (by omega)
    push_cast at hlo hhi hg1 hg2
    have hn0 : 3 * ((j : ℕ) + 1 : ℝ) < n 0 := by
      refine lt_of_le_of_ne (not_lt.1 fun h => absurd (hlo.2 h) (by linarith)) fun e => ?_
      have hpos : 0 < profile (g + 1) n := by
        refine Canon.HandlebodyProfile.profile_pos_of_rounded_pos ?_
        rw [← hq', hround]
        linarith [(Canon.StandardCollar.level_spec (g + 1)).1]
      have hf := Canon.HandlebodyProfile.profile_pos_iff.1 hpos (some ⟨j, by omega⟩)
      simp [factor, hn1, ← e] at hf
      linarith
    have hn0' : n 0 < 3 * ((j : ℕ) + 1 : ℝ) + 3 := by
      linarith [hhi.1 (by linarith)]
    set x := gapCoord j q with hx
    have hx1 : x.1 = 0 := by
      show q.2.1 = 0
      rw [hq, ← hn1]; simp [Knot.coords3]
    have hplace : gapPlace j x = q := gapPlace_gapCoord j q
    have hdom : x ∈ S.domain := by
      refine Or.inl ⟨by rw [hx1]; norm_num, ?_, ?_⟩
      · show |gapMiddle j - q.1| < 3 / 2
        have : q.1 = n 0 := by simp [hq, Knot.coords3]
        rw [this, gapMiddle, abs_lt]
        constructor <;> linarith
      · have h4 : (x.2.im / turnRatio) ^ 2 ≤ edge := by
          have h5 : x.2.im / turnRatio = n 2 := by
            simp [hx, gapCoord, hq, Knot.coords3, mul_div_cancel_left₀ _ turnRatio_pos.ne']
          have h6 : rounded (g + 1) n = Canon.StandardCollar.level (g + 1) / 2 := hq' ▸ hround
          rw [rounded] at h6
          rw [h5]
          linarith [Canon.HandlebodyProfile.profile_le_edge (g + 1) n,
            (Canon.StandardCollar.level_spec (g + 1)).1]
        rw [sq_div_turnRatio] at h4
        have : x.2.im ^ 2 ≤ 1 / 4 := by nlinarith [Canon.HandlebodyProfile.edge_pos]
        exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
    have hf : S.field x = Canon.StandardCollar.level (g + 1) / 2 := by
      show rounded (g + 1) (Skein.ofCoords3 (gapPlace j x)) = _
      rw [hplace, hround]
    have hsq : Complex.normSq (S.roundCoord x).2 = S.rimSq :=
      (SliceField.level_le_iff (S := S.toSliceField) S.middle_lt_low hdom).2.2 hf
    have hsR := Real.sqrt_pos.2 S.rimSq_pos
    have hcirc : (S.roundCoord x).2 / (√S.rimSq : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_def, hsq, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_self hsR.ne']
    refine ⟨(⟨_, hcirc⟩, ⟨1 / 2, by norm_num, by norm_num⟩), rfl, ?_⟩
    have hrim : S.rim (-(1 / 8)) (1 / 8) (⟨_, hcirc⟩, ⟨1 / 2, by norm_num, by norm_num⟩) =
        S.roundCoord x := by
      refine Prod.ext ?_ ?_
      · show (-(1 / 8) + (1 / 8 - -(1 / 8)) * (1 / 2) : ℝ) = x.1
        rw [hx1]; norm_num
      · show √S.rimSq • ((S.roundCoord x).2 / (√S.rimSq : ℂ)) = _
        rw [Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hsR.ne')]
    show (collarCoord g (S.place (S.unround (S.rim _ _ _)))).1 = a
    rw [hrim, SliceField.unround_roundCoord hdom]
    show (invFun (Canon.DoubleModel.spaceCollar (g + 1))
      (Skein.ofCoords3 (gapPlace j x))).1 = a
    rw [hplace, hq', hn, leftInverse_invFun (Canon.DoubleModel.injective_spaceCollar _)]

/-- Left of the holes nothing is turned. -/
theorem notMem_turned_gap (j : Fin g) (z : ℝ) :
    ((-(3 / 2) : ℝ), (0 : ℝ), z) ∉ (gapSlices g j).turned := by
  rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
  have h := (re_bound ((gapSlices g j).unround_mem hx).2).1
  change |((gapField g j).unround x).2.re| < _ at h
  have e1 := congrArg Prod.fst e
  simp [gapSlices, gapPlace, gapMiddle] at e1
  linarith [(abs_lt.1 h).2, Nat.cast_nonneg (α := ℝ) (j : ℕ)]

/-- Left of the holes the profile is flat. -/
theorem profile_left (g : ℕ) (z : ℝ) :
    profile (g + 1) (Skein.ofCoords3 ((-(3 / 2) : ℝ), (0 : ℝ), z)) = edge :=
  Canon.HandlebodyProfile.profile_eq_edge fun k => by
    cases k with
    | none => simp [factor, Skein.ofCoords3_apply]; nlinarith [Nat.cast_nonneg (α := ℝ) g]
    | some i =>
      simp [factor, Skein.ofCoords3_apply]
      nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]

/-- **The twist about a gap oval extends over the handlebody.** -/
theorem exists_gapTurnDiffeo (j : Fin g) :
    ∃ (Φ : HandlebodyDiffeo g) (f : (DGGPR.StateSpace.Handlebody.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (DGGPR.StateSpace.Handlebody.surface g).carrier),
      (DGGPR.StateSpace.Handlebody.bordism g).orientation.Preserves
        (DGGPR.StateSpace.Handlebody.bordism g).orientation Φ ∧
      (∀ y, Φ ((DGGPR.StateSpace.Handlebody.bordism g).outEnd y) =
        (DGGPR.StateSpace.Handlebody.bordism g).outEnd (f y)) ∧
      IsTurnNearGraph g (gapTurn j) Φ ∧
      ∀ t : Surface.Mod (DGGPR.StateSpace.Handlebody.surface g).orientation
          (∅ : Set (DGGPR.StateSpace.Handlebody.surface g).carrier),
        Surface.IsDehnTwist (DGGPR.StateSpace.Handlebody.surface g).orientation ∅
          (gapOval (g + 1) (j + 1)) t →
        ∃ F : Surface.diffeoGroup (DGGPR.StateSpace.Handlebody.surface g).orientation
            (∅ : Set (DGGPR.StateSpace.Handlebody.surface g).carrier),
          QuotientGroup.mk F = t ∧ (F : _ ≃ₜ _) = f.toHomeomorph := by
  set S := gapSlices g j
  have hE := Canon.HandlebodyProfile.edge_pos
  have hp₀ : ((-(3 / 2) : ℝ), (0 : ℝ), (0 : ℝ)) ∈ openSolid g := by
    show Canon.StandardCollar.level (g + 1) / 2 < rounded (g + 1) _
    rw [rounded, profile_left]
    simp [Skein.ofCoords3_apply]
    linarith [middle_le_half_edge g]
  obtain ⟨Φ, f, hΦ, hT, hbd⟩ := S.exists_diffeo (A := gapAngle)
    (fun p hp hl => gapAngle_int hp hl) contDiff_gapAngle hp₀ (notMem_turned_gap j 0)
  refine ⟨Φ, f, hΦ, hbd, ?_, fun t ht => ?_⟩
  · obtain ⟨V, hV, hsub, hVT⟩ := exists_nhd_gapTurn j
    exact ⟨V, hV, hsub, fun w hw => by rw [hT, hVT _ hw]⟩
  -- a point of the surface that does not move
  set q₀ : ℝ × ℝ × ℝ := (-(3 / 2), 0, √(edge - Canon.StandardCollar.level (g + 1) / 2))
  have hq₀ : rounded (g + 1) (Skein.ofCoords3 q₀) = Canon.StandardCollar.level (g + 1) / 2 := by
    rw [rounded, profile_left]
    simp [q₀, Skein.ofCoords3_apply, Real.sq_sqrt
      (show 0 ≤ edge - Canon.StandardCollar.level (g + 1) / 2 by linarith [middle_le_half_edge g])]
  have hy₀ : (collarCoord g q₀).1 ∉ range (S.annulus (-(1 / 8)) (1 / 8)) := by
    rintro ⟨p, hp⟩
    have h1 := S.toSpace_annulus (gapDiscs_rim g) (by norm_num : (-(1 / 8) : ℝ) ≤ 1 / 8) p
    rw [hp, (toSpace_outEnd_collarCoord hq₀).2] at h1
    exact notMem_turned_gap j _
      ⟨_, ⟨_, S.rim_mem_discs (gapDiscs_rim g) (by norm_num) p, rfl⟩, h1.symm⟩
  have hAout : ∀ p : ℝ × ℂ, Complex.normSq p.2 = S.rimSq → p.1 ∉ Icc (-(1 / 8) : ℝ) (1 / 8) →
      ∃ n : ℤ, gapAngle (p.1, Complex.normSq p.2) = n * (2 * Real.pi) := by
    intro p hr hpt
    rw [hr]
    show ∃ n : ℤ, gapAngle (p.1, gapRimSq g) = _
    rw [gapAngle_rim]
    rcases lt_or_ge p.1 (-(1 / 8)) with h | h
    · refine ⟨0, ?_⟩
      rw [Surface.AnnulusTwist.profile_of_le]
      · simp
      · rw [div_le_iff₀ (by norm_num)]; linarith
    · have h' : 1 / 8 < p.1 := not_le.1 fun h' => hpt ⟨h, h'⟩
      refine ⟨1, ?_⟩
      rw [Surface.AnnulusTwist.profile_of_ge]
      · simp
      · rw [le_div_iff₀ (by norm_num)]; linarith
  obtain ⟨F, hF, hFt⟩ := S.exists_isDehnTwist (gapDiscs_rim g) (A := gapAngle)
    (by norm_num : (-(1 / 8) : ℝ) < 1 / 8) (fun t _ => gapAngle_rim g t)
    (fun p _ hr hpt => hAout p hr hpt) hT hbd (preservesAt_gapAnnulus j) hy₀
  · refine ⟨F, ?_, hF⟩
    rw [gapAnnulus_core j] at hFt
    have key : ∀ (o : Manifold.Orientation (𝓡 2) (Canon.HandlebodyProfile.Surface (g + 1))),
        o = Canon.StandardSurface.leftOrientation (g + 1) →
        ∀ s u : Surface.Mod o (∅ : Set (Canon.HandlebodyProfile.Surface (g + 1))),
          Surface.IsDehnTwist o ∅ (gapOval (g + 1) (j + 1)) s →
          Surface.IsDehnTwist o ∅ (gapOval (g + 1) (j + 1)) u → s = u := by
      rintro o rfl s u hs hu
      exact isDehnTwist_left_eq hs hu
    exact key _ (DefectTQFT.AGS.handlebodySurface_orientation g) _ _ hFt ht

end DefectTQFT.HandlebodyModel

end
