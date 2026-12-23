/-
The twist about the circle across the upper side of a hole extends over the handlebody.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.GapTurn
import Canon.DefectTQFT.Proofs.RT.Handlebody.SliceCircle
import Canon.DefectTQFT.Proofs.RT.Handlebody.TopNearGraph
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcBand

/-!
# The twist about a meridian extends over the handlebody

The turn in the slices above a hole is a diffeomorphism of the handlebody which is the full turn
of the loop over the hole near the graph, and whose restriction to the surface is the twist about
the circle across the upper side of the hole.

## Main results

* `DefectTQFT.HandlebodyModel.exists_topTurnDiffeo`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Canon.HandlebodyProfile (factor profile edge rounded)
open Canon.RegularFunction (incl)
open Canon.StandardSurface (arcCurve)
open DGGPR.StateSpace.Handlebody (toSpace openSolid)

noncomputable section

namespace DefectTQFT.HandlebodyModel

variable {g : ℕ}

/-- The point of the flat part above the middle of a hole, over a rim point near the top. -/
theorem unround_rim_top (j : Fin (g + 1)) (u : ℝ × ℝ) (hτ : u.2 ∈ Icc (0 : ℝ) 1)
    (hs : 0 < Real.sin u.1)
    (hc : |turnRatio * √(edge - Canon.StandardCollar.level (g + 1) / 2) *
      Real.cos u.1 / Real.sin u.1| < 1 / 4) :
    (topSlices g j).place ((topSlices g j).unround ((topSlices g j).rim
      (holeMiddle j - 3 / 10) (holeMiddle j + 3 / 10)
      (Circle.exp u.1, Set.projIcc 0 1 zero_le_one u.2))) =
    (holeMiddle j - 3 / 10 + (holeMiddle j + 3 / 10 - (holeMiddle j - 3 / 10)) * u.2,
      topOrdinate j (holeMiddle j - 3 / 10 +
          (holeMiddle j + 3 / 10 - (holeMiddle j - 3 / 10)) * u.2) +
        turnRatio * √(edge - Canon.StandardCollar.level (g + 1) / 2) *
          Real.cos u.1 / Real.sin u.1,
      √(edge - Canon.StandardCollar.level (g + 1) / 2)) := by
  set S := topSlices g j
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
  set t := holeMiddle j - 3 / 10 + (holeMiddle j + 3 / 10 - (holeMiddle j - 3 / 10)) * u.2 with ht
  have htb : |t - holeMiddle j| < 2 / 5 :=
    abs_lt.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  set z : ℂ := ⟨c * Real.cos u.1 / Real.sin u.1, c⟩
  obtain ⟨hz1, hz2⟩ := abs_lt.1 (hc : |z.re| < 1 / 4)
  obtain ⟨hκ, hκ'⟩ := topOrdinate_mem htb
  have hdom : (t, z) ∈ S.domain :=
    ⟨htb, ⟨by dsimp only; linarith,
        by dsimp only; linarith [Nat.cast_nonneg (α := ℝ) g]⟩,
      by rw [show z.im = c from rfl, abs_of_pos hcpos]; exact hc1⟩
  have hfield : S.field (t, z) = ℓ := by
    have hp : profile (g + 1) (Skein.ofCoords3 (topPlace j (t, z))) = edge :=
      Canon.HandlebodyProfile.profile_eq_edge fun k =>
        (half_lt_factor_topPlace j htb hc k).le
    show rounded (g + 1) (Skein.ofCoords3 (topPlace j (t, z))) = ℓ
    rw [rounded, hp]
    have e : Skein.ofCoords3 (topPlace j (t, z)) 2 = c / turnRatio := by
      simp [topPlace, Skein.ofCoords3_apply, z]
    rw [e, sq_div_turnRatio]
    linarith
  have hround : S.roundCoord (t, z) = S.rim (holeMiddle j - 3 / 10) (holeMiddle j + 3 / 10)
      (Circle.exp u.1, Set.projIcc 0 1 zero_le_one u.2) := by
    have hlow : S.field (t, z) ≤ S.low := hfield.le.trans S.middle_lt_low.le
    have htop : ¬ S.top ≤ S.field (t, z) := by
      have := S.middle_lt_low
      linarith [S.low_lt_top]
    have hK : (0 : ℝ) < topCoeff g := (topField g j).coeff_pos
    have hst : √(S.stretchSq (t, z)) = √S.rimSq * Real.sin u.1 / c := by
      have e : S.stretchSq (t, z) = (√S.rimSq * Real.sin u.1 / c) ^ 2 := by
        rw [SliceField.stretchSq, if_neg htop, SliceField.gauge, S.weight_of_le hlow, hfield,
          div_pow, mul_pow, Real.sq_sqrt S.rimSq_pos.le]
        show (0 * _ + (1 - 0) * (edge - ℓ)) / (topCoeff g * Complex.normSq z) =
          (edge - ℓ) / topCoeff g * Real.sin u.1 ^ 2 / c ^ 2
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
  show topPlace j (t, z) = _
  simp [topPlace, z, hc0, mul_div_cancel_left₀ _ turnRatio_pos.ne']

theorem hasDerivAt_topOrdinate_middle (j : ℕ) :
    HasDerivAt (topOrdinate j) 0 (holeMiddle j) := by
  have h := ((((hasDerivAt_id (holeMiddle j)).sub_const (holeMiddle j)).div_const
    (29 / 20)).pow 2).const_sub 1
  simp only [id, sub_self, zero_div] at h
  have h2 := ((h.sqrt (by norm_num)).const_mul (207 / 50 : ℝ)).const_add (-2 : ℝ)
  exact h2.congr_deriv (by simp)

/-- The annulus above a hole is positive. -/
theorem preservesAt_topAnnulus (j : Fin (g + 1)) :
    (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt
      (DGGPR.StateSpace.Handlebody.surface g).orientation
      ((topSlices g j).annulus (holeMiddle j - 3 / 10) (holeMiddle j + 3 / 10))
      (Circle.exp (Real.pi / 2), Set.projIcc 0 1 zero_le_one (1 / 2)) := by
  set c := turnRatio * √(edge - Canon.StandardCollar.level (g + 1) / 2) with hc
  set a := holeMiddle j - 3 / 10 with ha
  set b := holeMiddle j + 3 / 10 with hb
  have hab : a < b := by rw [ha, hb]; linarith
  have hmid : a + (b - a) * (1 / 2) = holeMiddle j := by rw [ha, hb]; ring
  have hR : 0 < √(edge - Canon.StandardCollar.level (g + 1) / 2) :=
    Real.sqrt_pos.2 (by linarith [middle_le_half_edge g, Canon.HandlebodyProfile.edge_pos])
  have hcpos : 0 < c := mul_pos turnRatio_pos hR
  have h0 := unround_rim_top j (Real.pi / 2, 1 / 2) ⟨by norm_num, by norm_num⟩ (by simp) (by simp)
  rw [← ha, ← hb] at h0
  have hev : ∀ᶠ u in 𝓝 ((Real.pi / 2, 1 / 2) : ℝ × ℝ), u.2 ∈ Icc (0 : ℝ) 1 ∧ 0 < Real.sin u.1 ∧
      |c * Real.cos u.1 / Real.sin u.1| < 1 / 4 := by
    have hs : ContinuousAt (fun u : ℝ × ℝ => Real.sin u.1) (Real.pi / 2, 1 / 2) := by fun_prop
    refine (continuousAt_snd.eventually_mem (Icc_mem_nhds (by norm_num) (by norm_num))).and
      ((hs.eventually (eventually_gt_nhds (by simp))).and ?_)
    have hq : ContinuousAt (fun u : ℝ × ℝ => |c * Real.cos u.1 / Real.sin u.1|)
        (Real.pi / 2, 1 / 2) := (ContinuousAt.div (by fun_prop) hs (by simp)).abs
    exact hq.eventually (eventually_lt_nhds (by simp))
  refine (topSlices g j).preservesAt_annulus (topDiscs_rim g j) hab
    (P := fun u => (a + (b - a) * u.2,
      topOrdinate j (a + (b - a) * u.2) + c * Real.cos u.1 / Real.sin u.1))
    (D := ((b - a) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-c) • ContinuousLinearMap.fst ℝ ℝ ℝ)) ?_ ?_ ?_ ?_ ?_
  · rw [h0]; exact hR
  · rw [h0]
    simp only [Real.cos_pi_div_two, mul_zero, zero_div, add_zero, hmid]
    have hflat : ∀ k, 1 / 2 < factor (g + 1) k (Skein.ofCoords3 (holeMiddle j,
        topOrdinate j (holeMiddle j),
        √(edge - Canon.StandardCollar.level (g + 1) / 2))) := fun k => by
      have h := half_lt_factor_topPlace (g := g) j (p := (holeMiddle j, (0 : ℂ))) (by norm_num)
        (by simp) k
      cases k <;> simpa [factor, topPlace, Skein.ofCoords3_apply] using h
    filter_upwards [eventually_all.2 fun k =>
      ((Canon.HandlebodyProfile.contDiff_factor (g + 1) k).continuous.continuousAt).eventually
        (eventually_gt_nhds (hflat k))] with x hx
    exact Canon.HandlebodyProfile.profile_eq_edge fun k => (hx k).le
  · filter_upwards [hev] with u hu
    rw [unround_rim_top j u hu.1 hu.2.1 hu.2.2]
  · have hcot : HasDerivAt (fun θ => c * Real.cos θ / Real.sin θ) (-c) (Real.pi / 2) := by
      have h := ((Real.hasDerivAt_cos (Real.pi / 2)).const_mul c).div
        (Real.hasDerivAt_sin (Real.pi / 2)) (by simp)
      exact h.congr_deriv (by simp)
    have h1 := hcot.comp_hasFDerivAt (f := Prod.fst) ((Real.pi / 2, 1 / 2) : ℝ × ℝ)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := ((Real.pi / 2, 1 / 2) : ℝ × ℝ)))
    have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((Real.pi / 2, 1 / 2) : ℝ × ℝ))).const_mul
      (b - a)).const_add a
    have h3 : HasDerivAt (topOrdinate j) 0 (a + (b - a) * (1 / 2)) := by
      rw [hmid]; exact hasDerivAt_topOrdinate_middle j
    have h4 := h3.comp_hasFDerivAt (f := fun u : ℝ × ℝ => a + (b - a) * u.2)
      ((Real.pi / 2, 1 / 2) : ℝ × ℝ) h2
    refine h2.prodMk ((h4.add h1).congr_fderiv ?_)
    ext <;> simp
  · have e : LinearMap.det ((((b - a) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((-c) • ContinuousLinearMap.fst ℝ ℝ ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
        c * (b - a) := by
      rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply]
      ring
    rw [e]
    exact mul_pos hcpos (sub_pos.2 hab)

/-- The middle circle of the annulus, as the circle of the middle slice. -/
theorem topAnnulus_core (j : Fin (g + 1)) :
    (topSlices g j).annulus (holeMiddle j - 3 / 10) (holeMiddle j + 3 / 10) ''
        {p | (p.2 : ℝ) = 1 / 2} =
      range fun z : Circle => (collarCoord g ((topSlices g j).place ((topSlices g j).unround
        (holeMiddle j, √(topSlices g j).rimSq • (z : ℂ))))).1 := by
  have key : ∀ p : Circle × Icc (0 : ℝ) 1, (p.2 : ℝ) = 1 / 2 →
      (topSlices g j).rim (holeMiddle j - 3 / 10) (holeMiddle j + 3 / 10) p =
        (holeMiddle j, √(topSlices g j).rimSq • (p.1 : ℂ)) := fun p hp => by
    refine Prod.ext ?_ rfl
    show _ + _ * (p.2 : ℝ) = _
    rw [hp]
    ring
  refine Subset.antisymm ?_ (range_subset_iff.2 fun z => ?_)
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨p.1, ?_⟩
    simp only [SliceTurn.annulus, key p hp]
  · refine ⟨(z, ⟨1 / 2, by norm_num, by norm_num⟩), rfl, ?_⟩
    simp only [SliceTurn.annulus, key (z, ⟨1 / 2, by norm_num, by norm_num⟩) rfl]

/-- The circle across the upper side of a hole lies in the middle slice. -/
theorem arcCurve_mem_slice (j : Fin (g + 1)) (θ : ℝ) :
    ∃ p ∈ (topSlices g j).domain, p.1 = holeMiddle j ∧
      Skein.ofCoords3 ((topSlices g j).place p) = incl (arcCurve (g + 1) true j.2 θ) := by
  set a := arcCurve (g + 1) true j.2 θ
  obtain ⟨h0, h1⟩ := Canon.StandardSurface.arcCurve_coord j.2
    (show a ∈ (arcCurve (g + 1) true j.2).range from mem_range_self θ)
  simp [Canon.StandardSurface.sign] at h1
  have hr : rounded (g + 1) (incl a) = 0 := Canon.RegularFunction.toFun_incl a
  rw [rounded] at hr
  have hprof : 0 ≤ profile (g + 1) (incl a) := by nlinarith [sq_nonneg (incl a 2)]
  have hR := Canon.HandlebodyProfile.factor_nonneg hprof none
  have hz := Canon.HandlebodyProfile.profile_le_edge (g + 1) (incl a)
  set q := Knot.coords3 (incl a) with hq
  have e0 : q.1 = incl a 0 := by simp [hq, Knot.coords3]
  have e1 : q.2.1 = incl a 1 := by simp [hq, Knot.coords3]
  have e2 : q.2.2 = incl a 2 := by simp [hq, Knot.coords3]
  refine ⟨topCoord j q, ⟨?_, ⟨?_, ?_⟩, ?_⟩, e0.trans h0, ?_⟩
  · show |q.1 - _| < _
    rw [e0, h0]
    simp [holeMiddle, Canon.StandardSurface.holeAbscissa]
  · simp [topCoord, e1, h1]
  · simp [topCoord, e1]
    simp [factor] at hR
    nlinarith [sq_nonneg (incl a 0), Nat.cast_nonneg (α := ℝ) g]
  · show |turnRatio * q.2.2| < 1
    have h3 := sq_div_turnRatio (turnRatio * q.2.2)
    rw [mul_div_cancel_left₀ _ turnRatio_pos.ne', e2] at h3
    rw [e2, ← sq_lt_one_iff_abs_lt_one]
    nlinarith [Canon.HandlebodyProfile.edge_pos]
  · show Skein.ofCoords3 (topPlace j (topCoord j q)) = _
    rw [topPlace_topCoord, hq, Skein.ofCoords3_coords3]

/-- Left of the holes nothing is turned. -/
theorem notMem_turned_top (j : Fin (g + 1)) (z : ℝ) :
    ((-(3 / 2) : ℝ), (0 : ℝ), z) ∉ (topSlices g j).turned := by
  rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
  have h := ((topSlices g j).unround_mem hx).2.1
  rw [show ((topSlices g j).unround x).1 = -(3 / 2) from congrArg Prod.fst e] at h
  simp [holeMiddle] at h
  linarith [(abs_lt.1 h).1, Nat.cast_nonneg (α := ℝ) (j : ℕ)]

/-- **The twist about a meridian extends over the handlebody.** -/
theorem exists_topTurnDiffeo (j : Fin (g + 1)) :
    ∃ (Φ : HandlebodyDiffeo g) (f : (DGGPR.StateSpace.Handlebody.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (DGGPR.StateSpace.Handlebody.surface g).carrier),
      (DGGPR.StateSpace.Handlebody.bordism g).orientation.Preserves
        (DGGPR.StateSpace.Handlebody.bordism g).orientation Φ ∧
      (∀ y, Φ ((DGGPR.StateSpace.Handlebody.bordism g).outEnd y) =
        (DGGPR.StateSpace.Handlebody.bordism g).outEnd (f y)) ∧
      IsTurnNearGraph g (topTurn j) Φ ∧
      ∀ t : Surface.Mod (DGGPR.StateSpace.Handlebody.surface g).orientation
          (∅ : Set (DGGPR.StateSpace.Handlebody.surface g).carrier),
        Surface.IsDehnTwist (DGGPR.StateSpace.Handlebody.surface g).orientation ∅
          (arcCurve (g + 1) true j.2).range t →
        ∃ F : Surface.diffeoGroup (DGGPR.StateSpace.Handlebody.surface g).orientation
            (∅ : Set (DGGPR.StateSpace.Handlebody.surface g).carrier),
          QuotientGroup.mk F = t ∧ (F : _ ≃ₜ _) = f.toHomeomorph := by
  set S := topSlices g j
  set a := holeMiddle j - 3 / 10 with ha
  set b := holeMiddle j + 3 / 10 with hb
  have hab : a < b := by rw [ha, hb]; linarith
  have hE := Canon.HandlebodyProfile.edge_pos
  have hp₀ : ((-(3 / 2) : ℝ), (0 : ℝ), (0 : ℝ)) ∈ openSolid g := by
    show Canon.StandardCollar.level (g + 1) / 2 < rounded (g + 1) _
    rw [rounded, profile_left]
    simp [Skein.ofCoords3_apply]
    linarith [middle_le_half_edge g]
  obtain ⟨Φ, f, hΦ, hT, hbd⟩ := S.exists_diffeo (A := topAngle j)
    (fun p hp hl => topAngle_int hp hl) (contDiff_topAngle j) hp₀ (notMem_turned_top j 0)
  refine ⟨Φ, f, hΦ, hbd, ?_, fun t ht => ?_⟩
  · obtain ⟨V, hV, hsub, hVT⟩ := exists_nhd_topTurn j
    exact ⟨V, hV, hsub, fun w hw => by rw [hT, hVT _ hw]⟩
  -- a point of the surface that does not move
  set q₀ : ℝ × ℝ × ℝ := (-(3 / 2), 0, √(edge - Canon.StandardCollar.level (g + 1) / 2))
  have hq₀ : rounded (g + 1) (Skein.ofCoords3 q₀) = Canon.StandardCollar.level (g + 1) / 2 := by
    rw [rounded, profile_left]
    simp [q₀, Skein.ofCoords3_apply, Real.sq_sqrt
      (show 0 ≤ edge - Canon.StandardCollar.level (g + 1) / 2 by linarith [middle_le_half_edge g])]
  have hy₀ : (collarCoord g q₀).1 ∉ range (S.annulus a b) := by
    rintro ⟨p, hp⟩
    have h1 := S.toSpace_annulus (topDiscs_rim g j) hab.le p
    rw [hp, (toSpace_outEnd_collarCoord hq₀).2] at h1
    exact notMem_turned_top j _
      ⟨_, ⟨_, S.rim_mem_discs (topDiscs_rim g j) hab.le p, rfl⟩, h1.symm⟩
  obtain ⟨F, hF, hFt⟩ := S.exists_isDehnTwist (topDiscs_rim g j) (A := topAngle j) hab
    (fun t _ => rfl) (fun p _ hr hpt => topAngle_int (fun h => hpt h.1) hr.le) hT hbd
    (preservesAt_topAnnulus j) hy₀
  refine ⟨F, ?_, hF⟩
  obtain ⟨h, hh, hcc⟩ := S.exists_isotopy_sliceCircle (t := holeMiddle j)
    (top_le_topField j (p := (holeMiddle j, 0)) (by simp) (by simp)).1
    (fun u hu => topField_ray j (by simp) hu)
    (Canon.StandardCollar.orientation (g + 1)) (arcCurve (g + 1) true j.2) (arcCurve_mem_slice j)
  rw [topAnnulus_core j] at hFt
  have key : ∀ (o : Manifold.Orientation (𝓡 2) (Canon.HandlebodyProfile.Surface (g + 1))),
      o = Canon.StandardSurface.leftOrientation (g + 1) →
      ∀ (c c' : Set (Canon.HandlebodyProfile.Surface (g + 1))), h '' c = c' →
      ∀ s u : Surface.Mod o (∅ : Set (Canon.HandlebodyProfile.Surface (g + 1))),
        Surface.IsDehnTwist o ∅ c s → Surface.IsDehnTwist o ∅ c' u → s = u := by
    rintro o rfl c c' hc s u hs hu
    exact isDehnTwist_left_eq_of_isotopic hh hc hs hu
  exact key _ (DefectTQFT.AGS.handlebodySurface_orientation g) _ _ hcc _ _ hFt ht

end DefectTQFT.HandlebodyModel

end
