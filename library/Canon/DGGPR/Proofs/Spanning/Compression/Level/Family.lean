/-
Parallel copies of the middle level of a band surgery.
-/
import Canon.DGGPR.Proofs.Spanning.Compression.Level.LevelHeight
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.Level

/-!
# A family of copies of the middle level

The cut and capped surface in the cylinder surgered along a band moves upwards through parallel
copies of itself: by time away from small discs about the centres of the caps, along the new core
at the centres.  The height increases along the family.

## Main definitions

* `Canon.SimpleClosedCurve.CutAndCap.capMap`: the two caps as one map.
* `Canon.DecoratedSurface.BandSurgery.levelFamily`.

## Main results

* `Canon.DecoratedSurface.BandSurgery.contMDiff_levelFamily`.
* `Canon.DecoratedSurface.BandSurgery.exists_hasDerivAt_height_levelFamily`.
* `Canon.DecoratedSurface.BandSurgery.preservesOrientationAt_levelFamily`.
* `Canon.DecoratedSurface.BandSurgery.levelHeight_levelFamily_of_flat`.
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The two caps as one map. -/
def SimpleClosedCurve.CutAndCap.capMap {X : ClosedOrientedManifold 2}
    {γ : SimpleClosedCurve (𝓡 2) X.carrier} (c : γ.CutAndCap) (q : Bool × E2) : c.surface.carrier :=
  bif q.1 then c.disc₁ q.2 else c.disc₂ q.2

namespace SimpleClosedCurve.CutAndCap

variable {X : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) X.carrier}
  {c : γ.CutAndCap}

theorem injective_capMap : Injective (capMap c) := by
  rintro ⟨b, v⟩ ⟨b', w⟩ h
  cases b <;> cases b' <;> simp only [capMap, cond_true, cond_false] at h
  · rw [c.injective_disc₂ h]
  · exact absurd h.symm (Set.disjoint_iff_forall_ne.1 c.disjoint_discs ⟨w, rfl⟩ ⟨v, rfl⟩)
  · exact absurd h (Set.disjoint_iff_forall_ne.1 c.disjoint_discs ⟨v, rfl⟩ ⟨w, rfl⟩)
  · rw [c.injective_disc₁ h]

theorem isLocalDiffeomorph_capMap (b : Bool) :
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ fun v => capMap c (b, v) := by
  cases b
  exacts [c.isLocalDiffeomorph_disc₂, c.isLocalDiffeomorph_disc₁]

theorem notMem_centres_of_ne {y : c.surface.carrier}
    (hy : ∀ b, capMap c (b, 0) ≠ y) : y ∈ ({c.disc₁ 0, c.disc₂ 0} : Set c.surface.carrier)ᶜ := by
  rintro (h | h)
  exacts [hy true h.symm, hy false h.symm]

theorem band_notMem_core {q : ℝ × ℝ} (hq : q.2 ≠ 0) : c.band q ∉ γ.range := by
  rintro ⟨t, ht⟩
  exact hq ((c.isAnnularBand_band.injective_mod (t, 0) q ((c.band_core t).trans ht)).1).symm

/-- A point outside the caps lies outside the band. -/
theorem invFun_notMem_band {y : c.surface.carrier} (hy : y ∉ Set.range (capMap c)) :
    c.invFun y ∉ Set.range c.band := by
  rintro ⟨q, hq⟩
  have hy' := notMem_centres_of_ne fun b h => hy ⟨(b, 0), h⟩
  have hq0 : q.2 ≠ 0 := fun h0 => c.mapsTo_invFun hy'
    ⟨q.1, (c.band_core q.1).symm.trans (by rw [← h0]; exact hq)⟩
  have h1 := c.rightInvOn hy'
  rw [show c.invFun y = c.band q from hq.symm] at h1
  rcases hq0.lt_or_gt with h | h
  · exact hy ⟨(false, _), (c.toFun_band_neg q h).symm.trans h1⟩
  · exact hy ⟨(true, _), (c.toFun_band_pos q h).symm.trans h1⟩

end SimpleClosedCurve.CutAndCap

namespace DecoratedSurface.BandSurgery

open SimpleClosedCurve.CutAndCap (capMap injective_capMap isLocalDiffeomorph_capMap
  notMem_centres_of_ne band_notMem_core invFun_notMem_band)
open TQFT (isLocalDiffeomorph_circleExp)

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} (B : S.BandSurgery)
  {γ : SimpleClosedCurve (𝓡 2) S.surface.carrier} (c : γ.CutAndCap)

/-- The angle of a cap on the new core. -/
def capTurn (b : Bool) : ℝ := bif b then 0 else π

/-- The cutoff about the centre of a cap. -/
def levelBump : ContDiffBump (0 : E2) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- One near the centre of a cap and the distance from it away from the centre. -/
def capRadius (v : E2) : ℝ :=
  levelBump v + (1 - levelBump v) * ‖v‖

/-- A cap moved along the new core near its centre and in time away from it. -/
def capFamily (b : Bool) (q : ℝ × E2) : B.manifold.carrier :=
  B.newTube 0
    (Circle.exp (capTurn b + ((B.sign : ℤ) : ℝ) * cos (capTurn b) * arctan (q.1 / capRadius q.2)),
      Complex.orthonormalBasisOneI.repr.symm
        (Real.sqrt (1 + (1 - levelBump q.2) * (q.1 / capRadius q.2) ^ 2) • q.2))

/-- Parallel copies of the cut and capped surface in the surgered cylinder. -/
def levelFamily (p : ℝ × c.surface.carrier) : B.manifold.carrier :=
  extend (capMap c) (fun q => B.capFamily q.1 (p.1, q.2))
    (fun y => B.glue (c.invFun y, middleTime p.1)) p.2

variable {B c}

theorem capRadius_pos (v : E2) : 0 < capRadius v := by
  have h0 : 0 ≤ levelBump v := levelBump.nonneg
  rcases eq_or_ne v 0 with rfl | hv
  · simp [capRadius, levelBump.one_of_mem_closedBall (by simp [levelBump] : (0 : E2) ∈ _)]
  rcases (levelBump.le_one (x := v)).lt_or_eq with h | h
  · exact add_pos_of_nonneg_of_pos h0 (mul_pos (sub_pos.2 h) (norm_pos_iff.2 hv))
  · simp [capRadius, h]

theorem contDiff_capRadius : ContDiff ℝ ∞ capRadius := contDiff_iff_contDiffAt.2 fun v => by
  rcases eq_or_ne v 0 with rfl | hv
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [levelBump.eventuallyEq_one] with w hw
    simp only [Pi.one_apply] at hw
    simp [capRadius, hw]
  · exact levelBump.contDiffAt.add ((contDiffAt_const.sub levelBump.contDiffAt).mul
      (contDiffAt_norm ℝ hv))

theorem contMDiff_capFamily (b : Bool) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (collarModel 2) ∞ (B.capFamily b) := by
  have hdiv : ContDiff ℝ ∞ fun q : ℝ × E2 => q.1 / capRadius q.2 :=
    contDiff_fst.div (contDiff_capRadius.comp contDiff_snd) fun q => (capRadius_pos q.2).ne'
  have hpos : ∀ q : ℝ × E2, 0 < 1 + (1 - levelBump q.2) * (q.1 / capRadius q.2) ^ 2 := fun q =>
    add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (sub_nonneg.2 levelBump.le_one) (sq_nonneg _))
  have hroot : ContDiff ℝ ∞ fun q : ℝ × E2 =>
      Real.sqrt (1 + (1 - levelBump q.2) * (q.1 / capRadius q.2) ^ 2) :=
    (contDiff_const.add ((contDiff_const.sub (levelBump.contDiff.comp contDiff_snd)).mul
      (hdiv.pow 2))).sqrt fun q => (hpos q).ne'
  have hangle : ContDiff ℝ ∞ fun q : ℝ × E2 =>
      capTurn b + ((B.sign : ℤ) : ℝ) * cos (capTurn b) * arctan (q.1 / capRadius q.2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_arctan.comp hdiv))
  have hid := (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 2) (M := ℝ) (N := E2) (n := ∞)).prodMk_space
    contMDiff_snd
  exact (B.isSurgery.gluing.newTube_isLocalDiffeomorph 0).contMDiff.comp
    ((contMDiff_circleExp.comp (hangle.contMDiff.comp hid)).prodMk
      ((Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.comp
        (hroot.smul contDiff_snd)).contMDiff.comp hid))

theorem levelFamily_capMap (s : ℝ) (b : Bool) (v : E2) :
    B.levelFamily c (s, capMap c (b, v)) = B.capFamily b (s, v) :=
  injective_capMap.extend_apply _ _ (b, v)

theorem levelFamily_of_notMem {y : c.surface.carrier} (hy : y ∉ range (capMap c)) (s : ℝ) :
    B.levelFamily c (s, y) = B.glue (c.invFun y, middleTime s) :=
  extend_apply' _ _ _ hy

/-- Off its centre a cap is one side of the band. -/
theorem invFun_capMap (b : Bool) {v : E2} (hv : v ≠ 0) :
    c.invFun (capMap c (b, v)) = c.band ((Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * π),
      ‖v‖ * cos (capTurn b)) := by
  set a := (Complex.orthonormalBasisOneI.repr.symm v).arg / (2 * π)
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  cases b
  · have h := c.toFun_band_neg (a, -‖v‖) (neg_neg_iff_pos.2 hv')
    simp only [neg_neg] at h
    rw [turnPolar_arg] at h
    simp only [capMap, capTurn, cond_false, cos_pi, mul_neg, mul_one, ← h]
    exact c.leftInvOn (band_notMem_core (neg_ne_zero.2 hv'.ne'))
  · have h := c.toFun_band_pos (a, ‖v‖) hv'
    rw [turnPolar_arg] at h
    simp only [capMap, capTurn, cond_true, cos_zero, mul_one, ← h]
    exact c.leftInvOn (band_notMem_core (q := (a, ‖v‖)) hv'.ne')

theorem cos_sin_capTurn (b : Bool) (a : ℝ) :
    cos (capTurn b + ((B.sign : ℤ) : ℝ) * cos (capTurn b) * a) = cos (capTurn b) * cos a ∧
      ((B.sign : ℤ) : ℝ) * sin (capTurn b + ((B.sign : ℤ) : ℝ) * cos (capTurn b) * a) =
        sin a := by
  rcases Int.units_eq_one_or B.sign with h | h <;> cases b <;>
    simp [h, capTurn, cos_add, sin_add]

variable (hc : c.band = B.band)

include hc

theorem mem_exterior_invFun {y : c.surface.carrier}
    (hy : y ∈ ({c.disc₁ 0, c.disc₂ 0} : Set c.surface.carrier)ᶜ) (t : Icc (0 : ℝ) 1) :
    (c.invFun y, t) ∈ B.exterior := fun h => by
  obtain ⟨u, hu⟩ := B.mem_coreCircle_tube.1 h
  exact c.mapsTo_invFun hy
    ⟨u, ((congrArg Prod.fst hu).trans ((congrFun hc _).symm.trans (c.band_core u))).symm⟩

/-- Away from the centres a cap moves in time. -/
theorem capFamily_eq_glue (s : ℝ) (b : Bool) {v : E2} (hv : 1 / 4 ≤ ‖v‖) :
    B.capFamily b (s, v) = B.glue (c.invFun (capMap c (b, v)), middleTime s) := by
  have hv0 : 0 < ‖v‖ := lt_of_lt_of_le (by norm_num) hv
  have hv' : v ≠ 0 := norm_pos_iff.1 hv0
  have hz : levelBump v = 0 := levelBump.zero_of_le_dist (by simpa [levelBump] using hv)
  set x := s / ‖v‖
  set R := Real.sqrt (1 + x ^ 2)
  have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hCv : Complex.orthonormalBasisOneI.repr.symm (R • v) ≠ 0 :=
    Complex.orthonormalBasisOneI.repr.symm.map_ne_zero_iff.2 (smul_ne_zero hR.ne' hv')
  have harg : (Complex.orthonormalBasisOneI.repr.symm (R • v)).arg =
      (Complex.orthonormalBasisOneI.repr.symm v).arg := by
    rw [map_smul, Complex.real_smul, Complex.arg_real_mul _ hR]
  have hn : ‖Complex.orthonormalBasisOneI.repr.symm (R • v)‖ = R * ‖v‖ := by
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg hR.le]
  obtain ⟨h₁, h₂⟩ := cos_sin_capTurn (B := B) b (arctan x)
  rw [capFamily, invFun_capMap b hv']
  simp only [capRadius, hz, sub_zero, zero_add, one_mul]
  rw [(B.newTube_eq_band _ hCv).1, harg, hn, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, h₁, mul_left_comm ((B.sign : ℤ) : ℝ), h₂, cos_arctan,
    sin_arctan, hc]
  refine congrArg B.glue (Prod.ext (congrArg B.band (Prod.ext rfl ?_)) (congrArg middleTime ?_))
  · show R * ‖v‖ * (cos (capTurn b) * (1 / R)) = ‖v‖ * cos (capTurn b)
    field_simp
  · show R * ‖v‖ * (x / R) = s
    field_simp
    exact mul_div_cancel₀ s hv0.ne'

/-- Away from the centres of the caps the family moves in time. -/
theorem levelFamily_eq_glue {y : c.surface.carrier}
    (hy : ∀ b, ∀ v : E2, ‖v‖ < 1 / 4 → capMap c (b, v) ≠ y) (s : ℝ) :
    B.levelFamily c (s, y) = B.glue (c.invFun y, middleTime s) := by
  by_cases h : y ∈ range (capMap c)
  · obtain ⟨⟨b, v⟩, rfl⟩ := h
    rw [levelFamily_capMap, capFamily_eq_glue hc s b (not_lt.1 fun hv => hy b v hv rfl)]
  · exact levelFamily_of_notMem h s

/-- The family is smooth. -/
theorem contMDiff_levelFamily :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (collarModel 2) ∞ (B.levelFamily c) := by
  rintro ⟨s, y⟩
  by_cases hy : y ∈ range (capMap c)
  · obtain ⟨⟨b, v⟩, rfl⟩ := hy
    refine (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s).prodMap
      (isLocalDiffeomorph_capMap (c := c) b v)).contMDiffAt_comp_iff_o.1 ?_
    rw [show B.levelFamily c ∘ Prod.map (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
        (fun w => capMap c (b, w)) = B.capFamily b from
      funext fun q => levelFamily_capMap q.1 b q.2]
    exact contMDiff_capFamily b _
  set K := ⋃ b : Bool, (fun v => capMap c (b, v)) '' Metric.closedBall (0 : E2) (1 / 4)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun b =>
    ((isCompact_closedBall _ _).image
      (isLocalDiffeomorph_capMap (c := c) b).contMDiff.continuous).isClosed
  have hyK : y ∉ K := fun h => by
    obtain ⟨b, v, -, h⟩ := mem_iUnion.1 h
    exact hy ⟨(b, v), h⟩
  have hyc := notMem_centres_of_ne fun b h => hy ⟨(b, 0), h⟩
  refine (((B.isLocalDiffeomorphAt_glue (mem_exterior_invFun hc hyc _)).contMDiffAt.comp (s, y)
    (((c.contMDiffOn_invFun.contMDiffAt
      ((toFinite _).isClosed.isOpen_compl.mem_nhds hyc)).comp (s, y) contMDiffAt_snd).prodMk
      ((isLocalDiffeomorph_middleTime.contMDiff _).comp (s, y) contMDiffAt_fst)))
    ).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (hK.isOpen_compl.mem_nhds hyK)] with p hp
  refine levelFamily_eq_glue hc (fun b v hv h => hp (mem_iUnion.2 ⟨b, v, ?_, h⟩)) p.1
  simpa using hv.le

/-- The family starts at the cut and capped surface. -/
theorem levelFamily_zero (y : c.surface.carrier) : B.levelFamily c (0, y) = B.cutMap c y := by
  by_cases hy : y ∈ range (capMap c)
  · obtain ⟨⟨b, v⟩, rfl⟩ := hy
    rw [levelFamily_capMap]
    cases b <;> simp [capMap, capFamily, capTurn, cutMap_disc₁ hc, cutMap_disc₂ hc]
  · have hyc := notMem_centres_of_ne fun b h => hy ⟨(b, 0), h⟩
    rw [levelFamily_of_notMem hy, ← cutMap_toFun hc (c.mapsTo_invFun hyc), c.rightInvOn hyc]

/-- A height cut off about the new core increases along the family. -/
theorem exists_hasDerivAt_cutoff_levelFamily (κ : ContDiffBump (0 : ℂ))
    {f : B.manifold.carrier → ℝ}
    (hglue : ∀ p : S.Tube, p ∉ range B.tube → f (B.glue p) = (p.2 : ℝ) - 1 / 2)
    (htube : ∀ q : Circle × ℂ, f (B.newTube 0 q) = κ q.2 * (((B.sign : ℤ) : ℝ) * (q.1 : ℂ).im) +
      (1 - κ q.2) * (arctan (‖q.2‖ * (((B.sign : ℤ) : ℝ) * (q.1 : ℂ).im)) / (2 * π)))
    (y : c.surface.carrier) :
    ∃ d > (0 : ℝ), HasDerivAt (fun s => f (B.levelFamily c (s, y))) d 0 := by
  by_cases hy : y ∈ range (capMap c)
  swap
  · refine ⟨1 / (2 * π), by positivity, ?_⟩
    have hx := invFun_notMem_band hy
    have hτ : ∀ s : ℝ, (c.invFun y, middleTime s) ∉ range B.tube := fun s ⟨q, hq⟩ => hx (by
      rw [hc, ← show (B.tube q).1 = c.invFun y from congrArg Prod.fst hq]
      exact (B.tube_mem q).1)
    rw [show (fun s => f (B.levelFamily c (s, y))) = fun s => arctan s / (2 * π) from
      funext fun s => by
        rw [levelFamily_of_notMem hy, hglue _ (hτ s), coe_middleTime]
        ring]
    simpa using (hasDerivAt_arctan (0 : ℝ)).div_const (2 * π)
  obtain ⟨⟨b, v⟩, rfl⟩ := hy
  set z := Complex.orthonormalBasisOneI.repr.symm v
  set R : ℝ → ℝ := fun s => Real.sqrt (1 + (1 - levelBump v) * (s / capRadius v) ^ 2)
  have hR : HasDerivAt R 0 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).div_const (capRadius v)).pow 2).const_mul
      (1 - levelBump v)).const_add 1
    simpa [R] using h.sqrt (by simp)
  have hS : HasDerivAt (fun s => sin (arctan (s / capRadius v))) (1 / capRadius v) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).div_const (capRadius v)).arctan).sin
  have hb : HasDerivAt (fun s => κ (R s • z))
      (fderiv ℝ (fun w : ℂ => κ w) (R 0 • z) ((0 : ℝ) • z)) 0 :=
    ((κ.contDiff (n := ⊤)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (hR.smul_const z)
  have hf := (hb.mul hS).add (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hb).mul
    ((((hR.mul_const ‖z‖).mul hS).arctan).div_const (2 * π)))
  refine ⟨(κ z + (1 - κ z) * (‖z‖ / (2 * π))) / capRadius v,
    div_pos ?_ (capRadius_pos v), ?_⟩
  · rcases eq_or_ne z 0 with hz | hz
    · simp [hz, κ.one_of_mem_closedBall (by simp [κ.rIn_pos.le] : (0 : ℂ) ∈ _)]
    · rcases (κ.le_one (x := z)).lt_or_eq with h | h
      · exact add_pos_of_nonneg_of_pos κ.nonneg
          (mul_pos (sub_pos.2 h) (div_pos (norm_pos_iff.2 hz) two_pi_pos))
      · simp [h]
  refine (hf.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · simp [R]
    ring
  · show f (B.levelFamily c (s, capMap c (b, v))) = _
    rw [levelFamily_capMap, capFamily, htube]
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, map_smul,
      (cos_sin_capTurn (B := B) b _).2, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    simp [R, z]

/-- The height increases along the family. -/
theorem exists_hasDerivAt_height_levelFamily (y : c.surface.carrier) :
    ∃ d > (0 : ℝ), HasDerivAt (fun s => B.height (B.levelFamily c (s, y))) d 0 :=
  exists_hasDerivAt_cutoff_levelFamily hc coreBump (fun _ h => B.height_glue h) B.height_newTube y

/-- The height with the narrow cutoff increases along the family. -/
theorem exists_hasDerivAt_levelHeight_levelFamily (y : c.surface.carrier) :
    ∃ d > (0 : ℝ), HasDerivAt (fun s => B.levelHeight (B.levelFamily c (s, y))) d 0 :=
  exists_hasDerivAt_cutoff_levelFamily hc tubeBump (fun _ h => B.levelHeight_glue h)
    B.levelHeight_newTube y

/-- A motion of the cut and capped surface along which the height increases gives, after the
surface, the orientation of the surgered cylinder. -/
theorem preservesOrientationAt_of_hasDerivAt_height
    {F : c.surface.carrier × ℝ → B.manifold.carrier} {y : c.surface.carrier}
    (h₀ : ∀ z, F (z, 0) = B.cutMap c z)
    (hF : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) F (y, (0 : ℝ))) {d : ℝ} (hd₀ : 0 < d)
    (hd : HasDerivAt (fun t => B.height (F (y, t))) d 0) :
    PreservesOrientationAt (c.surface.orientation.prod ManifoldOrientation.real)
      B.manifold.orientation F (y, (0 : ℝ)) := by
  let u : ℝ → B.manifold.carrier := fun t => F (y, t)
  set v := differential 𝓘(ℝ) (collarModel 2) u 0 1
  have hu : MDifferentiableAt 𝓘(ℝ) (collarModel 2) u 0 :=
    hF.comp (0 : ℝ) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hv : differential (collarModel 2) 𝓘(ℝ, ℝ) B.height (B.cutMap c y) v = d := by
    have h := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1)
      (mfderiv_comp (0 : ℝ) (B.contMDiff_height.mdifferentiableAt (by simp)) hu)
    simp only [mfderiv_eq_fderiv] at h
    rw [show B.height ∘ u = fun t => B.height (F (y, t)) from rfl,
      hd.hasFDerivAt.fderiv, show u 0 = B.cutMap c y from h₀ y] at h
    exact h.symm.trans (by simp)
  have hK : differential ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) F (y, (0 : ℝ)) =
      (differential (𝓡 2) (collarModel 2) (B.cutMap c) y).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ v) := by
    refine ContinuousLinearMap.ext fun q => ?_
    refine (mfderiv_prod_eq_add_apply hF).trans ?_
    rw [show (fun z => F (z, (0 : ℝ))) = B.cutMap c from funext h₀]
    show _ + _ = _ + q.2 • v
    congr 1
    rw [← map_smul, smul_eq_mul, mul_one]
    rfl
  show PreservesOrientation _ _ (B.manifold.orientation.orient (F (y, 0)))
  rw [hK, h₀ y]
  exact preservesOrientation_cutMap hc y (hv.symm ▸ hd₀)

/-- The surface followed by the direction of the family gives the orientation of the surgered
cylinder. -/
theorem preservesOrientationAt_levelFamily (y : c.surface.carrier) :
    PreservesOrientationAt (c.surface.orientation.prod ManifoldOrientation.real)
      B.manifold.orientation (fun q : c.surface.carrier × ℝ => B.levelFamily c (q.2, q.1))
      (y, (0 : ℝ)) :=
  have ⟨_, hd, hd'⟩ := exists_hasDerivAt_height_levelFamily hc y
  preservesOrientationAt_of_hasDerivAt_height hc (levelFamily_zero hc)
    (((contMDiff_levelFamily hc).comp (contMDiff_snd.prodMk contMDiff_fst)).mdifferentiableAt
      (by simp)) hd hd'

/-- The differential of the family on the surface is bijective. -/
theorem bijective_mfderiv_levelFamily (y : c.surface.carrier) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (collarModel 2) (B.levelFamily c)
      ((0 : ℝ), y)) := by
  have h := (preservesOrientationAt_levelFamily hc y).bijective
  have hswap := (Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ c.surface.carrier ∞).isLocalDiffeomorph
    ((0 : ℝ), y)
  have e := mfderiv_comp (g := fun q : c.surface.carrier × ℝ => B.levelFamily c (q.2, q.1))
    ((0 : ℝ), y)
    (((contMDiff_levelFamily hc).comp (contMDiff_snd.prodMk contMDiff_fst)).mdifferentiableAt
      (x := (y, (0 : ℝ))) (by simp)) (hswap.mdifferentiableAt (by simp))
  have h' := h.comp (hswap.mfderivToContinuousLinearEquiv (by simp)).bijective
  show Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (collarModel 2)
    ((fun q : c.surface.carrier × ℝ => B.levelFamily c (q.2, q.1)) ∘
      Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ c.surface.carrier ∞) ((0 : ℝ), y))
  rw [e]
  exact h'

/-- A function vanishing on the cut and capped surface has on the image of a vector its
derivative along the family times the component of the vector along it. -/
theorem mfderiv_apply_mfderiv_levelFamily {g : B.manifold.carrier → ℝ}
    (hg : ContMDiff (collarModel 2) 𝓘(ℝ, ℝ) ∞ g)
    (h₀ : ∀ z, g (B.levelFamily c (0, z)) = 0) {y : c.surface.carrier} {d : ℝ}
    (hd : HasDerivAt (fun s => g (B.levelFamily c (s, y))) d 0)
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    mfderiv (collarModel 2) 𝓘(ℝ, ℝ) g (B.levelFamily c (0, y))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (collarModel 2) (B.levelFamily c) ((0 : ℝ), y) p) =
        p.1 * d := by
  have hF := (contMDiff_levelFamily hc).mdifferentiableAt (x := ((0 : ℝ), y)) (by simp)
  have hgF : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) (g ∘ B.levelFamily c) ((0 : ℝ), y) :=
    (hg.mdifferentiableAt (by simp)).comp _ hF
  refine (mfderiv_comp_apply _ (hg.mdifferentiableAt (by simp)) hF p).symm.trans
    ((mfderiv_prod_eq_add_apply hgF).trans ?_)
  rw [show (fun s : ℝ => (g ∘ B.levelFamily c) (s, y)) = fun s => g (B.levelFamily c (s, y)) from
      rfl, show (fun z => (g ∘ B.levelFamily c) ((0 : ℝ), z)) = fun _ => (0 : ℝ) from funext h₀]
  simp only [mfderiv_const, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
  erw [ContinuousLinearMap.toSpanSingleton_apply]
  show p.1 • d + (0 : ℝ) = p.1 * d
  rw [add_zero, smul_eq_mul]

/-- Away from the discs of radius `1 / 4` about the centres the height with the narrow cutoff
along the family is the time minus one half. -/
theorem levelHeight_levelFamily_of_flat {y : c.surface.carrier}
    (hy : ∀ b, ∀ v : E2, ‖v‖ < 1 / 4 → capMap c (b, v) ≠ y) (s : ℝ) :
    B.levelHeight (B.levelFamily c (s, y)) = arctan s / (2 * π) := by
  by_cases h : y ∈ range (capMap c)
  swap
  · rw [levelFamily_of_notMem h, B.levelHeight_glue, coe_middleTime]
    · ring
    · rintro ⟨q, hq⟩
      exact invFun_notMem_band h (by
        rw [hc, ← show (B.tube q).1 = c.invFun y from congrArg Prod.fst hq]
        exact (B.tube_mem q).1)
  obtain ⟨⟨b, v⟩, rfl⟩ := h
  have hv : 1 / 4 ≤ ‖v‖ := not_lt.1 fun hv => hy b v hv rfl
  have hv0 : 0 < ‖v‖ := lt_of_lt_of_le (by norm_num) hv
  have hz : levelBump v = 0 := levelBump.zero_of_le_dist (by simpa [levelBump] using hv)
  have hR : 1 ≤ Real.sqrt (1 + (s / ‖v‖) ^ 2) :=
    Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
  rw [levelFamily_capMap, capFamily, B.levelHeight_newTube]
  simp only [capRadius, hz, sub_zero, zero_add, one_mul, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im, (cos_sin_capTurn (B := B) b _).2, map_smul, norm_smul,
    LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [tubeBump.zero_of_le_dist (by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      LinearIsometryEquiv.norm_map]
    exact le_trans hv (le_mul_of_one_le_left hv0.le hR)), sin_arctan]
  rw [zero_mul, zero_add, sub_zero, one_mul]
  congr 2
  field_simp

end DecoratedSurface.BandSurgery

end Canon

end
