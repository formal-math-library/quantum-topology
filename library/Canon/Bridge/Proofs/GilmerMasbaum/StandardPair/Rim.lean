/-
The collar of the standard handlebody along the rays at the rim.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CutModel
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Slots
import Canon.Bridge.Proofs.GilmerMasbaum.Position.RimArcs
import Canon.Bridge.Proofs.GilmerMasbaum.StandardPair.Pieces
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.RoundedRegion

/-!
# The rim of the standard handlebody

At height one half the collar of the standard handlebody of genus `g` runs along the rays through
the origin: over the point of the rim of slope `s` the depth `w` is the point of that ray at the
radius `rimRadius g w`, the same for all slopes.  A point of a ray lies in the core at depth `w`
exactly when its radius is at most that one.  A surface with banded points is collared so that the
intervals run along the rim with given slopes.

## Main definitions

* `GilmerMasbaum.rayPoint`: the points of the rays.
* `GilmerMasbaum.rimRadius`: the radius of a depth.
* `GilmerMasbaum.rimCollar`: the standard collar read on an identified surface.

## Main results

* `GilmerMasbaum.rayPoint_mem_collarCore_iff`, `GilmerMasbaum.rayPoint_mem_openCore_iff`.
* `GilmerMasbaum.exists_depth`: depths past compact sets and near the rim.
* `GilmerMasbaum.exists_diffeomorph_rimSlopes`: banded points in position.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace GilmerMasbaum

open Canon (standardHandlebodyUnion openUnitInterval IsBoundaryCollar standardHandlebodyOrientation)
open Canon.HandlebodyProfile
open Canon.RegularFunction (incl)
open Canon.StandardPair (height height_le_iff height_lt_iff)
open Canon.BHMVPlanar (rimPoint rimPoint_coord)
open BordismB (ExtendedSurface)

variable {g : ℕ}

/-! ### The rays -/

/-- The point at radius `r` and height one half of the ray of slope `x / y = s`. -/
def rayPoint (s r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[s * r / √(1 + s ^ 2), r / √(1 + s ^ 2), 1 / 2]

theorem sqrt_one_add_sq_pos (s : ℝ) : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)

/-- The outer factor of a point of a ray. -/
theorem factor_none_rayPoint (g : ℕ) (s r : ℝ) :
    factor g none (rayPoint s r) = (3 * (g : ℝ) + 2) ^ 2 - r ^ 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + s ^ 2 by positivity)
  have := (sqrt_one_add_sq_pos s).ne'
  simp only [factor, rayPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  linear_combination (-(r ^ 2)) * 0 * h + (r ^ 2) * h

/-- The rounded profile along a ray where only the rim bends it. -/
def rayLevel (g : ℕ) (r : ℝ) : ℝ := edge - bump (1 - 2 * ((3 * (g : ℝ) + 2) ^ 2 - r ^ 2))

/-- Near the outer circle only the rim bends the profile. -/
theorem profile_eq_of_factor_none_lt {q : EuclideanSpace ℝ (Fin 3)}
    (h : factor g none q < 1) : profile g q = edge - bump (1 - 2 * factor g none q) := by
  rw [profile, Finset.sum_eq_single none (fun l _ hl => bump_of_nonpos
    (by linarith [one_le_factor h (Ne.symm hl)])) fun h => absurd (Finset.mem_univ none) h]

/-- A point of a ray near the outer circle has the profile of its radius. -/
theorem profile_rayPoint {s r : ℝ} (h : (3 * (g : ℝ) + 2) ^ 2 - 1 < r ^ 2) :
    profile g (rayPoint s r) = rayLevel g r := by
  rw [profile_eq_of_factor_none_lt (by rw [factor_none_rayPoint]; linarith), factor_none_rayPoint,
    rayLevel]

/-- A point of a ray high above the holes has the profile of its radius. -/
theorem profile_rayPoint_of_high {s r : ℝ} (h : 3 / 2 ≤ rayPoint s r 1 ^ 2) :
    profile g (rayPoint s r) = rayLevel g r := by
  rw [profile, Finset.sum_eq_single none (fun l _ hl => bump_of_nonpos ?_)
    fun h => absurd (Finset.mem_univ none) h, factor_none_rayPoint, rayLevel]
  cases l with
  | none => exact absurd rfl hl
  | some i =>
    show 1 - 2 * ((rayPoint s r 0 - 3 * ((i : ℕ) + 1)) ^ 2 + rayPoint s r 1 ^ 2 - 1) ≤ 0
    nlinarith [sq_nonneg (rayPoint s r 0 - 3 * ((i : ℕ) + 1))]

/-- The level falls strictly outwards in the collar of the rim. -/
theorem rayLevel_lt_rayLevel {r r' : ℝ} (h' : (3 * (g : ℝ) + 2) ^ 2 - 1 / 2 < r' ^ 2)
    (h : r ^ 2 < r' ^ 2) :
    rayLevel g r' < rayLevel g r := by
  refine sub_lt_sub_left ?_ _
  rcases le_or_gt (1 - 2 * ((3 * (g : ℝ) + 2) ^ 2 - r ^ 2)) 0 with h0 | h0
  · rw [bump_of_nonpos h0]
    exact bump_pos (by linarith)
  · exact strictMonoOn_bump (mem_Ici.2 h0.le) (mem_Ici.2 (by linarith)) (by linarith)

/-- Levels in the collar of the rim determine the radius. -/
theorem eq_of_rayLevel_eq {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 < r')
    (h' : (3 * (g : ℝ) + 2) ^ 2 - 1 / 2 < r' ^ 2) (h : rayLevel g r = rayLevel g r') : r = r' := by
  rcases lt_trichotomy r r' with hlt | heq | hgt
  · exact absurd h (rayLevel_lt_rayLevel h' (pow_lt_pow_left₀ hlt hr two_ne_zero)).ne'
  · exact heq
  · have := pow_lt_pow_left₀ hgt hr'.le two_ne_zero
    exact absurd h (rayLevel_lt_rayLevel (by linarith) this).ne

/-- Unsqueezing puts a point of a ray to height zero. -/
theorem rounded_unsqueeze_rayPoint (g : ℕ) (s r : ℝ) :
    rounded g (unsqueeze g (rayPoint s r)) = profile g (rayPoint s r) := by
  rw [rounded, profile_unsqueeze]
  simp [unsqueeze, rayPoint]

/-- A point of a ray is in the handlebody exactly when its profile is positive. -/
theorem rayPoint_mem_handlebody_iff {s r : ℝ} :
    rayPoint s r ∈ standardHandlebodyUnion [g] ↔ 0 < profile g (rayPoint s r) := by
  rw [mem_handlebody]
  simp [rayPoint]
  norm_num

/-- The slope of a point of the rim. -/
theorem rimPoint_injective (g : ℕ) : Injective (rimPoint g) := by
  intro s s' h
  have e := congrArg incl h
  rw [rimPoint_coord, rimPoint_coord] at e
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
  simp only [PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, mul_one] at h0 h1
  rw [h1] at h0
  exact mul_left_cancel₀ (div_ne_zero (by positivity) (sqrt_one_add_sq_pos s').ne') h0

/-! ### The collar over the rim -/

/-- The rim is the circle of its radius at height zero. -/
theorem sq_incl_rimPoint (g : ℕ) (s : ℝ) :
    incl (rimPoint g s) 0 ^ 2 + incl (rimPoint g s) 1 ^ 2 = (3 * (g : ℝ) + 2) ^ 2 ∧
      incl (rimPoint g s) 2 = 0 := by
  refine ⟨?_, by simp [rimPoint_coord]⟩
  rw [rimPoint_coord]
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + s ^ 2 by positivity)
  have := (sqrt_one_add_sq_pos s).ne'
  simp
  field_simp
  linear_combination (-1 : ℝ) * h

/-- The gradient of the rounded profile at the rim points to the origin. -/
theorem gradient_rimPoint (g : ℕ) (s : ℝ) :
    Canon.StandardCollar.gradient g (incl (rimPoint g s)) =
      (-(4 * deriv bump 1)) • incl (rimPoint g s) := by
  set a := incl (rimPoint g s) with ha
  obtain ⟨hsq, ha2⟩ := sq_incl_rimPoint g s
  rw [← ha] at hsq ha2
  ext i
  set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ) with hv
  have hline : HasDerivAt (fun t : ℝ => a + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  have h1 : HasDerivAt (fun t : ℝ => rounded g (a + t • v))
      (fderiv ℝ (rounded g) a v) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l := rounded g) 0
      ((contDiff_rounded g).differentiable (by simp) a).hasFDerivAt hline (by simp)
  have hf : HasDerivAt (fun t : ℝ => factor g none (a + t • v))
      (-(2 * (a 0 * v 0 + a 1 * v 1))) 0 := by
    have h : HasDerivAt
        (fun t : ℝ => (3 * (g : ℝ) + 2) ^ 2 - ((a 0 + t * v 0) ^ 2 + (a 1 + t * v 1) ^ 2))
        (-(2 * (a 0 * v 0 + a 1 * v 1))) 0 :=
      (((((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (a 0)).pow 2).add
        ((((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (a 1)).pow 2)).const_sub _
        |>.congr_deriv (by simp; ring)
    refine h.congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp [factor]
  have h2 : HasDerivAt (fun t : ℝ => edge - bump (1 - 2 * factor g none (a + t • v)) -
      (a 2 + t * v 2) ^ 2) (-(4 * deriv bump 1) * (a 0 * v 0 + a 1 * v 1)) 0 := by
    have hb : HasDerivAt bump (deriv bump 1) (1 - 2 * factor g none (a + (0 : ℝ) • v)) := by
      rw [show 1 - 2 * factor g none (a + (0 : ℝ) • v) = (1 : ℝ) by simp [factor, hsq]]
      exact ((contDiff_bump.differentiable (by simp)) 1).hasDerivAt
    refine (((hb.comp 0 ((hf.const_mul 2).const_sub 1)).const_sub edge).sub
      ((((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (a 2)).pow 2)).congr_deriv ?_
    simp [ha2]
    ring
  have h3 : HasDerivAt (fun t : ℝ => rounded g (a + t • v))
      (-(4 * deriv bump 1) * (a 0 * v 0 + a 1 * v 1)) 0 := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [((contDiff_factor g none).continuous.comp
      (show Continuous fun t : ℝ => a + t • v by fun_prop)).continuousAt.eventually_lt
        (continuousAt_const (y := (1 : ℝ))) (x₀ := (0 : ℝ)) (by simp [factor, hsq])] with t ht
    rw [rounded, profile_eq_of_factor_none_lt (q := a + t • v) ht]
    simp
  show fderiv ℝ (rounded g) a v = _
  rw [h1.unique h3]
  fin_cases i <;> simp [hv, ha2]

/-- The bump is flat at zero. -/
theorem hasDerivAt_bump_zero : HasDerivAt bump 0 0 := by
  have h : IsLocalMin bump 0 := Filter.Eventually.of_forall fun t => by
    rw [bump_of_nonpos le_rfl]
    exact bump_nonneg t
  have := ((contDiff_bump.differentiable (by simp)) (0 : ℝ)).hasDerivAt
  rwa [h.deriv_eq_zero] at this

/-- Over a point of the rim the collar runs along its ray. -/
theorem exists_collar_rimPoint (g : ℕ) (s : ℝ) (u : openUnitInterval) :
    ∃ r, 0 < r ∧ r < (3 * (g : ℝ) + 2) ∧ (3 * (g : ℝ) + 2) ^ 2 - 1 / 2 < r ^ 2 ∧
      (Canon.StandardCollar.collar g (rimPoint g s, u) : EuclideanSpace ℝ (Fin 3)) =
        rayPoint s r ∧ rayLevel g r = Canon.StandardCollar.level g * (1 - u) := by
  set κ := 4 * deriv bump 1 with hκdef
  have hκ : 0 < κ := mul_pos (by norm_num) (deriv_bump_pos one_pos)
  have hR : 0 < (3 * (g : ℝ) + 2) := by positivity
  have hR1 : 1 ≤ (3 * (g : ℝ) + 2) ^ 2 := by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  set a := rimPoint g s with ha
  have hline : ∀ t, Canon.StandardCollar.normalMap g (a, t) = (1 - κ * t) • incl a := fun t => by
    show incl a + t • Canon.StandardCollar.gradient g (incl a) = _
    rw [ha, gradient_rimPoint, smul_smul, hκdef, sub_smul, one_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  have hfac : ∀ t, factor g none (Canon.StandardCollar.normalMap g (a, t)) =
      (3 * (g : ℝ) + 2) ^ 2 - ((3 * (g : ℝ) + 2) * (1 - κ * t)) ^ 2 := fun t => by
    rw [hline, ha]
    obtain ⟨hsq, -⟩ := sq_incl_rimPoint g s
    simp [factor]
    linear_combination ((1 - κ * t) ^ 2) * hsq
  obtain ⟨hband, hclimb⟩ := Canon.StandardCollar.sink_spec g
    (Canon.StandardCollar.levelPoint_snd_mem g (a, u))
  have hcol : (Canon.StandardCollar.collar g (a, u) : EuclideanSpace ℝ (Fin 3)) =
      squeeze g (Canon.StandardCollar.normalMap g
        (Canon.StandardCollar.sink g (Canon.StandardCollar.levelPoint g (a, u)))) := rfl
  generalize Canon.StandardCollar.sink g (Canon.StandardCollar.levelPoint g (a, u)) = y
    at hband hclimb hcol
  obtain ⟨x, t⟩ := y
  obtain rfl : x = a := congrArg Prod.fst hclimb
  have hval : rounded g (Canon.StandardCollar.normalMap g (a, t)) =
      Canon.StandardCollar.level g * (1 - u) := congrArg Prod.snd hclimb
  have ht0 : 0 < t := (Canon.StandardCollar.rounded_normalMap_pos_iff g hband).1
    (hval ▸ (Canon.StandardCollar.levelPoint_snd_mem g (a, u)).1)
  set b := √((3 * (g : ℝ) + 2) ^ 2 - 1 / 2) / (3 * (g : ℝ) + 2) with hb
  have hb0 : 0 < b := div_pos (Real.sqrt_pos.2 (by linarith)) hR
  have hb1 : ((3 * (g : ℝ) + 2) * b) ^ 2 = (3 * (g : ℝ) + 2) ^ 2 - 1 / 2 := by
    rw [hb, mul_div_cancel₀ _ hR.ne', Real.sq_sqrt (by linarith)]
  have hbl : b < 1 := by
    rw [hb, div_lt_one hR, Real.sqrt_lt' hR]
    linarith
  -- the band ends before the bend of the rim
  have hlt : κ * t < 1 - b := by
    by_contra! hle
    set t' := (1 - b) / κ with ht'
    have htκ : κ * t' = 1 - b := mul_div_cancel₀ _ hκ.ne'
    have htb : (a, t') ∈ Canon.StandardCollar.band g := by
      refine ⟨mem_univ _, ?_, ?_⟩
      · have : 0 ≤ t' := div_nonneg (by linarith) hκ.le
        linarith [(Canon.StandardCollar.width_spec g).1]
      · have : t' ≤ t := le_of_mul_le_mul_left (by linarith) hκ
        exact this.trans_lt hband.2.2
    have hf' : factor g none (Canon.StandardCollar.normalMap g (a, t')) = 1 / 2 := by
      rw [hfac, htκ, sub_sub_cancel, hb1]
      ring
    have hd : HasDerivAt (fun t => rounded g (Canon.StandardCollar.normalMap g (a, t))) 0 t' := by
      have hfd : HasDerivAt (fun t => (3 * (g : ℝ) + 2) ^ 2 - ((3 * (g : ℝ) + 2) * (1 - κ * t)) ^ 2)
          _ t' := (((((hasDerivAt_id t').const_mul κ).const_sub 1).const_mul
            (3 * (g : ℝ) + 2)).pow 2).const_sub _
      have hbd : HasDerivAt bump 0
          (1 - 2 * ((3 * (g : ℝ) + 2) ^ 2 - ((3 * (g : ℝ) + 2) * (1 - κ * t')) ^ 2)) := by
        rw [← hfac, hf', show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num]
        exact hasDerivAt_bump_zero
      have h := ((hbd.comp t' ((hfd.const_mul 2).const_sub 1)).const_sub edge).congr_deriv
        (show _ = (0 : ℝ) by simp)
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [((contDiff_factor g none).continuous.comp
        ((Canon.StandardCollar.contMDiff_normalMap g).continuous.comp
          (continuous_const.prodMk continuous_id))).continuousAt.eventually_lt
            (continuousAt_const (y := (1 : ℝ))) (x₀ := t') (by
              show factor g none (Canon.StandardCollar.normalMap g (a, t')) < 1
              rw [hf']; norm_num)] with t ht
      show rounded g _ =
        edge - bump (1 - 2 * ((3 * (g : ℝ) + 2) ^ 2 - ((3 * (g : ℝ) + 2) * (1 - κ * t)) ^ 2))
      rw [rounded, profile_eq_of_factor_none_lt
        (q := Canon.StandardCollar.normalMap g (a, t)) ht, ← hfac, hline, ha, rimPoint_coord]
      simp
    have := (Canon.StandardCollar.width_spec g).2.2.2 _ htb
    rw [(Canon.StandardCollar.hasDerivAt_rounded_normalMap g a t').unique hd] at this
    exact lt_irrefl 0 this
  refine ⟨(3 * (g : ℝ) + 2) * (1 - κ * t), mul_pos hR (by linarith),
    mul_lt_of_lt_one_right hR (by linarith [mul_pos hκ ht0]), ?_, ?_, ?_⟩
  · rw [← hb1]
    exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_left (by linarith) hR) (mul_pos hR hb0).le
      two_ne_zero
  · rw [hcol, hline, ha, rimPoint_coord]
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [squeeze, rayPoint] <;> ring
  · rw [← hval, rounded, profile_eq_of_factor_none_lt, hfac, rayLevel, hline, ha, rimPoint_coord]
    · simp
    · rw [hfac]
      have : ((3 * (g : ℝ) + 2) * b) ^ 2 < ((3 * (g : ℝ) + 2) * (1 - κ * t)) ^ 2 :=
        pow_lt_pow_left₀ (mul_lt_mul_of_pos_left (by linarith) hR) (mul_pos hR hb0).le two_ne_zero
      linarith

/-- The radius of the collar over the rim at a depth. -/
def rimRadius (g : ℕ) (w : ℝ) : ℝ :=
  (Canon.StandardCollar.collar g (rimPoint g 0, height w) : EuclideanSpace ℝ (Fin 3)) 1

/-- The radius and its level. -/
theorem rimRadius_spec (g : ℕ) (w : ℝ) :
    0 < rimRadius g w ∧ rimRadius g w < (3 * (g : ℝ) + 2) ∧
      (3 * (g : ℝ) + 2) ^ 2 - 1 / 2 < rimRadius g w ^ 2 ∧
      rayLevel g (rimRadius g w) = Canon.StandardCollar.level g * (1 - height w) := by
  obtain ⟨r, h0, h1, h2, h3, h4⟩ := exists_collar_rimPoint g 0 (height w)
  have e : rimRadius g w = r := by
    rw [rimRadius, h3]
    simp [rayPoint]
  rw [e]
  exact ⟨h0, h1, h2, h4⟩

/-- Over every point of the rim the depth `w` is at the radius of `w`. -/
theorem collar_rimPoint (g : ℕ) (s w : ℝ) :
    (Canon.StandardCollar.collar g (rimPoint g s, height w) : EuclideanSpace ℝ (Fin 3)) =
      rayPoint s (rimRadius g w) := by
  obtain ⟨r, h0, -, h2, h3, h4⟩ := exists_collar_rimPoint g s (height w)
  obtain ⟨h0', -, h2', h4'⟩ := rimRadius_spec g w
  rw [h3, eq_of_rayLevel_eq h0.le h0' h2' (h4.trans h4'.symm)]

/-- The radius falls with the depth. -/
theorem rimRadius_le {a b : ℝ} (h : a ≤ b) : rimRadius g b ≤ rimRadius g a := by
  by_contra! hlt
  obtain ⟨ha, -, ha', hla⟩ := rimRadius_spec g a
  obtain ⟨-, -, hb', hlb⟩ := rimRadius_spec g b
  have := rayLevel_lt_rayLevel hb' (pow_lt_pow_left₀ hlt ha.le two_ne_zero)
  rw [hla, hlb] at this
  have hh : ((height b : openUnitInterval) : ℝ) ≤ height a := height_le_iff.2 h
  linarith [mul_le_mul_of_nonneg_left hh (Canon.StandardCollar.level_spec g).1.le]

/-! ### The collar read on a surface -/

variable {S : BordismB.ClosedOrientedManifold 2}
  (e : S.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Canon.HandlebodyProfile.Surface g)

/-- The standard collar read on a surface through an identification with the standard surface. -/
def rimCollar : S.toOther.reverse.carrier × openUnitInterval → standardHandlebodyUnion [g] :=
  Canon.StandardCollar.collar g ∘ Prod.map e id

/-- The standard collar read on a surface is a collar. -/
theorem isBoundaryCollar_rimCollar
    (he : Canon.IsOrientationPreserving S.toOther.reverse.orientation
      (Canon.StandardCollar.orientation g) e) :
    IsBoundaryCollar (Canon.Skein.thickeningOrientation S.toOther.reverse.orientation)
      (standardHandlebodyOrientation [g]) (rimCollar e) :=
  (Canon.StandardCollar.isBoundaryCollar g).comp_diffeomorph e he

/-- The collar over a point sent to the rim. -/
theorem lineCollar_rimCollar {x : S.carrier} {s : ℝ} (hx : e x = rimPoint g s) (w : ℝ) :
    lineCollar (rimCollar e) (w, x) = rayPoint s (rimRadius g w) := by
  show (Canon.StandardCollar.collar g (e x, height w) : EuclideanSpace ℝ (Fin 3)) = _
  rw [hx, collar_rimPoint]

/-- The upper parts are those of the standard collar. -/
theorem image_rimCollar (A : Set openUnitInterval) :
    rimCollar e '' (univ ×ˢ A) = Canon.StandardCollar.collar g '' (univ ×ˢ A) := by
  rw [rimCollar, image_comp, prodMap_image_prod, image_univ, (EquivLike.surjective e).range_eq,
    image_id]

variable {s r : ℝ}

/-- **The core along a ray.** -/
theorem rayPoint_mem_collarCore_iff (w : ℝ) (hr : 0 ≤ r)
    (hp : profile g (rayPoint s r) = rayLevel g r) :
    rayPoint s r ∈ collarCore (rimCollar e) w ↔ r ≤ rimRadius g w := by
  obtain ⟨hw0, -, hw2, hwl⟩ := rimRadius_spec g w
  constructor
  · rintro ⟨z, hz, hzv⟩
    by_contra! hlt
    refine hz ?_
    rw [image_rimCollar, Canon.StandardCollar.mem_image_collar_upper, hzv,
      rounded_unsqueeze_rayPoint, hp, ← hwl]
    have := pow_lt_pow_left₀ hlt hw0.le two_ne_zero
    exact rayLevel_lt_rayLevel (by linarith) this
  · intro hle
    have hlev : rayLevel g (rimRadius g w) ≤ rayLevel g r := by
      rcases hle.lt_or_eq with hlt | rfl
      · exact (rayLevel_lt_rayLevel hw2 (pow_lt_pow_left₀ hlt hr two_ne_zero)).le
      · exact le_rfl
    have hpos : 0 < rayLevel g (rimRadius g w) := hwl ▸
      mul_pos (Canon.StandardCollar.level_spec g).1 (sub_pos.2 (height w).2.2)
    refine ⟨⟨_, rayPoint_mem_handlebody_iff.2 (hp ▸ hpos.trans_le hlev)⟩, fun hz => ?_, rfl⟩
    rw [image_rimCollar, Canon.StandardCollar.mem_image_collar_upper,
      rounded_unsqueeze_rayPoint, hp, ← hwl] at hz
    exact absurd hz (not_lt.2 hlev)

/-- **The slice along a ray.** -/
theorem lineCollar_eq_rayPoint_iff (hr : 0 ≤ r) (hp : profile g (rayPoint s r) = rayLevel g r)
    (w : ℝ) (x : S.carrier) :
    lineCollar (rimCollar e) (w, x) = rayPoint s r ↔ r = rimRadius g w ∧ e x = rimPoint g s := by
  obtain ⟨hw0, -, hw2, hwl⟩ := rimRadius_spec g w
  refine ⟨fun h => ?_, fun ⟨hr', hx⟩ => hr' ▸ lineCollar_rimCollar e hx w⟩
  have hl := Canon.StandardCollar.rounded_unsqueeze_collar g (e x, height w)
  rw [show ((Canon.StandardCollar.collar g (e x, height w) : standardHandlebodyUnion [g]) :
    EuclideanSpace ℝ (Fin 3)) = rayPoint s r from h, rounded_unsqueeze_rayPoint, hp, ← hwl] at hl
  have hrw := eq_of_rayLevel_eq hr hw0 hw2 hl
  refine ⟨hrw, ?_⟩
  have e' : Canon.StandardCollar.collar g (e x, height w) =
      Canon.StandardCollar.collar g (rimPoint g s, height w) := Subtype.ext
    (h.trans (by rw [collar_rimPoint, hrw]))
  exact congrArg Prod.fst (Canon.StandardCollar.injective_collar g e')

/-- **The open core along a ray.** -/
theorem rayPoint_mem_openCore_iff
    (he : Canon.IsOrientationPreserving S.toOther.reverse.orientation
      (Canon.StandardCollar.orientation g) e) (w : ℝ) (hr : 0 ≤ r)
    (hp : profile g (rayPoint s r) = rayLevel g r) :
    rayPoint s r ∈ openCore (rimCollar e) w ↔ r < rimRadius g w := by
  have hc := isBoundaryCollar_rimCollar e he
  constructor
  · intro h
    refine ((rayPoint_mem_collarCore_iff e w hr hp).1
      (openCore_subset_collarCore w h)).lt_of_ne fun hrw => ?_
    obtain ⟨x, hx⟩ := EquivLike.surjective e (rimPoint g s)
    rw [← (lineCollar_eq_rayPoint_iff e hr hp w x).2 ⟨hrw, hx⟩,
      lineCollar_mem_openCore_iff hc] at h
    exact lt_irrefl w h
  · intro h
    by_contra hn
    obtain ⟨⟨u, x⟩, hq⟩ := exists_lineCollar_eq
      ((rayPoint_mem_collarCore_iff e w hr hp).2 h.le) hn
    have hwu : w ≤ u := (lineCollar_mem_collarCore_iff hc).1
      (hq ▸ (rayPoint_mem_collarCore_iff e w hr hp).2 h.le)
    rw [← hq, lineCollar_mem_openCore_iff hc, not_lt] at hn
    obtain rfl : u = w := le_antisymm hn hwu
    exact h.ne ((lineCollar_eq_rayPoint_iff e hr hp u x).1 hq).1

/-- **Depths** past a compact part of the handlebody and nearer the rim than a given radius. -/
theorem exists_depth
    (he : Canon.IsOrientationPreserving S.toOther.reverse.orientation
      (Canon.StandardCollar.orientation g) e)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hKg : K ⊆ (standardHandlebodyUnion [g] : Set (EuclideanSpace ℝ (Fin 3))))
    {r₀ : ℝ} (hr₀ : r₀ < (3 * (g : ℝ) + 2)) :
    ∃ a : ℝ, ∀ b ≤ a, K ⊆ openCore (rimCollar e) b ∧ r₀ < rimRadius g b := by
  obtain ⟨h0, h1, h2, -⟩ := rimRadius_spec g 0
  set r := max r₀ (rimRadius g 0)
  have hr0 : 0 ≤ r := h0.le.trans (le_max_right _ _)
  have hrR : r < (3 * (g : ℝ) + 2) := max_lt hr₀ h1
  have hr2 : (3 * (g : ℝ) + 2) ^ 2 - 1 / 2 < r ^ 2 :=
    h2.trans_le (pow_le_pow_left₀ h0.le (le_max_right _ _) 2)
  have hp : profile g (rayPoint 0 r) = rayLevel g r := profile_rayPoint (by linarith)
  have hmem : rayPoint 0 r ∈ standardHandlebodyUnion [g] := by
    rw [rayPoint_mem_handlebody_iff, hp, rayLevel, sub_pos, edge]
    have := pow_lt_pow_left₀ hrR hr0 two_ne_zero
    exact strictMonoOn_bump (mem_Ici.2 (by linarith)) (mem_Ici.2 zero_le_one) (by linarith)
  obtain ⟨a, ha⟩ := exists_subset_openCore (isBoundaryCollar_rimCollar e he)
    (hK.insert (rayPoint 0 r)) (insert_subset hmem hKg)
  refine ⟨a, fun b hb => ⟨(subset_insert _ _).trans (ha b hb), ?_⟩⟩
  exact (le_max_left _ _).trans_lt
    ((rayPoint_mem_openCore_iff e he b hr0 hp).1 (ha b hb (mem_insert _ _)))

/-! ### Banded points along the rim -/

/-- An arc of the rim with moving slope is smooth with non-zero velocity. -/
theorem contMDiff_rimPoint_comp {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t => rimPoint g (σ t) := by
  refine Canon.RegularFunction.contMDiff_of_incl
    (contMDiff_iff_contDiff.2 (contDiff_piLp' 2 fun k => ?_))
  have ha : ContDiff ℝ ∞ fun t => Real.pi / 2 - Real.arctan (σ t) :=
    contDiff_const.sub (Real.contDiff_arctan.comp hσ)
  fin_cases k
  · exact contDiff_const.mul (Real.contDiff_cos.comp ha)
  · exact contDiff_const.mul (Real.contDiff_sin.comp ha)
  · exact contDiff_const

/-- An arc of the rim with slope of non-zero derivative has non-zero velocity. -/
theorem mfderivWithin_rimPoint_comp_ne_zero {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (h0 : deriv σ t ≠ 0) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (fun t => rimPoint g (σ t)) (Icc (-1) 1) t ≠ 0 := by
  intro h
  have hI : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
    (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt
  have hsm := contMDiff_rimPoint_comp (g := g) hσ
  have hcomp := mfderiv_comp_mfderivWithin t
    (g := (incl : Canon.HandlebodyProfile.Surface g → EuclideanSpace ℝ (Fin 3)))
    (Canon.RegularFunction.contMDiff_incl.mdifferentiableAt (n := ∞) (by simp))
    ((hsm.mdifferentiableAt (by simp)).mdifferentiableWithinAt) hI
  rw [h, ContinuousLinearMap.comp_zero, mfderivWithin_eq_fderivWithin] at hcomp
  have hd : HasDerivAt (fun u => (3 * (g : ℝ) + 2) * Real.sin (Real.arctan (σ u)))
      ((3 * (g : ℝ) + 2) * (Real.cos (Real.arctan (σ t)) * ((1 / (1 + σ t ^ 2)) * deriv σ t))) t :=
    ((hσ.differentiable (by simp) t).hasDerivAt.arctan.sin).const_mul _
  have hP : HasFDerivWithinAt (incl ∘ fun u => rimPoint g (σ u))
      (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (Icc (-1) 1) t := by
    have := (((Canon.RegularFunction.contMDiff_incl.comp hsm).contDiff.differentiable (by simp) t)
      |>.differentiableWithinAt).hasFDerivWithinAt (s := Icc (-1 : ℝ) 1)
    rwa [hcomp] at this
  have h1 := ((EuclideanSpace.proj (0 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasFDerivWithinAt t hP).hasDerivWithinAt
  have he : ∀ u, (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (incl (rimPoint g (σ u))) = (3 * (g : ℝ) + 2) * Real.sin (Real.arctan (σ u)) := fun u => by
    simp [rimPoint, incl, Real.cos_pi_div_two_sub]
  have := (uniqueDiffOn_Icc (by norm_num) t ht).eq_deriv _ h1
    (hd.hasDerivWithinAt.congr (fun u _ => he u) (he t))
  simp only [ContinuousLinearMap.comp_zero, zero_apply] at this
  have hc : 0 < Real.cos (Real.arctan (σ t)) := Real.cos_arctan_pos _
  have hR : (3 * (g : ℝ) + 2) ≠ 0 := by positivity
  have h1' : 1 / (1 + σ t ^ 2) ≠ 0 := by positivity
  exact mul_ne_zero hR (mul_ne_zero hc.ne' (mul_ne_zero h1' h0)) this.symm

/-- **Banded points in position.**  A surface identified with the standard one is identified with
it so that the intervals of banded points run along the rim with given slopes. -/
theorem exists_diffeomorph_rimSlopes {S : ExtendedSurface} (P : WRT.BandedPoints S)
    (e₀ : S.surface.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Canon.HandlebodyProfile.Surface g)
    (he₀ : Canon.IsOrientationPreserving S.surface.toOther.reverse.orientation
      (Canon.StandardCollar.orientation g) e₀)
    {σ : Fin P.count → ℝ → ℝ} (hσ : ∀ i, ContDiff ℝ ∞ (σ i))
    (hd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, deriv (σ i) t ≠ 0)
    (hi : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1, σ i t = σ j u → i = j ∧ t = u) :
    ∃ e : S.surface.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Canon.HandlebodyProfile.Surface g,
      Canon.IsOrientationPreserving S.surface.toOther.reverse.orientation
        (Canon.StandardCollar.orientation g) e ∧
      ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, e (P.interval i t) = rimPoint g (σ i t) := by
  obtain ⟨E, hE, hEi, hEd, hEγ⟩ := exists_strips (γ := fun i => e₀ ∘ P.interval i)
    (fun i => e₀.contMDiff.comp_contMDiffOn (P.contMDiffOn_interval i))
    (fun i t ht h => P.mfderivWithin_interval_ne_zero i t ht <| by
      have := mfderiv_comp_mfderivWithin t (g := e₀) (e₀.mdifferentiable (by simp) _)
        ((P.contMDiffOn_interval i t ht).mdifferentiableWithinAt (by simp))
        (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt
      ext
      exact (e₀.mfderivToContinuousLinearEquiv (by simp) (P.interval i t)).injective
        ((DFunLike.congr_fun (this.symm.trans h) 1).trans (map_zero _).symm))
    (fun i j t ht u hu h => P.interval_injective i j t ht u hu (e₀.injective h))
  obtain ⟨F, hF, hFi, hFd, hFγ⟩ := exists_strips (γ := fun i t => rimPoint g (σ i t))
    (fun i => (contMDiff_rimPoint_comp (hσ i)).contMDiffOn)
    (fun i t ht => mfderivWithin_rimPoint_comp_ne_zero (hσ i) ht (hd i t ht))
    (fun i j t ht u hu h => hi i j t ht u hu (rimPoint_injective g h))
  have : ConnectedSpace (Canon.HandlebodyProfile.Surface g) :=
    inferInstanceAs (ConnectedSpace (Canon.RegularFunction.ZeroSet _))
  obtain ⟨φ, hφ, hφe⟩ :=
    Canon.exists_diffeomorph_strips (Canon.StandardCollar.orientation g) hE hEi hEd hF hFi hFd
  exact ⟨e₀.trans φ, hφ.comp he₀ (φ.mdifferentiable (by simp)) (e₀.mdifferentiable (by simp)),
    fun i t ht => by
      show φ (e₀ (P.interval i t)) = _
      rw [show e₀ (P.interval i t) = E i (Canon.axisPoint t) from (hEγ i t ht).symm, hφe i t ht,
        hFγ i t ht]⟩

end GilmerMasbaum

end
