/-
Maps that fail to be collars, and two small world sheets over the rationals.
-/
import Canon.Lemmas.DefectTQFT.FRS.FlatCut
import Canon.Lemmas.DefectTQFT.FRS.RoundCap
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Maps that fail to be collars

Maps of the sphere and the disc that collapse a middle band, and one that is the radial projection
on the sphere, to first order, but is not smooth off it.

## Main definitions

* `DefectTQFT.RoundSheets.bandMap ε`, `DefectTQFT.FlatDisc.bandPt ε`: the collapsing maps.
* `DefectTQFT.RoundSheets.kinkMap`: the map that is not smooth.
* `DefectTQFT.RoundSheets.plainSphere`, `DefectTQFT.FlatDisc.plainDiscPair`: world sheets whose
  fields are zero.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory MonObj Set Filter DefectTQFT.FRS DefectTQFT.RoundSphere

noncomputable section

namespace DefectTQFT.RoundSheets

/-- The radial projection above and below the band `|z| ≤ ε`, the band being sent to one point. -/
def bandMap (ε : ℝ) (p : ℝ × ℝ × ℝ) : Sheet :=
  if ε < |p.2.2| then spaceMap p else spaceMap (1, 0, 0)

theorem bandMap_eventuallyEq {ε : ℝ} {p : ℝ × ℝ × ℝ} (hp : ε < |p.2.2|) :
    bandMap ε =ᶠ[𝓝 p] spaceMap := by
  filter_upwards [(isOpen_lt continuous_const (continuous_snd.comp continuous_snd).abs).mem_nhds
    (show p ∈ {q : ℝ × ℝ × ℝ | ε < |q.2.2|} from hp)] with q hq
  exact if_pos hq

theorem bandMap_of_le {ε : ℝ} {p : ℝ × ℝ × ℝ} (hp : |p.2.2| ≤ ε) :
    bandMap ε p = spaceMap (1, 0, 0) :=
  if_neg (not_lt.2 hp)

/-- `u²` for `u ≥ 0` and `0` before: once but not twice differentiable at `0`. -/
def bend (u : ℝ) : ℝ :=
  if u < 0 then 0 else u ^ 2

theorem hasDerivAt_bend (u : ℝ) : HasDerivAt bend (2 * max u 0) u := by
  rcases lt_trichotomy u 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun y hy => if_pos hy)
  · have h1 : HasDerivWithinAt bend 0 (Iic 0) (0 : ℝ) :=
      (hasDerivWithinAt_const (0 : ℝ) _ (0 : ℝ)).congr (fun y hy => by
        rcases (show y ≤ 0 from hy).lt_or_eq with h | rfl
        · exact if_pos h
        · simp [bend]) (by simp [bend])
    have h2 : HasDerivWithinAt bend 0 (Ici 0) (0 : ℝ) :=
      (((hasDerivAt_id (0 : ℝ)).fun_pow 2).congr_deriv (by simp)).hasDerivWithinAt.congr
        (fun y hy => if_neg (not_lt.2 hy)) (by simp [bend])
    have h3 := h1.union h2
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h3
    simpa using h3
  · rw [max_eq_left h.le]
    refine (((hasDerivAt_id u).fun_pow 2).congr_deriv (by simp)).congr_of_eventuallyEq ?_
    exact (lt_mem_nhds h).mono fun y hy => if_neg (not_lt.2 hy.le)

theorem not_contDiffAt_bend : ¬ ContDiffAt ℝ 2 bend 0 := fun h => by
  have h1 : ContDiffAt ℝ 1 (deriv bend) 0 := h.derivWithin (m := 1) (by norm_num)
  have he : deriv bend = fun u => 2 * max u 0 := funext fun u => (hasDerivAt_bend u).deriv
  rw [he] at h1
  have h2 : DifferentiableAt ℝ (fun u : ℝ => 2 * max u 0 - u) 0 :=
    (h1.differentiableAt (by norm_num)).sub differentiableAt_id
  have e : (fun u : ℝ => 2 * max u 0 - u) = abs := funext fun u => by
    rcases le_total 0 u with hu | hu
    · rw [max_eq_left hu, abs_of_nonneg hu]
      ring
    · rw [max_eq_right hu, abs_of_nonpos hu]
      ring
  exact not_differentiableAt_abs_zero (e ▸ h2)

/-- The radial projection composed with a map that fixes the unit sphere to first order and is
not twice differentiable there. -/
def kinkMap (p : ℝ × ℝ × ℝ) : Sheet :=
  spaceMap (p + bend (sqLength p - 1) • (0, 0, 1))

theorem kinkMap_eq {p : ℝ × ℝ × ℝ} (hp : sqLength p = 1) : kinkMap p = spaceMap p := by
  simp [kinkMap, hp, bend]

theorem mfderiv_kinkMap {p : ℝ × ℝ × ℝ} (hp : sqLength p = 1) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) kinkMap p :
        (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) spaceMap p := by
  have hs : DifferentiableAt ℝ (fun r : ℝ × ℝ × ℝ => sqLength r - 1) p := by
    unfold sqLength
    fun_prop
  have hb : HasFDerivAt (fun r : ℝ × ℝ × ℝ => bend (sqLength r - 1))
      (0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) p := by
    have := (hasDerivAt_bend (sqLength p - 1)).comp_hasFDerivAt p hs.hasFDerivAt
    rw [show 2 * max (sqLength p - 1) 0 = 0 by simp [hp], zero_smul] at this
    exact this
  have hK : HasFDerivAt (fun r : ℝ × ℝ × ℝ => r + bend (sqLength r - 1) • ((0, 0, 1) : ℝ × ℝ × ℝ))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p := by
    simpa using (hasFDerivAt_id p).fun_add (hb.smul_const ((0, 0, 1) : ℝ × ℝ × ℝ))
  have he : p + bend (sqLength p - 1) • ((0, 0, 1) : ℝ × ℝ × ℝ) = p := by simp [hp, bend]
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) spaceMap
      (p + bend (sqLength p - 1) • ((0, 0, 1) : ℝ × ℝ × ℝ)) := by
    rw [he]
    exact (contMDiffAt_spaceMap (hp ▸ one_pos)).mdifferentiableAt (by simp)
  have h := HasMFDerivAt.comp p
    (f := fun r : ℝ × ℝ × ℝ => r + bend (sqLength r - 1) • ((0, 0, 1) : ℝ × ℝ × ℝ))
    hd.hasMFDerivAt hK.hasMFDerivAt
  rw [show kinkMap = spaceMap ∘ fun r : ℝ × ℝ × ℝ => r + bend (sqLength r - 1) • ((0, 0, 1) :
    ℝ × ℝ × ℝ) from rfl, h.mfderiv, he]
  exact ContinuousLinearMap.comp_id _

/-- The kinked projection is not smooth at a point of the equator. -/
theorem not_contMDiffAt_kinkMap :
    ¬ ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ kinkMap (1, 0, 0) := fun h => by
  have hc : ContDiffAt ℝ 2 (fun t : ℝ => ((Real.sqrt (1 + t), 0, 0) : ℝ × ℝ × ℝ)) 0 :=
    ((contDiffAt_const.add contDiffAt_id).sqrt (by simp)).prodMk
      (contDiffAt_const (c := ((0, 0) : ℝ × ℝ)))
  have h1 : ContDiffAt ℝ ∞ (coord ∘ kinkMap) (1, 0, 0) :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiff_coord _).comp _ h)
  have h2 : ContDiffAt ℝ 2 (fun t : ℝ => coord (kinkMap (Real.sqrt (1 + t), 0, 0))) 0 :=
    ContDiffAt.comp (g := coord ∘ kinkMap) (0 : ℝ)
      (by simpa using h1.of_le (m := 2) (by norm_cast)) hc
  have h4 : ∀ᶠ t in 𝓝 (0 : ℝ), bend t = Real.sqrt (1 + t) *
      (coord (kinkMap (Real.sqrt (1 + t), 0, 0))).2.2 /
        (coord (kinkMap (Real.sqrt (1 + t), 0, 0))).1 := by
    filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have hs : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.2 (by linarith)
    have hu : sqLength (Real.sqrt (1 + t), 0, 0) - 1 = t := by
      simp [sqLength, Real.sq_sqrt (show (0 : ℝ) ≤ 1 + t by linarith)]
    have hq : 0 < sqLength ((Real.sqrt (1 + t), 0, bend t) : ℝ × ℝ × ℝ) := by
      simp [sqLength]
      nlinarith
    have e : kinkMap (Real.sqrt (1 + t), 0, 0) = spaceMap (Real.sqrt (1 + t), 0, bend t) := by
      simp [kinkMap, hu]
    have hc' : coord (spaceMap (Real.sqrt (1 + t), 0, bend t)) =
        (Real.sqrt (sqLength (Real.sqrt (1 + t), 0, bend t)))⁻¹ •
          ((Real.sqrt (1 + t), 0, bend t) : ℝ × ℝ × ℝ) := toE3_injective <| by
      rw [coord, spaceMap, toSheet.symm_apply_apply, toE3_spacePoint, val_ofSpace hq, map_smul]
    rw [e, hc']
    have := (Real.sqrt_pos.2 hq).ne'
    simp
    field_simp
  have h3 : (coord (kinkMap (Real.sqrt (1 + 0), 0, 0))).1 ≠ 0 := by
    rw [show ((Real.sqrt (1 + 0), 0, 0) : ℝ × ℝ × ℝ) = (1, 0, 0) by simp,
      kinkMap_eq (by simp [sqLength]), coord_spaceMap (by simp [sqLength])]
    norm_num
  refine not_contDiffAt_bend (ContDiffAt.congr_of_eventuallyEq ?_ h4)
  exact (((contDiffAt_const.add contDiffAt_id).sqrt (by simp)).mul h2.snd.snd).div h2.fst h3

/-- The two-point sphere with zero fields over the rationals. -/
def plainSphere : WorldSheet ℚ (𝟙_ (FGModuleCat ℚ)) :=
  spherePair (l := fun _ => 𝟙_ _) (r := fun _ => 𝟙_ _) 0 fun _ => zero_mem _

end DefectTQFT.RoundSheets

namespace DefectTQFT.FlatDisc

/-- The inverse of the coordinates above and below the band `|y| ≤ ε`, the band being sent to
the centre. -/
def bandPt (ε : ℝ) (p : ℝ × ℝ) : Carrier :=
  if ε < |p.2| then flatPt p else flatPt (0, 0)

theorem bandPt_eq {ε : ℝ} {p : ℝ × ℝ} (hp : ε < |p.2|) : bandPt ε p = flatPt p :=
  if_pos hp

theorem bandPt_of_le {ε : ℝ} {p : ℝ × ℝ} (hp : |p.2| ≤ ε) : bandPt ε p = flatPt (0, 0) :=
  if_neg (not_lt.2 hp)

/-- The one-dimensional module of the trivial algebra. -/
def lineModule : Mod (FGModuleCat ℚ) (𝟙_ (FGModuleCat ℚ)) where
  X := FGModuleCat.of ℚ ℚ
  mod := inferInstance

/-- The disc with two zero boundary fields over the rationals. -/
def plainDiscPair : WorldSheet ℚ (𝟙_ (FGModuleCat ℚ)) :=
  discPair (c := fun _ => 𝟙_ _) (fun _ => lineModule) (fun _ => 0) fun _ => zero_mem _

end DefectTQFT.FlatDisc

end
