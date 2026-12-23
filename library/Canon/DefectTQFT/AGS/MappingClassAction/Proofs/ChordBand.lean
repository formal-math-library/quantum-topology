import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ChordSections
import Canon.Surface.Wajnryb.Proofs.Relations.GapTwist
import Canon.Surface.Wajnryb.Proofs.Relations.BandSigns

/-!
# The band about the curve over a chord

The upright plane between two holes cuts the standard surface in a curve with the holes before it
on one side. The sections next to it fill a positive band. The twist along the band fixes the
crossings before the plane and conjugates those behind it by the loop along the curve, taken from
the two sides of the axis.

## Main definitions

* `Canon.StandardSurface.chordBand`: the band.
* `Canon.StandardSurface.chordLoop`: the two loops along the curve.

## Main results

* `Canon.StandardSurface.isAnnularBand_chordBand`,
  `Canon.StandardSurface.isOrientationPreserving_chordBand`
* `Canon.StandardSurface.loopRepresents_chordBand`
* `Canon.StandardSurface.map_crossing_chordBand`
-/

noncomputable section

namespace Canon.StandardSurface

open Set Filter
open scoped Topology unitInterval _root_.Manifold ContDiff
open Path.Homotopic.Quotient (mk)
open Surface.DehnLickorish (arc tiedHom tiedHom_apply tied mk_arc_trans)
open HandlebodyProfile RegularFunction
open Skein.Torus (planeManifoldOrientation)

variable {g i : ℕ}

/-- The abscissa of the band at a height. -/
def chordBandAbscissa (i : ℕ) (t : ℝ) : ℝ := chordAbscissa i + squeezeLine (1 / 5) t

theorem abs_chordBandAbscissa (i : ℕ) (t : ℝ) :
    |chordBandAbscissa i t - chordAbscissa i| < 1 / 5 := by
  simpa [chordBandAbscissa] using abs_squeezeLine_lt (show (0 : ℝ) < 1 / 5 by norm_num) t

/-- The point of space of the band. -/
def chordBandPoint (g i : ℕ) (q : ℝ × ℝ) : Space :=
  chordSectionPoint g (chordBandAbscissa i q.2)
    ⟨Real.cos (2 * Real.pi * q.1), Real.sin (2 * Real.pi * q.1)⟩

/-- The band about the curve over the chord behind the hole `i`. -/
def chordBand (g i : ℕ) (q : ℝ × ℝ) : Surface g :=
  ofPoint (base g) (chordBandPoint g i q)

theorem incl_chordBand (hi : i < g) (q : ℝ × ℝ) :
    incl (chordBand g i q) = chordBandPoint g i q := by
  refine incl_ofPoint _ ?_
  obtain ⟨κ, hκ⟩ := exists_chordSection hi (abs_chordBandAbscissa i q.2).le
  have h := hκ q.1
  rw [unitCircle_apply] at h
  show HandlebodyProfile.rounded g (chordBandPoint g i q) = 0
  have h' := toFun_incl (κ q.1)
  rw [h] at h'
  exact h'

/-- The coordinates of the band. -/
theorem chordBand_coord (hi : i < g) (q : ℝ × ℝ) :
    incl (chordBand g i q) 0 = chordBandAbscissa i q.2 ∧
      incl (chordBand g i q) 1 =
        rim g (chordBandAbscissa i q.2) * Real.cos (2 * Real.pi * q.1) ∧
      incl (chordBand g i q) 2 = Real.sin (2 * Real.pi * q.1) *
        chordSectionStretch g (chordBandAbscissa i q.2) (Real.cos (2 * Real.pi * q.1)) := by
  rw [incl_chordBand hi]
  simp [chordBandPoint, chordSectionPoint]

theorem contDiff_chordBandPoint (hi : i < g) : ContDiff ℝ ∞ (chordBandPoint g i) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.cos (2 * Real.pi * q.1) := by fun_prop
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.sin (2 * Real.pi * q.1) := by fun_prop
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (⟨Real.cos (2 * Real.pi * q.1), Real.sin (2 * Real.pi * q.1)⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (hc.prodMk hs)
  have hX : ContDiff ℝ ∞ fun q : ℝ × ℝ => chordBandAbscissa i q.2 :=
    contDiff_const.add ((contDiff_squeezeLine _).comp contDiff_snd)
  exact ContDiffAt.comp q (g := fun p : ℝ × ℂ => chordSectionPoint g p.1 p.2)
    (f := fun q : ℝ × ℝ => (chordBandAbscissa i q.2,
      (⟨Real.cos (2 * Real.pi * q.1), Real.sin (2 * Real.pi * q.1)⟩ : ℂ)))
    (contDiffAt_chordSectionPoint hi (abs_chordBandAbscissa i q.2).le _)
    (hX.prodMk hu).contDiffAt

theorem contMDiff_chordBand (hi : i < g) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (chordBand g i) :=
  contMDiff_of_incl (by
    rw [show incl ∘ chordBand g i = chordBandPoint g i from funext (incl_chordBand hi)]
    exact (contDiff_chordBandPoint hi).contMDiff)

theorem injective_fderiv_chordBandPoint (hi : i < g) (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (chordBandPoint g i) q) := by
  set L := fderiv ℝ (chordBandPoint g i) q
  have hd := ((contDiff_chordBandPoint hi).differentiable (by simp) q).hasFDerivAt
  have hp : ∀ l : Fin 3, HasFDerivAt (fun z => chordBandPoint g i z l)
      ((EuclideanSpace.proj l : Space →L[ℝ] ℝ).comp L) q := fun l =>
    (EuclideanSpace.proj l : Space →L[ℝ] ℝ).hasFDerivAt.comp q hd
  refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
  have hl : ∀ l : Fin 3, (EuclideanSpace.proj l : Space →L[ℝ] ℝ).comp L v = 0 := fun l => by
    simp [hv]
  have hK : (0 : ℝ) < 1 / 5 * (2 / Real.pi) * (1 / (1 + q.2 ^ 2)) := by
    have := Real.pi_pos
    positivity
  have hs : HasDerivAt (squeezeLine (1 / 5)) (1 / 5 * (2 / Real.pi) * (1 / (1 + q.2 ^ 2))) q.2 :=
    (Real.hasDerivAt_arctan q.2).const_mul _
  have e0 := (hp 0).congr_of_eventuallyEq (f₁ := fun z : ℝ × ℝ => chordBandAbscissa i z.2)
    (.of_forall fun z => by simp [chordBandPoint, chordSectionPoint])
  have e0' : HasFDerivAt (fun z : ℝ × ℝ => chordBandAbscissa i z.2)
      ((1 / 5 * (2 / Real.pi) * (1 / (1 + q.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (HasDerivAt.comp_hasFDerivAt (f := Prod.snd) q hs hasFDerivAt_snd).const_add
      (chordAbscissa i)
  have h0 := DFunLike.congr_fun (e0.unique e0') v
  rw [hl 0] at h0
  have hv2 : v.2 = 0 := (mul_eq_zero.1 (show
    1 / 5 * (2 / Real.pi) * (1 / (1 + q.2 ^ 2)) * v.2 = 0 from h0.symm)).resolve_left hK.ne'
  have hpath : HasDerivAt (fun s : ℝ => ((s, q.2) : ℝ × ℝ)) (1, 0) q.1 :=
    (hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hv' : v = v.1 • (1, 0) := Prod.ext (by simp) (by simp [hv2])
  have hz : ∀ l : Fin 3, v.1 = 0 ∨ HasDerivAt (fun s => chordBandPoint g i (s, q.2) l) 0 q.1 := by
    intro l
    rcases eq_or_ne v.1 0 with h | h
    · exact .inl h
    refine .inr ?_
    have := hl l
    rw [hv', map_smul, smul_eq_zero] at this
    exact ((hp l).comp_hasDerivAt (f := fun s : ℝ => ((s, q.2) : ℝ × ℝ)) q.1 hpath).congr_deriv
      (this.resolve_left h)
  by_contra hne
  have h1 : v.1 ≠ 0 := fun h => hne (Prod.ext h hv2)
  have hturn : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) q.1 := by
    simpa using (hasDerivAt_id q.1).const_mul (2 * Real.pi)
  set x := chordBandAbscissa i q.2
  have hR : 0 < rim g x := (rim_chordStrip hi (abs_chordBandAbscissa i q.2).le).1
  have e1 := (((hz 1).resolve_left h1).congr_of_eventuallyEq
    (f₁ := fun s => rim g x * Real.cos (2 * Real.pi * s))
    (.of_forall fun s => by simp [chordBandPoint, chordSectionPoint, x])).unique
      (hturn.cos.const_mul (rim g x))
  have hsin : Real.sin (2 * Real.pi * q.1) = 0 := by simpa [hR.ne', Real.pi_ne_zero] using e1
  have hS : DifferentiableAt ℝ
      (fun s => chordSectionStretch g x (Real.cos (2 * Real.pi * s))) q.1 :=
    DifferentiableAt.comp (g := chordSectionStretch g x)
      (f := fun s : ℝ => Real.cos (2 * Real.pi * s)) q.1
      (((chordSectionOval hi (abs_chordBandAbscissa i q.2).le).contDiffAt_stretch _
        (Real.cos_mem_Icc _)).differentiableAt (by simp)) hturn.cos.differentiableAt
  have e2 := (((hz 2).resolve_left h1).congr_of_eventuallyEq
    (f₁ := fun s => Real.sin (2 * Real.pi * s) *
      chordSectionStretch g x (Real.cos (2 * Real.pi * s)))
    (.of_forall fun s => by simp [chordBandPoint, chordSectionPoint, x])).unique
      (hturn.sin.mul hS.hasDerivAt)
  have hcos : Real.cos (2 * Real.pi * q.1) ≠ 0 := fun h => by
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * q.1)
    norm_num [h, hsin] at this
  simp [hsin, hcos, Real.pi_ne_zero] at e2
  exact (chordSectionStretch_pos hi (abs_chordBandAbscissa i q.2).le _).ne' e2

/-- It is a band. -/
theorem isAnnularBand_chordBand (hi : i < g) : IsAnnularBand (𝓡 2) (chordBand g i) := by
  have hsm := contMDiff_chordBand hi
  refine ⟨hsm, fun x t => ?_, fun p q h => ?_, fun u => ?_⟩
  · refine isEmbedding_incl.injective ?_
    rw [incl_chordBand hi, incl_chordBand hi]
    simp [chordBandPoint, chordSectionPoint, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · obtain ⟨a0, a1, a2⟩ := chordBand_coord hi p
    obtain ⟨b0, b1, b2⟩ := chordBand_coord hi q
    rw [h] at a0 a1 a2
    have ht : p.2 = q.2 := by
      refine (strictMono_squeezeLine (show (0 : ℝ) < 1 / 5 by norm_num)).injective ?_
      simpa [chordBandAbscissa] using a0.symm.trans b0
    rw [ht] at a1 a2
    have hc : Real.cos (2 * Real.pi * p.1) = Real.cos (2 * Real.pi * q.1) :=
      mul_left_cancel₀ (rim_chordStrip hi (abs_chordBandAbscissa i q.2).le).1.ne'
        (a1.symm.trans b1)
    have hs : Real.sin (2 * Real.pi * p.1) = Real.sin (2 * Real.pi * q.1) := by
      rw [hc] at a2
      exact mul_right_cancel₀
        (chordSectionStretch_pos hi (abs_chordBandAbscissa i q.2).le _).ne' (a2.symm.trans b2)
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hc hs)
    exact ⟨ht, -m, mul_left_cancel₀ Real.two_pi_pos.ne' (by push_cast; linear_combination -hm)⟩
  · have h := mfderiv_comp u (contMDiff_incl.mdifferentiable (by simp) _)
      (hsm.mdifferentiable (by simp) u)
    rw [show incl ∘ chordBand g i = chordBandPoint g i from funext (incl_chordBand hi),
      mfderiv_eq_fderiv] at h
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (chordBand g i) u) := fun v w hvw =>
      injective_fderiv_chordBandPoint hi u ((congrArg (fun L => L v) h).trans
        ((congrArg (mfderiv (𝓡 2) (𝓡 3) incl (chordBand g i u)) hvw).trans
          (congrArg (fun L => L w) h).symm))
    let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (chordBand g i) u
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).1 hinj⟩

/-- The band is positive. -/
theorem isOrientationPreserving_chordBand (hi : i < g) :
    IsOrientationPreserving planeManifoldOrientation (StandardCollar.orientation g)
      (chordBand g i) := by
  have he := isAnnularBand_chordBand hi
  have hi' : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
  have hq : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  obtain ⟨h0, h1, h2⟩ := chordBand_coord hi (1 / 4, 0)
  simp only [hq, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, one_mul] at h0 h1 h2
  have hx : chordBandAbscissa i 0 = chordAbscissa i := by
    simp [chordBandAbscissa, squeezeLine_zero]
  rw [hx] at h0 h2
  refine isOrientationPreserving_of_plane he (q := (1 / 4, 0))
    (h2 ▸ chordSectionStretch_pos hi (by simp) _) ?_ ?_
  · have hF : ∀ j, 1 / 2 < factor g j (incl (chordBand g i (1 / 4, 0))) := fun j => by
      obtain ⟨p, hp⟩ : ∃ p, incl (chordBand g i (1 / 4, 0)) = p := ⟨_, rfl⟩
      rw [hp] at h0 h1 ⊢
      rcases j with _ | l
      · simp [factor, h0, h1, chordAbscissa]
        nlinarith [i.cast_nonneg (α := ℝ)]
      · simp [factor, h0, h1, chordAbscissa]
        rcases Nat.lt_or_ge i l with h | h
        · have : (i : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast h
          nlinarith
        · have : ((l : ℕ) : ℝ) ≤ i := by exact_mod_cast h
          nlinarith
    filter_upwards [eventually_all.2 fun j => ((contDiff_factor g j).continuous.continuousAt)
      |>.eventually (eventually_gt_nhds (hF j))] with a ha
    exact profile_eq_edge fun j => (ha j).le
  set L := fderiv ℝ (plane ∘ chordBand g i) (1 / 4, 0) with hL
  have hd : DifferentiableAt ℝ (plane ∘ chordBand g i) (1 / 4, 0) :=
    (contMDiff_plane.comp he.contMDiff).contDiff.differentiable (by simp) _
  have hu : HasDerivAt (fun u : ℝ => (plane ∘ chordBand g i) (u, 0)) (L (1, 0)) (1 / 4) :=
    hd.hasFDerivAt.comp_hasDerivAt (1 / 4 : ℝ)
      ((hasDerivAt_id' (1 / 4 : ℝ)).prodMk (hasDerivAt_const (1 / 4 : ℝ) (0 : ℝ)))
  have ht : HasDerivAt (fun t : ℝ => (plane ∘ chordBand g i) (1 / 4, t)) (L (0, 1)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (1 / 4 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ)))
  have hcos : HasDerivAt (fun u : ℝ => rim g (chordAbscissa i) * Real.cos (2 * Real.pi * u))
      (rim g (chordAbscissa i) * (-Real.sin (2 * Real.pi * (1 / 4)) * (2 * Real.pi))) (1 / 4) :=
    ((hasDerivAt_id' (1 / 4 : ℝ)).const_mul (2 * Real.pi)).cos.const_mul _ |>.congr_deriv (by simp)
  have p : (L (1, 0)).2 = -(2 * Real.pi * rim g (chordAbscissa i)) := by
    refine ((hasFDerivAt_snd.comp_hasDerivAt (1 / 4 : ℝ) hu).unique
      (hcos.congr_of_eventuallyEq (.of_forall fun u => ?_))).trans ?_
    · show incl (chordBand g i (u, 0)) 1 = _
      rw [(chordBand_coord hi (u, 0)).2.1, hx]
    · rw [hq, Real.sin_pi_div_two]; ring
  have p' : (L (1, 0)).1 = 0 :=
    (hasFDerivAt_fst.comp_hasDerivAt (1 / 4 : ℝ) hu).unique
      ((hasDerivAt_const (1 / 4 : ℝ) (chordAbscissa i)).congr_of_eventuallyEq
        (.of_forall fun u => by
          show incl (chordBand g i (u, 0)) 0 = _
          rw [(chordBand_coord hi (u, 0)).1, hx]))
  have r : (L (0, 1)).1 = 1 / 5 * (2 / Real.pi) := by
    refine (hasFDerivAt_fst.comp_hasDerivAt (0 : ℝ) ht).unique
      ((((Real.hasDerivAt_arctan 0).const_mul (1 / 5 * (2 / Real.pi))).const_add
        (chordAbscissa i)).congr_deriv (by simp) |>.congr_of_eventuallyEq
          (.of_forall fun t => (chordBand_coord hi (1 / 4, t)).1))
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, p, p', r]
  exact mul_pos (by have := Real.pi_pos; positivity)
    (mul_pos Real.two_pi_pos (rim_chord hi).1)

/-- The twist fixes the points away from the plane. -/
theorem twist_chordBand_eq (hi : i < g) (n : ℤ) {p : Surface g}
    (hp : 1 / 10 ≤ |incl p 0 - chordAbscissa i|) : Band.twist (chordBand g i) n p = p := by
  by_cases h : p ∈ range (chordBand g i)
  · obtain ⟨q, rfl⟩ := h
    refine Band.twist_apply_of_notMem_Icc (isAnnularBand_chordBand hi) n fun hq => ?_
    rw [(chordBand_coord hi q).1] at hp
    simp only [chordBandAbscissa, add_sub_cancel_left] at hp
    have h5 : (0 : ℝ) < 1 / 5 := by norm_num
    have h1 : squeezeLine (1 / 5) 1 = 1 / 10 := by
      rw [squeezeLine, Real.arctan_one]
      field_simp [Real.pi_ne_zero]
      norm_num
    have hlt := strictMono_squeezeLine h5 (show q.2 < 1 by linarith [hq.2])
    have hgt := strictMono_squeezeLine h5 (show (-1 : ℝ) < q.2 by linarith [hq.1])
    rw [squeezeLine_neg] at hgt
    rw [h1] at hlt hgt
    exact absurd hp (not_le.2 (abs_lt.2 ⟨hgt, hlt⟩))
  · exact Band.twist_of_notMem h n

/-- A band point between the quarters. -/
theorem chordBand_mem_quarter (hi : i < g) {u : ℝ} (t : ℝ) {s τ : Bool}
    (hc : 0 ≤ sign s * Real.cos (2 * Real.pi * u))
    (hs : 0 ≤ sign τ * Real.sin (2 * Real.pi * u)) : chordBand g i (u, t) ∈ quarter g (s, τ) := by
  obtain ⟨-, h1, h2⟩ := chordBand_coord hi (u, t)
  refine ⟨?_, ?_⟩
  · rw [h1, mul_left_comm]
    exact mul_nonneg (rim_chordStrip hi (abs_chordBandAbscissa i t).le).1.le hc
  · rw [h2, ← mul_assoc]
    exact mul_nonneg hs (chordSectionStretch_pos hi (abs_chordBandAbscissa i t).le _).le

/-- Where the band meets the rim. -/
theorem chordBand_rim (hi : i < g) (s : Bool) (t : ℝ) :
    chordBand g i (if s then 0 else 1 / 2, t) = rimPoint g s (chordBandAbscissa i t) := by
  obtain ⟨h0, h1, h2⟩ := chordBand_coord hi (if s then 0 else 1 / 2, t)
  have hz : incl (chordBand g i (if s then 0 else 1 / 2, t)) 2 = 0 := by
    rw [h2]
    cases s <;> simp [show 2 * Real.pi * (2⁻¹ : ℝ) = Real.pi by ring]
  rw [← lift_plane (p := chordBand g i (if s then 0 else 1 / 2, t)) (b := true)
    (by rw [hz, mul_zero]), rimPoint]
  refine congrArg (lift g true) (Prod.ext h0 ?_)
  show incl _ 1 = _
  rw [h1]
  cases s <;> simp [sign, show 2 * Real.pi * (2⁻¹ : ℝ) = Real.pi by ring]

/-- A piece of the rim on one side stays over its abscissae. -/
theorem joinedIn_rim_piece {x x' : ℝ} (hx : -(3 * (g : ℝ) + 2) ≤ x) (hxx : x ≤ x')
    (hx' : x' ≤ 3 * (g : ℝ) + 2) (s τ : Bool) :
    JoinedIn (quarter g (s, τ) ∩ {p | incl p 0 ∈ Icc x x'}) (rimPoint g s x)
      (rimPoint g s x') := by
  let z : I → ℝ := fun t => (1 - (t : ℝ)) * x + t * x'
  have hz : ∀ t, z t ∈ Icc x x' := fun t => by
    constructor <;> simp only [z] <;> nlinarith [t.2.1, t.2.2]
  have hz2 : ∀ t, z t ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 := fun t => by
    nlinarith [(hz t).1, (hz t).2]
  refine ⟨{ toFun := fun t => rimPoint g s (z t)
            continuous_toFun := continuous_lift true (by unfold z rim; fun_prop)
              fun t => inRegion_rim (hz2 t)
            source' := by simp [z]
            target' := by simp [z] }, fun t => ?_⟩
  have hp : profile g !₂[z t, sign s * rim g (z t), 0] = 0 := profile_eq_zero (k := none)
    (by simp [factor, mul_pow, rim, Real.sq_sqrt (sub_nonneg.2 (hz2 t))])
  have e : incl (rimPoint g s (z t)) = !₂[z t, sign s * rim g (z t), 0] := by
    rw [rimPoint, incl_lift true (inRegion_rim (hz2 t))]
    simp [hp]
  show rimPoint g s (z t) ∈ quarter g (s, τ) ∩ {p | incl p 0 ∈ Icc x x'}
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    simp [e, (hz t).1, (hz t).2, ← mul_assoc, rim, Real.sqrt_nonneg]

theorem rimPoint_left (s : Bool) : rimPoint g s (-(3 * (g : ℝ) + 2)) = base g :=
  lift_rim_base s

/-- A right end is reached from the rim over the abscissae up to it. -/
theorem joinedIn_rightEnd {l : ℕ} (hl : l ≤ g) {x : ℝ} (hx : -(3 * (g : ℝ) + 2) ≤ x)
    (hxl : x ≤ 3 * (l : ℝ) + 2) (q : Bool × Bool) :
    JoinedIn (quarter g q ∩ {p | x ≤ incl p 0 ∧ incl p 0 ≤ 3 * (l : ℝ) + 2})
      (rimPoint g q.1 x) (rightEnd g l) := by
  obtain ⟨s, τ⟩ := q
  have hl' : (l : ℝ) ≤ g := by exact_mod_cast hl
  have hlo : -(3 * (g : ℝ) + 2) ≤ 3 * (l : ℝ) + 2 := hx.trans hxl
  have hreg : InRegion g (3 * (l : ℝ) + 2, 0) :=
    inRegion_segment hl hlo (.inr (by linarith)) le_rfl
  have hflat : profile g !₂[3 * (l : ℝ) + 2, 0, 0] = 0 :=
    le_antisymm (profile_rightEnd_nonpos l) (profile_nonneg_of_factor_nonneg hreg)
  have hcol := joinedIn_column τ hreg (s := s) (by simp)
  rw [show lift g τ (3 * (l : ℝ) + 2, 0) = rightEnd g l by simp [rightEnd, lift, hflat]] at hcol
  have hpiece : JoinedIn
      (quarter g (s, τ) ∩ {p | x ≤ incl p 0 ∧ incl p 0 ≤ 3 * (l : ℝ) + 2})
      (rimPoint g s x) (rimPoint g s (3 * (l : ℝ) + 2)) :=
    (joinedIn_rim_piece hx hxl (by linarith) s τ).mono fun p hp => ⟨hp.1, hp.2⟩
  refine hpiece.trans (hcol.mono fun p hp => ⟨hp.1, ?_⟩)
  rw [mem_ofPred_eq, hp.2.1]
  exact ⟨hxl, le_rfl⟩

variable (g) in
/-- The loop along the curve, based on a side of the axis. -/
def chordLoop (i : ℕ) (s : Bool) : FundamentalGroup (Surface g) (base g) :=
  if s then crossing g (true, false) (false, false) (i + 1) *
      crossing g (false, true) (true, true) (i + 1)
    else crossing g (false, true) (true, true) (i + 1) *
      crossing g (true, false) (false, false) (i + 1)

/-- An arc in a quarter is the difference of two rays. -/
theorem mk_arc_eq_rays (F : C(ℝ, Surface g)) {a b : ℝ} (hab : a ≤ b) {x y : Surface g}
    (ha : F a = x) (hb : F b = y) {q : Bool × Bool} (h : ∀ u ∈ Icc a b, F u ∈ quarter g q)
    (hx : x ∈ quarter g q) (hy : y ∈ quarter g q) :
    mk (arc F a b ha hb) = (ray hx).symm.trans (ray hy) := by
  have hr : range (arc F a b ha hb) ⊆ quarter g q := range_subset_iff.2 fun t => by
    show F (Path.segment a b t) ∈ quarter g q
    refine h _ ?_
    rw [← segment_eq_Icc hab, ← Path.range_segment]
    exact mem_range_self t
  rw [← ray_trans_mk hx hy hr, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- Rays that differ by a trivial switch are equal. -/
theorem ray_eq_of_switch_eq_one {q q' : Bool × Bool} {p : Surface g} {h : p ∈ quarter g q}
    {h' : p ∈ quarter g q'} (e : switch h h' = 1) : ray h' = ray h := by
  have h1 : (ray h').trans (ray h).symm = Path.Homotopic.Quotient.refl _ :=
    congrArg FundamentalGroup.toPath e
  calc ray h' = ((ray h').trans (ray h).symm).trans (ray h) := by
        rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
    _ = ray h := by rw [h1, Path.Homotopic.Quotient.refl_trans]

/-- Where the band meets the rim the switches are trivial. -/
theorem switch_chordBand_rim (hi : i < g) (s : Bool) (t : ℝ) {u : ℝ}
    (hu : chordBand g i (u, t) = rimPoint g s (chordBandAbscissa i t)) {τ τ' : Bool}
    (h : chordBand g i (u, t) ∈ quarter g (s, τ))
    (h' : chordBand g i (u, t) ∈ quarter g (s, τ')) : switch h h' = 1 := by
  have habs := abs_lt.1 (abs_chordBandAbscissa i t)
  rw [chordAbscissa] at habs
  have hi' : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
  have hxR : |chordBandAbscissa i t| ≤ 3 * (g : ℝ) + 2 :=
    abs_le.2 ⟨by linarith [i.cast_nonneg (α := ℝ)], by linarith⟩
  have hj : JoinedIn (quarter g (s, τ) ∩ quarter g (s, τ')) (chordBand g i (u, t)) (base g) := by
    rw [hu, rimPoint]
    exact joinedIn_rim hxR s τ τ'
  exact (switch_eq_of_joinedIn hj h h' (base_mem _) (base_mem _)).symm.trans (switch_base _ _)

/-- Where the band meets the axis the switches are the crossings at the gap. -/
theorem switch_chordBand_axis (hi : i < g) (t : ℝ) {u : ℝ}
    (hu : Real.cos (2 * Real.pi * u) = 0) (s s' τ : Bool)
    (h : chordBand g i (u, t) ∈ quarter g (s, τ))
    (h' : chordBand g i (u, t) ∈ quarter g (s', τ)) :
    switch h h' = crossing g (s, τ) (s', τ) (i + 1) := by
  have habs := abs_lt.1 (abs_chordBandAbscissa i t)
  rw [chordAbscissa] at habs
  have hi' : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
  obtain ⟨h0, h1, -⟩ := chordBand_coord hi (u, t)
  rw [hu, mul_zero] at h1
  have e : lift g τ (chordBandAbscissa i t, 0) = chordBand g i (u, t) := by
    rw [← lift_plane (p := chordBand g i (u, t)) (b := τ) h.2]
    exact congrArg (lift g τ) (Prod.ext h0 h1).symm
  have hj := joinedIn_segment (g := g) (k := i + 1) hi (x := chordBandAbscissa i t)
    (by linarith [i.cast_nonneg (α := ℝ)]) (.inr (by push_cast; linarith))
    (by push_cast; linarith) s s' τ
  rw [e] at hj
  exact (switch_eq_of_joinedIn hj h h' (rightEnd_mem (i + 1) (s, τ))
    (rightEnd_mem (i + 1) (s', τ))).symm

/-- The four arcs of a section lie in the four quarters. -/
theorem chordBand_arc_mem (hi : i < g) (t : ℝ) :
    (∀ u ∈ Icc (0 : ℝ) (1 / 4), chordBand g i (u, t) ∈ quarter g (true, true)) ∧
    (∀ u ∈ Icc (1 / 4 : ℝ) (1 / 2), chordBand g i (u, t) ∈ quarter g (false, true)) ∧
    (∀ u ∈ Icc (1 / 2 : ℝ) (3 / 4), chordBand g i (u, t) ∈ quarter g (false, false)) ∧
    ∀ u ∈ Icc (3 / 4 : ℝ) 1, chordBand g i (u, t) ∈ quarter g (true, false) := by
  have cpos : ∀ u : ℝ, -(1 / 4) ≤ u → u ≤ 1 / 4 →
      0 ≤ sign true * Real.cos (2 * Real.pi * u) := fun u h h' => by
    simp only [sign, if_true, one_mul]
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have cneg : ∀ u : ℝ, 1 / 4 ≤ u → u ≤ 3 / 4 →
      0 ≤ sign false * Real.cos (2 * Real.pi * u) := fun u h h' => by
    simp only [sign, Bool.false_eq_true, if_false, neg_one_mul, neg_nonneg]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  have spos : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 2 → 0 ≤ sign true * Real.sin (2 * Real.pi * u) :=
    fun u h h' => by simpa [sign] using sin_turn_nonneg (t := u) ⟨h, h'⟩
  have sneg : ∀ u : ℝ, 1 / 2 ≤ u → u ≤ 1 → 0 ≤ sign false * Real.sin (2 * Real.pi * u) :=
    fun u h h' => by simpa [sign] using sin_turn_nonpos (t := u) ⟨h, h'⟩
  refine ⟨fun u ⟨h, h'⟩ => chordBand_mem_quarter hi t (cpos u (by linarith) h')
      (spos u h (by linarith)),
    fun u ⟨h, h'⟩ => chordBand_mem_quarter hi t (cneg u h (by linarith))
      (spos u (by linarith) h'),
    fun u ⟨h, h'⟩ => chordBand_mem_quarter hi t (cneg u (by linarith) h')
      (sneg u h (by linarith)),
    fun u ⟨h, h'⟩ => chordBand_mem_quarter hi t ?_ (sneg u (by linarith) h')⟩
  rw [← Real.cos_sub_two_pi, show 2 * Real.pi * u - 2 * Real.pi = 2 * Real.pi * (u - 1) by ring]
  exact cpos _ (by linarith) (by linarith)

/-- The cosine vanishes at the odd quarters of a turn. -/
theorem cos_quarter_turns :
    Real.cos (2 * Real.pi * (1 / 4)) = 0 ∧ Real.cos (2 * Real.pi * (3 / 4)) = 0 := by
  rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
    show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi]
  simp

/-- The loop along a section, based by a path in a quarter of its side. -/
theorem fromPath_chordSection (hi : i < g) (s : Bool) (t : ℝ)
    (c : Path (base g) (chordBand g i (if s then 0 else 1 / 2, t)))
    (hc : range c ⊆ quarter g (s, true) ∨ range c ⊆ quarter g (s, false))
    (ℓ : Path (chordBand g i (if s then 0 else 1 / 2, t))
      (chordBand g i (if s then 0 else 1 / 2, t)))
    (hℓ : ∀ u : I, ℓ u = chordBand g i ((if s then 0 else 1 / 2) + (u : ℝ), t)) :
    FundamentalGroup.fromPath (mk ((c.trans ℓ).trans c.symm)) = chordLoop g i s := by
  have he := isAnnularBand_chordBand hi
  let F : C(ℝ, Surface g) :=
    ⟨fun u => chordBand g i (u, t), he.contMDiff.continuous.comp (by fun_prop)⟩
  have hper : ∀ u, F (u + 1) = F u := fun u => he.periodic u t
  obtain ⟨q1, q2, q3, q4⟩ := chordBand_arc_mem hi t
  have r0 : chordBand g i (0, t) = rimPoint g true (chordBandAbscissa i t) :=
    chordBand_rim hi true t
  have r2 : chordBand g i (1 / 2, t) = rimPoint g false (chordBandAbscissa i t) :=
    chordBand_rim hi false t
  have r4 : chordBand g i (1, t) = rimPoint g true (chordBandAbscissa i t) := by
    rw [← r0, ← he.periodic 0 t, zero_add]
  have m11 : F (1 / 4) ∈ quarter g (true, true) := q1 _ ⟨by norm_num, le_rfl⟩
  have m21 : F (1 / 4) ∈ quarter g (false, true) := q2 _ ⟨le_rfl, by norm_num⟩
  have m22 : F (1 / 2) ∈ quarter g (false, true) := q2 _ ⟨by norm_num, le_rfl⟩
  have m32 : F (1 / 2) ∈ quarter g (false, false) := q3 _ ⟨le_rfl, by norm_num⟩
  have m33 : F (3 / 4) ∈ quarter g (false, false) := q3 _ ⟨by norm_num, le_rfl⟩
  have m43 : F (3 / 4) ∈ quarter g (true, false) := q4 _ ⟨le_rfl, by norm_num⟩
  have m44 : F 1 ∈ quarter g (true, false) := q4 _ ⟨by norm_num, le_rfl⟩
  have m10 : F 0 ∈ quarter g (true, true) := q1 _ ⟨le_rfl, by norm_num⟩
  have e4 : F 1 = F 0 := by simpa using hper 0
  have m14 : F 1 ∈ quarter g (true, true) := e4 ▸ m10
  have s1 : switch m21 m11 = crossing g (false, true) (true, true) (i + 1) :=
    switch_chordBand_axis hi t cos_quarter_turns.1 false true true m21 m11
  have s3 : switch m43 m33 = crossing g (true, false) (false, false) (i + 1) :=
    switch_chordBand_axis hi t cos_quarter_turns.2 true false false m43 m33
  have hrr : ray m32 = ray m22 :=
    ray_eq_of_switch_eq_one (switch_chordBand_rim hi false t r2 m22 m32)
  have cancel : ∀ {x y z : Surface g} (a : Path.Homotopic.Quotient x y)
      (b : Path.Homotopic.Quotient x z), a.trans (a.symm.trans b) = b := fun a b => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  have A3 := mk_arc_eq_rays F (by norm_num) (rfl : F (1 / 2) = _) (rfl : F (3 / 4) = _) q3 m32 m33
  cases s
  · -- from the lower side
    have hℓ' : ∀ u : I, ℓ u = F (1 / 2 + (u : ℝ)) := hℓ
    have A4 := mk_arc_eq_rays F (by norm_num) (rfl : F (3 / 4) = _) (rfl : F 1 = _) q4 m43 m44
    have e5 : F (5 / 4) = F (1 / 4) := by rw [← hper (1 / 4)]; norm_num
    have e6 : F (3 / 2) = F (1 / 2) := by rw [← hper (1 / 2)]; norm_num
    have q1' : ∀ u ∈ Icc (1 : ℝ) (5 / 4), F u ∈ quarter g (true, true) := fun u hu => by
      rw [← sub_add_cancel u 1, hper]
      exact q1 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have q2' : ∀ u ∈ Icc (5 / 4 : ℝ) (3 / 2), F u ∈ quarter g (false, true) := fun u hu => by
      rw [← sub_add_cancel u 1, hper]
      exact q2 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have A5 := mk_arc_eq_rays F (by norm_num) (rfl : F 1 = _) e5 q1' m14 m11
    have A6 := mk_arc_eq_rays F (by norm_num) e5 e6 q2' m21 m22
    have hloop : mk ℓ = (((mk (arc F (1 / 2) (3 / 4) rfl rfl)).trans
        (mk (arc F (3 / 4) 1 rfl rfl))).trans (mk (arc F 1 (5 / 4) rfl e5))).trans
          (mk (arc F (5 / 4) (3 / 2) e5 e6)) := by
      rw [mk_arc_trans, mk_arc_trans, mk_arc_trans]
      congr 1
      ext u
      rw [hℓ']
      show F _ = F (Path.segment (1 / 2 : ℝ) (3 / 2) u)
      congr 1
      simp [Path.segment_apply, AffineMap.lineMap_apply]
      ring
    rw [A3, A4, A5, A6] at hloop
    have h14 : ray m14 = ray m44 :=
      ray_eq_of_switch_eq_one (switch_chordBand_rim hi true t r4 m44 m14)
    have hc' : mk c = ray m22 := by
      rcases hc with h | h
      exacts [mk_eq_ray _ h, (mk_eq_ray m32 h).trans hrr]
    rw [show chordLoop g i false = switch m21 m11 * switch m43 m33 by rw [s1, s3]; rfl,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, hc', hloop, hrr, h14]
    simp [switch, FundamentalGroup.fromPath, Path.Homotopic.Quotient.trans_assoc, cancel]
    exact congrArg FundamentalGroup.fromArrow
      (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
  · have hℓ' : ∀ u : I, ℓ u = F (0 + (u : ℝ)) := hℓ
    have A1 := mk_arc_eq_rays F (by norm_num) (rfl : F 0 = _) (rfl : F (1 / 4) = _) q1 m10 m11
    have A2 := mk_arc_eq_rays F (by norm_num) (rfl : F (1 / 4) = _) (rfl : F (1 / 2) = _) q2
      m21 m22
    have m40 : F 0 ∈ quarter g (true, false) := e4 ▸ m44
    have A4 := mk_arc_eq_rays F (by norm_num) (rfl : F (3 / 4) = _) e4 q4 m43 m40
    have hloop : mk ℓ = (((mk (arc F 0 (1 / 4) rfl rfl)).trans
        (mk (arc F (1 / 4) (1 / 2) rfl rfl))).trans (mk (arc F (1 / 2) (3 / 4) rfl rfl))).trans
          (mk (arc F (3 / 4) 1 rfl e4)) := by
      rw [mk_arc_trans, mk_arc_trans, mk_arc_trans]
      congr 1
      ext u
      rw [hℓ']
      show F _ = F (Path.segment (0 : ℝ) 1 u)
      simp [Path.segment_apply, AffineMap.lineMap_apply_module]
    rw [A1, A2, A3, A4] at hloop
    have h00 : ray m40 = ray m10 :=
      ray_eq_of_switch_eq_one (switch_chordBand_rim hi true t r0 m10 m40)
    have hc' : mk c = ray m10 := by
      rcases hc with h | h
      exacts [mk_eq_ray _ h, (mk_eq_ray m40 h).trans h00]
    rw [show chordLoop g i true = switch m43 m33 * switch m21 m11 by rw [s1, s3]; rfl,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, hc', hloop, hrr, h00]
    simp [switch, FundamentalGroup.fromPath, Path.Homotopic.Quotient.trans_assoc, cancel]
    exact congrArg FundamentalGroup.fromArrow
      (Path.Homotopic.Quotient.trans_assoc _ _ _).symm

/-- The core represents the loop along the curve. -/
theorem loopRepresents_chordBand (hi : i < g) :
    LoopRepresents (fun u => chordBand g i (u, 0)) (chordLoop g i true) := by
  have he := isAnnularBand_chordBand hi
  have h0 := chordBand_mem_quarter hi (u := 0) 0 (s := true) (τ := true) (by simp [sign])
    (by simp)
  refine ⟨⟨⟨fun u => chordBand g i ((u : ℝ), 0), he.contMDiff.continuous.comp (by fun_prop)⟩,
      by simp, by simpa using he.periodic 0 0⟩, (joinedIn_base h0).somePath, fun u => rfl,
    (fromPath_chordSection hi true 0 _
      (.inl (range_subset_iff.2 (joinedIn_base h0).somePath_mem)) _ fun u => ?_).symm⟩
  show chordBand g i ((u : ℝ), 0) = chordBand g i (0 + (u : ℝ), 0)
  rw [zero_add]

/-- The action of a twist along the band on a crossing: the crossings before the plane are kept and
those behind it conjugated by the loops along the curve. -/
theorem map_crossing_chordBand (hi : i < g) (n : ℤ) :
    ∃ hb : Band.twist (chordBand g i) n (base g) = base g, ∀ q q' : Bool × Bool, ∀ l ≤ g,
      FundamentalGroup.mapOfEq (Band.twistMap (isAnnularBand_chordBand hi) n) hb
          (crossing g q q' l) =
        if l ≤ i then crossing g q q' l
        else ((chordLoop g i q.1) ^ n)⁻¹ * crossing g q q' l * (chordLoop g i q'.1) ^ n := by
  have he := isAnnularBand_chordBand hi
  have hi' : (i : ℝ) + 1 ≤ g := by exact_mod_cast hi
  set a := chordAbscissa i with ha
  rw [chordAbscissa] at ha
  have hbase : 1 / 10 ≤ |incl (base g) 0 - chordAbscissa i| := by
    rw [abs_of_nonpos] <;> simp [chordAbscissa] <;> linarith [i.cast_nonneg (α := ℝ)]
  refine ⟨twist_chordBand_eq hi n hbase, fun q q' l hl => ?_⟩
  set f := Band.twistMap he n
  set hb : f (base g) = base g := twist_chordBand_eq hi n hbase
  split_ifs with hli
  · -- before the plane
    have hl' : (l : ℝ) ≤ i := by exact_mod_cast hli
    have key : ∀ q : Bool × Bool, ∃ γ : Path (base g) (rightEnd g l),
        (∀ t, γ t ∈ quarter g q) ∧ ∀ t, f (γ t) = γ t := fun q => by
      have h := joinedIn_rightEnd (g := g) hl (x := -(3 * (g : ℝ) + 2)) le_rfl
        (by linarith [l.cast_nonneg (α := ℝ)]) q
      rw [rimPoint_left] at h
      refine ⟨h.somePath, fun t => (h.somePath_mem t).1, fun t => twist_chordBand_eq hi n ?_⟩
      obtain ⟨-, -, h2⟩ := h.somePath_mem t
      rw [abs_of_nonpos] <;> simp only [chordAbscissa] <;> linarith
    obtain ⟨γ, hγ, hγf⟩ := key q
    obtain ⟨γ', hγ', hγf'⟩ := key q'
    exact mapOfEq_switch_of_fixed hb _ _ hγ hγ' hγf hγf'
  -- behind it: out along the rim, through the band and on
  have hl' : (i : ℝ) + 1 ≤ l := by exact_mod_cast not_le.1 hli
  have hlR : (l : ℝ) ≤ g := by exact_mod_cast hl
  have h5 : (0 : ℝ) < 1 / 5 := by norm_num
  have hX : chordBandAbscissa i 1 = a + 1 / 10 ∧ chordBandAbscissa i (-1) = a - 1 / 10 := by
    have h1 : squeezeLine (1 / 5) 1 = 1 / 10 := by
      rw [squeezeLine, Real.arctan_one]
      field_simp [Real.pi_ne_zero]
      norm_num
    rw [ha]
    simp only [chordBandAbscissa, squeezeLine_neg, h1, chordAbscissa]
    exact ⟨trivial, (sub_eq_add_neg _ _).symm⟩
  have hfp : f (rightEnd g l) = rightEnd g l := by
    refine twist_chordBand_eq hi n ?_
    have hreg : InRegion g (3 * (l : ℝ) + 2, 0) :=
      inRegion_segment hl (by linarith [l.cast_nonneg (α := ℝ)]) (.inr (by linarith)) le_rfl
    rw [rightEnd, incl_lift true hreg, abs_of_nonneg] <;> simp [chordAbscissa] <;> linarith
  have key : ∀ q : Bool × Bool, ∃ γ : Path (base g) (rightEnd g l),
      range γ ⊆ quarter g q ∧ mk ((γ.map f.continuous).cast hb.symm hfp.symm) =
        (FundamentalGroup.toPath ((chordLoop g i q.1) ^ n)).trans
          (ray (rightEnd_mem (g := g) l q)) := fun q => by
    obtain ⟨s, τ⟩ := q
    set u : ℝ := if s then 0 else 1 / 2 with hu
    have hA := joinedIn_rim_piece (g := g) (x := -(3 * (g : ℝ) + 2)) (x' := a - 1 / 10) le_rfl
      (by linarith [i.cast_nonneg (α := ℝ)]) (by linarith) s τ
    have hB := joinedIn_rightEnd (g := g) hl (x := a + 1 / 10)
      (by linarith [i.cast_nonneg (α := ℝ)]) (by linarith) (s, τ)
    rw [rimPoint_left] at hA
    rw [← hX.2, ← chordBand_rim hi s, ← hu] at hA
    rw [← hX.1, ← chordBand_rim hi s, ← hu] at hB
    have hF : ∀ t, chordBand g i (u, t) ∈ quarter g (s, τ) := fun t => by
      refine chordBand_mem_quarter hi t ?_ ?_ <;> rw [hu] <;> cases s <;>
        simp [sign, show 2 * Real.pi * (2⁻¹ : ℝ) = Real.pi by ring]
    let F : C(ℝ, Surface g) :=
      ⟨fun t => chordBand g i (u, t), he.contMDiff.continuous.comp (by fun_prop)⟩
    let L := arc F (-1) 1 (rfl : F (-1) = chordBand g i (u, -1))
      (rfl : F 1 = chordBand g i (u, 1))
    let ℓ := bandLoop he (q := (u, (1 : ℝ))) (x := chordBand g i (u, 1)) rfl
    have hLq : range L ⊆ quarter g (s, τ) := range_subset_iff.2 fun t => hF _
    have hAq : range hA.somePath ⊆ quarter g (s, τ) :=
      range_subset_iff.2 fun t => (hA.somePath_mem t).1
    have hBq : range hB.somePath ⊆ quarter g (s, τ) :=
      range_subset_iff.2 fun t => (hB.somePath_mem t).1
    have hfA : ∀ t, f (hA.somePath t) = hA.somePath t := fun t => by
      refine twist_chordBand_eq hi n ?_
      obtain ⟨-, -, h2⟩ := hA.somePath_mem t
      have h3 := h2.trans_eq hX.2
      rw [abs_of_nonpos] <;> simp only [chordAbscissa] <;> linarith
    have hfB : ∀ t, f (hB.somePath t) = hB.somePath t := fun t => by
      refine twist_chordBand_eq hi n ?_
      obtain ⟨-, h1, -⟩ := hB.somePath_mem t
      have h3 := hX.1.symm.le.trans h1
      rw [abs_of_nonneg] <;> simp only [chordAbscissa] <;> linarith
    refine ⟨(hA.somePath.trans L).trans hB.somePath, ?_, ?_⟩
    · rw [Path.trans_range, Path.trans_range, union_subset_iff, union_subset_iff]
      exact ⟨⟨hAq, hLq⟩, hBq⟩
    have h0 : Band.twist (chordBand g i) n (chordBand g i (u, -1)) = chordBand g i (u, -1) := by
      have h := hfA 1
      rw [Path.target] at h
      exact h
    have h1 : Band.twist (chordBand g i) n (chordBand g i (u, 1)) = chordBand g i (u, 1) := by
      have h := hfB 0
      rw [Path.source] at h
      exact h
    have htw := Band.map_twist_path he n (u := (u, -1)) (v := (u, 1))
      (by norm_num) (by norm_num) (y := chordBand g i (u, 1)) rfl L
      (Path.segment _ _) (fun t => by
        show chordBand g i _ = chordBand g i _
        congr 1
        ext <;> simp [Path.segment_apply, AffineMap.lineMap_apply_module]
        ring)
      h0 h1
    let L' := (L.map f.continuous).cast h0.symm h1.symm
    have hL' : mk L' = (mk L).trans
        (FundamentalGroup.toPath (FundamentalGroup.fromPath (mk ℓ) ^ n)) := by
      rw [← htw, ← Path.Homotopic.Quotient.mk_map]
      exact Path.Homotopic.Quotient.mk_cast _ _ _
    have hpath : (((hA.somePath.trans L).trans hB.somePath).map f.continuous).cast
        hb.symm hfp.symm = (hA.somePath.trans L').trans hB.somePath := Path.ext (funext fun t => by
      show f (((hA.somePath.trans L).trans hB.somePath) t) = _
      simp only [Path.trans_apply]
      split_ifs
      · exact hfA _
      · rfl
      · exact hfB _)
    have hbase' := mk_eq_ray (rightEnd_mem (g := g) l (s, τ))
      (show range ((hA.somePath.trans L).trans hB.somePath) ⊆ quarter g (s, τ) by
        rw [Path.trans_range, Path.trans_range, union_subset_iff, union_subset_iff]
        exact ⟨⟨hAq, hLq⟩, hBq⟩)
    have hC : FundamentalGroup.fromPath
        (mk (((hA.somePath.trans L).trans ℓ).trans (hA.somePath.trans L).symm)) =
          chordLoop g i s := by
      refine fromPath_chordSection hi s 1 _ ?_ _ fun v => rfl
      have h : range (hA.somePath.trans L) ⊆ quarter g (s, τ) := by
        rw [Path.trans_range, union_subset_iff]
        exact ⟨hAq, hLq⟩
      cases τ
      exacts [.inr h, .inl h]
    rw [hpath, ← hbase', ← hC,
      show FundamentalGroup.fromPath
          (mk (((hA.somePath.trans L).trans ℓ).trans (hA.somePath.trans L).symm)) =
        tiedHom (mk (hA.somePath.trans L)) (FundamentalGroup.fromPath (mk ℓ)) by
          rw [tiedHom_apply, tied, Path.Homotopic.Quotient.mk_trans,
            Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm],
      ← map_zpow, tiedHom_apply]
    simp only [Path.Homotopic.Quotient.mk_trans, hL', tied]
    have cancel : ∀ {x y z : Surface g} (a : Path.Homotopic.Quotient x y)
        (b : Path.Homotopic.Quotient y z), a.symm.trans (a.trans b) = b := fun a b => by
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    simp [FundamentalGroup.fromPath, FundamentalGroup.toPath,
      Path.Homotopic.Quotient.trans_assoc, symm_trans, cancel]
  obtain ⟨γ, hγ, e⟩ := key q
  obtain ⟨γ', hγ', e'⟩ := key q'
  exact mapOfEq_switch hb hfp _ _ hγ hγ' e e'

end Canon.StandardSurface

end
