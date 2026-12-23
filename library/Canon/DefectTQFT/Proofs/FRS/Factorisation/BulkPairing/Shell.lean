/-
The shell in space over the double of the round two-point sphere.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.World
import Canon.Other.Proofs.Lemmas.Manifold.DomainComplement
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Collar
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# The shell over the two-point sphere

The sphere times an interval is read in space as a shell, the upper sheet outside, off centre so
that the origin lies on the middle sphere.  Its collars run along the radii and slide along the
sphere by translations of the plane, at the rate at which the columns over the insertions move
with their height, so that the columns leave along lines of the collars.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.shift`: the velocity of the columns in the plane.
* `DefectTQFT.FRS.SphereSketch.slide`: the sliding of the sphere over the depths.
* `DefectTQFT.FRS.SphereSketch.shell`: the shell, a domain with collars.
-/

open Set Function Metric Real
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

open Canon.Manifold (CollaredDomain RadialCollar.collarMap RadialCollar.radius collarProfile)
open Canon.Manifold

/-- The velocity in the plane of the columns of a side. -/
def shift (above : Bool) : ℝ × ℝ :=
  planeTilt (slot above, scale)

/-- How far the collar has slid at a depth. -/
def slid (t : ℝ) : ℝ :=
  2 * collarProfile t

theorem contDiff_slid : ContDiff ℝ ∞ slid :=
  contDiff_const.mul contDiff_collarProfile

theorem slid_zero : slid 0 = 0 := by
  simp [slid, collarProfile_zero]

/-- The reading of a sphere of the double in the sheet: the lower one is reflected. -/
def sideFlip (above : Bool) : S2 → S2 :=
  if above then id else flip

theorem contMDiff_sideFlip (above : Bool) : ContMDiff (𝓡 2) (𝓡 2) ∞ (sideFlip above) := by
  cases above
  · exact flip.contMDiff
  · exact contMDiff_id

theorem sideFlip_sideFlip (above : Bool) (p : S2) : sideFlip above (sideFlip above p) = p := by
  cases above
  · show flip (flip p) = p
    have h1 : 0 < sqLength (spherePos p) := by rw [sqLength_spherePos]; exact one_pos
    have h2 : 0 < sqLength ((spherePos p).1, -(spherePos p).2.1, (spherePos p).2.2) := by
      simpa [sqLength] using h1
    conv_lhs => rw [← ofSpace_spherePos p, flip_ofSpace h1]
    rw [flip_ofSpace h2]
    simp only [neg_neg, Prod.mk.eta]
    exact ofSpace_spherePos p
  · rfl

/-- The sliding of the sphere by `a` times the velocity of the columns at each height. -/
def slideBy (above : Bool) (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) :
    (S2 × ℝ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (S2 × ℝ) where
  toFun p := (translateFun (a p.2 • shift above) (sideFlip above p.1), p.2)
  invFun p := (sideFlip above (translateFun (-(a p.2 • shift above)) p.1), p.2)
  left_inv p := by
    refine Prod.ext ?_ rfl
    show sideFlip above (translateFun (-(a p.2 • shift above))
      (translateFun (a p.2 • shift above) (sideFlip above p.1))) = p.1
    rw [translateFun_translateFun, add_neg_cancel, translateFun_zero, sideFlip_sideFlip]
  right_inv p := by
    refine Prod.ext ?_ rfl
    show translateFun (a p.2 • shift above)
      (sideFlip above (sideFlip above (translateFun (-(a p.2 • shift above)) p.1))) = p.1
    rw [sideFlip_sideFlip, translateFun_translateFun, neg_add_cancel, translateFun_zero]
  contMDiff_toFun :=
    (contMDiff_translateFun.comp (((ha.smul contDiff_const).contMDiff.comp
      contMDiff_snd).prodMk ((contMDiff_sideFlip above).comp contMDiff_fst))).prodMk contMDiff_snd
  contMDiff_invFun :=
    ((contMDiff_sideFlip above).comp (contMDiff_translateFun.comp
      (((ha.smul contDiff_const).neg.contMDiff.comp contMDiff_snd).prodMk
        contMDiff_fst))).prodMk contMDiff_snd

/-- **The sliding**: the point of the sheet under a point of the double at a depth. -/
def slide (above : Bool) : (S2 × ℝ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (S2 × ℝ) :=
  slideBy above slid contDiff_slid

theorem slide_apply (above : Bool) (p : S2 × ℝ) :
    slide above p = (translateFun (slid p.2 • shift above) (sideFlip above p.1), p.2) :=
  rfl

/-- The radius of the middle sphere. -/
def middleRadius : ℝ :=
  exp (1 / 8)

/-- The centre of the shell. -/
def shellCentre : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 middleRadius

theorem norm_shellCentre : ‖shellCentre‖ = middleRadius := by
  simp [shellCentre, middleRadius, abs_of_pos (exp_pos _)]

/-- The radius of the sheet of a side. -/
def sheetRadius (above : Bool) : ℝ :=
  if above then exp (1 / 4) else 1

theorem sheetRadius_pos (above : Bool) : 0 < sheetRadius above := by
  cases above <;> simp [sheetRadius, exp_pos]

/-- The way into the shell along the radii. -/
def inward (above : Bool) : ℝ :=
  if above then -1 else 1

theorem inward_ne_zero (above : Bool) : inward above ≠ 0 := by
  cases above <;> simp [inward]

/-- The collar of one side. -/
def sideCollar (above : Bool) (p : S2 × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  RadialCollar.collarMap shellCentre (inward above) (sheetRadius above) (slide above p)

theorem isLocalDiffeomorph_sideCollar (above : Bool) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (sideCollar above) := fun p =>
  ((slide above).isLocalDiffeomorph p).comp _ _
    (RadialCollar.isLocalDiffeomorph_collarMap (sheetRadius_pos above) (inward_ne_zero above) _)

theorem injective_sideCollar (above : Bool) : Injective (sideCollar above) :=
  (RadialCollar.injective_collarMap (sheetRadius_pos above) (inward_ne_zero above)).comp
    (slide above).injective

theorem norm_sideCollar (above : Bool) (p : S2 × ℝ) :
    ‖sideCollar above p - shellCentre‖ =
      RadialCollar.radius (inward above) (sheetRadius above) p.2 :=
  RadialCollar.norm_collarMap_sub (sheetRadius_pos above) _

theorem norm_lower_lt (p : S2 × ℝ) : ‖sideCollar false p - shellCentre‖ < middleRadius := by
  rw [norm_sideCollar]
  refine (RadialCollar.radius_lt one_pos (show (0 : ℝ) < inward false by simp [inward])
    p.2).trans_eq
    ?_
  simp [inward, middleRadius]

theorem lt_norm_upper (p : S2 × ℝ) : middleRadius < ‖sideCollar true p - shellCentre‖ := by
  rw [norm_sideCollar]
  refine Eq.trans_lt ?_ (RadialCollar.lt_radius (sheetRadius_pos true)
    (show inward true < 0 by simp [inward]) p.2)
  simp only [middleRadius, sheetRadius, inward, if_true, ← exp_add]
  norm_num

theorem middleRadius_mem : middleRadius ∈ Ioo 1 (exp (1 / 4)) :=
  ⟨one_lt_exp_iff.2 (by norm_num), exp_lt_exp.2 (by norm_num)⟩

/-- The collars of both sides. -/
def shellCollar (p : (S2 ⊕ S2) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (fun y => sideCollar true (y, p.2)) (fun y => sideCollar false (y, p.2)) p.1

/-- The shell as a set. -/
def shellSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | ‖v - shellCentre‖ ∈ Icc 1 (exp (1 / 4))}

theorem zero_mem_shellSet : (0 : EuclideanSpace ℝ (Fin 3)) ∈ shellSet := by
  show ‖(0 : EuclideanSpace ℝ (Fin 3)) - shellCentre‖ ∈ Icc 1 (exp (1 / 4))
  rw [zero_sub, norm_neg, norm_shellCentre]
  exact Ioo_subset_Icc_self middleRadius_mem

theorem zero_notMem_range_shellCollar :
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ range shellCollar := by
  rintro ⟨⟨y | y, t⟩, h⟩
  · have := lt_norm_upper (y, t)
    rw [show sideCollar true (y, t) = 0 from h, zero_sub, norm_neg, norm_shellCentre] at this
    exact lt_irrefl _ this
  · have := norm_lower_lt (y, t)
    rw [show sideCollar false (y, t) = 0 from h, zero_sub, norm_neg, norm_shellCentre] at this
    exact lt_irrefl _ this

theorem injective_shellCollar : Injective shellCollar := by
  rintro ⟨y | y, s⟩ ⟨z | z, t⟩ h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (injective_sideCollar true h)
    rfl
  · have e : sideCollar true (y, s) = sideCollar false (z, t) := h
    exact absurd (e ▸ lt_norm_upper (y, s)) (norm_lower_lt (z, t)).not_gt
  · have e : sideCollar false (y, s) = sideCollar true (z, t) := h
    exact absurd (e ▸ norm_lower_lt (y, s)) (lt_norm_upper (z, t)).not_gt
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (injective_sideCollar false h)
    rfl

theorem shellCollar_mem_iff (p : (S2 ⊕ S2) × ℝ) : shellCollar p ∈ shellSet ↔ 0 ≤ p.2 := by
  obtain ⟨m1, m2⟩ := middleRadius_mem
  rcases p with ⟨y | y, t⟩
  · show ‖sideCollar true (y, t) - shellCentre‖ ∈ Icc _ _ ↔ _
    rw [mem_Icc, and_iff_right (m1.trans (lt_norm_upper _)).le, norm_sideCollar]
    exact RadialCollar.radius_le_iff (sheetRadius_pos true) (by simp [inward])
  · show ‖sideCollar false (y, t) - shellCentre‖ ∈ Icc _ _ ↔ _
    rw [mem_Icc, and_iff_left ((norm_lower_lt _).trans m2).le, norm_sideCollar]
    exact RadialCollar.le_radius_iff (sheetRadius_pos false) (by simp [inward])

theorem image_zero_sideCollar (above : Bool) :
    sideCollar above '' {p | p.2 = 0} = {v | ‖v - shellCentre‖ = sheetRadius above} := by
  rw [← RadialCollar.image_zero (c := shellCentre) (sheetRadius_pos above) (inward_ne_zero above)]
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨slide above p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(slide above).symm p, hp, ?_⟩
    exact congrArg (RadialCollar.collarMap shellCentre (inward above) (sheetRadius above))
      ((slide above).apply_symm_apply p)

/-- **The shell.** -/
def shell : CollaredDomain 2 (S2 ⊕ S2) where
  carrier := shellSet
  collarMap := shellCollar
  isCompact_carrier := (isCompact_closedBall shellCentre (exp (1 / 4))).of_isClosed_subset
    (isClosed_Icc.preimage (continuous_id.sub continuous_const).norm)
    fun v hv => mem_closedBall_iff_norm.2 hv.2
  injective_collarMap := injective_shellCollar
  isLocalDiffeomorph_collarMap := by
    have hid : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (id : ℝ → ℝ) :=
      (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph
    rintro ⟨y | y, s⟩
    · exact ((Canon.isLocalDiffeomorph_inl (M' := S2) y).prodMap (hid s)).of_comp_right
        (f := Prod.map Sum.inl id) (h := shellCollar) (isLocalDiffeomorph_sideCollar true _)
    · exact ((Canon.isLocalDiffeomorph_inr (M' := S2) y).prodMap (hid s)).of_comp_right
        (f := Prod.map Sum.inr id) (h := shellCollar) (isLocalDiffeomorph_sideCollar false _)
  mem_carrier_iff := shellCollar_mem_iff
  isOpen_diff := by
    have e : shellCollar '' {p | p.2 = 0} =
        {v | ‖v - shellCentre‖ = exp (1 / 4)} ∪ {v | ‖v - shellCentre‖ = 1} := by
      have h1 := image_zero_sideCollar true
      have h2 := image_zero_sideCollar false
      simp only [sheetRadius, if_true, Bool.false_eq_true, if_false] at h1 h2
      rw [← h1, ← h2]
      ext v
      constructor
      · rintro ⟨⟨y | y, t⟩, ht, rfl⟩
        · exact .inl ⟨(y, t), ht, rfl⟩
        · exact .inr ⟨(y, t), ht, rfl⟩
      · rintro (⟨⟨y, t⟩, ht, rfl⟩ | ⟨⟨y, t⟩, ht, rfl⟩)
        · exact ⟨(.inl y, t), ht, rfl⟩
        · exact ⟨(.inr y, t), ht, rfl⟩
    rw [e, show shellSet \
          ({v | ‖v - shellCentre‖ = exp (1 / 4)} ∪ {v | ‖v - shellCentre‖ = 1}) =
        (fun v => ‖v - shellCentre‖) ⁻¹' Ioo 1 (exp (1 / 4)) by
          ext v
          simp only [shellSet, mem_sdiff, mem_ofPred_eq, mem_union, mem_preimage, mem_Icc, mem_Ioo,
            not_or, lt_iff_le_and_ne, ne_comm]
          tauto]
    exact isOpen_Ioo.preimage (continuous_id.sub continuous_const).norm

end DefectTQFT.FRS.SphereSketch

end
