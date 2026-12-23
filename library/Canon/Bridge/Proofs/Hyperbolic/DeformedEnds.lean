import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Hyperbolic.GeneralizedDehnSurgery
import Canon.Lemmas.DehnSurgeryCompleteness.CompleteNear
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Hyperbolic.CuspDeformationTube
import Canon.Lemmas.Hyperbolic.CuspTubeLift
import Canon.Lemmas.Hyperbolic.InvariantCuspHoroball
import Canon.Lemmas.Hyperbolic.IsometryExtension
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.DeformedEnds

/-!
# Ends of deformed structures as cusps and tubes

A structure that develops high in a cusp by the model `Canon.DeformedEnd.endModel` develops
there, after a straightening of horospheres, by the model deformation `Hyperbolic.cuspDev`. So
its end is a cusp when the parameter is zero and otherwise covers a deleted tube, with complex
lengths `u` and `u * T` for the meridian and the longitude.

## Main results

* `Hyperbolic.isCuspGenerators_of_isCuspData`: normalised cusp data give generators of a cusp.
* `Hyperbolic.isComplexLength_of_isDeformationFamily`: the complex length of an end of a member
  of a deformation family.
* `Hyperbolic.hasDehnSurgeryCoefficient_of_isDeformationFamily`: its Dehn surgery coefficient.
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Hyperbolic

open UpperHalfSpace

/-! ### Straightening of horospheres -/

/-- The horizontal translation that turns the model developing map into the bending map. -/
def straightenShift (c : ℂ) (t : ℝ) : ℂ :=
  (Real.log √(1 + ‖c‖ ^ 2 * t ^ 2) : ℝ) / c

/-- The straightening depends continuously on the height. -/
theorem continuous_straightenShift (c : ℂ) : Continuous (straightenShift c) := by
  refine (Complex.continuous_ofReal.comp
    (Real.continuousOn_log.comp_continuous (by fun_prop) fun t => ?_)).div_const c
  exact (Real.sqrt_pos.2 (by positivity)).ne'

/-- Shear the horospheres so that `τ` goes to `T` and translate each of them along itself. -/
def straighten {τ T : ℂ} (hτ : τ.im ≠ 0) (hT : T.im ≠ 0) (c : ℂ) :
    UpperHalfSpace ≃ₜ UpperHalfSpace :=
  ((toOther.toHomeomorph.trans (Canon.DeformedEnd.shearHomeomorph hτ hT)).trans
    toOther.symm.toHomeomorph).trans
    { toFun := fun p => shift (straightenShift c p.t) p
      invFun := fun p => shift (-straightenShift c p.t) p
      left_inv := fun p => UpperHalfSpace.ext (add_neg_cancel_right _ _) rfl
      right_inv := fun p => UpperHalfSpace.ext (neg_add_cancel_right _ _) rfl
      continuous_toFun := isOpenEmbedding_coords.isInducing.continuous_iff.2 <| by
        have h₁ : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_coords
        have h₂ : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_coords
        exact (h₁.add ((continuous_straightenShift c).comp h₂)).prodMk h₂
      continuous_invFun := isOpenEmbedding_coords.isInducing.continuous_iff.2 <| by
        have h₁ : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_coords
        have h₂ : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_coords
        exact (h₁.add ((continuous_straightenShift c).comp h₂).neg).prodMk h₂ }

/-- The straightened point. -/
theorem straighten_apply {τ T : ℂ} (hτ : τ.im ≠ 0) (hT : T.im ≠ 0) (c : ℂ) (p : UpperHalfSpace) :
    straighten hτ hT c p = shift (straightenShift c p.t)
      (UpperHalfSpace.mk (Canon.DeformedEnd.shearBase τ T p.z) p.t p.t_pos) :=
  rfl

/-- Straightening keeps the height. -/
@[simp]
theorem straighten_t {τ T : ℂ} (hτ : τ.im ≠ 0) (hT : T.im ≠ 0) (c : ℂ) (p : UpperHalfSpace) :
    (straighten hτ hT c p).t = p.t :=
  rfl

/-- Straightening takes the lattice of `τ` to the lattice of `T`. -/
theorem straighten_shift {τ T : ℂ} (hτ : τ.im ≠ 0) (hT : T.im ≠ 0) (c : ℂ) (a b : ℤ)
    (p : UpperHalfSpace) :
    straighten hτ hT c (shift (a + b * τ) p) = shift (a + b * T) (straighten hτ hT c p) := by
  refine UpperHalfSpace.ext ?_ rfl
  show Canon.DeformedEnd.shearBase τ T (p.z + (a + b * τ)) + straightenShift c p.t =
    Canon.DeformedEnd.shearBase τ T p.z + straightenShift c p.t + (a + b * T)
  rw [Canon.DeformedEnd.shearBase_add hτ]
  ring

/-- A horoball about the point at infinity is kept by straightening. -/
theorem image_straighten {τ T : ℂ} (hτ : τ.im ≠ 0) (hT : T.im ≠ 0) (c : ℂ) (t : ℝ) :
    straighten hτ hT c '' {p | t < p.t} = {p | t < p.t} := by
  refine Subset.antisymm (image_subset_iff.2 fun p hp => hp) fun q hq => ?_
  obtain ⟨p, rfl⟩ := (straighten hτ hT c).surjective q
  exact ⟨p, hq, rfl⟩

/-- After straightening the model deformation is the model of a deformed end. -/
theorem toOther_cuspDev_straighten {τ T : ℂ} (hτ : τ.im ≠ 0) (hT : T.im ≠ 0) (c : ℂ)
    (p : UpperHalfSpace) :
    toOther (cuspDev c (straighten hτ hT c p)) =
      Canon.DeformedEnd.endModel τ T c (toOther p) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [cuspDev_zero]
    ext1
    · simp [straighten_apply, straightenShift, shift, Canon.DeformedEnd.endModel,
        Canon.LatticeCusp.bend, Canon.LatticeCusp.bendBase_zero, Canon.DeformedEnd.shearPoint]
    · simp [straighten_apply, shift, Canon.DeformedEnd.endModel,
        Canon.LatticeCusp.bend, Canon.DeformedEnd.shearPoint]
  · set z := Canon.DeformedEnd.shearBase τ T p.z
    set r := √(1 + ‖c‖ ^ 2 * p.t ^ 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hz : c * (straighten hτ hT c p).z = c * z + (Real.log r : ℝ) := by
      show c * (z + (Real.log r : ℝ) / c) = _
      rw [mul_add, mul_div_cancel₀ _ hc]
    ext1
    · refine mul_left_cancel₀ hc (add_right_cancel (b := 1) ?_)
      rw [toOther_base, mul_cuspDev_z_add_one, straighten_t, ← hr, hz, Complex.exp_add,
        ← Complex.ofReal_exp, Real.exp_log hr0,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hr0.ne')]
      show _ = c * Canon.LatticeCusp.bendBase c z + 1
      rw [Canon.LatticeCusp.mul_bendBase, sub_add_cancel]
    · rw [toOther_height, cuspDev_t, straighten_t, ← hr, hz, Complex.norm_exp, Complex.add_re,
        Complex.ofReal_re, Real.exp_add, Real.exp_log hr0]
      show _ = Real.exp (c * z).re * p.t
      field_simp

/-- The linear map of complex lengths with values `c` and `c * T` on the two generators. -/
def endLength (c T : ℂ) : ℝ × ℝ →ₗ[ℝ] ℂ :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight c + (LinearMap.snd ℝ ℝ ℝ).smulRight (c * T)

/-- The values of `endLength`. -/
theorem endLength_apply (c T : ℂ) (x : ℝ × ℝ) :
    endLength c T x = c * (x.1 + x.2 * T) := by
  simp [endLength, Complex.real_smul]
  ring

/-! ### Cusp data and deformation families -/

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {ι : Type*} {i : ι}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {m' l' : ι → otherGroup S.Γ} {τ : ι → ℂ} {H : ι → ℝ}
  {U : Set (ι → ℂ)} {F : (ι → ℂ) → Canon.HyperbolicDevelopingPair (otherGroup S.Γ)}
  {k : (ι → ℂ) → ι → SL(2, ℂ)} {T : (ι → ℂ) → ι → ℂ} {u : ι → ℂ} {m l : S.Γ}
  {P : DevelopingPair S.homeomorph}

section CuspData

variable (hD : Canon.IsCuspData (otherGroup S.Γ) g h m' l' τ)
  (hm : otherGroupEquiv S.Γ m = m' i) (hl : otherGroupEquiv S.Γ l = l' i)

include hD hm hl

/-- The group of a cusp consists of translations in its frame. -/
theorem lattice_apply (a b : ℤ) (p : UpperHalfSpace) :
    ((m ^ a * l ^ b : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • shift (a + b * τ i) p := by
  refine toOther.injective ?_
  rw [← otherGroupEquiv_smul, toOther_smul, toOther_smul, toOther_shift, map_mul, map_zpow,
    map_zpow, hm, hl, inv_smul_eq_iff.1 (hD.lattice_smul i a b _), inv_smul_smul]
  congr 2
  rw [mul_one, add_comm]

/-- The group of a cusp keeps every horoball in its frame. -/
theorem image_lattice (a b : ℤ) (t : ℝ) :
    ((m ^ a * l ^ b : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) ''
      ((fun p => g i • p) '' {p | t < p.t}) = (fun p => g i • p) '' {p | t < p.t} := by
  rw [image_image]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨shift (a + b * τ i) p, hp, (lattice_apply hD hm hl a b p).symm⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨shift (-(a + b * τ i)) p, hp, (lattice_apply hD hm hl a b _).trans ?_⟩
    exact congrArg (g i • ·) (UpperHalfSpace.ext (neg_add_cancel_right _ _) rfl)

/-- Normalised cusp data give generators of a cusp of the structure. -/
theorem isCuspGenerators_of_isCuspData : S.IsCuspGenerators m l := by
  have hh := hD.height_pos i
  have hscale : ∀ (w : ℂ) (p : UpperHalfSpace),
      dilationMatrix (h i) hh • shift (w / h i) p = shift w (dilationMatrix (h i) hh • p) := by
    intro w p
    refine UpperHalfSpace.ext ?_ ?_
    · simp only [shift, UpperHalfSpace.mk_z, dilationMatrix_smul_z]
      rw [mul_add, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hh.ne')]
    · simp only [shift, UpperHalfSpace.mk_t, dilationMatrix_smul_t]
  have hone : ∀ (a b : ℤ) (p : UpperHalfSpace),
      ((m ^ a * l ^ b : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace)
          ((g i * dilationMatrix (h i) hh) • p) =
        (g i * dilationMatrix (h i) hh) • shift ((a + b * τ i) / h i) p := fun a b p => by
    rw [mul_smul, mul_smul, lattice_apply hD hm hl, hscale]
  refine ⟨g i * dilationMatrix (h i) hh, 1 / h i, τ i / h i, ?_, fun p => ?_, fun p => ?_,
    fun γ hγ hne => ?_⟩
  · refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have him := congrArg Complex.im hst
    simp [hD.tau_im_ne_zero i, hh.ne'] at him
    subst him
    simpa [hh.ne'] using hst
  · simpa using hone 1 0 p
  · simpa using hone 0 1 p
  · rw [horoball_mul_dilationMatrix] at hne
    obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, q, hq, hpq⟩ := hne
    obtain ⟨-, a, b, hab⟩ := hD.eq_of_height_le i i (otherGroupEquiv S.Γ ⟨γ, hγ⟩)
      (toOther (g i • p)) (by rw [toOther_smul, inv_smul_smul]; exact le_of_lt hp) (by
        rw [otherGroupEquiv_smul, show γ (g i • p) = g i • q from hpq.symm, toOther_smul,
          inv_smul_smul]
        exact le_of_lt hq)
    have hγeq : (⟨γ, hγ⟩ : S.Γ) = m ^ a * l ^ b := (otherGroupEquiv S.Γ).injective (by
      rw [hab, map_mul, map_zpow, map_zpow, hm, hl])
    have := congrArg (fun x : S.Γ => (x : UpperHalfSpace ≃ᵢ UpperHalfSpace)) hγeq
    rw [show γ = _ from this, Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow]
    refine Subgroup.mul_mem _ (Subgroup.zpow_mem _ ?_ a) (Subgroup.zpow_mem _ ?_ b) <;>
      exact Subgroup.subset_closure (by simp)

end CuspData

variable (hD : Canon.IsCuspData (otherGroup S.Γ) g h m' l' τ)
  (hF : Canon.DeformedEnd.IsDeformationFamily g τ H U F k T) (hu : u ∈ U)
  (hdev : ∀ p, toOther (P.dev p) = (F u).developingMap (toOther p))

section Dev

include hdev

/-- A developing map that corresponds to a local homeomorphism is open. -/
theorem isOpenMap_dev : IsOpenMap P.dev := by
  have he : P.dev = toOther.symm ∘ (F u).developingMap ∘ toOther :=
    funext fun p => by
      show _ = toOther.symm ((F u).developingMap (toOther p))
      rw [← hdev, IsometryEquiv.symm_apply_apply]
  rw [he]
  exact toOther.symm.toHomeomorph.isOpenMap.comp
    ((F u).isLocalHomeomorph.isOpenMap.comp toOther.toHomeomorph.isOpenMap)

include hF hu

/-- High in a cusp a member of a deformation family develops by the model deformation. -/
theorem dev_smul_eq (hτ : (τ i).im ≠ 0) {p : UpperHalfSpace} (hp : H i < p.t) :
    P.dev (g i • p) =
      k u i • cuspDev (u i) (straighten hτ (hF.modulus_im_ne_zero u hu i) (u i) p) := by
  refine toOther.injective ?_
  rw [hdev, toOther_smul, hF.developingMap_eq u hu i _ hp, toOther_smul,
    toOther_cuspDev_straighten]

end Dev

section Ends

variable (hm : otherGroupEquiv S.Γ m = m' i) (hl : otherGroupEquiv S.Γ l = l' i)

include hD hF hu hdev hm hl

/-- The holonomy of the group of a cusp is that of the model deformation. -/
theorem hol_lattice (a b : ℤ) :
    P.hol (m ^ a * l ^ b) =
      moebius (k u i * cuspHolMatrix (u i) (a + b * T u i) * (k u i)⁻¹) := by
  have hN : IsOpen ((moebius (g i)) '' {p | H i < p.t}) :=
    (moebius (g i)).toHomeomorph.isOpenMap _
      (isOpen_lt continuous_const (continuous_snd.comp continuous_coords))
  refine isometryEquiv_eq_of_eqOn (isOpenMap_dev hdev _ hN) ?_ ?_
  · exact ((Set.nonempty_of_mem (show UpperHalfSpace.mk 0 (max 0 (H i) + 1) (by positivity) ∈
      {p | H i < p.t} from
        (le_max_right 0 (H i)).trans_lt (lt_add_one (max 0 (H i))))).image _).image _
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  simp only [moebius_apply]
  rw [dev_smul_eq hF hu hdev (hD.tau_im_ne_zero i) hp, mul_smul, mul_smul, inv_smul_smul,
    ← dev_smul_eq hF hu hdev (hD.tau_im_ne_zero i) hp, ← P.dev_apply]
  show P.dev (((m ^ a * l ^ b : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p)) = _
  rw [lattice_apply hD hm hl, dev_smul_eq hF hu hdev (hD.tau_im_ne_zero i) (show H i <
      (shift (a + b * τ i) p).t from hp), straighten_shift]
  exact congrArg (k u i • ·) (cuspDev_shift _ _ _)

/-- An end with parameter zero is a cusp. -/
theorem isCuspEnd_of_isDeformationFamily (hui : u i = 0) : P.IsCuspEnd m l := by
  have hτ := hD.tau_im_ne_zero i
  have hT := hF.modulus_im_ne_zero u hu i
  set t := max (H i) (h i)
  have ht : 0 < t := lt_max_of_lt_right (hD.height_pos i)
  have heq : ∀ p ∈ {p : UpperHalfSpace | t < p.t},
      P.dev (g i • p) = k u i • straighten hτ hT (u i) p := fun p hp => by
    rw [dev_smul_eq hF hu hdev hτ ((le_max_left _ _).trans_lt hp), hui, cuspDev_zero]
  refine ⟨g i * dilationMatrix t ht, g i * dilationMatrix t ht, k u i * dilationMatrix t ht,
    _, Subset.rfl, Subset.rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [horoball_mul_dilationMatrix]
  · simpa using image_lattice hD hm hl 1 0 t
  · simpa using image_lattice hD hm hl 0 1 t
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    rw [heq p hp, heq q hq] at hpq
    rw [(straighten hτ hT (u i)).injective (smul_left_cancel _ hpq)]
  · rw [image_image, image_congr heq, ← image_image (fun p => k u i • p), image_straighten]

/-- An end with nonzero parameter covers a deleted tube, with the lengths of the model. -/
theorem isTubeEndAlong_of_isDeformationFamily (hui : u i ≠ 0) :
    P.IsTubeEndAlong m l (k u i * affineMatrix 0 (-1 / u i)) (endLength (u i) (T u i)) := by
  have hτ := hD.tau_im_ne_zero i
  have hT := hF.modulus_im_ne_zero u hu i
  set c := u i
  set t := max (H i) (h i)
  have ht : 0 < t := lt_max_of_lt_right (hD.height_pos i)
  set A : Set UpperHalfSpace := {p | t < p.t}
  set Ψ : UpperHalfSpace ≃ₜ UpperHalfSpace :=
    (moebius (g i)).toHomeomorph.symm.trans (straighten hτ hT c) with hΨdef
  have hΨ : ∀ p, Ψ (g i • p) = straighten hτ hT c p := fun p => by
    show straighten hτ hT c ((moebius (g i)).symm (moebius (g i) p)) = _
    rw [IsometryEquiv.symm_apply_apply]
  have hdevN : ∀ x ∈ (fun p => g i • p) '' A, P.dev x = k u i • cuspDev c (Ψ x) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hΨ, dev_smul_eq hF hu hdev hτ ((le_max_left _ _).trans_lt hp)]
  have hΨN : Ψ '' ((fun p => g i • p) '' A) = A := by
    rw [image_image, image_congr fun p _ => hΨ p, image_straighten]
  have himage : P.dev '' ((fun p => g i • p) '' A) =
      (fun p => k u i • p) '' (cuspDev c '' A) := by
    rw [image_congr hdevN, ← image_image (fun p => k u i • p),
      ← image_image (cuspDev c) Ψ, hΨN]
  refine ⟨g i * dilationMatrix t ht, g i * dilationMatrix t ht,
    Real.arsinh (1 / (‖c‖ * t)), (fun p => g i • p) '' A, fun x => cuspTubeLog c (Ψ x),
    (horoball_mul_dilationMatrix _ _ _).subset, (horoball_mul_dilationMatrix _ _ _).symm.subset,
    ?_, ?_, ?_, ?_, ?_, ?_, fun a b => ⟨?_, ?_⟩⟩
  · simpa using image_lattice hD hm hl 1 0 t
  · simpa using image_lattice hD hm hl 0 1 t
  · rw [himage, image_cuspDev_setOf_lt_t_eq_thickening_diff hui ht]
    ext x
    obtain ⟨q, rfl⟩ : ∃ q, k u i • q = x := ⟨_, smul_inv_smul (k u i) x⟩
    rw [(MulAction.injective (k u i)).mem_set_image, mem_sdiff, mem_sdiff,
      mem_thickening_smul_setOf_z_eq_zero_iff, mem_thickening_smul_setOf_z_eq_zero_iff,
      mul_inv_rev, mul_smul, inv_smul_smul]
    refine and_congr Iff.rfl (not_congr ?_)
    simp only [mul_smul]
    rw [← image_image (fun p => k u i • p) (fun p => affineMatrix 0 (-1 / c) • p),
      (MulAction.injective (k u i)).mem_set_image]
  · have hcomp : (((fun p => g i • p) '' A).domRestrict P.dev) =
        (moebius (k u i)).toHomeomorph ∘ A.domRestrict (cuspDev c) ∘
          ((Ψ.image _).trans (Homeomorph.setCongr hΨN)) := funext fun x => hdevN x x.2
    rw [hcomp, himage]
    have h1 := ((isCoveringMapOn_domRestrict_cuspDev_image hui t).comp_homeomorph
      ((Ψ.image ((fun p => g i • p) '' A)).trans (Homeomorph.setCongr hΨN))).homeomorph_comp
      (moebius (k u i)).toHomeomorph
    rwa [← Homeomorph.image_eq_preimage_symm] at h1
  · exact ((continuous_cuspTubeLog hui).comp Ψ.continuous).continuousOn
  · intro x hx
    rw [hdevN x hx, mul_inv_rev, mul_smul, inv_smul_smul, inv_smul_cuspDev_z hui]
  · intro p
    rw [hol_lattice hD hF hu hdev hm hl]
    rw [endLength_apply, axial_eq_affineMatrix_smul, moebius_apply, ← mul_smul, ← mul_smul]
    congr 1
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [cuspHolMatrix_mul_affineMatrix hui]
    push_cast
    rfl
  · rintro _ ⟨p, hp, rfl⟩
    simp only [lattice_apply hD hm hl, hΨ, straighten_shift, endLength_apply]
    push_cast
    exact cuspTubeLog_mk_add _ _ _

/-- At an end with nonzero parameter the two holonomies are not both trivial. -/
theorem hol_ne_one_of_isDeformationFamily (hui : u i ≠ 0) : P.hol m ≠ 1 ∨ P.hol l ≠ 1 := by
  have hT := hF.modulus_im_ne_zero u hu i
  obtain ⟨g₁, g₂, r, N, ζ, -, -, -, -, -, -, -, -, hL⟩ :=
    isTubeEndAlong_of_isDeformationFamily hD hF hu hdev hm hl hui
  have key : ∀ a b : ℤ, P.hol (m ^ a * l ^ b) = 1 →
      ∃ n : ℤ, u i * (a + b * T u i) = n * (2 * Real.pi * Complex.I) := fun a b hab => by
    have h1 := (hL a b).1 (UpperHalfSpace.mk 1 1 one_pos)
    rw [hab] at h1
    simp only [IsometryEquiv.coe_one, id_eq] at h1
    have h2 := congrArg UpperHalfSpace.z (smul_left_cancel _ h1)
    simp only [UpperHalfSpace.axial, UpperHalfSpace.mk_z, mul_one, endLength_apply] at h2
    push_cast at h2
    exact Complex.exp_eq_one_iff.1 h2.symm
  by_contra! hone
  obtain ⟨n, hn⟩ := key 1 0 (by simpa using hone.1)
  obtain ⟨n', hn'⟩ := key 0 1 (by simpa using hone.2)
  simp only [Int.cast_one, Int.cast_zero, zero_mul, add_zero, one_mul, mul_one, zero_add] at hn hn'
  have h3 : ((n : ℂ) * T u i - n') * (2 * Real.pi * Complex.I) = 0 := by
    linear_combination hn' - T u i * hn
  have h4 := congrArg Complex.im
    ((mul_eq_zero.1 h3).resolve_right Complex.two_pi_I_ne_zero)
  simp [hT] at h4
  exact hui (by simpa [h4] using hn)

/-- The complex length of an end of a member of a deformation family, along the axis of its
model. -/
theorem isComplexLength_of_isDeformationFamily :
    P.IsComplexLength m l (k u i * affineMatrix 0 (-1 / u i)) (endLength (u i) (T u i)) := by
  refine ⟨isCuspGenerators_of_isCuspData hD hm hl, ?_⟩
  rcases eq_or_ne (u i) 0 with hui | hui
  · refine Or.inl ⟨LinearMap.ext fun x => ?_,
      isCuspEnd_of_isDeformationFamily hD hF hu hdev hm hl hui⟩
    simp [endLength_apply, hui]
  · obtain ⟨g₁, g₂, r, N, ζ, h1, h2, h3, h4, -, -, hc, he, hs⟩ :=
      isTubeEndAlong_of_isDeformationFamily hD hF hu hdev hm hl hui
    obtain ⟨h₀, hsub', -, hm₀, hl₀⟩ :=
      (isCuspGenerators_of_isCuspData hD hm hl).exists_invariant_horoball_subset h1 h2 h3
    have hsub : horoball h₀ ⊆ N := hsub'.trans h1
    exact Or.inr ⟨hol_ne_one_of_isDeformationFamily hD hF hu hdev hm hl hui, h₀, ζ, hm₀, hl₀,
      hc.mono hsub, fun p hp => he p (hsub hp),
      fun x y => ⟨(hs x y).1, fun p hp => (hs x y).2 p (hsub hp)⟩⟩

/-- An end with nonzero parameter covers a deleted tube with lengths `u` and `u * T` of the
meridian and the longitude. -/
theorem isTubeEnd_of_isDeformationFamily (hui : u i ≠ 0) :
    P.IsTubeEnd m l (u i) (u i * T u i) := by
  obtain ⟨g₁, g₂, r, N, ζ, h1, h2, h3, h4, h5, h6, h7, h8, hL⟩ :=
    isTubeEndAlong_of_isDeformationFamily hD hF hu hdev hm hl hui
  refine ⟨g₁, g₂, _, r, N, ζ, h1, h2, h3, h4, h5, h6, fun p => ⟨?_, ?_⟩, h7, h8,
    fun p hp => ⟨?_, ?_⟩⟩
  · simpa [endLength_apply] using (hL 1 0).1 p
  · simpa [endLength_apply] using (hL 0 1).1 p
  · simpa [endLength_apply] using (hL 1 0).2 p hp
  · simpa [endLength_apply] using (hL 0 1).2 p hp

/-- The generalized Dehn surgery coefficient of an end of a member of a deformation family is
the one that its lengths satisfy. -/
theorem hasDehnSurgeryCoefficient_of_isDeformationFamily {d : OnePoint (ℝ × ℝ)}
    (hd : (u i = 0 ∧ d = OnePoint.infty) ∨ ∃ x : ℝ × ℝ, d = (x : OnePoint (ℝ × ℝ)) ∧
      (x.1 : ℂ) * u i + (x.2 : ℂ) * (u i * T u i) = 2 * Real.pi * Complex.I) :
    P.HasDehnSurgeryCoefficient m l d := by
  have hS := isCuspGenerators_of_isCuspData hD hm hl
  refine ⟨hS, ?_⟩
  rcases hd with ⟨hui, rfl⟩ | ⟨x, rfl, hx⟩
  · exact Or.inl
      ⟨rfl, (isCuspEnd_of_isDeformationFamily hD hF hu hdev hm hl hui).isCompleteNear hS⟩
  · have hui : u i ≠ 0 := fun h0 => by simp [h0, Real.pi_ne_zero] at hx
    exact Or.inr ⟨x.1, x.2, u i, u i * T u i, rfl,
      hol_ne_one_of_isDeformationFamily hD hF hu hdev hm hl hui,
      isTubeEnd_of_isDeformationFamily hD hF hu hdev hm hl hui, hx⟩

end Ends

end Hyperbolic

end
