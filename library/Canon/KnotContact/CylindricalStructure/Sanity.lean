/-
Tests of cylindrical almost complex structures and of their complex frames.
-/
import Canon.KnotContact.CylindricalStructure
import Canon.Lemmas.KnotContact.StandardStructure
import Canon.Lemmas.KnotContact.StructureModels
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Module

/-!
# Tests of cylindrical almost complex structures

The standard structure and those squeezed in the contact planes; structures that fail single laws;
the form and the structure give a symmetric pairing of the contact planes; the horizontal space is
totally real and the frame is complex linear.
-/

noncomputable section

namespace KnotContact.CylindricalStructureSanity

open scoped RealInnerProductSpace ContDiff
open StructureModels

/-- The standard structure is cylindrical. -/
theorem isCylindrical_standard : IsCylindrical standard :=
  StructureModels.isCylindrical_standard

/-- A field of endomorphisms with smooth components is smooth. -/
theorem contDiffAt_prod {A B : P6 → P6 →L[ℝ] V3} {x : P6} (hA : ContDiffAt ℝ ∞ A x)
    (hB : ContDiffAt ℝ ∞ B x) : ContDiffAt ℝ ∞ (fun y => (A y).prod (B y)) x := by
  have h : (fun y => (A y).prod (B y)) = fun y =>
      (ContinuousLinearMap.inl ℝ V3 V3).comp (A y) + (ContinuousLinearMap.inr ℝ V3 V3).comp (B y) :=
    funext fun y => ContinuousLinearMap.ext fun v => by simp
  rw [h]
  exact (contDiffAt_const.clm_comp hA).add (contDiffAt_const.clm_comp hB)

/-- Squeezed by a smooth factor the standard structure stays smooth off the zero section. -/
theorem contDiffOn_squeezed {f : P6 → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ x, f x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => squeezed (f x) x) {x : P6 | x.2 ≠ 0} := by
  intro x (hx : x.2 ≠ 0)
  refine ContDiffAt.contDiffWithinAt ?_
  have hd : ContDiffAt ℝ ∞ dir x :=
    (((contDiffAt_norm ℝ hx).comp x contDiffAt_snd).inv (norm_ne_zero_iff.2 hx)).smul
      contDiffAt_snd
  have hl : ContDiffAt ℝ ∞ along x :=
    ((innerSL ℝ).contDiff.contDiffAt.comp x hd).smulRight hd
  have hi : ContDiffAt ℝ ∞ (fun y => (f y)⁻¹) x := hf.contDiffAt.inv (h0 x)
  exact (contDiffAt_standard hx).clm_comp (contDiffAt_prod
    ((hf.contDiffAt.smul contDiffAt_const).add
      ((contDiffAt_const.sub hf.contDiffAt).smul (hl.clm_comp contDiffAt_const)))
    ((hi.smul contDiffAt_const).add
      ((contDiffAt_const.sub hi).smul (hl.clm_comp contDiffAt_const))))

/-- The standard structure squeezed in the contact planes is cylindrical, so a cylindrical structure
is free to choose there. -/
theorem isCylindrical_squeezed {a : ℝ} (ha : 0 < a) : IsCylindrical (squeezed a) := by
  have hc : ∀ x : Phase, x.2 ≠ 0 → ∀ v ∈ contactSpace x,
      squeezed a x v = ((a⁻¹ * ‖x.2‖⁻¹) • v.2, -((a * ‖x.2‖) • v.1)) := fun x hx v hv => by
    simp [squeezed_apply, standard_apply, along_apply, inner_dir, hv.1, hv.2, smul_smul, mul_comm]
  constructor
  · exact contDiffOn_squeezed contDiff_const fun _ => ha.ne'
  · intro x hx v
    have hn := norm_ne_zero_iff.2 hx
    simp only [squeezed_apply, standard_apply, along_apply, inner_add_right, inner_neg_right,
      real_inner_smul_right, inner_dir_self hx]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_neg, Prod.snd_neg] <;>
      · match_scalars <;> field_simp
        ring
  · intro x hx
    have hn := norm_ne_zero_iff.2 hx
    simp only [squeezed_apply, standard_apply, along_apply, inner_zero_right, zero_smul,
      smul_zero, add_zero, neg_zero, inner_dir, real_inner_self_eq_norm_sq]
    refine Prod.ext ?_ rfl
    simp only [dir]
    match_scalars
    field_simp
    ring
  · intro x hx v hv
    rw [hc x hx v hv]
    exact ⟨by rw [real_inner_smul_right, hv.2, mul_zero],
      by rw [inner_neg_right, real_inner_smul_right, hv.1, mul_zero, neg_zero]⟩
  · intro x hx v hv hne
    rw [hc x hx v hv]
    have hn : 0 < ‖x.2‖ := norm_pos_iff.2 hx
    simp only [liouvillePairing, inner_neg_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq, sub_neg_eq_add]
    rcases (not_and_or.1 (fun w : v.1 = 0 ∧ v.2 = 0 => hne (Prod.ext w.1 w.2))) with w | w <;>
      have := norm_pos_iff.2 w <;> positivity
  · intro x hx v hv w hw
    rw [hc x hx v hv, hc x hx w hw]
    have hn : 0 < ‖x.2‖ := norm_pos_iff.2 hx
    simp only [liouvillePairing, inner_neg_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_comm v.1 w.2, real_inner_comm v.2 w.1]
    field_simp
    ring
  · intro x c hx hc v
    have hn := norm_ne_zero_iff.2 hx
    simp only [squeezed_apply, standard_apply, along_apply, dir_scale x hc, norm_smul,
      Real.norm_of_nonneg hc.le, real_inner_smul_right]
    refine Prod.ext ?_ ?_ <;>
      · match_scalars <;> field_simp

/-- Squeezed by a positive factor that varies with the first coordinate, the standard structure is
cylindrical exactly if the factor is smooth. -/
theorem isCylindrical_squeezed_iff {f : ℝ → ℝ} (hf : ∀ t, 0 < f t) :
    IsCylindrical (fun x => squeezed (f (x.1 0)) x) ↔ ContDiff ℝ ∞ f := by
  have hs (x : Phase) : IsCylindrical (squeezed (f (x.1 0))) := isCylindrical_squeezed (hf _)
  refine ⟨fun h => ?_, fun h => ⟨contDiffOn_squeezed (h.comp (by fun_prop)) fun x => (hf _).ne',
    fun x => (hs x).apply_apply x, fun x => (hs x).apply_radial x, fun x => (hs x).mapsTo_contact x,
    fun x => (hs x).pairing_pos x, fun x => (hs x).pairing_map x, fun x => (hs x).apply_scale x⟩⟩
  have h1 : ContDiff ℝ ∞ fun t : ℝ => squeezed (f ((t • e0 : V3) 0)) (t • e0, e0) (0, e1) :=
    (h.contDiffOn.comp_contDiff (f := fun t : ℝ => ((t • e0, e0) : P6)) (by fun_prop)
      fun t => by simp).clm_apply contDiff_const
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp h1.fst
  rw [show _ ∘ _ = f⁻¹ from funext fun t => by
    simp [squeezed_apply, standard_apply, along_apply, dir, PiLp.inner_apply]] at h2
  exact inv_inv f ▸ h2.inv fun t => (inv_pos.2 (hf t)).ne'

/-- A cylindrical structure other than the standard one, at every covector. -/
theorem exists_isCylindrical_ne_standard :
    ∃ J, IsCylindrical J ∧ ∀ x : Phase, x.2 ≠ 0 → J x ≠ standard x := by
  refine ⟨squeezed 2, isCylindrical_squeezed two_pos, fun x hx h => ?_⟩
  have hv : ∀ v : V3, v = ⟪dir x, v⟫ • dir x := fun v => by
    have h1 := congrArg Prod.snd (DFunLike.congr_fun h (v, 0))
    simp only [squeezed_apply, standard_apply, neg_inj, along_apply] at h1
    have h2 := smul_right_injective V3 (norm_ne_zero_iff.2 hx) h1
    linear_combination (norm := module) h2
  have key : ∀ v w : V3, ⟪v, w⟫ = ⟪dir x, v⟫ * ⟪dir x, w⟫ := fun v w => by
    have h1 : ⟪v, w⟫ = ⟪v, ⟪dir x, w⟫ • dir x⟫ := congrArg (fun u => ⟪v, u⟫) (hv w)
    rw [h1, real_inner_smul_right, real_inner_comm (dir x) v, mul_comm]
  have h00 : (1 : ℝ) = ⟪dir x, e0⟫ * ⟪dir x, e0⟫ := by simpa using key e0 e0
  have h11 : (1 : ℝ) = ⟪dir x, e1⟫ * ⟪dir x, e1⟫ := by simpa using key e1 e1
  have h01 : ⟪dir x, e0⟫ * ⟪dir x, e1⟫ = (0 : ℝ) := by
    rw [← key]
    simp [PiLp.inner_apply]
  rcases mul_eq_zero.1 h01 with h | h <;> simp [h] at h00 h11

/-- The values on the zero section play no part. -/
theorem isCylindrical_congr {J J' : Phase → Phase →L[ℝ] Phase}
    (h : ∀ x : Phase, x.2 ≠ 0 → J x = J' x) : IsCylindrical J ↔ IsCylindrical J' := by
  suffices ∀ {J J' : Phase → Phase →L[ℝ] Phase}, (∀ x : Phase, x.2 ≠ 0 → J x = J' x) →
      IsCylindrical J → IsCylindrical J' from ⟨this h, this fun x hx => (h x hx).symm⟩
  intro J J' h H
  refine ⟨H.contDiffOn.congr fun x hx => (h x hx).symm, fun x hx v => ?_, fun x hx => ?_,
    fun x hx v hv => ?_, fun x hx v hv hne => ?_, fun x hx v hv w hw => ?_,
    fun x c hx hc v => ?_⟩
  · rw [← h x hx]; exact H.apply_apply x hx v
  · rw [← h x hx]; exact H.apply_radial x hx
  · rw [← h x hx]; exact H.mapsTo_contact x hx v hv
  · rw [← h x hx]; exact H.pairing_pos x hx v hv hne
  · rw [← h x hx]; exact H.pairing_map x hx v hv w hw
  · rw [← h x hx, ← h (x.1, c • x.2) (smul_ne_zero hc.ne' hx)]; exact H.apply_scale x c hx hc v

/-- The opposite of the standard structure is not cylindrical: it sends the direction of the
symplectisation against the Reeb field. -/
theorem not_isCylindrical_neg : ¬ IsCylindrical fun x => -standard x := fun h => by
  have := h.apply_radial (0, e0) (by simp)
  have := congrArg (fun v : Phase => v.1 0) this
  simp [standard_apply] at this
  norm_num at this

/-- Without the weights by the length of the covector the structure is not cylindrical. -/
theorem not_isCylindrical_unweighted : ¬ IsCylindrical fun _ : Phase =>
    (ContinuousLinearMap.snd ℝ Space Space).prod (-ContinuousLinearMap.fst ℝ Space Space) :=
  fun h => by
  have := h.apply_radial (0, (2 : ℝ) • e0) (by simp)
  have := congrArg (fun v : Phase => v.1 0) this
  simp [norm_smul] at this

/-- The standard structure squeezed by the length of the covector is not cylindrical: it is not
invariant under the scalings of the fibres. -/
theorem not_isCylindrical_squeezed_norm : ¬ IsCylindrical fun x => squeezed ‖x.2‖ x := fun h => by
  have h1 := congrArg (fun v : Phase => v.1 1)
    (h.apply_scale (0, e0) 2 (by simp) two_pos (0, e1))
  simp [squeezed_apply, standard_apply, along_apply, dir, norm_smul, PiLp.inner_apply] at h1

/-- The zero endomorphism is not cylindrical. -/
theorem not_isCylindrical_zero : ¬ IsCylindrical fun _ : Phase => (0 : Phase →L[ℝ] Phase) :=
  fun h => by
  have := congrArg Prod.fst (h.apply_apply (0, e0) (by simp) (e1, 0))
  have := congrArg (fun v : Space => v 1) this
  simp at this

/-- A field that is right point by point but jumps on a hyperplane is not cylindrical. -/
theorem not_isCylindrical_jumping : ¬ IsCylindrical jumping := fun h => by
  have hc : ContinuousAt jumping ((0, e0) : Phase) :=
    h.contDiffOn.continuousOn.continuousAt ((isOpen_ne.preimage continuous_snd).mem_nhds (by simp))
  have hp : Continuous fun r : ℝ => ((r • e0, e0) : Phase) := by fun_prop
  have hv := ((ContinuousLinearMap.apply ℝ Phase ((0, e1) : Phase)).continuous.tendsto _).comp
    (hc.tendsto.comp (show Filter.Tendsto (fun r : ℝ => ((r • e0, e0) : Phase))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0, e0)) from
        ((hp.tendsto' 0 _ (by simp)).mono_left inf_le_left)))
  have hval : ∀ r : ℝ, 0 < r → jumping ((r • e0, e0) : Phase) (0, e1) = ((2 : ℝ)⁻¹ • e1, 0) := by
    intro r hr
    simp [jumping, hr, squeezed_apply, standard_apply, along_apply, dir, PiLp.inner_apply]
  have hl : Filter.Tendsto (fun r : ℝ => jumping ((r • e0, e0) : Phase) (0, e1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 : ℝ)⁻¹ • e1, 0)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr => (hval r hr).symm)
  have e := congrArg (fun v : Phase => v.1 1) (tendsto_nhds_unique hl hv)
  simp [jumping, standard_apply] at e

/-- The image of the unit Reeb vector is the inward radial vector. -/
theorem apply_reeb {J : Phase → Phase →L[ℝ] Phase} (h : IsCylindrical J) {x : Phase}
    (hx : x.2 ≠ 0) : J x (‖x.2‖⁻¹ • x.2, 0) = (0, -x.2) := by
  rw [← h.apply_radial x hx, h.apply_apply x hx]
  simp

/-- A cylindrical structure is compatible with the form, not tamed by it only: on the contact planes
`dp ∧ dq (v, J w)` is symmetric. -/
theorem pairing_symm {J : Phase → Phase →L[ℝ] Phase} (h : IsCylindrical J) {x : Phase}
    (hx : x.2 ≠ 0) {v w : Phase} (hv : v ∈ contactSpace x) (hw : w ∈ contactSpace x) :
    liouvillePairing v (J x w) = liouvillePairing w (J x v) := by
  rw [← h.pairing_map x hx v hv _ (h.mapsTo_contact x hx w hw), h.apply_apply x hx]
  simp only [liouvillePairing, Prod.fst_neg, Prod.snd_neg, inner_neg_left, inner_neg_right]
  ring

/-- The horizontal space is totally real: the frame of a cylindrical structure is injective. -/
theorem injective_complexFrame {J : Phase → Phase →L[ℝ] Phase} (h : IsCylindrical J) {x : Phase}
    (hx : x.2 ≠ 0) : Function.Injective (complexFrame J x) := by
  refine (injective_iff_map_eq_zero _).2 fun ζ hζ => ?_
  set a : Space := (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i => (ζ i).re with ha
  set b : Space := (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i => (ζ i).im with hb
  have hz : ((a, 0) : Phase) + J x (b, 0) = 0 := hζ
  set β := ⟪x.2, b⟫ / ‖x.2‖ with hβ
  set b' := b - β • ‖x.2‖⁻¹ • x.2 with hb'
  have hn := norm_ne_zero_iff.2 hx
  have hc : ((b', 0) : Phase) ∈ contactSpace x := by
    refine ⟨?_, inner_zero_right _⟩
    rw [hb', inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hβ]
    field_simp
    ring
  obtain ⟨hJ1, hJ2⟩ := h.mapsTo_contact x hx _ hc
  have hs : ((b, 0) : Phase) = (b', 0) + β • (‖x.2‖⁻¹ • x.2, 0) := by
    simp [hb']
  rw [hs, map_add, map_smul, apply_reeb h hx] at hz
  have e2 : (J x (b', 0)).2 + β • (-x.2) = 0 := by simpa using congrArg Prod.snd hz
  have β0 : β = 0 := by
    have := congrArg (fun v => ⟪x.2, v⟫) e2
    simp only [inner_add_right, hJ2, real_inner_smul_right, inner_neg_right, inner_zero_right,
      real_inner_self_eq_norm_sq, zero_add, mul_eq_zero, neg_eq_zero, pow_eq_zero_iff two_ne_zero]
      at this
    exact this.resolve_right hn
  rw [β0, zero_smul, add_zero] at e2 hz
  have hb0 : b' = 0 := by
    by_contra hne
    have hp := h.pairing_pos x hx _ hc fun e => hne (congrArg Prod.fst e)
    simp [liouvillePairing, e2] at hp
  rw [hb0] at hz
  have a0 : a = 0 := by
    simpa [show ((0 : Space), (0 : Space)) = (0 : Phase) from rfl] using congrArg Prod.fst hz
  have b0 : b = 0 := by
    rw [β0, zero_smul, sub_zero] at hb'
    rw [← hb']
    exact hb0
  funext i
  refine Complex.ext ?_ ?_
  · simpa [ha] using congrArg (fun v : Space => v i) a0
  · simpa [hb] using congrArg (fun v : Space => v i) b0

/-- The frame turns multiplication by `i` into `J`. -/
theorem complexFrame_I_smul {J : Phase → Phase →L[ℝ] Phase} (h : IsCylindrical J) {x : Phase}
    (hx : x.2 ≠ 0) (ζ : Fin 3 → ℂ) :
    complexFrame J x (Complex.I • ζ) = J x (complexFrame J x ζ) := by
  have hre : horizontalRe (Complex.I • ζ) = -horizontalIm ζ := by
    refine Prod.ext ?_ (by simp [horizontalRe, horizontalIm])
    ext i
    simp [horizontalRe, horizontalIm]
  have him : horizontalIm (Complex.I • ζ) = horizontalRe ζ := by
    refine Prod.ext ?_ (by simp [horizontalRe, horizontalIm])
    ext i
    simp [horizontalRe, horizontalIm]
  simp [complexFrame, hre, him, h.apply_apply x hx, add_comm]

/-- In the frame of the standard structure a real vector is horizontal and an imaginary one is
vertical, scaled by the length of the covector. -/
theorem complexFrame_standard (x : Phase) (i : Fin 3) :
    complexFrame standard x (Pi.single i 1) = (EuclideanSpace.single i 1, 0) ∧
      complexFrame standard x (Pi.single i Complex.I) =
        (0, -(‖x.2‖ • EuclideanSpace.single i 1)) := by
  constructor <;>
    refine Prod.ext ?_ ?_ <;>
    · ext j
      by_cases hj : j = i
      · subst hj
        simp [complexFrame, horizontalRe, horizontalIm, standard_apply]
      · simp [complexFrame, horizontalRe, horizontalIm, standard_apply, hj]

end KnotContact.CylindricalStructureSanity

end
