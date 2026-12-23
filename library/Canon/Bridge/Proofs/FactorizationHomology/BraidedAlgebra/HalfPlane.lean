/-
The surface of the gluing pattern without handles as one disc.
-/
import Canon.Other.Proofs.Lemmas.FactorizationHomology.DiscConnectivity
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternSurface
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationChart

/-!
# The half plane of the empty gluing pattern

The surface of the gluing pattern without handles is the upper half plane; the Cayley transform
identifies it with the open unit disc, and reading a positive map in it gives a map that preserves
the orientation of the plane.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.pattern`, `HalfPlane.orientation`: the pattern and its
  surface's orientation.
* `FactorizationHomology.Bridge.HalfPlane.toDisc`: the identification with the disc.
* `FactorizationHomology.Bridge.HalfPlane.whole`: the whole surface as one embedded disc.
-/

open Set Topology Filter Complex

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

/-- The gluing pattern without handles. -/
def pattern : Canon.GluingPattern 0 where
  place :=
    haveI : IsEmpty (Fin (2 * 0)) := ⟨fun i => i.elim0⟩
    Equiv.equivOfIsEmpty _ _
  lt i := i.elim0

/-- The surface: the upper half plane. -/
abbrev Carrier : Type := pattern.Surface

/-- Its orientation. -/
abbrev orientation : Canon.SurfaceOrientation Carrier := pattern.orientation

theorem gluingDisc_zero : Canon.gluingDisc 0 = {z : ℂ | 0 < z.im} := by
  simp [Canon.gluingDisc]

theorem im_pos_of_mem (z : Canon.gluingDisc 0) : 0 < (z : ℂ).im :=
  gluingDisc_zero.subset z.2

theorem surjective_discMap : Function.Surjective pattern.discMap := by
  intro x
  rcases pattern.exists_discMap_or_bandMap x with h | ⟨i, -⟩
  · exact h
  · exact i.elim0

/-- The half plane is the surface. -/
def planeHomeomorph : Canon.gluingDisc 0 ≃ₜ Carrier :=
  pattern.isOpenEmbedding_discMap.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr surjective_discMap.range_eq).trans (Homeomorph.Set.univ _))

theorem planeHomeomorph_apply (z : Canon.gluingDisc 0) : planeHomeomorph z = pattern.discMap z :=
  rfl

/-- The Cayley transform. -/
def cayley (z : ℂ) : ℂ :=
  (z - I) / (z + I)

theorem add_I_ne_zero {z : ℂ} (hz : 0 < z.im) : z + I ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  linarith

theorem norm_cayley_lt_one {z : ℂ} (hz : 0 < z.im) : ‖cayley z‖ < 1 := by
  have h := norm_pos_iff.2 (add_I_ne_zero hz)
  rw [cayley, norm_div, div_lt_one h]
  have e : ∀ w : ℂ, ‖w‖ = Real.sqrt (w.re * w.re + w.im * w.im) := fun w => by
    rw [Complex.norm_def, Complex.normSq_apply]
  rw [e, e]
  exact Real.sqrt_lt_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    (by simp; nlinarith)

theorem one_sub_ne_zero (w : Canon.PlaneDisc) : 1 - (w : ℂ) ≠ 0 := fun h => by
  have := mem_ball_zero_iff.1 w.2
  rw [← sub_eq_zero.1 h] at this
  simp at this

theorem im_cayleySymm_pos (w : Canon.PlaneDisc) : 0 < (I * (1 + w) / (1 - w) : ℂ).im := by
  have h := mem_ball_zero_iff.1 w.2
  have hsq : Complex.normSq (w : ℂ) < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (w : ℂ)]
  have hd := Complex.normSq_pos.2 (one_sub_ne_zero w)
  rw [Complex.normSq_apply] at hsq
  rw [Complex.div_im, div_sub_div_same]
  refine div_pos ?_ hd
  simp
  nlinarith

/-- The half plane is the disc. -/
def cayleyHomeomorph : Canon.gluingDisc 0 ≃ₜ Canon.PlaneDisc where
  toFun z := ⟨cayley z, mem_ball_zero_iff.2 (norm_cayley_lt_one (im_pos_of_mem z))⟩
  invFun w := ⟨I * (1 + w) / (1 - w), gluingDisc_zero.symm.subset (im_cayleySymm_pos w)⟩
  left_inv z := by
    have h := add_I_ne_zero (im_pos_of_mem z)
    refine Subtype.ext ?_
    change I * (1 + cayley z) / (1 - cayley z) = (z : ℂ)
    rw [cayley]
    field_simp
    ring
  right_inv w := by
    have h := one_sub_ne_zero w
    have h' := add_I_ne_zero (im_cayleySymm_pos w)
    refine Subtype.ext ?_
    change cayley (I * (1 + w) / (1 - w)) = (w : ℂ)
    rw [cayley] at *
    field_simp
    ring
  continuous_toFun := Continuous.subtype_mk
    (((continuous_subtype_val.sub continuous_const).div
      (continuous_subtype_val.add continuous_const) fun z => add_I_ne_zero (im_pos_of_mem z))) _
  continuous_invFun := Continuous.subtype_mk
    ((continuous_const.mul (continuous_const.add continuous_subtype_val)).div
      (continuous_const.sub continuous_subtype_val) one_sub_ne_zero) _

/-- The surface is the disc. -/
def toDisc : Carrier ≃ₜ Canon.PlaneDisc :=
  planeHomeomorph.symm.trans cayleyHomeomorph

theorem toDisc_discMap (z : Canon.gluingDisc 0) : (toDisc (pattern.discMap z) : ℂ) = cayley z := by
  rw [← planeHomeomorph_apply, toDisc, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rfl

theorem discChart_source : pattern.discChart.source = univ :=
  (Canon.planeChart_source (Canon.isOpen_gluingDisc 0) pattern.isOpenEmbedding_discMap).trans
    surjective_discMap.range_eq

theorem toDisc_eq_cayley_discChart (x : Carrier) : (toDisc x : ℂ) = cayley (pattern.discChart x) := by
  obtain ⟨z, rfl⟩ := surjective_discMap x
  rw [toDisc_discMap]
  exact congrArg cayley (Canon.planeChart_apply _ pattern.isOpenEmbedding_discMap z).symm

theorem hasDerivAt_cayley {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt cayley (2 * I / (z + I) ^ 2) z := by
  refine (((hasDerivAt_id z).sub_const I).div ((hasDerivAt_id z).add_const I)
    (add_I_ne_zero hz)).congr_deriv ?_
  simp only [id]
  ring

theorem isPlaneOrientationPreservingAt_cayley {z : ℂ} (hz : 0 < z.im) :
    Canon.IsPlaneOrientationPreservingAt cayley z := by
  refine Canon.isPlaneOrientationPreservingAt_of_hasDerivAt (hasDerivAt_cayley hz)
    (div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (pow_ne_zero 2 (add_I_ne_zero hz))) ?_
  exact ((isOpen_lt continuous_const Complex.continuous_im).eventually_mem hz).mono
    fun w hw => (hasDerivAt_cayley hw).continuousAt

/-- A positive map read in the disc preserves the orientation of the plane. -/
theorem isPlaneOrientationPreservingAt_toDisc_comp {g : ℂ → Carrier} {p : ℂ}
    (hg : orientation.IsPositiveAt g p) :
    Canon.IsPlaneOrientationPreservingAt (fun w => (toDisc (g w) : ℂ)) p := by
  have hmem : g p ∈ pattern.discChart.source := discChart_source.symm.subset (mem_univ _)
  have hf := hg.2.2 pattern.discChart (mem_insert _ _) hmem
  have him : 0 < (pattern.discChart (g p)).im := by
    obtain ⟨z, hz⟩ := surjective_discMap (g p)
    rw [← hz, show pattern.discChart (pattern.discMap z) = z from Canon.planeChart_apply _ pattern.isOpenEmbedding_discMap z]
    exact im_pos_of_mem z
  have hc : ContinuousAt (pattern.discChart ∘ g) p :=
    ContinuousAt.comp (pattern.discChart.continuousAt hmem) hg.2.1
  have h := (Canon.SurfaceOrientation.isPositiveAt_plane (hasDerivAt_cayley him).continuousAt
    (isPlaneOrientationPreservingAt_cayley him)).comp (f := pattern.discChart ∘ g) hf hc
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds him)
    (fun w hw => (hasDerivAt_cayley hw).continuousAt.continuousWithinAt)
    (fun v hv w hw e => by
      have hv' := add_I_ne_zero hv
      have hw' := add_I_ne_zero hw
      rw [cayley, cayley, div_eq_div_iff hv' hw'] at e
      have e' : (2 * I) * (v - w) = 0 := by linear_combination e
      exact sub_eq_zero.1 ((mul_eq_zero.1 e').resolve_left (mul_ne_zero two_ne_zero I_ne_zero)))
  exact (Canon.SurfaceOrientation.IsPositiveAt.preserves h).congr
    (Eventually.of_forall fun w => (toDisc_eq_cayley_discChart (g w)).symm)

/-- The whole surface as one embedded disc. -/
def whole : Canon.DiscEmbeddings orientation 1 :=
  ⟨⟨fun q => toDisc.symm q.2, toDisc.symm.continuous.comp continuous_snd⟩,
    toDisc.symm.isOpenEmbedding.comp
      (Homeomorph.uniqueProd (Fin 1) Canon.PlaneDisc).isOpenEmbedding,
    fun i z hz => by
      have hmem : (toDisc.symm ⟨z, hz⟩) ∈ pattern.discChart.source :=
        discChart_source.symm.subset (mem_univ _)
      have him := im_cayleySymm_pos ⟨z, hz⟩
      have hd : (1 : ℂ) - z ≠ 0 := one_sub_ne_zero ⟨z, hz⟩
      have hder : HasDerivAt (fun w : ℂ => I * (1 + w) / (1 - w)) (2 * I / (1 - z) ^ 2) z := by
        refine ((((hasDerivAt_id z).const_add 1).const_mul I).div
          ((hasDerivAt_id z).const_sub 1) hd).congr_deriv ?_
        simp only [id]
        ring
      refine ((pattern.isPositiveAt_discChart_symm_comp
        (f := fun w : ℂ => I * (1 + w) / (1 - w))
        (Canon.isPlaneOrientationPreservingAt_of_hasDerivAt hder
          (div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (pow_ne_zero 2 hd)) ?_)
        hder.continuousAt (gluingDisc_zero.symm.subset him))).congr ?_
      · exact ((isOpen_ne_fun (continuous_const.sub continuous_id) continuous_const).eventually_mem
          hd).mono fun w hw => (continuous_const.mul (continuous_const.add continuous_id)
            |>.continuousAt).div (continuous_const.sub continuous_id).continuousAt hw
      · refine (Metric.isOpen_ball.eventually_mem hz).mono fun w hw => ?_
        rw [Function.comp_apply, Canon.discToPlane, dif_pos hw]
        exact pattern.discChart_symm_apply ⟨_, gluingDisc_zero.symm.subset
          (im_cayleySymm_pos ⟨w, hw⟩)⟩⟩

theorem whole_apply (z : Canon.PlaneDisc) : whole.1 (0, z) = toDisc.symm z :=
  rfl

/-- The spaces of families of discs of the half plane are path connected. -/
instance pathConnectedSpace_discEmbeddings (r : ℕ) :
    PathConnectedSpace (Canon.DiscEmbeddings orientation r) :=
  Canon.pathConnectedSpace_discEmbeddings
    (Set.eq_univ_of_forall pattern.mem_manifoldInterior) orientation r

end FactorizationHomology.Bridge.HalfPlane
