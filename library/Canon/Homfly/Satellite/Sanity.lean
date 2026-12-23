/-
Tests for tubular families along framed links.
-/
import Canon.Homfly.Satellite
import Canon.Lemmas.Homfly.Satellite.CoreExamples
import Canon.Lemmas.Homfly.Satellite.TubeUnique

/-!
# Tests for tubes for satellites

The thickened annulus is a tube of its own core circle with the vertical framing, also after
adding a multiple of the velocity to the framing and after changing the map outside the
thickened annulus. It is none for the opposite framing or the
opposite orientation of the core, and a map reversing the orientation of space is none either.
The tubes of a family do not meet, and they come in the order of the components.
Every framed link has a tubular family, and all of them give one satellite map.
-/

namespace Homfly.SatelliteSanity

noncomputable section

open Set Manifold
open Braid.ClosedBraid (cyl)

lemma fderiv_id_vertical (θ : ℝ) :
    fderiv ℝ ((![id] : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) 0)
      (cyl (3 / 2, 0) θ) vertical = vertical := by
  simp

/-- The identity is the tube of the core circle, whatever positive multiple of the vertical
vector and whatever multiple of the velocity make up the framing. -/
theorem core_tubular :
    ∀ (a : ℝˣ) (b : ℝ), 0 < (a : ℝ) → IsTubularFamily (coreLink 1 a b) ![id] := by
  intro a b ha
  refine ⟨⟨fun i => ?_, fun i p _ => ?_, fun i j p _ q _ e => ⟨Subsingleton.elim _ _, ?_⟩,
    fun i p _ => by simp [thickening]⟩, fun i t => ⟨?_, ?_⟩⟩
  · fin_cases i
    exact contDiffOn_id
  · fin_cases i
    exact Manifold.Orientation.preservesAt_id _ _
  · fin_cases i
    fin_cases j
    exact e
  · fin_cases i
    simp [coreLink_toFun]
  · refine ⟨(a : ℝ)⁻¹, -((a : ℝ)⁻¹ * b), inv_pos.2 ha, ?_⟩
    fin_cases i
    simp only [Fin.zero_eta, fderiv_id_vertical]
    rw [coreLink_framing, show (coreLink 1 a b).toFun 0 = fun t => cyl (3 / 2, 0) (1 * t) from
      funext fun t => by rw [coreLink_toFun]; simp, (hasDerivAt_core 1 t).deriv]
    simp [smul_add, smul_smul]

open Classical in
/-- The values off the thickened annulus play no part: the identity there, continued by `0`, is
still a tube of the core circle. -/
theorem core_tubular_restrict : IsTubularFamily (coreLink 1 1 0)
    ![(thickening Annulus.region).piecewise id 0] := by
  have h := core_tubular 1 0 (by simp)
  have he : ∀ i : Fin 1, ∀ p ∈ thickening Annulus.region,
      (![(thickening Annulus.region).piecewise id 0] :
        Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) i =ᶠ[nhds p]
      (![id] : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) i := by
    intro i p hp
    fin_cases i
    filter_upwards [(isOpen_thickening _).mem_nhds hp] with q hq
    simp [hq]
  refine ⟨⟨fun i => ?_, fun i p hp => ?_, fun i j p hp q hq e => ?_, fun i p _ => by
    simp [thickening]⟩, fun i t => ?_⟩
  · exact (h.1.contDiffOn i).congr fun p hp => (he i p hp).eq_of_nhds
  · rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, (he i p hp).fderiv_eq,
      ← Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
    exact h.1.preservesAt i p hp
  · rw [(he i p hp).eq_of_nhds, (he j q hq).eq_of_nhds] at e
    exact h.1.eq_imp i j p hp q hq e
  · rw [(he i _ (mem_thickening_core t)).eq_of_nhds, (he i _ (mem_thickening_core t)).fderiv_eq]
    exact h.2 i t

/-- It is no tube when the framing points down. -/
theorem not_downward : ¬ IsTubularFamily (coreLink 1 (-1) 0) ![id] := by
  rintro ⟨-, h⟩
  obtain ⟨-, e, b, he, h⟩ := h 0 0
  rw [fderiv_id_vertical, coreLink_framing, show (coreLink 1 (-1) 0).toFun 0 =
    fun t => cyl (3 / 2, 0) (1 * t) from funext fun t => by rw [coreLink_toFun]; simp,
    (hasDerivAt_core 1 0).deriv] at h
  have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
  simp [coreVelocity, vertical] at this
  linarith

/-- It is no tube of the core circle run clockwise. -/
theorem not_reversed : ¬ IsTubularFamily (coreLink (-1) 1 0) ![id] := by
  rintro ⟨-, h⟩
  have h1 := (h 0 (Real.pi / 2)).1
  have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h1
  simp [coreLink_toFun, cyl] at this
  norm_num at this

/-- Two copies of the same tube meet. -/
theorem not_double (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 2) :
    ¬ IsTubularFamily L ![id, id] := by
  rintro ⟨h, -⟩
  refine absurd (h.eq_imp 0 1 (cyl (3 / 2, 0) 0) ?_ (cyl (3 / 2, 0) 0) ?_ rfl).1 (by decide) <;>
    exact mem_thickening_core 0

/-- The core circle with a framing that makes one full turn round it. -/
def twistedCore : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 where
  toLink := (coreLink 1 1 0).toLink
  framing _ t := !₂[Real.sin t * Real.cos t, Real.sin t * Real.sin t, Real.cos t]
  contDiff_framing' _ := by
    rw [contDiff_euclidean]
    intro k
    fin_cases k <;> simp <;> fun_prop
  periodic_framing' _ t := by
    ext k
    fin_cases k <;> simp
  not_tangent' i t c h := by
    rw [show (coreLink 1 1 0).toFun i = fun t => cyl (3 / 2, 0) (1 * t) from
      funext fun t => by rw [coreLink_toFun]; simp, (hasDerivAt_core 1 t).deriv] at h
    have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
    have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h
    have h2 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
    simp [coreVelocity] at h0 h1 h2
    have hs := Real.sin_sq_add_cos_sq t
    rw [h2, mul_zero, mul_zero] at h1
    rw [h2] at hs
    nlinarith

/-- The identity is no tube of it: the vertical direction has to follow the framing all the way
round, not only at one point. -/
theorem not_twisted : ¬ IsTubularFamily twistedCore ![id] := by
  rintro ⟨-, h⟩
  obtain ⟨-, e, b, he, h⟩ := h 0 (Real.pi / 2)
  rw [fderiv_id_vertical, show twistedCore.toFun 0 = fun t => cyl (3 / 2, 0) (1 * t) from
    funext fun t => by simp [twistedCore, coreLink_toFun], (hasDerivAt_core 1 _).deriv] at h
  have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
  simp [twistedCore, coreVelocity, vertical] at this

/-- The multiples of the framing and of the velocity may change along the component: the identity is
a tube of the core circle with a framing whose length and whose lean along the circle change. -/
theorem leaning_tubular : IsTubularFamily leaningCore ![id] := by
  refine ⟨(core_tubular 1 0 (by simp)).1, fun i t => ⟨?_, ?_⟩⟩
  · fin_cases i
    simp [leaningCore, coreLink_toFun]
  · have hp : 0 < 2 + Real.cos t := by linarith [Real.neg_one_le_cos t]
    refine ⟨(2 + Real.cos t)⁻¹, -((2 + Real.cos t)⁻¹ * Real.sin t), inv_pos.2 hp, ?_⟩
    fin_cases i
    simp only [Fin.zero_eta, fderiv_id_vertical]
    rw [show leaningCore.toFun 0 = fun t => cyl (3 / 2, 0) (1 * t) from
      funext fun t => by simp [leaningCore, coreLink_toFun], (hasDerivAt_core 1 t).deriv]
    simp [leaningCore, smul_add, smul_smul, inv_mul_cancel₀ hp.ne']

lemma fderiv_translate_vertical (v p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun q => v + q) p vertical = vertical := by
  rw [fderiv_const_add]
  simp

/-- The tubes of a family do not meet: of two core circles, one above the other, each has a tube,
the thickened annulus and its translate, but the two tubes meet. -/
theorem not_overlapping : ¬ IsTubularFamily (twoCores vertical cyl_core_ne_vertical_add)
    fun i p => (![0, vertical] : Fin 2 → EuclideanSpace ℝ (Fin 3)) i + p := by
  rintro ⟨h, -⟩
  have hv : vertical + cyl (3 / 2, 0) 0 ∈ thickening Annulus.region := by
    have : shadow (vertical + cyl (3 / 2, 0) 0) = shadow (cyl (3 / 2, 0) 0) := by
      simp [shadow, vertical]
    exact mem_preimage.2 (this ▸ mem_thickening_core 0)
  exact absurd (h.eq_imp 0 1 _ hv _ (mem_thickening_core 0) (by simp)).1 (by decide)

/-- The tubes are numbered as the components: the thickened annulus and its translate to the side
are tubes of the core circle and of its translate, in this order and not in the other. -/
theorem twoCores_sideways :
    IsTubularFamily (twoCores sideways cyl_core_ne_sideways_add)
        (fun i p => (![0, sideways] : Fin 2 → EuclideanSpace ℝ (Fin 3)) i + p) ∧
      ¬ IsTubularFamily (twoCores sideways cyl_core_ne_sideways_add)
        fun i p => (![sideways, 0] : Fin 2 → EuclideanSpace ℝ (Fin 3)) i + p := by
  refine ⟨⟨isEmbeddingFamily_translate _ fun i j p hp q hq h => ?_, fun i t =>
    ⟨rfl, 1, 0, one_pos, ?_⟩⟩, fun ⟨_, h⟩ => ?_⟩
  · fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa using h.symm) (sideways_add_ne hq hp)
    · exact absurd (by simpa using h) (sideways_add_ne hp hq)
    · rfl
  · rw [fderiv_translate_vertical]
    simp [twoCores]
  · have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) (h 0 0).1
    simp [twoCores, sideways] at this

/-- Tubes preserve the orientation: the radial reflection of three-space in the cylinder over the
core circle keeps the core with its orientation and the vertical direction along it, but is no
tube of it. -/
theorem not_radial_mirror : ¬ IsTubularFamily (coreLink 1 1 0)
    ![fun p : EuclideanSpace ℝ (Fin 3) => !₂[(3 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - 1) * p 0,
      (3 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - 1) * p 1, p 2]] := by
  rintro ⟨h, -⟩
  set E := fun p : EuclideanSpace ℝ (Fin 3) => !₂[(3 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - 1) * p 0,
      (3 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - 1) * p 1, p 2] with hE
  set q : EuclideanSpace ℝ (Fin 3) := cyl (3 / 2, 0) 0 with hqd
  have hq : q ∈ thickening Annulus.region := mem_thickening_core 0
  have hd : HasFDerivAt E (fderiv ℝ E q) q :=
    (((h.contDiffOn 0).contDiffAt ((isOpen_thickening _).mem_nhds hq)).differentiableAt
      (by simp)).hasFDerivAt
  have hdet := h.preservesAt 0 q hq
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos] at hdet
  have hcol : ∀ (j i : Fin 3) (c : ℝ),
      HasDerivAt (fun s : ℝ => E (q + s • EuclideanSpace.single j (1 : ℝ)) i) c 0 →
        fderiv ℝ E q (EuclideanSpace.single j (1 : ℝ)) i = c := by
    intro j i c hw
    have hl : HasDerivAt (fun s : ℝ => q + s • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single j (1 : ℝ))).const_add q
    have he := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((show HasFDerivAt E (fderiv ℝ E q) (q + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) by
        simpa using hd).comp_hasDerivAt (0 : ℝ) hl)
    exact he.unique hw
  have hv : q = !₂[3 / 2, 0, 0] := by
    ext i
    fin_cases i <;> simp [hqd, cyl]
  have h00 : fderiv ℝ E q (EuclideanSpace.single 0 1) 0 = -1 :=
    hcol 0 0 _ (((hasDerivAt_id (0 : ℝ)).const_add (3 / 2 : ℝ)).const_sub 3
      |>.congr_of_eventuallyEq (by
        filter_upwards [eventually_gt_nhds (show (-3 / 2 : ℝ) < 0 by norm_num)] with s hs
        have : (0 : ℝ) < 3 / 2 + s := by linarith
        simp [hE, hv, Real.sqrt_sq this.le, sub_mul, div_mul_cancel₀ _ this.ne']))
  have h10 : fderiv ℝ E q (EuclideanSpace.single 0 1) 1 = 0 :=
    hcol 0 1 _ (by simpa [hE, hv] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have h20 : fderiv ℝ E q (EuclideanSpace.single 0 1) 2 = 0 :=
    hcol 0 2 _ (by simpa [hE, hv] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have h21 : fderiv ℝ E q (EuclideanSpace.single 1 1) 2 = 0 :=
    hcol 1 2 _ (by simpa [hE, hv] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have h22 : fderiv ℝ E q (EuclideanSpace.single 2 1) 2 = 1 :=
    hcol 2 2 _ (by simpa [hE, hv] using hasDerivAt_id' (0 : ℝ))
  have h11 : fderiv ℝ E q (EuclideanSpace.single 1 1) 1 = 1 := by
    refine hcol 1 1 _ ?_
    have hf : DifferentiableAt ℝ (fun s : ℝ => 3 / Real.sqrt ((3 / 2) ^ 2 + s ^ 2) - 1) 0 := by
      have : ((3 : ℝ) / 2) ^ 2 + (0 : ℝ) ^ 2 ≠ 0 := by norm_num
      fun_prop (disch := norm_num)
    have := hf.hasDerivAt.fun_mul (hasDerivAt_id' (0 : ℝ))
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => by simp [hE, hv])
    norm_num [show Real.sqrt 9 = 3 from (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2 (by norm_num),
      show Real.sqrt 4 = 2 from (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2 (by norm_num)]
  simp [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply,
    h00, h10, h20, h21, h22, h11] at hdet
  norm_num at hdet

/-- Every framed link has a tubular family. -/
theorem exists_tubes {k : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ E, IsTubularFamily L E :=
  exists_isTubularFamily L

/-- The satellite map does not depend on the tubular family. -/
theorem tubes_unique {k : ℕ} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k}
    {E E' : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsTubularFamily L E) (hE' : IsTubularFamily L E') {R : Type*} [CommRing R] (x v : Rˣ)
    (z : R) : ClosedSkein.pushMap hE.isEmbeddingFamily x v z =
      ClosedSkein.pushMap hE'.isEmbeddingFamily x v z :=
  IsTubularFamily.pushMap_eq hE hE' x v z

end

end Homfly.SatelliteSanity
