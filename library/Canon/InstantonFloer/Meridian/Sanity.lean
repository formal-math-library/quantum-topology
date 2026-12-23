/-
Tests for meridian disks, balls away from a link, and the links with an arc that they give.
-/
import Canon.InstantonFloer.Meridian
import Canon.Knot.LinkingNumber
import Canon.Knot.Standard
import Canon.Lemmas.InstantonFloer.HopfBall
import Canon.Lemmas.InstantonFloer.MeridianDisk
import Canon.Lemmas.Knot.AmbientEquivalence
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SeifertDisc
import Canon.Lemmas.Knot.SingularCurves
import Canon.Lemmas.Knot.SplitExamples
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.FurtherProofs.SingularDetection.Disks

/-!
# Tests for `SingularInstanton.MeridianDisk`, `SingularInstanton.HopfBall` and their links

* The flat disk `w ↦ (1 + Re w, 0, -Im w)` is a meridian disk of the unknot of `ℝ³` at the point
  `(1, 0, 0)` with normal vector `(1, 0, 0)`; its link with an arc is the Hopf link, parametrized
  with linking number `1`, and the segment from `(1, 0, 0)` to `(2, 0, 0)`, so that `K♮` of the
  unknot is the Hopf link.  Its image in the 3-sphere is a meridian disk of the unknot of the
  3-sphere.
* No orientation is built in: a disk and its mirror image give the same unoriented link with the
  same arc, the new circle run through in opposite directions; for the flat disk the mirror image
  gives the Hopf link with linking number `-1`.
* Only the closed unit disk counts: the flat disk continued by a map of `ℂ` that is constant where
  `2 ≤ ‖w‖` is a meridian disk.  In the same way only the closed unit ball counts for a ball.
* What fails: the disk `w ↦ (1 + Re w, Im w, 0)` in the plane of the unknot is no meridian disk,
  nor is a flat disk with a dent, which is injective but not an immersion at one inner point; there
  is no meridian disk whose normal vector is tangent to the link or zero; the unit ball is not a
  ball away from the unknot, and a closed ball that touches itself is no ball either, nor is one
  that is flattened along its boundary sphere.
* Properties: a meridian disk is transverse to the link at its centre and meets the link only
  there; the arc starts at the basepoint with the normal vector as velocity and ends on the new
  circle.
* The choice of the disk does not matter: for a link of the 3-sphere, the links with arcs of two
  meridian disks at the same component correspond under an orientation-preserving diffeomorphism.
* Balls: the ball of radius `1/2` is a ball away from the unknot; for the identity of `ℝ³`, a ball
  away from the empty link, the circles `U`, `L` and the arc are the Hopf link and its segment
  scaled by `1/4`, and `U` and `L` have linking number `1`.
* The 3-sphere: both constructions commute with embeddings; the image of the flat disk under the
  inverse stereographic projection is a meridian disk of the unknot of the 3-sphere, and `U♮` is
  the Hopf link of the 3-sphere with the image of the segment; the image of the identity ball is
  a ball away from the empty link of the 3-sphere, and `∅♯` is isotopic to the Hopf link of the
  3-sphere.
-/

namespace SingularInstanton

namespace MeridianSanity

open scoped Manifold ContDiff
open Metric

noncomputable section

/-! ### The mirror image of a meridian disk -/

section Mirror

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {K : Knot.Link (𝓡 3) M n} {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)}

/-- The differential of the map `w ↦ D (conj w)` at `w₀` sends `u` to the image of `conj u` under
the differential of `D` at `conj w₀`. -/
theorem mfderiv_mirror_apply (D : MeridianDisk K i t v) (w₀ u : ℂ) {w₁ : ℂ}
    (hw : starRingEnd ℂ w₀ = w₁) :
    mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => D (starRingEnd ℂ w)) w₀ u =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D w₁ (starRingEnd ℂ u) := by
  subst hw
  have h : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => D (Complex.conjCLE w)) w₀ =
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D (Complex.conjCLE w₀)).comp
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    Knot.Link.mfderiv_comp_map_of_hasFDerivAt (D.mdifferentiableAt _)
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  exact congrArg (fun φ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ u) h

/-- The mirror image of a meridian disk `D` in its real axis: the disk `w ↦ D (conj w)`.  It has
the same points, the same centre, the same radius along the positive real axis and the same
normal vector as `D`, and its boundary circle is that of `D` run through in the opposite
direction. -/
def mirror (D : MeridianDisk K i t v) : MeridianDisk K i t v where
  toFun w := D (starRingEnd ℂ w)
  contMDiff' := D.contMDiff.comp Complex.conjCLE.contDiff.contMDiff
  mfderiv_injective' w hw := by
    intro u u' e
    rw [mfderiv_mirror_apply D w u rfl, mfderiv_mirror_apply D w u' rfl] at e
    exact (starRingEnd ℂ).injective
      (D.mfderiv_injective (w := starRingEnd ℂ w) (by rwa [RCLike.norm_conj]) e)
  injOn' w hw w' hw' e :=
    (starRingEnd ℂ).injective
      (D.injOn (by rwa [mem_closedBall_zero_iff, RCLike.norm_conj, ← mem_closedBall_zero_iff])
        (by rwa [mem_closedBall_zero_iff, RCLike.norm_conj, ← mem_closedBall_zero_iff]) e)
  apply_zero' := by
    rw [map_zero]
    exact D.apply_zero
  eq_zero_of_apply_eq' w hw j s h := by
    have h0 := D.eq_zero_of_apply_eq (w := starRingEnd ℂ w) (by rwa [RCLike.norm_conj]) h
    exact (map_eq_zero (starRingEnd ℂ)).1 h0
  mfderiv_ne' w := by
    rw [mfderiv_mirror_apply D 0 w (map_zero _)]
    exact D.mfderiv_ne _
  mfderiv_one' := by
    rw [mfderiv_mirror_apply D 0 1 (map_zero _), map_one]
    exact D.mfderiv_one

end Mirror

/-! ### The flat disk of the unknot -/

/-- The flat unit disk around `(1, 0, 0)` in the plane `y = 0`, which the unknot crosses
positively. -/
def flat (w : ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[1 + w.re, 0, -w.im]

/-- The flat disk is the standard disk of the unit ball, scaled by `4`. -/
theorem flat_eq (w : ℂ) : flat w = (4 : ℝ) • ballDisk w := by
  ext i
  fin_cases i <;> simp [flat, ballDisk] <;> ring

/-- The derivative of the flat disk is `u ↦ (Re u, 0, -Im u)` at every point. -/
theorem hasFDerivAt_flat (w : ℂ) : HasFDerivAt flat ((4 : ℝ) • ballDiskLinear) w := by
  have h : flat = (4 : ℝ) • ballDisk := funext flat_eq
  rw [h]
  exact (hasFDerivAt_ballDisk w).const_smul 4

/-- The values of the derivative of the flat disk. -/
theorem fderiv_flat_apply (w u : ℂ) : fderiv ℝ flat w u = !₂[u.re, 0, -u.im] := by
  rw [(hasFDerivAt_flat w).fderiv]
  ext i
  fin_cases i <;> simp [ballDiskLinear_apply] <;> ring

/-- The flat disk is smooth. -/
theorem contDiff_flat : ContDiff ℝ ∞ flat := by
  have h : flat = (4 : ℝ) • ballDisk := funext flat_eq
  rw [h]
  exact contDiff_ballDisk.const_smul (4 : ℝ)

/-- The flat disk is injective. -/
theorem flat_injective : Function.Injective flat := by
  intro w w' h
  have h0 : 1 + w.re = 1 + w'.re := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have h2 : -w.im = -w'.im := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  exact Complex.ext (by linarith) (neg_injective h2)

/-- The vector `(1, 0, 0)` as a tangent vector of `ℝ³` at the point `(1, 0, 0)` of the unknot:
it points away from the centre of the unknot. -/
def flatNormal : TangentSpace (𝓡 3) (Knot.unknot 0 0) :=
  (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))

/-- The flat disk as a meridian disk of the unknot of `ℝ³` at the point `(1, 0, 0)`, with normal
vector `(1, 0, 0)`. -/
def flatDisk : MeridianDisk Knot.unknot 0 0 flatNormal :=
  MeridianDisk.ofContDiff Knot.unknot 0 0 flat contDiff_flat
    (fun w _ u u' h => by
      rw [fderiv_flat_apply, fderiv_flat_apply] at h
      have h0 : u.re = u'.re := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      have h2 : -u.im = -u'.im := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
      exact Complex.ext h0 (neg_injective h2))
    (fun _ _ _ _ h => flat_injective h)
    (by
      show flat 0 = Knot.unknotCurve 0
      ext i
      fin_cases i <;> simp [flat, Knot.unknotCurve])
    (fun w hw j s h => by
      have h0 : 1 + w.re = Real.cos s := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      have h1 : (0 : ℝ) = Real.sin s := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
      have h2 : w.im = 0 :=
        neg_eq_zero.1 (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h)
      have h3 := Real.sin_sq_add_cos_sq s
      rw [← h1, ← h0] at h3
      have h4 : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
        have h5 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
        rw [Complex.sq_norm, Complex.normSq_apply] at h5
        nlinarith
      have h6 : w.re = 0 := by nlinarith
      exact Complex.ext h6 h2)
    (fun w h => by
      have hd : deriv (Knot.unknot 0) 0 = !₂[-Real.sin 0, Real.cos 0, 0] :=
        (Knot.hasDerivAt_unknotCurve 0).deriv
      rw [fderiv_flat_apply, hd] at h
      have h1 : (0 : ℝ) = Real.cos 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
      rw [Real.cos_zero] at h1
      norm_num at h1)
    flatNormal
    (by
      rw [fderiv_flat_apply]
      show (!₂[(1 : ℂ).re, 0, -(1 : ℂ).im] : EuclideanSpace ℝ (Fin 3)) = !₂[1, 0, 0]
      simp)

/-- The points of the flat disk. -/
theorem flatDisk_apply (w : ℂ) : flatDisk w = !₂[1 + w.re, 0, -w.im] := rfl

/-! ### The link with an arc of the flat disk -/

/-- `K♮` of the unknot, formed with the flat disk, is the Hopf link with its second circle run
through the other way: the new circle is `θ ↦ (1 + cos θ, 0, -sin θ)`. -/
theorem flatDisk_arcLink_link :
    flatDisk.arcLink.link = Knot.hopfLink.reorient ![false, true] := by
  refine Knot.Link.ext fun j θ => ?_
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · rw [MeridianDisk.arcLink_link_last]
    show flat (Complex.exp (θ * Complex.I)) = Knot.hopfCurve 1 (-θ)
    ext k
    fin_cases k <;>
      simp [flat, Knot.hopfCurve, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · rw [MeridianDisk.arcLink_link_castSucc]
    fin_cases j'
    show Knot.unknotCurve θ = Knot.hopfCurve 0 θ
    rw [Knot.hopfCurve_zero]

/-- The arc of the flat disk is the segment from `(1, 0, 0)` on the unknot to `(2, 0, 0)` on the
new circle. -/
theorem flatDisk_arcLink_arc (s : ℝ) : flatDisk.arcLink.arc s = !₂[1 + s, 0, 0] := by
  show flat (s : ℂ) = _
  ext k
  fin_cases k <;> simp [flat]

/-- The unknot and its meridian circle have linking number `1`. -/
theorem flatDisk_linkingNumber : flatDisk.arcLink.link.linkingNumber 0 1 = 1 := by
  rw [flatDisk_arcLink_link, Knot.Link.linkingNumber_reorient_of_ne _ (by decide),
    Knot.Link.linkingNumber_hopfLink (by decide), neg_neg]

/-- `K♮` of the unknot is not a trivial link. -/
theorem flatDisk_arcLink_link_not_isotopic_unlink :
    ¬ flatDisk.arcLink.link.IsotopicB (Knot.unlink 2) := by
  intro h
  have h1 := h.linkingNumber_eq 0 1
  rw [flatDisk_linkingNumber, Knot.Link.linkingNumber_unlink] at h1
  exact one_ne_zero h1

/-- The mirror image of the flat disk gives the Hopf link, with linking number `-1`. -/
theorem flatDisk_conj_arcLink_link : (mirror flatDisk).arcLink.link = Knot.hopfLink := by
  refine Knot.Link.ext fun j θ => ?_
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · rw [MeridianDisk.arcLink_link_last]
    show flat (starRingEnd ℂ (Complex.exp (θ * Complex.I))) = Knot.hopfCurve 1 θ
    ext k
    fin_cases k <;>
      simp [flat, Knot.hopfCurve, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · rw [MeridianDisk.arcLink_link_castSucc]
    fin_cases j'
    show Knot.unknotCurve θ = Knot.hopfCurve 0 θ
    rw [Knot.hopfCurve_zero]

/-- The flat disk exists: the unknot has a meridian disk at `(1, 0, 0)` with normal vector
`(1, 0, 0)` given by `w ↦ (1 + Re w, 0, -Im w)`, whose link is a Hopf link with linking number `1`
and whose arc is the segment `s ↦ (1 + s, 0, 0)`. -/
theorem exists_flatDisk :
    ∃ D : MeridianDisk Knot.unknot 0 0 flatNormal,
      (∀ w : ℂ, D w = !₂[1 + w.re, 0, -w.im]) ∧
        D.arcLink.link = Knot.hopfLink.reorient ![false, true] ∧
        D.arcLink.link.linkingNumber 0 1 = 1 ∧
        ∀ s : ℝ, D.arcLink.arc s = !₂[1 + s, 0, 0] :=
  ⟨flatDisk, flatDisk_apply, flatDisk_arcLink_link, flatDisk_linkingNumber, flatDisk_arcLink_arc⟩

/-- Near a point of the closed unit disk the map `w ↦ c(w) w` is the identity, where the factor
`c(w)` is `1` for `‖w‖ ^ 2 ≤ 3` and `0` for `4 ≤ ‖w‖ ^ 2`. -/
theorem smoothTransition_smul_eventuallyEq {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (fun u : ℂ => Real.smoothTransition (4 - ‖u‖ ^ 2) • u) =ᶠ[nhds w] id := by
  filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
    (hw.trans_lt (by norm_num : (1 : ℝ) < 3 / 2))] with u hu
  rw [Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg u]), one_smul, id]

/-- A meridian disk is constrained on the closed unit disk only: the flat disk of the unknot can be
continued by a map of `ℂ` that is constant where `2 ≤ ‖w‖`, hence neither injective nor an
immersion. -/
theorem exists_folded :
    ∃ D : MeridianDisk Knot.unknot 0 0 flatNormal,
      (∀ w : ℂ, ‖w‖ ≤ 1 → D w = !₂[1 + w.re, 0, -w.im]) ∧ ∀ w : ℂ, 2 ≤ ‖w‖ → D w = D 0 := by
  let c : ℂ → ℂ := fun u => Real.smoothTransition (4 - ‖u‖ ^ 2) • u
  have hc : ContDiff ℝ ∞ c :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))).smul contDiff_id
  have heq {w : ℂ} (hw : ‖w‖ ≤ 1) : (fun u => flatDisk (c u)) =ᶠ[nhds w] flatDisk :=
    (smoothTransition_smul_eventuallyEq hw).fun_comp flatDisk
  have h0 : ‖(0 : ℂ)‖ ≤ 1 := by simp
  refine ⟨{ toFun := fun u => flatDisk (c u)
            contMDiff' := flatDisk.contMDiff.comp hc.contMDiff
            mfderiv_injective' := fun w hw => ?_
            injOn' := flatDisk.injOn.congr fun w hw =>
              (heq (mem_closedBall_zero_iff.1 hw)).eq_of_nhds.symm
            apply_zero' := (heq h0).eq_of_nhds.trans flatDisk.apply_zero
            eq_zero_of_apply_eq' := fun w hw j s h =>
              flatDisk.eq_zero_of_apply_eq hw ((heq hw).eq_of_nhds.symm.trans h)
            mfderiv_ne' := fun w => ?_
            mfderiv_one' := ?_ }, fun w hw => (heq hw).eq_of_nhds, fun w hw => ?_⟩
  · rw [(heq hw).mfderiv_eq]
    exact flatDisk.mfderiv_injective hw
  · rw [(heq h0).mfderiv_eq]
    exact flatDisk.mfderiv_ne w
  · rw [(heq h0).mfderiv_eq]
    exact flatDisk.mfderiv_one
  · show flatDisk (Real.smoothTransition (4 - ‖w‖ ^ 2) • w) =
      flatDisk (Real.smoothTransition (4 - ‖(0 : ℂ)‖ ^ 2) • 0)
    rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_smul, smul_zero]

/-- The image of the flat disk in the 3-sphere: the unknot of the 3-sphere has a meridian
disk. -/
theorem nonempty_meridianDisk_unknot_toSphere :
    ∃ v : TangentSpace (𝓡 3) (Knot.unknot.toSphere 0 0),
      Nonempty (MeridianDisk Knot.unknot.toSphere 0 0 v) :=
  ⟨_, ⟨flatDisk.map Knot.stereoInv Knot.contMDiff_stereoInv Knot.stereoInv_injective
    Knot.mfderiv_stereoInv_injective⟩⟩

/-- The disk `w ↦ (1 + Re w, Im w, 0)` in the plane of the unknot is no meridian disk of the
unknot, whatever the normal vector: it meets the unknot again at `(1/2, √3/2, 0)`. -/
theorem not_exists_meridianDisk_in_plane :
    ¬ ∃ (v : TangentSpace (𝓡 3) (Knot.unknot 0 0)) (D : MeridianDisk Knot.unknot 0 0 v),
      ∀ w : ℂ, D w = !₂[1 + w.re, w.im, 0] := by
  rintro ⟨v, D, hD⟩
  have hw : ‖(⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ)‖ ≤ 1 := by
    have h1 : ‖(⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    nlinarith [norm_nonneg (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ)]
  have h : D (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ) = Knot.unknot 0 (Real.pi / 3) := by
    rw [hD]
    show _ = Knot.unknotCurve (Real.pi / 3)
    ext k
    fin_cases k <;> simp [Knot.unknotCurve, Real.cos_pi_div_three, Real.sin_pi_div_three]
    norm_num
  have h0 := congrArg Complex.re (D.eq_zero_of_apply_eq hw h)
  norm_num at h0

/-- The flat disk of the unknot with a dent is no meridian disk: the map
`x + iy ↦ x + i ((y - 1/2)³ + 1/8 + x² y)` of `ℂ` is injective, but its differential at `i/2` is
not, so the disk is not embedded there. -/
theorem not_exists_dented :
    ¬ ∃ D : MeridianDisk Knot.unknot 0 0 flatNormal, ∀ w : ℂ,
      D w = !₂[1 + w.re, 0, -((w.im - 1 / 2) ^ 3 + 1 / 8 + w.re ^ 2 * w.im)] := by
  rintro ⟨D, hD⟩
  have hc : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I (1 / 2 : ℝ) := by
    simpa using (hasDerivAt_id (1 / 2 : ℝ)).ofReal_comp.mul_const Complex.I
  have hd : HasDerivAt (fun s : ℝ => D ((s : ℂ) * Complex.I)) 0 (1 / 2 : ℝ) := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro k
    fin_cases k
    · simpa [hD] using hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)
    · simpa [hD] using hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)
    · have h3 : HasDerivAt (fun s : ℝ => -(s - 1 / 2) ^ 3) 0 (1 / 2) :=
        (((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2)).fun_pow 3).fun_neg.congr_deriv
          (by norm_num)
      simpa [hD] using h3
  have h := Knot.Link.mfderiv_comp_curve_apply_one (I := 𝓡 3) (D.mdifferentiableAt _) hc
  refine Complex.I_ne_zero (D.mfderiv_injective (w := ((1 / 2 : ℝ) : ℂ) * Complex.I) ?_
    (h.symm.trans ?_))
  · rw [norm_mul, Complex.norm_I, Complex.norm_real]
    norm_num
  · rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    exact (one_smul ℝ _).trans (map_zero _).symm

/-! ### Properties of every meridian disk -/

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {K : Knot.Link (𝓡 3) M n} {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)}

/-- A meridian disk is transverse to the link at its centre: the two tangent directions of the
disk and the velocity of the link are linearly independent, so that they span the tangent space
of the 3-manifold. -/
theorem linearIndependent_tangent (D : MeridianDisk K i t v) :
    LinearIndependent ℝ ![
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0 : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℂ),
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0 : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) Complex.I,
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ)] := by
  exact Knot.Link.linearIndependent_apply_one_apply_I (F := EuclideanSpace ℝ (Fin 3))
    (φ := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D 0) (D.mfderiv_injective (w := 0) (by simp)) D.mfderiv_ne

/-- The normal vector of a meridian disk is not a multiple of the velocity of the link: it is
not zero and not tangent to the link. -/
theorem normal_ne_smul (D : MeridianDisk K i t v) (c : ℝ) :
    v ≠ c • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) :=
  D.normal_ne_smul c

/-- There is no meridian disk whose normal vector is tangent to the link or zero. -/
theorem isEmpty_meridianDisk_smul (K : Knot.Link (𝓡 3) M n) (i : Fin n) (t c : ℝ) :
    IsEmpty (MeridianDisk K i t
      (c • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ))) :=
  ⟨fun D => D.normal_ne_smul c rfl⟩

/-- A meridian disk meets the link only at its centre. -/
theorem apply_mem_carrier_iff (D : MeridianDisk K i t v) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    D w ∈ K.carrier ↔ w = 0 := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
    obtain ⟨s, hs⟩ := hj
    exact D.eq_zero_of_apply_eq hw hs.symm
  · rintro rfl
    exact Set.mem_iUnion.2 ⟨i, t, D.apply_zero.symm⟩

/-- The link `K ⊔ L` of a meridian disk contains `K`, with its labels. -/
theorem arcLink_link_castSucc (D : MeridianDisk K i t v) (j : Fin n) (s : ℝ) :
    D.arcLink.link j.castSucc s = K j s := by
  rw [MeridianDisk.arcLink_link_castSucc]

/-- The new component of the link `K ⊔ L` is the boundary of the disk, run counterclockwise in
the parameter of the disk. -/
theorem arcLink_link_last (D : MeridianDisk K i t v) (θ : ℝ) :
    D.arcLink.link (Fin.last n) θ = D (Complex.exp (θ * Complex.I)) := by
  rw [MeridianDisk.arcLink_link_last]
  rfl

/-- The arc starts at the basepoint on `K`. -/
theorem arcLink_arc_zero (D : MeridianDisk K i t v) :
    D.arcLink.arc 0 = D.arcLink.link i.castSucc t := by
  rw [arcLink_link_castSucc, MeridianDisk.arcLink_arc, Complex.ofReal_zero]
  exact D.apply_zero

/-- The arc ends on the new circle. -/
theorem arcLink_arc_one (D : MeridianDisk K i t v) :
    D.arcLink.arc 1 = D.arcLink.link (Fin.last n) 0 := by
  rw [arcLink_link_last, MeridianDisk.arcLink_arc]
  simp

/-- The arc leaves the basepoint with the normal vector as its velocity. -/
theorem mfderiv_arcLink_arc_zero (D : MeridianDisk K i t v) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) D.arcLink.arc 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) = v :=
  (D.mfderiv_radius_apply_one 0 Complex.ofReal_zero).trans D.mfderiv_one

/-- A disk and its mirror image give the same link up to the direction of the new circle. -/
theorem conj_arcLink_link (D : MeridianDisk K i t v) :
    (mirror D).arcLink.link = D.arcLink.link.reorient (Fin.snoc (fun _ => false) true) := by
  refine Knot.Link.ext fun j θ => ?_
  refine Fin.lastCases ?_ (fun j => ?_) j
  · rw [Knot.Link.reorient_apply, Fin.snoc_last, Knot.Link.flip_true,
      MeridianDisk.arcLink_link_last, MeridianDisk.arcLink_link_last, MeridianDisk.circle_apply,
      MeridianDisk.circle_apply]
    show D (starRingEnd ℂ (Complex.exp (θ * Complex.I))) = _
    rw [← Complex.exp_conj]
    simp
  · rw [Knot.Link.reorient_apply, Fin.snoc_castSucc, Knot.Link.flip_false,
      MeridianDisk.arcLink_link_castSucc, MeridianDisk.arcLink_link_castSucc]

/-- The construction `K ↦ K ⊔ L` of unoriented links does not see the direction of the disk: a disk
and its mirror image give the same set of points and the same arc. -/
theorem conj_arcLink_unoriented (D : MeridianDisk K i t v) :
    (mirror D).arcLink.link.carrier = D.arcLink.link.carrier ∧
      ∀ s, (mirror D).arcLink.arc s = D.arcLink.arc s := by
  refine ⟨?_, fun s => ?_⟩
  · rw [conj_arcLink_link, Knot.Link.carrier_reorient]
  · rw [MeridianDisk.arcLink_arc, MeridianDisk.arcLink_arc]
    show D (starRingEnd ℂ (s : ℂ)) = _
    rw [Complex.conj_ofReal]

/-- The meridian circle construction commutes with embeddings of 3-manifolds. -/
theorem arcLink_map {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (D : MeridianDisk K i t v) (f : M → M')
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) (s : ℝ) :
    (D.map f hf hinj hd).arcLink.arc s = f (D.arcLink.arc s) ∧
      (D.map f hf hinj hd).arcLink.link = D.arcLink.link.map f hf hinj hd := by
  rw [MeridianDisk.arcLink_map]
  exact ⟨rfl, rfl⟩

end General

/-- The choice of the disk does not matter: for a link of the 3-sphere, two meridian disks at the
same component, with any basepoints and normal vectors, give links with arcs that correspond under
an orientation-preserving diffeomorphism, which carries the old components to themselves. -/
theorem exists_diffeomorph_arcLink {n : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i : Fin n} {t t' : ℝ}
    {v : TangentSpace (𝓡 3) (K i t)} {v' : TangentSpace (𝓡 3) (K i t')}
    (D : MeridianDisk K i t v) (D' : MeridianDisk K i t' v') :
    ∃ Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ ∧
      (∀ j, Ξ '' Set.range (D.arcLink.link j) = Set.range (D'.arcLink.link j)) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, Ξ (D.arcLink.arc s) = D'.arcLink.arc s := by
  obtain ⟨Ξ, ho, hK, hD⟩ := MeridianDisk.exists_diffeomorph_link (Knot.Link.IsotopicB.refl K) D D'
  have hn : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖(s : ℂ)‖ ≤ 1 := fun s hs => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hc : ∀ θ : ℝ, (starRingEnd ℂ) (Complex.exp (θ * Complex.I)) =
      Complex.exp ((-θ : ℝ) * Complex.I) := fun θ => by
    rw [← Complex.exp_conj]
    simp
  refine ⟨Ξ, ho, fun j => ?_, fun s hs => ?_⟩
  · rw [← Set.range_comp]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [MeridianDisk.arcLink_link_last, MeridianDisk.arcLink_link_last]
      rcases hD with h | h
      · exact congrArg Set.range (funext fun θ => h _ (Complex.norm_exp_ofReal_mul_I θ).le)
      · rw [← (Equiv.neg ℝ).surjective.range_comp (D'.circle 0)]
        exact congrArg Set.range (funext fun θ =>
          (h _ (Complex.norm_exp_ofReal_mul_I θ).le).trans (congrArg D' (hc θ)))
    · rw [MeridianDisk.arcLink_link_castSucc, MeridianDisk.arcLink_link_castSucc,
        ← (Equiv.addLeft t).surjective.range_comp, ← (Equiv.addLeft t').surjective.range_comp (K j)]
      exact congrArg Set.range (funext (hK j))
  · rcases hD with h | h
    · exact h _ (hn s hs)
    · exact (h _ (hn s hs)).trans (congrArg D' (Complex.conj_ofReal s))

/-! ### Balls away from a link -/

/-- The identity of `ℝ³`: the closed unit ball is a ball away from the empty link. -/
def idBall : HopfBall (Knot.trivialLink 0) where
  toFun := id
  contMDiff' := contMDiff_id
  mfderiv_injective' p _ := by
    rw [mfderiv_id]
    exact Function.injective_id
  injOn' := Set.injOn_id _
  apply_ne' _ _ j := j.elim0

/-- The points of the identity ball. -/
theorem idBall_apply (p : EuclideanSpace ℝ (Fin 3)) : idBall p = p := rfl

/-- The closed ball of radius `1/2` around the origin is a ball away from the unknot of `ℝ³`,
the unit circle of the plane `z = 0`. -/
def halfBall : HopfBall Knot.unknot where
  toFun p := (1 / 2 : ℝ) • p
  contMDiff' := (contDiff_const_smul (1 / 2 : ℝ)).contMDiff
  mfderiv_injective' p _ := by
    have h : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => (1 / 2 : ℝ) • q)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p :=
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt
    have h1 : (mfderiv (𝓡 3) (𝓡 3) (fun q : EuclideanSpace ℝ (Fin 3) => (1 / 2 : ℝ) • q) p :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
        (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
      mfderiv_eq_fderiv.trans h.fderiv
    rw [h1]
    exact smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)
  injOn' _ _ _ _ h := smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h
  apply_ne' p hp j s h := by
    have h1 : ‖(1 / 2 : ℝ) • p‖ = 1 := by
      rw [h]
      exact Knot.norm_unknotCurve s
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
    linarith

/-- The points of the ball of radius `1/2`. -/
theorem halfBall_apply (p : EuclideanSpace ℝ (Fin 3)) : halfBall p = (1 / 2 : ℝ) • p := rfl

/-- The unit ball is not a ball away from the unknot: it contains the unknot. -/
theorem not_exists_hopfBall_unknot_id :
    ¬ ∃ B : HopfBall Knot.unknot, ∀ p : EuclideanSpace ℝ (Fin 3), B p = p := by
  rintro ⟨B, hB⟩
  refine B.apply_ne (p := Knot.unknotCurve 0) ?_ 0 0 ?_
  · rw [Knot.norm_unknotCurve]
  · rw [hB]
    rfl

/-- A closed ball that touches itself is not a ball away from the empty link: the local
diffeomorphism `(x, y, z) ↦ (e^y cos πx, e^y sin πx, z)` of `ℝ³` is injective on the open unit
ball, but sends `(1, 0, 0)` and `(-1, 0, 0)` to the same point. -/
theorem not_exists_selfTouching :
    ¬ ∃ B : HopfBall (Knot.trivialLink 0), ∀ p : EuclideanSpace ℝ (Fin 3),
      B p = !₂[Real.exp (p 1) * Real.cos (Real.pi * p 0),
        Real.exp (p 1) * Real.sin (Real.pi * p 0), p 2] := by
  rintro ⟨B, hB⟩
  have h : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) = !₂[-1, 0, 0] := by
    refine B.injOn ?_ ?_ ?_
    · simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    · simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    · rw [hB, hB]
      simp
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  norm_num at h0

/-- A closed ball that is flattened along its boundary sphere is no ball: the smooth map
`p ↦ (3 - ‖p‖²) p` is injective on the closed unit ball and an immersion inside, but its
differential kills the radial direction where `‖p‖ = 1`. -/
theorem not_exists_flattened :
    ¬ ∃ B : HopfBall (Knot.trivialLink 0), ∀ p : EuclideanSpace ℝ (Fin 3),
      B p = (3 - ‖p‖ ^ 2) • p := by
  rintro ⟨B, hB⟩
  let p : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hp : ‖p‖ = 1 := by simp [p]
  have h : HasFDerivAt (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      ((3 - ‖p‖ ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
        (-(2 • innerSL ℝ p)).smulRight p) p := by
    rw [funext hB]
    exact ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_sub 3).smul (hasFDerivAt_id p)
  refine one_ne_zero (hp.symm.trans (norm_eq_zero.2 (B.mfderiv_injective hp.le ?_)))
  rw [mfderiv_eq_fderiv, h.fderiv]
  refine Eq.trans (b := (0 : EuclideanSpace ℝ (Fin 3))) ?_ (map_zero _).symm
  show (3 - ‖p‖ ^ 2) • p + (-(2 • inner ℝ p p)) • p = (0 : EuclideanSpace ℝ (Fin 3))
  rw [real_inner_self_eq_norm_sq, hp, ← add_smul]
  norm_num

/-- A ball is constrained on the closed unit ball only: the identity of the unit ball can be
continued by a map of `ℝ³` that is zero where `2 ≤ ‖p‖`, hence neither injective nor an
immersion. -/
theorem exists_folded_ball :
    ∃ B : HopfBall (Knot.trivialLink 0),
      (∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ ≤ 1 → B p = p) ∧ ∀ p, 2 ≤ ‖p‖ → B p = 0 := by
  let c : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p => Real.smoothTransition (4 - ‖p‖ ^ 2) • p
  have hc : ContDiff ℝ ∞ c :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))).smul contDiff_id
  have heq {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ 1) : c =ᶠ[nhds p] id := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
      (hp.trans_lt (by norm_num : (1 : ℝ) < 3 / 2))] with q hq
    show Real.smoothTransition (4 - ‖q‖ ^ 2) • q = q
    rw [Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg q]), one_smul]
  refine ⟨{ toFun := c
            contMDiff' := hc.contMDiff
            mfderiv_injective' := fun p hp => ?_
            injOn' := (Set.injOn_id _).congr fun p hp =>
              (heq (mem_closedBall_zero_iff.1 hp)).eq_of_nhds.symm
            apply_ne' := fun _ _ j => j.elim0 }, fun p hp => (heq hp).eq_of_nhds, fun p hp => ?_⟩
  · rw [(heq hp).mfderiv_eq]
    exact idBall.mfderiv_injective hp
  · show Real.smoothTransition (4 - ‖p‖ ^ 2) • p = 0
    rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_smul]

section Ball

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {K : Knot.Link (𝓡 3) M n}

/-- A ball away from a link contains no point of the link. -/
theorem apply_not_mem_carrier (B : HopfBall K) {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ 1) :
    B p ∉ K.carrier := by
  intro h
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
  obtain ⟨s, hs⟩ := hj
  exact B.apply_ne hp j s hs.symm

/-- The link `K ⊔ H` with its arc is the link with an arc of the meridian disk, at the basepoint
of `U`, of the link `K ⊔ U`: the unreduced construction is the reduced one applied to
`K ⊔ U`. -/
theorem ball_arcLink_eq (B : HopfBall K) : B.arcLink = B.meridianDisk.arcLink := rfl

/-- The link `K ⊔ H` contains `K`, with its labels. -/
theorem ball_arcLink_link_castSucc_castSucc (B : HopfBall K) (j : Fin n) (s : ℝ) :
    B.arcLink.link j.castSucc.castSucc s = K j s := by
  show B.meridianDisk.arcLink.link j.castSucc.castSucc s = K j s
  rw [MeridianDisk.arcLink_link_castSucc, HopfBall.link_castSucc]

/-- The next component of `K ⊔ H` is the circle `U`, the image of the round circle of radius
`1/4` in the plane `z = 0`. -/
theorem ball_arcLink_link_castSucc_last (B : HopfBall K) (θ : ℝ) :
    B.arcLink.link (Fin.last n).castSucc θ = B !₂[Real.cos θ / 4, Real.sin θ / 4, 0] := by
  show B.meridianDisk.arcLink.link (Fin.last n).castSucc θ = _
  rw [MeridianDisk.arcLink_link_castSucc, HopfBall.link_last]
  rfl

/-- The last component of `K ⊔ H` is the circle `L`, the image of the round circle of radius
`1/4` around `(1/4, 0, 0)` in the plane `y = 0`. -/
theorem ball_arcLink_link_last (B : HopfBall K) (θ : ℝ) :
    B.arcLink.link (Fin.last (n + 1)) θ =
      B !₂[(1 + Real.cos θ) / 4, 0, -Real.sin θ / 4] := by
  show B.meridianDisk.arcLink.link (Fin.last (n + 1)) θ = _
  rw [MeridianDisk.arcLink_link_last]
  show B (ballDisk (Complex.exp (θ * Complex.I))) = _
  rw [ballDisk_exp]

/-- The arc of `K ⊔ H` is the image of the segment from `(1/4, 0, 0)` on `U` to `(1/2, 0, 0)`
on `L`. -/
theorem ball_arcLink_arc (B : HopfBall K) (s : ℝ) :
    B.arcLink.arc s = B !₂[(1 + s) / 4, 0, 0] := by
  show B (ballDisk (s : ℂ)) = _
  congr 1
  ext k
  fin_cases k <;> simp [ballDisk]

end Ball

/-- For the identity ball the circles `U` and `L` are the two circles of the Hopf link, the second
one run through the other way, scaled by `1/4`: the link `H` is a Hopf link. -/
theorem idBall_arcLink_link (i : Fin 2) (θ : ℝ) :
    idBall.arcLink.link i θ = (1 / 4 : ℝ) • Knot.hopfLink.reorient ![false, true] i θ := by
  fin_cases i
  · show idBall.arcLink.link (Fin.last 0).castSucc θ = (1 / 4 : ℝ) • Knot.hopfCurve 0 θ
    rw [ball_arcLink_link_castSucc_last, idBall_apply]
    ext k
    fin_cases k <;> simp [Knot.hopfCurve] <;> ring
  · show idBall.arcLink.link (Fin.last 1) θ = (1 / 4 : ℝ) • Knot.hopfCurve 1 (-θ)
    rw [ball_arcLink_link_last, idBall_apply]
    ext k
    fin_cases k <;> simp [Knot.hopfCurve] <;> ring

/-- For the identity ball the arc is the segment from `(1/4, 0, 0)` to `(1/2, 0, 0)`. -/
theorem idBall_arcLink_arc (s : ℝ) : idBall.arcLink.arc s = !₂[(1 + s) / 4, 0, 0] := by
  rw [ball_arcLink_arc, idBall_apply]

/-- For the identity ball the normal vector at the basepoint `(1/4, 0, 0)` of `U` is
`(1/4, 0, 0)`: it points away from the centre of the ball. -/
theorem idBall_normal : (idBall.normal : EuclideanSpace ℝ (Fin 3)) = !₂[1 / 4, 0, 0] := by
  have h1 := idBall.mfderiv_comp_ballDisk_apply 0 (1 : ℂ) ballDisk_zero
  have h2 : (mfderiv (𝓡 3) (𝓡 3) idBall (ballCircle 0) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := mfderiv_id
  have h3 : (ballDiskLinear (1 : ℂ) : EuclideanSpace ℝ (Fin 3)) = !₂[1 / 4, 0, 0] := by
    rw [ballDiskLinear_apply]
    ext k
    fin_cases k <;> simp
  exact h1.trans ((congrArg (fun φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
    φ (ballDiskLinear (1 : ℂ))) h2).trans h3)

/-! ### The 3-sphere -/

/-- The scaling of `ℝ³` by `1/4`, as a linear automorphism. -/
def quarter : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 4 : ℝ) (by norm_num))

theorem quarter_apply (p : EuclideanSpace ℝ (Fin 3)) : quarter p = (1 / 4 : ℝ) • p := rfl

/-- For the identity ball the two circles `U` and `L` form a link that is isotopic to the Hopf
link with linking number `1`: it is that link scaled by `1/4`, and a scaling by a positive factor
carries a link to an isotopic one. -/
theorem idBall_arcLink_link_isotopic :
    idBall.arcLink.link.IsotopicB (Knot.hopfLink.reorient ![false, true]) := by
  have h : idBall.arcLink.link = (Knot.hopfLink.reorient ![false, true]).mapEquiv quarter :=
    Knot.Link.ext fun i θ => idBall_arcLink_link i θ
  rw [h]
  refine Knot.Link.isotopic_mapEquiv_of_det_pos _ _ ?_
  have e : ((quarter : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (1 / 4 : ℝ) • LinearMap.id := LinearMap.ext fun p => rfl
  rw [ContinuousLinearMap.det, e, LinearMap.det_smul, LinearMap.det_id, mul_one]
  positivity

/-- In the coordinates of the identity ball the circles `U` and `L` have linking number `1`, the
sign that orients the meridian of an oriented link. -/
theorem idBall_linkingNumber : idBall.arcLink.link.linkingNumber 0 1 = 1 := by
  rw [idBall_arcLink_link_isotopic.linkingNumber_eq,
    Knot.Link.linkingNumber_reorient_of_ne _ (by decide),
    Knot.Link.linkingNumber_hopfLink (by decide), neg_neg]

/-- The identity ball exists, with the values of its arc and of its circle `L`: the arc ends at
`(1/2, 0, 0)`, and `L` passes through `(1/4, 0, -1/4)` a quarter of the way round, so that its
linking number with `U` is `1`. -/
theorem exists_idBall :
    ∃ B : HopfBall (Knot.trivialLink 0), (∀ p : EuclideanSpace ℝ (Fin 3), B p = p) ∧
      B.arcLink.arc 1 = !₂[1 / 2, 0, 0] ∧
      B.arcLink.link (Fin.last 1) (Real.pi / 2) = !₂[1 / 4, 0, -(1 / 4)] ∧
      B.arcLink.link.linkingNumber 0 1 = 1 := by
  refine ⟨idBall, idBall_apply, ?_, ?_, idBall_linkingNumber⟩
  · rw [idBall_arcLink_arc]
    norm_num
  · rw [ball_arcLink_link_last, idBall_apply]
    simp [neg_div]

/-- The construction `K ↦ K ⊔ H` commutes with embeddings of 3-manifolds. -/
theorem ball_arcLink_map {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] [T2Space M'] {n : ℕ}
    {K : Knot.Link (𝓡 3) M n}
    (B : HopfBall K) (f : M → M') (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x))
    (s : ℝ) :
    (B.map f hf hinj hd).arcLink.arc s = f (B.arcLink.arc s) ∧
      (B.map f hf hinj hd).arcLink.link = B.arcLink.link.map f hf hinj hd := by
  rw [HopfBall.arcLink_map]
  exact ⟨rfl, rfl⟩

/-- The identity ball carried to the 3-sphere by the inverse stereographic projection: a ball
away from the empty link of the 3-sphere. -/
def sphereBall : HopfBall (Knot.trivialLink 0).toSphere :=
  idBall.map Knot.stereoInv Knot.contMDiff_stereoInv Knot.stereoInv_injective
    Knot.mfderiv_stereoInv_injective

/-- The points of the ball in the 3-sphere. -/
theorem sphereBall_apply (p : EuclideanSpace ℝ (Fin 3)) : sphereBall p = Knot.stereoInv p := rfl

/-- The empty link of the 3-sphere: the link `∅♯ = H` of the ball is isotopic to the Hopf link
of the 3-sphere with linking number `1`. -/
theorem sphereBall_arcLink_link_isotopic :
    sphereBall.arcLink.link.IsotopicB (Knot.hopfLink.reorient ![false, true]).toSphere := by
  have h : sphereBall.arcLink.link = idBall.arcLink.link.toSphere :=
    (ball_arcLink_map idBall Knot.stereoInv Knot.contMDiff_stereoInv Knot.stereoInv_injective
      Knot.mfderiv_stereoInv_injective 0).2
  rw [h]
  exact idBall_arcLink_link_isotopic.map Knot.stereoInv Knot.contMDiff_stereoInv
    Knot.stereoInv_injective Knot.mfderiv_stereoInv_injective

/-- The arc of the link `∅♯` in the 3-sphere is the image of the segment from `(1/4, 0, 0)` to
`(1/2, 0, 0)`. -/
theorem sphereBall_arcLink_arc (s : ℝ) :
    sphereBall.arcLink.arc s = Knot.stereoInv !₂[(1 + s) / 4, 0, 0] := by
  have h : sphereBall.arcLink.arc s = Knot.stereoInv (idBall.arcLink.arc s) :=
    (ball_arcLink_map idBall Knot.stereoInv Knot.contMDiff_stereoInv Knot.stereoInv_injective
      Knot.mfderiv_stereoInv_injective s).1
  rw [h, idBall_arcLink_arc]

/-- The empty link of the 3-sphere has a ball away from it, and the link with an arc of the
ball is a Hopf link: its two circles form a link isotopic to the Hopf link of the 3-sphere. -/
theorem exists_hopfBall_sphere :
    ∃ B : HopfBall (Knot.trivialLink 0).toSphere,
      B.arcLink.link.IsotopicB (Knot.hopfLink.reorient ![false, true]).toSphere :=
  ⟨sphereBall, sphereBall_arcLink_link_isotopic⟩

/-- The image of the flat disk in the 3-sphere is a meridian disk of the unknot of the 3-sphere:
the link `U♮` is the Hopf link of the 3-sphere, and its arc is the image of the segment from
`(1, 0, 0)` to `(2, 0, 0)`. -/
theorem exists_meridianDisk_unknot_toSphere :
    ∃ (v : TangentSpace (𝓡 3) (Knot.unknot.toSphere 0 0))
      (D : MeridianDisk Knot.unknot.toSphere 0 0 v),
      D.arcLink.link = (Knot.hopfLink.reorient ![false, true]).toSphere ∧
        ∀ s : ℝ, D.arcLink.arc s = Knot.stereoInv !₂[1 + s, 0, 0] := by
  refine ⟨_, flatDisk.map Knot.stereoInv Knot.contMDiff_stereoInv Knot.stereoInv_injective
    Knot.mfderiv_stereoInv_injective, ?_, fun s => ?_⟩
  · exact (arcLink_map flatDisk Knot.stereoInv Knot.contMDiff_stereoInv Knot.stereoInv_injective
      Knot.mfderiv_stereoInv_injective 0).2.trans
        (congrArg Knot.Link.toSphere flatDisk_arcLink_link)
  · exact (arcLink_map flatDisk Knot.stereoInv Knot.contMDiff_stereoInv Knot.stereoInv_injective
      Knot.mfderiv_stereoInv_injective s).1.trans
        (congrArg Knot.stereoInv (flatDisk_arcLink_arc s))

end

end MeridianSanity

end SingularInstanton
