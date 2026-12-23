/-
A round circle far from the trefoil of the 3-sphere, seen through a surgery on the trefoil: it
becomes a zero-framed knot of a manifold which is not simply connected.
-/
import Canon.Lemmas.DehnSurgery.FarCircle
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.Manifold3.TrivialSurgery

/-!
# A far circle and a surgery on the trefoil

The link `DehnSurgery.farTrefoil` of the 3-sphere has two components: the image of the round
circle of radius `1` with centre `(6, 0, 0)` of `ℝ³`, and the trefoil `T(2, 3)` on the Clifford
torus.  Its tube `DehnSurgery.farTrefoilTube k` is the exponential tube of radius `1 / 2` around
the far circle and the tube of the trefoil twisted `k` times with respect to the Clifford torus.
The tubes of the trefoil lie in the region `|w|² < 2 |z|²` of the sphere and everything near the
far circle in the region `2 |z|² ≤ |w|²`, so the two do not meet.

## Main results

* `DehnSurgery.isAlgebraicallySplit_farTrefoil`: the two components have linking number `0`.
* `DehnSurgery.sphereLinkingNumber_corePair_farTrefoilTube_zero`,
  `DehnSurgery.sphereLinkingNumber_corePair_farTrefoilTube_one`: the parallels of the tube have
  the linking numbers `0` and `6 + k` with their components.
* `DehnSurgery.exists_isSurgeryMap_farTrefoilTube`: for coprime `p`, `q` with `q ≠ 0` there is a
  surgery map with coefficient `p / q` along the solid torus of the trefoil which carries the far
  tube to a zero-framed tube, and the result is not simply connected.
* `Manifold3.IsSurgeryMap.simplyConnectedSpace_of_one_zero`: the trivial surgery on the 3-sphere
  gives a simply connected manifold.
-/

open scoped Manifold ContDiff
open Metric Set Knot.SphereTube

noncomputable section

namespace DehnSurgery

open Kirby Manifold3.UnknotSurgery Knot.TorusKnotTube

/-- The integers `2` and `3` are coprime. -/
theorem gcd_two_three : Int.gcd 2 3 = 1 := by decide

/-- The radius of the tubes of the trefoil. -/
theorem eps_two_three : eps 2 3 = 1 / 28 := by
  unfold eps
  norm_num

/-- The points of the tubes of the trefoil lie in the region `|w|² < 2 |z|²` of the sphere:
there `|z| = cos (π/4 - s)` and `|w| = sin (π/4 - s)` with `|s| < 1 / 28`. -/
theorem norm_wCoord_tubeFun_trefoil_lt (k : ℤ) (x : ℝ × ℂ) :
    ‖wCoord (Knot.TorusKnotTube.tubeFun 2 3 k x)‖ ^ 2 <
      2 * ‖zCoord (Knot.TorusKnotTube.tubeFun 2 3 k x)‖ ^ 2 := by
  set s := (bend 2 3 k x).im with hs
  have hlt : |s| < 1 / 28 := by
    have h := abs_im_bend_lt 2 3 k x
    rwa [eps_two_three] at h
  have hsin : |Real.sin s| < 1 / 28 := lt_of_le_of_lt Real.abs_sin_le_abs hlt
  have hcos : |Real.cos s| ≤ 1 := Real.abs_cos_le_one s
  have hu : |Real.sin s * Real.cos s| < 1 / 28 := by
    rw [abs_mul]
    calc |Real.sin s| * |Real.cos s| ≤ |Real.sin s| * 1 :=
          mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
      _ < 1 / 28 := by rwa [mul_one]
  have hu' := abs_lt.1 hu
  have h1 := Real.sin_sq_add_cos_sq s
  obtain ⟨θ, ψ, hfun⟩ : ∃ θ ψ : ℝ, Knot.TorusKnotTube.tubeFun 2 3 k x =
      Knot.torusPoint (Real.cos (Real.pi / 4 - s)) (Real.sin (Real.pi / 4 - s)) θ ψ :=
    ⟨_, _, rfl⟩
  have hz : ‖zCoord (Knot.TorusKnotTube.tubeFun 2 3 k x)‖ ^ 2 =
      Real.cos (Real.pi / 4 - s) ^ 2 := by
    rw [hfun, Complex.sq_norm]
    simp only [zCoord, Complex.normSq_mk, Knot.torusPoint.apply_zero, Knot.torusPoint.apply_one]
    linear_combination Real.cos (Real.pi / 4 - s) ^ 2 * Real.cos_sq_add_sin_sq θ
  have hw : ‖wCoord (Knot.TorusKnotTube.tubeFun 2 3 k x)‖ ^ 2 =
      Real.sin (Real.pi / 4 - s) ^ 2 := by
    rw [hfun, Complex.sq_norm]
    simp only [wCoord, Complex.normSq_mk, Knot.torusPoint.apply_two, Knot.torusPoint.apply_three]
    linear_combination Real.sin (Real.pi / 4 - s) ^ 2 * Real.cos_sq_add_sin_sq ψ
  rw [hz, hw, Real.sin_sub, Real.cos_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have h2 : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have e1 : (√2 / 2 * Real.cos s - √2 / 2 * Real.sin s) ^ 2 =
      (√2 / 2) ^ 2 * (Real.sin s ^ 2 + Real.cos s ^ 2 - 2 * (Real.sin s * Real.cos s)) := by ring
  have e2 : (√2 / 2 * Real.cos s + √2 / 2 * Real.sin s) ^ 2 =
      (√2 / 2) ^ 2 * (Real.sin s ^ 2 + Real.cos s ^ 2 + 2 * (Real.sin s * Real.cos s)) := by ring
  rw [e1, e2, h2, h1]
  linarith [hu'.1, hu'.2]

/-- The tubes of the trefoil miss the image in the 3-sphere of every point of `ℝ³` whose first
coordinate is larger than `4`. -/
theorem tube_trefoil_ne_stereoInv (k : ℤ) (p : ℝ × ℂ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : 4 < x 0) : tube 2 3 gcd_two_three k 0 p ≠ Knot.stereoInv x := by
  intro h
  have h1 := norm_wCoord_tubeFun_trefoil_lt k p
  rw [← coe_tube 2 3 gcd_two_three k 0 p, h] at h1
  exact absurd h1 (not_lt.2 (two_mul_le_of_four_lt hx).1)

/-- The trefoil misses the image in the 3-sphere of every point of `ℝ³` whose first coordinate
is larger than `4`. -/
theorem torusKnot_trefoil_ne_stereoInv (t : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : 4 < x 0) :
    Knot.torusKnot 2 3 gcd_two_three 0 t ≠ Knot.stereoInv x := by
  rw [← (tube 2 3 gcd_two_three 0).core 0 t]
  exact tube_trefoil_ne_stereoInv 0 (t, 0) hx

/-- The image in the 3-sphere of a point of `ℝ³` whose first coordinate is larger than `4` lies
off the trefoil. -/
theorem stereoInv_mem_complement_trefoil {x : EuclideanSpace ℝ (Fin 3)} (hx : 4 < x 0) :
    Knot.stereoInv x ∈ (Knot.torusKnot 2 3 gcd_two_three).complement := by
  rw [Knot.Link.mem_complement]
  intro i t h
  rw [Fin.fin_one_eq_zero i] at h
  exact torusKnot_trefoil_ne_stereoInv t hx h

/-- The far circle of the 3-sphere is the core of the image of the far tube. -/
theorem farCircle_toSphere_apply (t : ℝ) :
    farCircle.toSphere 0 t = Knot.stereoInv (farTube 0 (t, 0)) := by
  rw [Knot.Link.toSphere_apply, farTube.core]

/-- The image in the 3-sphere of the round circle with centre `(6, 0, 0)` of the plane `z = 0`
of `ℝ³`, together with the trefoil `T(2, 3)` on the Clifford torus, in this order. -/
def farTrefoil : Knot.Link (𝓡 3) S3 2 where
  toFun i := if i = 0 then farCircle.toSphere 0 else Knot.torusKnot 2 3 gcd_two_three 0
  contMDiff' i := by
    split_ifs
    · exact farCircle.toSphere.contMDiff 0
    · exact (Knot.torusKnot 2 3 gcd_two_three).contMDiff 0
  periodic' i := by
    split_ifs
    · exact farCircle.toSphere.periodic 0
    · exact (Knot.torusKnot 2 3 gcd_two_three).periodic 0
  mfderiv_ne_zero' i t := by
    by_cases hi : i = 0
    · have h : (if i = 0 then farCircle.toSphere 0 else Knot.torusKnot 2 3 gcd_two_three 0) =
          farCircle.toSphere 0 := if_pos hi
      rw [h]
      exact farCircle.toSphere.mfderiv_ne_zero 0 t
    · have h : (if i = 0 then farCircle.toSphere 0 else Knot.torusKnot 2 3 gcd_two_three 0) =
          Knot.torusKnot 2 3 gcd_two_three 0 := if_neg hi
      rw [h]
      exact (Knot.torusKnot 2 3 gcd_two_three).mfderiv_ne_zero 0 t
  injective' i j s t h := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · rw [if_pos hi, if_pos hj] at h
      exact ⟨hi.trans hj.symm, (farCircle.toSphere.injective h).2⟩
    · rw [if_pos hi, if_neg hj, farCircle_toSphere_apply] at h
      exact absurd h.symm (torusKnot_trefoil_ne_stereoInv t (four_lt_farTube_apply_zero 0 _))
    · rw [if_neg hi, if_pos hj, farCircle_toSphere_apply] at h
      exact absurd h (torusKnot_trefoil_ne_stereoInv s (four_lt_farTube_apply_zero 0 _))
    · rw [if_neg hi, if_neg hj] at h
      refine ⟨?_, ((Knot.torusKnot 2 3 gcd_two_three).injective h).2⟩
      omega

/-- The first component of `farTrefoil` is the image of the round circle with centre
`(6, 0, 0)`. -/
theorem farTrefoil_zero (t : ℝ) : farTrefoil 0 t = farCircle.toSphere 0 t := rfl

/-- The second component of `farTrefoil` is the trefoil. -/
theorem farTrefoil_one (t : ℝ) : farTrefoil 1 t = Knot.torusKnot 2 3 gcd_two_three 0 t := rfl

/-- The sublink of `farTrefoil` without its first component is the trefoil. -/
theorem sublink_succEmb_farTrefoil :
    farTrefoil.sublink (Fin.succEmb 1) = Knot.torusKnot 2 3 gcd_two_three :=
  Knot.Link.ext fun i t => by
    rw [Fin.fin_one_eq_zero i]
    exact farTrefoil_one t

/-- The tube of the link `farTrefoil` whose first solid torus is the image of the far tube and
whose second solid torus is the tube of the trefoil twisted `k` times with respect to the
Clifford torus. -/
def farTrefoilTube (k : ℤ) : Knot.Tube farTrefoil where
  toFun i := if i = 0 then farTube.toSphere 0 else tube 2 3 gcd_two_three k 0
  contMDiff' i := by
    split_ifs
    · exact farTube.toSphere.contMDiff 0
    · exact (tube 2 3 gcd_two_three k).contMDiff 0
  periodic' i t w := by
    split_ifs
    · exact farTube.toSphere.periodic 0 t w
    · exact (tube 2 3 gcd_two_three k).periodic 0 t w
  mfderiv_injective' i x := by
    by_cases hi : i = 0
    · have h : (if i = 0 then farTube.toSphere 0 else tube 2 3 gcd_two_three k 0) =
          farTube.toSphere 0 := if_pos hi
      rw [h]
      exact farTube.toSphere.mfderiv_injective 0 x
    · have h : (if i = 0 then farTube.toSphere 0 else tube 2 3 gcd_two_three k 0) =
          tube 2 3 gcd_two_three k 0 := if_neg hi
      rw [h]
      exact (tube 2 3 gcd_two_three k).mfderiv_injective 0 x
  injective' i j s t w w' h := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · rw [if_pos hi, if_pos hj] at h
      exact ⟨hi.trans hj.symm, (farTube.toSphere.injective h).2⟩
    · rw [if_pos hi, if_neg hj] at h
      exact absurd h.symm (tube_trefoil_ne_stereoInv k _ (four_lt_farTube_apply_zero 0 _))
    · rw [if_neg hi, if_pos hj] at h
      exact absurd h (tube_trefoil_ne_stereoInv k _ (four_lt_farTube_apply_zero 0 _))
    · rw [if_neg hi, if_neg hj] at h
      refine ⟨?_, ((tube 2 3 gcd_two_three k).injective h).2⟩
      omega
  core' i t := by
    by_cases hi : i = 0
    · subst hi
      rw [if_pos rfl]
      exact farTube.toSphere.core 0 t
    · have h1 : i = 1 := by omega
      subst h1
      rw [if_neg hi]
      exact (tube 2 3 gcd_two_three k).core 0 t

/-- The first solid torus of `farTrefoilTube k` is the image of the far tube. -/
theorem farTrefoilTube_zero (k : ℤ) (x : ℝ × ℂ) :
    farTrefoilTube k 0 x = Knot.stereoInv (farTube 0 x) := rfl

/-- The second solid torus of `farTrefoilTube k` is the tube of the trefoil twisted `k` times. -/
theorem farTrefoilTube_one (k : ℤ) (x : ℝ × ℂ) :
    farTrefoilTube k 1 x = tube 2 3 gcd_two_three k 0 x := rfl

/-- The flat disc bounded by the far circle, in the 3-sphere: the point `w = x + i y` of the
plane goes to the image of the point `(6 + x, y, 0)` of `ℝ³`. -/
def farDisc (w : ℂ) : S3 := Knot.stereoInv (!₂[6 + w.re, w.im, 0] : EuclideanSpace ℝ (Fin 3))

/-- The flat disc is smooth. -/
theorem contMDiff_farDisc : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ farDisc := by
  have hD : ContDiff ℝ ∞
      fun w : ℂ => (!₂[6 + w.re, w.im, 0] : EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_const.add Complex.reCLM.contDiff
    · exact Complex.imCLM.contDiff
    · exact contDiff_const
  exact Knot.contMDiff_stereoInv.comp hD.contMDiff

/-- The boundary of the flat disc is the far circle. -/
theorem farDisc_exp (t : ℝ) : farDisc (Complex.exp (t * Complex.I)) = farTrefoil 0 t := by
  rw [farTrefoil_zero, Knot.Link.toSphere_apply, farCircle_apply]
  refine congrArg Knot.stereoInv ?_
  ext j
  fin_cases j
  · simp [Knot.xyCircle, Complex.exp_ofReal_mul_I_re]
  · simp [Knot.xyCircle, Complex.exp_ofReal_mul_I_im]
  · simp [Knot.xyCircle]

/-- The flat disc over the closed unit disc misses the trefoil. -/
theorem farDisc_notMem_range {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    farDisc w ∉ range (farTrefoil 1) := by
  rintro ⟨t, ht⟩
  have h1 : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw)
  have h2 := abs_le.1 h1
  have hx : 4 < (!₂[6 + w.re, w.im, 0] : EuclideanSpace ℝ (Fin 3)) 0 := by
    show 4 < 6 + w.re
    linarith [h2.1]
  exact torusKnot_trefoil_ne_stereoInv t hx ht

/-- The two components of `farTrefoil` have linking number `0`: the far circle bounds a flat
disc which misses the trefoil. -/
theorem isAlgebraicallySplit_farTrefoil : farTrefoil.IsAlgebraicallySplit := by
  have key : farTrefoil.sphereLinkingNumber 1 0 = 0 :=
    Knot.Link.sphereLinkingNumber_eq_zero_of_disc farTrefoil 1 0 contMDiff_farDisc farDisc_exp
      fun w hw => farDisc_notMem_range hw
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · rw [Knot.Link.sphereLinkingNumber_symm]
    exact key
  · exact key
  · exact absurd rfl hij

/-- The far circle and its parallel with respect to `farTrefoilTube k` have linking number
`0`. -/
theorem sphereLinkingNumber_corePair_farTrefoilTube_zero (k : ℤ) :
    ((farTrefoilTube k).corePair 0).sphereLinkingNumber 0 1 = 0 := by
  have h : (farTrefoilTube k).corePair 0 = farPairTube.corePair 1 :=
    Knot.Link.ext fun j t => rfl
  rw [h, sphereLinkingNumber_corePair_farPairTube_one]

/-- The trefoil and its parallel with respect to `farTrefoilTube k` have linking number
`6 + k`: the Clifford torus induces the framing `6` of the trefoil. -/
theorem sphereLinkingNumber_corePair_farTrefoilTube_one (k : ℤ) :
    ((farTrefoilTube k).corePair 1).sphereLinkingNumber 0 1 = 6 + k := by
  have h : (farTrefoilTube k).corePair 1 = (tube 2 3 gcd_two_three k).corePair 0 :=
    Knot.Link.ext fun j t => rfl
  rw [h, (Knot.Tube.hasFraming_iff_corePair _ (preservesOrientation_tube 2 3 gcd_two_three k) 0
    (2 * 3 + k)).1 (hasFraming_tube 2 3 gcd_two_three k)]
  norm_num

/-- A property of a link with a tube passes to every link with a tube that has the same
parametrizations: the link is the family of the cores. -/
theorem tube_congr {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {n : ℕ} {L L' : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (T' : Knot.Tube L')
    (h : ∀ i x, T i x = T' i x) {P : ∀ K : Knot.Link (𝓡 3) M n, Knot.Tube K → Prop}
    (hP : P L T) : P L' T' := by
  obtain rfl : L = L' := Knot.Link.ext fun i t => by rw [← T.core, ← T'.core, h]
  obtain rfl : T = T' := by
    cases T
    cases T'
    congr
    funext i x
    exact h i x
  exact hP

/-- The solid torus of `farTrefoilTube k` around the trefoil has the parametrization of the tube
of the trefoil twisted `k` times. -/
theorem sublink_succEmb_farTrefoilTube_apply (k : ℤ) (i : Fin 1) (x : ℝ × ℂ) :
    (farTrefoilTube k).sublink (Fin.succEmb 1) i x = tube 2 3 gcd_two_three k i x := by
  rw [Fin.fin_one_eq_zero i]
  rfl

/-- The solid torus of `farTrefoilTube k` around the trefoil preserves the standard orientation
of the 3-sphere. -/
theorem preservesOrientation_sublink_farTrefoilTube (k : ℤ) :
    ((farTrefoilTube k).sublink (Fin.succEmb 1)).PreservesOrientation
      (Manifold.sphereOrientation 3) :=
  tube_congr (tube 2 3 gcd_two_three k) _
    (fun i x => (sublink_succEmb_farTrefoilTube_apply k i x).symm)
    (P := fun _ T => T.PreservesOrientation (Manifold.sphereOrientation 3))
    (preservesOrientation_tube 2 3 gcd_two_three k)

/-- **A far circle under a surgery on the trefoil.**  For coprime `p` and `q` with `q ≠ 0` there
are an oriented smooth 3-manifold `(M, oM)` and a map `φ` of the 3-sphere to `M` which exhibits
`(M, oM)` as the result of the surgery with coefficient `p / q` along the solid torus of
`farTrefoilTube k` around the trefoil, and which carries the solid torus around the far circle
to a zero-framed tube of a knot of `M`; the manifold `M` is not simply connected. -/
theorem exists_isSurgeryMap_farTrefoilTube (k : ℤ) {p q : Fin 1 → ℤ}
    (hpq : IsCoprime (p 0) (q 0)) (hq : q 0 ≠ 0) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M) (φ : S3 → M)
      (K₁ : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K₁),
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3)
        ((farTrefoilTube k).sublink (Fin.succEmb 1)) p q oM φ ∧
      (∀ x, TK 0 x = φ (farTrefoilTube k 0 x)) ∧ TK.IsZeroFramed ∧
        ¬ SimplyConnectedSpace M := by
  obtain ⟨r, s, hdet⟩ := Manifold3.exists_det_eq_one_of_isCoprime (p := p) (q := q) fun i => by
    rw [Subsingleton.elim i 0]
    exact hpq
  obtain ⟨oM, hs⟩ := Manifold3.exists_isOrientedDehnSurgery (Manifold.sphereOrientation 3) _
    (preservesOrientation_sublink_farTrefoilTube k) hdet
  obtain ⟨φ, hφ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ p q oM).1 hs
  obtain ⟨K₁, TK, hTK, hz⟩ := hφ.exists_isZeroFramed_tube farTube.toSphere
    (fun x => by
      rw [sublink_succEmb_farTrefoil]
      exact stereoInv_mem_complement_trefoil (four_lt_farTube_apply_zero 0 x))
    farDome continuous_farDome.continuousOn (farDome_exp 0)
    (fun w hw => by
      rw [sublink_succEmb_farTrefoil]
      exact stereoInv_mem_complement_trefoil (four_lt_farDomePoint hw))
    fun w _ => farDome_notMem_range w
  have hs' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3)
      (tube 2 3 gcd_two_three k) p q oM :=
    tube_congr _ (tube 2 3 gcd_two_three k) (sublink_succEmb_farTrefoilTube_apply k)
      (P := fun _ T => Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM)
      hs
  exact ⟨_, inferInstance, inferInstance, inferInstance, oM, φ, K₁, TK, hφ, hTK, hz,
    hs'.not_simplyConnectedSpace_trefoil_of_ne_zero gcd_two_three hq⟩

end DehnSurgery

namespace Manifold3

open Manifold3.UnknotSurgery

/-- **The trivial surgery on the 3-sphere.**  A manifold obtained from the 3-sphere by a surgery
with the coefficients `1 / 0`, in which the meridians of the tube bound the new discs, is simply
connected: it is homeomorphic to the 3-sphere, because the identity of the 3-sphere is a surgery
map with these coefficients and the result of a surgery is unique. -/
theorem IsSurgeryMap.simplyConnectedSpace_of_one_zero {n : ℕ} {L : Knot.Link (𝓡 3) S3 n}
    {T : Knot.Tube L} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} {g : S3 → M}
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T 1 0 oM g) : SimplyConnectedSpace M := by
  have ho := hg.isOrientedDehnSurgery
  have h' :=
    (isSurgeryMap_id_one_zero (Manifold.sphereOrientation 3) T ho.2.1).isOrientedDehnSurgery
  obtain ⟨e⟩ := ho.nonempty_homeomorph h'
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact e.toHomotopyEquiv.simplyConnectedSpace

end Manifold3
