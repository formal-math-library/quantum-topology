/-
Coordinates of rounded lifts near the corners.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Rest.Rounding

/-!
# Coordinates of rounded lifts near corners

For a bump that is small beside the intervals and the velocities, the rounded lift stays near each
corner on three radii about it, and there the velocity and the acceleration of each coordinate are
those given by the weight of the corner.  Away from corners a coordinate lies between those of the
two ends of the segment.

## Main definitions

* `FloerLinks.Sweep.IsTightBump`: the bump is small.

## Main results

* `FloerLinks.Sweep.exists_isTightBump`: small bumps are tight.
* `FloerLinks.Sweep.IsTightBump.near_mollify`: the rounding is near its corners.
* `FloerLinks.Sweep.hasDerivAt_coord_corner`, `FloerLinks.Sweep.deriv_deriv_coord_corner`:
  the velocity and the acceleration there.
-/

noncomputable section

open Set Filter Topology AffineMap GlFoam FoamCat Knot
open FloerLinks.SphereLoops
open scoped ContDiff

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {D : DrawnDiagram} {n : ℕ} {P : Fin n → ℝ → Space} {comp : Fin D.numEdges → Fin n}
  {lo hi : Fin D.numEdges → ℝ} {φ : ContDiffBump (0 : ℝ)}

/-- The radius of the bump is small beside the intervals and beside the velocities. -/
structure IsTightBump (D : DrawnDiagram) (P : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))
    (comp : Fin D.numEdges → Fin n) (lo hi : Fin D.numEdges → ℝ) (φ : ContDiffBump (0 : ℝ)) :
    Prop where
  /-- The intervals are long. -/
  length : ∀ e, 8 * φ.rOut ≤ hi e - lo e
  /-- Little happens in four radii. -/
  speed : ∀ e, 4 * φ.rOut * (‖spaceVel P comp lo hi (D.succEdge.symm e)‖ +
    ‖spaceVel P comp lo hi e‖) ≤ 1 / 16

/-- Small bumps are tight. -/
theorem exists_isTightBump (hL : Lifts D P comp lo hi) :
    ∃ δ > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut < δ → IsTightBump D P comp lo hi φ := by
  have hle : ∀ (c : ℝ) {b : ℝ}, 0 < b → ∀ᶠ d in 𝓝[>] (0 : ℝ), c * d < b := fun c b hb => by
    have hc : Tendsto (fun d => c * d) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_const_mul c).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact hc.eventually (Iio_mem_nhds hb)
  obtain ⟨δ, ⟨h₁, h₂⟩, hδ⟩ :=
    (((eventually_all.2 fun e => hle 8 (sub_pos.2 (hL.lt e))).and
      (eventually_all.2 fun e => hle
        (4 * (‖spaceVel P comp lo hi (D.succEdge.symm e)‖ + ‖spaceVel P comp lo hi e‖))
        (show (0 : ℝ) < 1 / 16 by norm_num))).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  refine ⟨δ, hδ, fun φ hφ => ⟨fun e => ?_, fun e => ?_⟩⟩
  · linarith [h₁ e]
  · have h0 : 0 ≤ ‖spaceVel P comp lo hi (D.succEdge.symm e)‖ + ‖spaceVel P comp lo hi e‖ := by
      positivity
    nlinarith [h₂ e, φ.rOut_pos]

variable (hL : Lifts D P comp lo hi)
include hL

/-- The end of an interval is the start of the next one. -/
theorem apply_hi (e : Fin D.numEdges) :
    P (comp e) (hi e) = P (comp (D.succEdge e)) (lo (D.succEdge e)) := by
  obtain ⟨hc, z, hz⟩ := hL.next e _ (D.tail_succEdge e)
  rw [hc, hz]
  exact ((hL.periodic (comp e)).int_mul z (hi e)).symm

/-- On an interval a coordinate is between those of the two ends. -/
theorem coord_mem_uIcc (e : Fin D.numEdges) {y : ℝ} (hy : y ∈ Icc (lo e) (hi e)) (k : Fin 3) :
    P (comp e) y k ∈
      uIcc (P (comp e) (lo e) k) (P (comp (D.succEdge e)) (lo (D.succEdge e)) k) := by
  obtain ⟨s, hs, rfl⟩ := exists_eq_lineMap_of_mem (hL.lt e) hy
  rw [← apply_hi hL e, hL.affine e s hs, ← segment_eq_uIcc, segment_eq_image_lineMap]
  exact ⟨s, hs, by simp [lineMap_apply_module]⟩

/-- A coordinate is at most a bound of it at the corners. -/
theorem coord_le {k : Fin 3} {C : ℝ} (h : ∀ e, P (comp e) (lo e) k ≤ C) (i : Fin n) (t : ℝ) :
    P i t k ≤ C := by
  obtain ⟨e, he, z, hz⟩ := hL.cover i t
  rw [← (hL.periodic i).int_mul z t, ← he]
  exact (coord_mem_uIcc hL e hz k).2.trans (max_le (h e) (h _))

/-- A coordinate is at least a bound of it at the corners. -/
theorem le_coord {k : Fin 3} {C : ℝ} (h : ∀ e, C ≤ P (comp e) (lo e) k) (i : Fin n) (t : ℝ) :
    C ≤ P i t k := by
  obtain ⟨e, he, z, hz⟩ := hL.cover i t
  rw [← (hL.periodic i).int_mul z t, ← he]
  exact (le_min (h e) (h _)).trans (coord_mem_uIcc hL e hz k).1

variable (hT : IsTightBump D P comp lo hi φ)
include hT

/-- The lift is near a corner on four radii about it. -/
theorem IsTightBump.near_lift (e : Fin D.numEdges) {y : ℝ} (hy : |y - lo e| ≤ 4 * φ.rOut)
    (k : Fin 3) :
    |P (comp e) y k - P (comp e) (lo e) k| ≤ 1 / 16 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hy
  have hl := hT.length e
  have hl' := hT.length (D.succEdge.symm e)
  have hr := φ.rOut_pos
  rw [hL.apply_corner e (by linarith) (by linarith)]
  set a := spaceVel P comp lo hi (D.succEdge.symm e)
  set b := spaceVel P comp lo hi e
  have hs := hT.speed e
  have hnorm : ∀ x : Space, |x k| ≤ ‖x‖ := fun x => by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x k
  have hv : ‖(y - lo e) • ((1 / 2 : ℝ) • (a + b)) + |y - lo e| • ((1 / 2 : ℝ) • (b - a))‖ ≤
      |y - lo e| * (‖a‖ + ‖b‖) := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_abs]
    rw [
      show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    nlinarith [norm_add_le a b, norm_sub_le b a, abs_nonneg (y - lo e)]
  have hk := hnorm ((y - lo e) • ((1 / 2 : ℝ) • (a + b)) + |y - lo e| • ((1 / 2 : ℝ) • (b - a)))
  rw [add_assoc, PiLp.add_apply, add_sub_cancel_left]
  refine (hk.trans hv).trans ((mul_le_mul_of_nonneg_right hy (by positivity)).trans hs)

/-- The rounding is near a corner on three radii about it. -/
theorem IsTightBump.near_mollify (e : Fin D.numEdges) {x : ℝ} (hx : |x - lo e| ≤ 3 * φ.rOut)
    (k : Fin 3) : |mollify φ (P (comp e)) x k - P (comp e) (lo e) k| ≤ 1 / 16 := by
  have h : ∀ t, |t - x| ≤ φ.rOut → |t - lo e| ≤ 4 * φ.rOut := fun t ht =>
    (abs_sub_le t x (lo e)).trans (by linarith)
  rw [abs_le]
  constructor
  · have := le_mollify_coord φ (hL.continuous (comp e)) (x := x) (k := k)
      (C := P (comp e) (lo e) k - 1 / 16) fun t ht => by
        linarith [(abs_le.1 (hT.near_lift hL e (h t ht) k)).1]
    linarith
  · have := mollify_coord_le φ (hL.continuous (comp e)) (x := x) (k := k)
      (C := P (comp e) (lo e) k + 1 / 16) fun t ht => by
        linarith [(abs_le.1 (hT.near_lift hL e (h t ht) k)).2]
    linarith

omit hT
variable {j : Fin n} {Q : ℝ → Space} (hQ : ∀ t, Q t = mollify φ (P j) t)
include hQ

/-- The rounding at a parameter read at a corner. -/
theorem apply_turns {e : Fin D.numEdges} (he : comp e = j) (θ : ℝ) (z : ℤ) :
    Q θ = mollify φ (P (comp e)) (θ + z * (2 * Real.pi)) := by
  rw [hQ, he]
  exact ((hL.mollify_periodic φ j).int_mul z θ).symm

/-- The velocity of a coordinate well inside an interval. -/
theorem hasDerivAt_coord_straight {e : Fin D.numEdges} (he : comp e = j) {θ : ℝ} {z : ℤ}
    (h : θ + z * (2 * Real.pi) ∈ Ioo (lo e + φ.rOut) (hi e - φ.rOut)) (k : Fin 3) :
    HasDerivAt (fun t => Q t k) (spaceVel P comp lo hi e k) θ := by
  rw [funext hQ]
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt θ
    (hL.hasDerivAt_mollify φ he h)

include hT

/-- The velocity of a coordinate near a corner. -/
theorem hasDerivAt_coord_corner {e : Fin D.numEdges} (he : comp e = j) {θ : ℝ} {z : ℤ}
    (h : |θ + z * (2 * Real.pi) - lo e| ≤ 3 * φ.rOut) (k : Fin 3) :
    HasDerivAt (fun t => Q t k)
      ((1 - cornerWeight φ (θ + z * (2 * Real.pi) - lo e)) *
          spaceVel P comp lo hi (D.succEdge.symm e) k +
        cornerWeight φ (θ + z * (2 * Real.pi) - lo e) * spaceVel P comp lo hi e k) θ := by
  have hl := hT.length e
  have hl' := hT.length (D.succEdge.symm e)
  have hr := φ.rOut_pos
  have hd := (hasDerivAt_corner φ hL e (x := θ + z * (2 * Real.pi)) (by linarith)
    (by linarith)).comp_add_const θ (z * (2 * Real.pi))
  have hd' := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt θ hd
  simp only [EuclideanSpace.proj, PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hd'
  refine hd'.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp [apply_turns hL hQ he t z]

/-- The acceleration of a coordinate near a corner. -/
theorem deriv_deriv_coord_corner {e : Fin D.numEdges} (he : comp e = j) {θ : ℝ} {z : ℤ}
    (h : |θ + z * (2 * Real.pi) - lo e| ≤ 2 * φ.rOut) (k : Fin 3) :
    deriv (deriv fun t => Q t k) θ = deriv (cornerWeight φ) (θ + z * (2 * Real.pi) - lo e) *
      (spaceVel P comp lo hi e k - spaceVel P comp lo hi (D.succEdge.symm e) k) := by
  have hc : Continuous fun t : ℝ => |t + z * (2 * Real.pi) - lo e| := by fun_prop
  have hev : ∀ᶠ t in 𝓝 θ, |t + z * (2 * Real.pi) - lo e| ≤ 3 * φ.rOut :=
    hc.continuousAt.eventually_le_const (by linarith [φ.rOut_pos])
  set g : ℝ → ℝ := fun t =>
    (1 - cornerWeight φ (t + z * (2 * Real.pi) - lo e)) *
      spaceVel P comp lo hi (D.succEdge.symm e) k +
      cornerWeight φ (t + z * (2 * Real.pi) - lo e) * spaceVel P comp lo hi e k
  have heq : deriv (fun t => Q t k) =ᶠ[𝓝 θ] g :=
    hev.mono fun t ht => (hasDerivAt_coord_corner hL hT hQ he ht k).deriv
  rw [heq.deriv_eq]
  have hw : HasDerivAt (fun t => cornerWeight φ (t + z * (2 * Real.pi) - lo e))
      (deriv (cornerWeight φ) (θ + z * (2 * Real.pi) - lo e)) θ := by
    have := ((differentiable_cornerWeight φ (θ + z * (2 * Real.pi) - lo e)).hasDerivAt).comp θ
      (((hasDerivAt_id θ).add_const (z * (2 * Real.pi))).sub_const (lo e))
    simpa [Function.comp_def] using this
  refine (((hw.const_sub 1).mul_const _).add (hw.mul_const _)).deriv.trans ?_
  ring

end FloerLinks.Sweep

end
