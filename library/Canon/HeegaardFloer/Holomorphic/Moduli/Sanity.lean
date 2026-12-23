/-
Tests for holomorphic disks and their moduli spaces.
-/
import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.HeegaardFloer.Holomorphic.WhitneyDisk.Sanity
import Canon.Lemmas.HeegaardFloer.BigonUnique
import Canon.Lemmas.HeegaardFloer.CauchyRiemann
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.HeegaardFloer.HolomorphicBigon
import Canon.Lemmas.HeegaardFloer.ModelDisk
import Canon.Lemmas.HeegaardFloer.PlaneDisk
import Canon.Lemmas.HeegaardFloer.StandardPath
import Canon.Lemmas.HeegaardFloer.StripMap
import Canon.Lemmas.HeegaardFloer.TorusDisk
import Canon.Lemmas.HeegaardFloer.WhitneyTranslation
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Canon.Lemmas.Analysis.MulAbs

/-!
# Tests for `HeegaardFloer.unparametrizedModuli`

* The source's form.  The sources work on the strip `[0, 1] × ℝ` with the coordinates `s + i t`;
  here the point `s + i t` corresponds to the point `-i (e^{iπ(s + it)} - i) / (e^{iπ(s + it)} + i)`
  of the disk (`HeegaardFloer.stripMap`).  The strip coordinate of that point is `s`; a Whitney
  disk sends the line `s = 1` into the first subset, the line `s = 0` into the second, and has
  the limits `x` for `t → -∞` and `y` for `t → +∞`; a map is a holomorphic disk exactly when it
  satisfies `∂u/∂s + J_s ∂u/∂t = 0` on the open strip; and the translates of a map are the maps
  `(s, t) ↦ u (s, t + t₀)`.
* Examples: constant maps, for every family of endomorphisms; the inclusion of the disk, for the
  standard complex structure of the plane, and its reflection, for the conjugate structure; the
  holomorphic map of the disk onto the upper half disk, a bigon between the real axis and the
  unit circle.  For the inclusion and for the bigon the set of the translates is an element of the
  unparametrised moduli space of the class, and it is infinite.
* Values: the strip coordinate at the centre and on the two open half circles; for the standard
  complex structure of the plane the holomorphic disks are the maps that are complex
  differentiable in the open disk; between the real and the imaginary axis the unparametrised
  moduli space of every class from `0` to `0` is one point, the constant disk; when both subsets
  are the real axis it is empty for every class from `0` to `1`; between the real axis and the
  unit circle without the point `-i` a bigon counts once: the unparametrised moduli space of the
  class of the upper half disk from `-1` to `1` is one point, the translates of the holomorphic
  map onto it, and no other class from `-1` to `1` has a holomorphic disk; a translate has the
  same values at `±i`; the translates of the inclusion by different automorphisms differ.
* Properties: being a translate is an equivalence relation; a translate of a Whitney disk is a
  Whitney disk of the same class, and for a path of almost complex structures a translate of a
  holomorphic disk is holomorphic; the elements of the unparametrised moduli space are pairwise
  disjoint, none is empty, each is the set of the translates of any of its members, and their
  union is the moduli space; the translations act freely on the disks that are not constant; the
  moduli spaces of different classes are disjoint; only the members `J_s` with `0 < s < 1` of the
  family and the values of a disk in the open disk enter the equation of a holomorphic disk.
* Non-examples: the inclusion of the disk is not holomorphic for the conjugate structure, nor its
  reflection for the standard one; the inclusion is not in the moduli space of the class of its
  mirror image between the unit circle and itself; between the real axis and the unit circle
  without the point `-i` there are Whitney disks from `1` to `-1`, but none is holomorphic for
  the standard structure: the direction of a disk matters.  A family of almost complex structures
  that jumps from `i` to `-i` at `s = 1 / 2` is not a path, nor is one that depends on `s` with
  a continuous derivative only.  The set of the translates of the
  inclusion is not an element of the unparametrised moduli space of its class for the conjugate
  structure, nor for a family that is the conjugate structure at the points of the right half
  of the disk for the parameters `s > 1 / 2`, as the strip coordinate is greater than `1 / 2`
  there; between the unit circle and itself it is an element of the unparametrised moduli space
  of the class of the inclusion and not of that of the class of its mirror image.
* A path that varies.  For a smooth path of almost complex structures `J_s` of the plane that
  depends on `s`, the inclusion of the disk is in a moduli space; it is in none for the constant
  path `J_r` with a fixed `r`, nor for the path that runs backwards.
* A closed surface.  The torus of two angles is a compact Riemann surface, the quotient of the
  plane by a lattice.  For its complex structure a disk is holomorphic exactly when its lifts
  to the plane are complex differentiable in the open disk; the projection of the inclusion of
  the disk is a holomorphic disk, and it is not one for the conjugate structure.  The meridian
  and the longitude, the two circles of the Heegaard diagram of genus one of the three-sphere,
  cross once: every class of Whitney disks from the crossing point to itself has one
  holomorphic disk, the constant one, so its unparametrised moduli space has one point; a
  Whitney disk that bulges along the meridian is not in the moduli space.
-/

namespace HeegaardFloer

namespace ModuliSanity

open scoped Manifold ContDiff Real Topology

open Complex Metric Set Filter ModelDisk

/-! ### The strip coordinate -/

/-- Value. The centre of the disk lies on the middle line `s = 1 / 2` of the strip. -/
theorem stripCoordinate_zero : stripCoordinate 0 = 1 / 2 := by
  have h : I * (1 + I * 0) / (1 - I * 0) = I := by simp
  rw [stripCoordinate, h, arg_I]
  field_simp

/-- Value. On the open half circle of positive real part the strip coordinate is `1`: this is
the line of the strip that a Whitney disk sends into the first subset. -/
theorem stripCoordinate_of_re_pos {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 < z.re) :
    stripCoordinate z = 1 := by
  have hne : 1 - I * z ≠ 0 := one_sub_I_mul_ne_zero fun h => by simp [h] at hre
  have hpos := normSq_pos.2 hne
  have hn : normSq z = 1 := by rw [normSq_eq_norm_sq, hz, one_pow]
  have h : arg (halfPlanePoint z) = π := by
    rw [arg_eq_pi_iff, re_halfPlanePoint, im_halfPlanePoint, hn]
    exact ⟨div_neg_of_neg_of_pos (by linarith) hpos, by simp⟩
  rw [stripCoordinate, ← halfPlanePoint, h, div_self Real.pi_ne_zero]

/-- Value. On the open half circle of negative real part the strip coordinate is `0`. -/
theorem stripCoordinate_of_re_neg {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re < 0) :
    stripCoordinate z = 0 := by
  have hne : 1 - I * z ≠ 0 := one_sub_I_mul_ne_zero fun h => by simp [h] at hre
  have hpos := normSq_pos.2 hne
  have hn : normSq z = 1 := by rw [normSq_eq_norm_sq, hz, one_pow]
  have h : arg (halfPlanePoint z) = 0 := by
    rw [arg_eq_zero_iff, re_halfPlanePoint, im_halfPlanePoint, hn]
    exact ⟨div_nonneg (by linarith) hpos.le, by simp⟩
  rw [stripCoordinate, ← halfPlanePoint, h, zero_div]

/-- Property. In the open disk the strip coordinate lies strictly between `0` and `1`. -/
theorem stripCoordinate_mem_Ioo {z : ℂ} (hz : ‖z‖ < 1) : stripCoordinate z ∈ Ioo (0 : ℝ) 1 := by
  have h : stripCoordinate z = (stripInv z).re := (re_stripInv z).symm
  rw [h]
  exact ⟨re_stripInv_pos hz, re_stripInv_lt_one hz⟩

/-- The source's form. The strip coordinate of the point `-i (e^{iπw} - i) / (e^{iπw} + i)` of
the disk that corresponds to the point `w = s + i t` of the strip `[0, 1] × ℝ` is `s`. -/
theorem stripCoordinate_stripMap {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) :
    stripCoordinate (stripMap w) = w.re := by
  rw [stripCoordinate, ← halfPlanePoint, halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero h0 h1),
    arg_exp_pi_I_mul (by linarith) h1, mul_div_cancel_left₀ _ Real.pi_ne_zero]

/-- Property. The strip coordinate is unchanged by the maps `z ↦ (z - i c) / (1 + i c z)`: in
the coordinates of the strip they are translations in the direction of `ℝ`. -/
theorem stripCoordinate_diskTranslationFun {c : ℝ} (hc : |c| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    stripCoordinate (diskTranslationFun c z) = stripCoordinate z := by
  rw [stripCoordinate, stripCoordinate, arg_diskTranslationFun hc hz]

/-! ### Maps of the disk and of the strip -/

section Maps

variable {X : Type*} [TopologicalSpace X]

/-- On the closed unit disk the extension of a map of the disk is the map itself. -/
theorem diskExtension_of_mem (u : C(closedBall (0 : ℂ) 1, X)) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : diskExtension u z = u ⟨z, hz⟩ := by
  simp [diskExtension, hz]

/-- The extension of a map of the closed unit disk is continuous on the closed disk. -/
theorem continuousOn_diskExtension (u : C(closedBall (0 : ℂ) 1, X)) :
    ContinuousOn (diskExtension u) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine u.continuous.congr fun z => ?_
  simp [diskExtension_of_mem u z.2]

/-- The source's form. A Whitney disk from `x` to `y`, as a map `U` of the strip `[0, 1] × ℝ`:
it sends the line `s = 1` into the first subset and the line `s = 0` into the second, and
`U (s + i t)` tends to `x` for `t → -∞` and to `y` for `t → +∞`. -/
theorem IsWhitneyDisk.strip {Tα Tβ : Set X} {x y : X} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk Tα Tβ x y u) :
    (∀ w : ℂ, w.re = 1 → diskExtension u (stripMap w) ∈ Tα) ∧
      (∀ w : ℂ, w.re = 0 → diskExtension u (stripMap w) ∈ Tβ) ∧
      (∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 →
        Tendsto (fun t : ℝ => diskExtension u (stripMap (w + t * I))) atBot (𝓝 x)) ∧
      ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 →
        Tendsto (fun t : ℝ => diskExtension u (stripMap (w + t * I))) atTop (𝓝 y) := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hmem : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → ∀ t : ℝ,
      stripMap (w + t * I) ∈ closedBall (0 : ℂ) 1 := fun w ha hb t =>
    mem_closedBall_zero_iff.2 (norm_stripMap_le (by simpa using ha) (by simpa using hb))
  have hI : (I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hnI : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun w ha hb => ?_, fun w ha hb => ?_⟩
  · have hn := norm_stripMap_of_re_eq_one hw
    rw [diskExtension_of_mem u (mem_closedBall_zero_iff.2 hn.le)]
    exact h3 _ hn (re_stripMap_pos_of_re_eq_one hw).le
  · have hn := norm_stripMap_of_re_eq_zero hw
    rw [diskExtension_of_mem u (mem_closedBall_zero_iff.2 hn.le)]
    exact h4 _ hn (re_stripMap_neg_of_re_eq_zero hw).le
  · have hx : diskExtension u (-I) = x := by
      rw [diskExtension_of_mem u hnI]
      exact h1 _ rfl
    rw [← hx]
    exact ((continuousOn_diskExtension u).continuousWithinAt hnI).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_stripMap_atBot w, Eventually.of_forall (hmem w ha hb)⟩)
  · have hy : diskExtension u I = y := by
      rw [diskExtension_of_mem u hI]
      exact h2 _ rfl
    rw [← hy]
    exact ((continuousOn_diskExtension u).continuousWithinAt hI).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_stripMap_atTop w, Eventually.of_forall (hmem w ha hb)⟩)

/-- The extension of a composite `u ∘ σ`, for a map `σ` of the closed disk into itself, is the
extension of `u` composed with the extension of `σ`. -/
theorem diskExtension_comp (u : C(closedBall (0 : ℂ) 1, X))
    (σ : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) :
    diskExtension (u.comp σ) = diskExtension u ∘ diskExtension (incl.comp σ) := by
  funext z
  by_cases hz : z ∈ closedBall (0 : ℂ) 1
  · simp [diskExtension, hz, incl_apply]
  · simp [diskExtension, hz, incl_apply]

/-- On the closed disk the extension of the automorphism `z ↦ (z - i c) / (1 + i c z)` is given
by this formula. -/
theorem diskExtension_diskTranslation {c : ℝ} (hc : |c| < 1) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension (incl.comp (diskTranslation c hc)) z = diskTranslationFun c z := by
  rw [diskExtension_of_mem _ hz]
  rfl

end Maps

/-! ### Holomorphic disks -/

section Holomorphic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}

/-- Example. A constant map of the disk is holomorphic for every family of endomorphisms. -/
theorem isHolomorphicDisk_const (J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p)
    (x : X) : IsHolomorphicDisk I J (ContinuousMap.const (closedBall (0 : ℂ) 1) x) := by
  have h : diskExtension (ContinuousMap.const (closedBall (0 : ℂ) 1) x) = fun _ => x := by
    funext z
    simp [diskExtension]
  refine ⟨?_, fun z _ => ?_⟩
  · rw [h]
    exact contMDiffOn_const
  · rw [h, mfderiv_const]
    exact (map_zero (J (stripCoordinate z) x)).symm

/-- Property. Only the members `J_s` with `0 ≤ s ≤ 1` of a family count when it is asked to be a
smooth path of almost complex structures. -/
theorem isAlmostComplexPath_congr [IsManifold I ∞ X]
    {J' : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, J s = J' s) :
    IsAlmostComplexPath I J ↔ IsAlmostComplexPath I J' := by
  refine and_congr (forall₂_congr fun s hs => by rw [h s hs]) (contMDiffOn_congr fun a ha => ?_)
  rw [h a.1 ha.1]

/-- Property. Holomorphy of a disk only involves the endomorphisms `J_s` with `0 < s < 1`. -/
theorem isHolomorphicDisk_congr {J' : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
    (h : ∀ s ∈ Ioo (0 : ℝ) 1, J s = J' s) (u : C(closedBall (0 : ℂ) 1, X)) :
    IsHolomorphicDisk I J u ↔ IsHolomorphicDisk I J' u := by
  unfold IsHolomorphicDisk
  refine and_congr_right fun _ => forall₂_congr fun z hz => ?_
  rw [h _ (stripCoordinate_mem_Ioo (mem_ball_zero_iff.1 hz))]

/-- Property. The extension of a map of the disk to the plane by its value at the centre is
harmless: holomorphy of a disk `u` can be read on any map of the plane that agrees with `u` in the
open disk. -/
theorem isHolomorphicDisk_iff_of_eqOn (u : C(closedBall (0 : ℂ) 1, X)) {f : ℂ → X}
    (hf : ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1), ‖z‖ < 1 → f z = u ⟨z, hz⟩) :
    IsHolomorphicDisk I J u ↔
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ f (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) I f z Complex.I =
          J (stripCoordinate z) (f z) (mfderiv 𝓘(ℝ, ℂ) I f z (1 : ℂ)) := by
  have heq : EqOn f (diskExtension u) (ball 0 1) := fun z hz => by
    rw [hf z (ball_subset_closedBall hz) (mem_ball_zero_iff.1 hz),
      diskExtension_of_mem u (ball_subset_closedBall hz)]
  unfold IsHolomorphicDisk
  refine and_congr (contMDiffOn_congr heq).symm (forall₂_congr fun z hz => ?_)
  have hev : f =ᶠ[𝓝 z] diskExtension u := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
  rw [hev.mfderiv_eq, heq hz]

/-- The map of the strip onto the disk is smooth on the open strip. -/
theorem contMDiffOn_stripMap :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ stripMap {w : ℂ | 0 < w.re ∧ w.re < 1} := by
  have ho : IsOpen {w : ℂ | 0 < w.re ∧ w.re < 1} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hd : DifferentiableOn ℂ stripMap {w : ℂ | 0 < w.re ∧ w.re < 1} := fun w hw =>
    (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero hw.1.le hw.2.le)).differentiableAt
      |>.differentiableWithinAt
  exact ((hd.contDiffOn ho).restrict_scalars ℝ).contMDiffOn

/-- The map of the disk onto the strip is smooth on the open disk. -/
theorem contMDiffOn_stripInv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ stripInv (ball 0 1) :=
  ((differentiableOn_stripInv.contDiffOn isOpen_ball).restrict_scalars ℝ).contMDiffOn

/-- The source's form. For a path `J_s` of almost complex structures, a map `u` of the disk is
holomorphic exactly when the corresponding map `U` of the strip `[0, 1] × ℝ`, with the
coordinates `s + i t`, is smooth in the open strip and satisfies there the equation
`∂U/∂s + J_s ∂U/∂t = 0`. -/
theorem isHolomorphicDisk_iff_strip
    (hJ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ (p : X) (v : TangentSpace I p), J s p (J s p v) = -v)
    (u : C(closedBall (0 : ℂ) 1, X)) :
    IsHolomorphicDisk I J u ↔
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (diskExtension u ∘ stripMap) {w : ℂ | 0 < w.re ∧ w.re < 1} ∧
        ∀ w : ℂ, 0 < w.re → w.re < 1 →
          mfderiv 𝓘(ℝ, ℂ) I (diskExtension u ∘ stripMap) w (1 : ℂ) +
            J w.re ((diskExtension u ∘ stripMap) w)
              (mfderiv 𝓘(ℝ, ℂ) I (diskExtension u ∘ stripMap) w Complex.I) = 0 := by
  constructor
  · rintro ⟨hs, heq⟩
    refine ⟨hs.comp contMDiffOn_stripMap fun w hw =>
      mem_ball_zero_iff.2 (norm_stripMap_lt hw.1 hw.2), fun w h0 h1 => ?_⟩
    have hz : stripMap w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (norm_stripMap_lt h0 h1)
    have hf : MDifferentiableAt 𝓘(ℝ, ℂ) I (diskExtension u) (stripMap w) :=
      (hs.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
    have hj := hJ w.re ⟨h0, h1⟩ ((diskExtension u ∘ stripMap) w)
    have h := heq _ hz
    rw [stripCoordinate_stripMap h0.le h1.le] at h
    rw [mfderiv_comp_I_eq (j := J w.re ((diskExtension u ∘ stripMap) w)) hj hf
      (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero h0.le h1.le)) h, hj]
    exact add_neg_cancel _
  · rintro ⟨hs, heq⟩
    have hsm : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (diskExtension u) (ball 0 1) := by
      refine (hs.comp contMDiffOn_stripInv fun z hz => ?_).congr fun z hz => ?_
      · exact ⟨re_stripInv_pos (mem_ball_zero_iff.1 hz),
          re_stripInv_lt_one (mem_ball_zero_iff.1 hz)⟩
      · simp [stripMap_stripInv (mem_ball_zero_iff.1 hz)]
    refine ⟨hsm, fun z hz => ?_⟩
    obtain ⟨w, h0, h1, rfl⟩ : ∃ w : ℂ, 0 < w.re ∧ w.re < 1 ∧ stripMap w = z :=
      ⟨stripInv z, re_stripInv_pos (mem_ball_zero_iff.1 hz),
        re_stripInv_lt_one (mem_ball_zero_iff.1 hz), stripMap_stripInv (mem_ball_zero_iff.1 hz)⟩
    have hE := exp_pi_I_mul_add_I_ne_zero h0.le h1.le
    have hf : MDifferentiableAt 𝓘(ℝ, ℂ) I (diskExtension u) (stripMap w) :=
      (hsm.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
    have hj := hJ w.re ⟨h0, h1⟩ ((diskExtension u ∘ stripMap) w)
    have h := heq w h0 h1
    have h' : mfderiv 𝓘(ℝ, ℂ) I (diskExtension u ∘ stripMap) w Complex.I =
        J w.re ((diskExtension u ∘ stripMap) w)
          (mfderiv 𝓘(ℝ, ℂ) I (diskExtension u ∘ stripMap) w (1 : ℂ)) := by
      have h2 := congrArg (J w.re ((diskExtension u ∘ stripMap) w)) h
      rw [map_add, hj, map_zero] at h2
      exact neg_add_eq_zero.1 (by rwa [add_comm] at h2)
    rw [stripCoordinate_stripMap h0.le h1.le]
    exact mfderiv_I_eq_of_comp (j := J w.re ((diskExtension u ∘ stripMap) w)) hj hf
      (hasDerivAt_stripMap hE) (deriv_stripMap_ne_zero hE) h'

end Holomorphic

/-! ### The complex plane -/

section Plane

/-- Multiplication by the complex number `c` on every tangent space of the complex plane, as a
constant family of endomorphisms: for `c = i` the standard complex structure of the plane, for
`c = -i` the conjugate structure. -/
noncomputable def mulStructure (c : ℂ) :
    ℝ → ∀ p : ℂ, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p :=
  fun _ _ => (c • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ)

/-- The standard complex structure of the plane and its conjugate have square `-1`. -/
theorem mulStructure_apply_apply {c : ℂ} (hc : c * c = -1) (s : ℝ) (p : ℂ)
    (v : TangentSpace 𝓘(ℝ, ℂ) p) : mulStructure c s p (mulStructure c s p v) = -v := by
  have h : ∀ w : ℂ, c * (c * w) = -w := fun w => by rw [← mul_assoc, hc, neg_one_mul]
  exact h v

/-- Example. The standard complex structure of the plane and its conjugate are smooth paths of
almost complex structures. -/
theorem isAlmostComplexPath_mulStructure {c : ℂ} (hc : c * c = -1) :
    IsAlmostComplexPath 𝓘(ℝ, ℂ) (X := ℂ) (mulStructure c) :=
  PlaneModel.isAlmostComplexPath_constFamily _ (mulStructure_apply_apply hc 0 0)

/-- Non-example. Multiplication by `2` on the tangent spaces of the plane is not a path of
almost complex structures, so all its moduli spaces are empty. -/
theorem not_isAlmostComplexPath_mulStructure_two :
    ¬ IsAlmostComplexPath 𝓘(ℝ, ℂ) (X := ℂ) (mulStructure 2) := by
  intro h
  have h1 := h.1 0 (Set.left_mem_Icc.mpr zero_le_one) 0 (1 : ℂ)
  have h2 : (2 : ℂ) * (2 * 1) = -1 := h1
  norm_num at h2

/-- Example. Multiplication by `i` for the parameters `0 ≤ s ≤ 1` and by `2` for all others is a
smooth path of almost complex structures of the plane: a path is given on `[0, 1]` only. -/
theorem isAlmostComplexPath_mulStructure_Icc :
    IsAlmostComplexPath 𝓘(ℝ, ℂ) (X := ℂ)
      fun s => mulStructure (if s ∈ Icc (0 : ℝ) 1 then I else 2) s :=
  (isAlmostComplexPath_congr fun s hs => by rw [if_pos hs]).2
    (isAlmostComplexPath_mulStructure I_mul_I)

/-- Property. Along a smooth path of almost complex structures of the plane the image `J_s v` of
a tangent vector is continuous in the parameter `s ∈ [0, 1]`. -/
theorem continuousOn_apply_of_isAlmostComplexPath
    {J : ℝ → ∀ p : ℂ, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p}
    (h : IsAlmostComplexPath 𝓘(ℝ, ℂ) (X := ℂ) J) (p v : ℂ) :
    ContinuousOn (fun s => (J s p v : ℂ)) (Icc 0 1) := by
  let x₀ : TangentBundle 𝓘(ℝ, ℂ) ℂ := ⟨p, v⟩
  have hγ : Continuous fun s : ℝ => ((s, x₀) : ℝ × TangentBundle 𝓘(ℝ, ℂ) ℂ) :=
    continuous_id.prodMk continuous_const
  have hsnd : Continuous fun x : TangentBundle 𝓘(ℝ, ℂ) ℂ => (x.2 : ℂ) :=
    (contMDiff_snd_tangentBundle_modelSpace (n := ∞) ℂ 𝓘(ℝ, ℂ)).continuous
  exact hsnd.comp_continuousOn
    (h.2.continuousOn.comp hγ.continuousOn fun s hs => ⟨hs, mem_univ _⟩)

/-- The function that jumps from `i` to `-i` at `1 / 2` is not continuous. -/
theorem not_continuousOn_jump :
    ¬ ContinuousOn (fun s : ℝ => if 1 / 2 < s then -I else I) (Icc 0 1) := by
  intro h
  obtain ⟨c, -, hc⟩ := intermediate_value_Icc' zero_le_one (continuous_im.comp_continuousOn h)
    (show (0 : ℝ) ∈ Icc (if 1 / 2 < (1 : ℝ) then -I else I).im
      (if 1 / 2 < (0 : ℝ) then -I else I).im by norm_num)
  have hc' : (if 1 / 2 < c then -I else I).im = 0 := hc
  split_ifs at hc' <;> simp at hc'

/-- Non-example. The family that is multiplication by `i` for the parameters `s ≤ 1 / 2` and by
`-i` for `s > 1 / 2` consists of almost complex structures of the plane, but it jumps, so it is
not a smooth path of them. -/
theorem not_isAlmostComplexPath_jump :
    (∀ s : ℝ, IsAlmostComplexPath 𝓘(ℝ, ℂ) (X := ℂ)
        fun _ => mulStructure (if 1 / 2 < s then -I else I) s) ∧
      ¬ IsAlmostComplexPath 𝓘(ℝ, ℂ) (X := ℂ)
        fun s => mulStructure (if 1 / 2 < s then -I else I) s := by
  refine ⟨fun s => isAlmostComplexPath_mulStructure (by split_ifs <;> simp), fun h => ?_⟩
  refine not_continuousOn_jump
    ((continuousOn_apply_of_isAlmostComplexPath h 0 1).congr fun s _ => ?_)
  exact (mul_one (if 1 / 2 < s then -I else I)).symm

/-- The other form. On a vector space a family of endomorphisms is a smooth path of almost complex
structures exactly when they have square `-1` and `J_s v` at the point `p` is a smooth function of
`(s, p, v)`, for `s ∈ [0, 1]`. -/
theorem isAlmostComplexPath_iff_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : ℝ → ∀ p : E, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p} :
    IsAlmostComplexPath 𝓘(ℝ, E) (X := E) J ↔
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : E) (v : TangentSpace 𝓘(ℝ, E) p), J s p (J s p v) = -v) ∧
        ContDiffOn ℝ ∞ (fun a : ℝ × E × E => (J a.1 a.2.1 a.2.2 : E)) (Icc 0 1 ×ˢ univ) := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have hsec : ContMDiff 𝓘(ℝ, ℝ × E × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) ∞
        fun a : ℝ × E × E => (a.1, (⟨a.2.1, a.2.2⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
      refine contDiff_fst.contMDiff.prodMk fun a => ?_
      rw [Bundle.contMDiffAt_totalSpace]
      simp only [trivializationAt_model_space_apply]
      exact ⟨(contDiff_fst.comp contDiff_snd).contMDiff.contMDiffAt,
        (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffAt⟩
    exact ((contMDiff_snd_tangentBundle_modelSpace (n := ∞) E 𝓘(ℝ, E)).comp_contMDiffOn
      (h.comp hsec.contMDiffOn fun a ha => ⟨ha.1, mem_univ _⟩)).contDiffOn
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, ℝ × E × E) ∞
        fun a : ℝ × TangentBundle 𝓘(ℝ, E) E => (a.1, a.2.1, (a.2.2 : E)) :=
      contMDiff_fst.prodMk_space (((Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E))).comp
        contMDiff_snd).prodMk_space
          ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp contMDiff_snd))
    intro a ha
    rw [Bundle.contMDiffWithinAt_totalSpace]
    simp only [trivializationAt_model_space_apply]
    exact ⟨((Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E))).comp contMDiff_snd).contMDiffOn a ha,
      (h.contMDiffOn.comp h1.contMDiffOn fun a ha => ⟨ha.1, mem_univ _⟩) a ha⟩

/-- The structure of the plane that sends `1` to `c + i`. -/
noncomputable def shearMap (c : ℝ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight ((c : ℂ) + I) - imCLM.smulRight (1 + (c : ℂ) ^ 2 + c * I)

theorem shear_apply (c : ℝ) (v : ℂ) :
    shearMap c v = v.re • ((c : ℂ) + I) - v.im • (1 + (c : ℂ) ^ 2 + c * I) :=
  rfl

/-- Value. The structures of the plane that send `1` to `f s + i` form a smooth path exactly when `f`
is smooth on `[0, 1]`: finitely many derivatives are not enough. -/
theorem isAlmostComplexPath_shear_iff {f : ℝ → ℝ} :
    IsAlmostComplexPath 𝓘(ℝ, ℂ) (X := ℂ) (fun s _ => shearMap (f s)) ↔
      ContDiffOn ℝ ∞ f (Icc 0 1) := by
  refine isAlmostComplexPath_iff_contDiffOn.trans ⟨fun h => ?_, fun h => ⟨fun s _ p v => ?_, ?_⟩⟩
  · have h1 : ContDiff ℝ ∞ fun s : ℝ => ((s, 0, 1) : ℝ × ℂ × ℂ) := by fun_prop
    have h2 := reCLM.contDiff.comp_contDiffOn
      (h.2.comp h1.contDiffOn fun s hs => ⟨hs, mem_univ _⟩)
    refine h2.congr fun s _ => ?_
    change f s = (shearMap (f s) 1).re
    simp [shear_apply]
  · have h1 : ∀ v : ℂ, shearMap (f s) (shearMap (f s) v) = -v := fun v => by
      refine Complex.ext ?_ ?_ <;> simp [shear_apply, pow_two] <;> ring
    exact h1 v
  · have h1 : ContDiffOn ℝ ∞ (fun a : ℝ × ℂ × ℂ => (f a.1 : ℂ)) (Icc 0 1 ×ˢ univ) :=
      ofRealCLM.contDiff.comp_contDiffOn (h.comp contDiff_fst.contDiffOn fun a ha => ha.1)
    have h2 : ContDiff ℝ ∞ fun a : ℝ × ℂ × ℂ => a.2.2 := contDiff_snd.comp contDiff_snd
    exact ((reCLM.contDiff.comp h2).contDiffOn.smul (h1.add contDiffOn_const)).sub
      ((imCLM.contDiff.comp h2).contDiffOn.smul
        ((contDiffOn_const.add (h1.pow 2)).add (h1.mul contDiffOn_const)))

/-- Non-example. The structures that send `1` to `t |t| + i`, for `t = s - 1 / 2`, depend on `s`
with a continuous derivative, but not with a second one: they are no smooth path. -/
theorem not_isAlmostComplexPath_shear_mul_abs :
    ¬ IsAlmostComplexPath 𝓘(ℝ, ℂ) (X := ℂ)
      fun s _ => shearMap ((s - 1 / 2) * |s - 1 / 2|) := fun h => by
  refine Real.not_contDiff_two_mul_abs (contDiff_iff_contDiffAt.2 fun x => ?_)
  rcases eq_or_ne x 0 with rfl | hx
  · have h1 := ((isAlmostComplexPath_shear_iff.1 h).contDiffAt (x := (1 / 2 : ℝ))
      (Icc_mem_nhds (by norm_num) (by norm_num))).of_le (m := 2) (by decide)
    have h2 : ContDiffAt ℝ 2 (fun x : ℝ => x + 1 / 2) 0 := by fun_prop
    have h3 := ContDiffAt.comp (x := (0 : ℝ)) (g := fun s : ℝ => (s - 1 / 2) * |s - 1 / 2|)
      (by simpa using h1) h2
    simpa [Function.comp_def] using h3
  · exact contDiffAt_id.mul (contDiffAt_abs hx)

/-- The other form. For multiplication by `c` in the plane, a map of the disk is holomorphic
when it is smooth in the open disk and its real derivative sends `i` to `c` times the image of
`1`. -/
theorem isHolomorphicDisk_mulStructure_iff (c : ℂ) (u : C(closedBall (0 : ℂ) 1, ℂ)) :
    IsHolomorphicDisk 𝓘(ℝ, ℂ) (mulStructure c) u ↔
      ContDiffOn ℝ ∞ (diskExtension u) (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1,
        fderiv ℝ (diskExtension u) z I = c * fderiv ℝ (diskExtension u) z 1 := by
  unfold IsHolomorphicDisk
  rw [contMDiffOn_iff_contDiffOn]
  refine and_congr_right fun _ => forall₂_congr fun z hz => ?_
  rw [mfderiv_eq_fderiv]
  rfl

/-- Value. For the standard complex structure of the plane, the holomorphic disks are the maps
of the closed disk that are complex differentiable in the open disk. -/
theorem isHolomorphicDisk_mulStructure_I_iff (u : C(closedBall (0 : ℂ) 1, ℂ)) :
    IsHolomorphicDisk 𝓘(ℝ, ℂ) (mulStructure I) u ↔
      DifferentiableOn ℂ (diskExtension u) (ball 0 1) := by
  rw [isHolomorphicDisk_mulStructure_iff, contDiffOn_and_fderiv_I_iff]

/-- Value. For the conjugate complex structure of the plane, the holomorphic disks are the maps
of the closed disk whose complex conjugate is complex differentiable in the open disk. -/
theorem isHolomorphicDisk_mulStructure_neg_I_iff (u : C(closedBall (0 : ℂ) 1, ℂ)) :
    IsHolomorphicDisk 𝓘(ℝ, ℂ) (mulStructure (-I)) u ↔
      DifferentiableOn ℂ (fun z => (starRingEnd ℂ) (diskExtension u z)) (ball 0 1) := by
  rw [isHolomorphicDisk_mulStructure_iff, contDiffOn_and_fderiv_neg_I_iff]

/-- The extension of the inclusion of the disk is the identity on the closed disk. -/
theorem diskExtension_incl {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : diskExtension incl z = z :=
  diskExtension_of_mem incl hz

/-- Example. The inclusion of the disk in the plane is a holomorphic disk for the standard
complex structure. -/
theorem isHolomorphicDisk_incl : IsHolomorphicDisk 𝓘(ℝ, ℂ) (mulStructure I) incl := by
  rw [isHolomorphicDisk_mulStructure_I_iff]
  exact differentiableOn_id.congr fun z hz => diskExtension_incl (ball_subset_closedBall hz)

/-- Non-example. The inclusion of the disk is not a holomorphic disk for the conjugate complex
structure: the sign in `du ∘ i = J ∘ du` matters. -/
theorem not_isHolomorphicDisk_incl_neg_I :
    ¬ IsHolomorphicDisk 𝓘(ℝ, ℂ) (mulStructure (-I)) incl := by
  intro h
  have h1 := (isHolomorphicDisk_mulStructure_I_iff incl).1 isHolomorphicDisk_incl
  have h2 := (isHolomorphicDisk_mulStructure_neg_I_iff incl).1 h
  have hhalf : (1 / 2 : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]
    norm_num
  have key := eqOn_const_of_differentiableOn_conj (continuousOn_diskExtension incl) h1 h2 _ hhalf
  rw [diskExtension_incl hhalf, diskExtension_incl (mem_closedBall_self zero_le_one)] at key
  norm_num at key

/-- Non-example. The reflection of the disk in the real axis is not a holomorphic disk for the
standard complex structure. -/
theorem not_isHolomorphicDisk_conj :
    ¬ IsHolomorphicDisk 𝓘(ℝ, ℂ) (mulStructure I) (incl.comp conjDisk) := by
  intro h
  have h1 := (isHolomorphicDisk_mulStructure_I_iff _).1 h
  have hext : ∀ z ∈ closedBall (0 : ℂ) 1,
      diskExtension (incl.comp conjDisk) z = (starRingEnd ℂ) z := fun z hz =>
    diskExtension_of_mem _ hz
  have h2 : DifferentiableOn ℂ (fun z => (starRingEnd ℂ) (diskExtension (incl.comp conjDisk) z))
      (ball 0 1) := differentiableOn_id.congr fun z hz => by
    rw [hext z (ball_subset_closedBall hz)]
    simp
  have hhalf : (1 / 2 : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]
    norm_num
  have key := eqOn_const_of_differentiableOn_conj (continuousOn_diskExtension _) h1 h2 _ hhalf
  rw [hext _ hhalf, hext _ (mem_closedBall_self zero_le_one)] at key
  norm_num at key

/-- Example. The reflection of the disk in the real axis is a holomorphic disk for the conjugate
complex structure. -/
theorem isHolomorphicDisk_conj_neg_I :
    IsHolomorphicDisk 𝓘(ℝ, ℂ) (mulStructure (-I)) (incl.comp conjDisk) := by
  rw [isHolomorphicDisk_mulStructure_neg_I_iff]
  refine differentiableOn_id.congr fun z hz => ?_
  rw [diskExtension_of_mem _ (ball_subset_closedBall hz)]
  change (starRingEnd ℂ) ((starRingEnd ℂ) z) = z
  simp

end Plane

/-! ### Translates -/

section Translates

variable {X : Type*} [TopologicalSpace X]

/-- The other form. A map of the disk is a translate of another exactly when it is its composite
with one of the automorphisms `z ↦ (z - i c) / (1 + i c z)`, `|c| < 1`, of the closed disk. -/
theorem isTranslate_iff {u v : C(closedBall (0 : ℂ) 1, X)} :
    IsTranslate u v ↔ ∃ (c : ℝ) (hc : |c| < 1), v = u.comp (diskTranslation c hc) := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, ContinuousMap.ext fun z =>
      h z (diskTranslation c hc z) ((eq_diskTranslation_iff hc z _).1 rfl)⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c, hc, fun z z' h => ?_⟩
    rw [(eq_diskTranslation_iff hc z z').2 h]
    rfl

/-- Property. Every map of the disk is a translate of itself. -/
theorem isTranslate_refl (u : C(closedBall (0 : ℂ) 1, X)) : IsTranslate u u :=
  isTranslate_iff.2 ⟨0, by simp, ContinuousMap.ext fun z => by simp [diskTranslation_zero]⟩

/-- Property. A translate of a translate of a map is a translate of the map: the translations
form a group. -/
theorem isTranslate_trans {u v w : C(closedBall (0 : ℂ) 1, X)} (huv : IsTranslate u v)
    (hvw : IsTranslate v w) : IsTranslate u w := by
  obtain ⟨c, hc, rfl⟩ := isTranslate_iff.1 huv
  obtain ⟨d, hd, rfl⟩ := isTranslate_iff.1 hvw
  exact isTranslate_iff.2 ⟨(c + d) / (1 + c * d), abs_add_div_one_add_mul_lt hc hd,
    ContinuousMap.ext fun z => by simp [diskTranslation_comp hc hd]⟩

/-- Property. If a map is a translate of another, then the other is a translate of it. -/
theorem isTranslate_symm {u v : C(closedBall (0 : ℂ) 1, X)} (huv : IsTranslate u v) :
    IsTranslate v u := by
  obtain ⟨c, hc, rfl⟩ := isTranslate_iff.1 huv
  exact isTranslate_iff.2 ⟨-c, by rwa [abs_neg], ContinuousMap.ext fun z => by
    simp [diskTranslation_neg_comp hc]⟩

/-- Value. A translate of a map has the same value at `-i`, the end `t = -∞` of the strip. -/
theorem isTranslate_apply_neg_I {u v : C(closedBall (0 : ℂ) 1, X)} (huv : IsTranslate u v)
    (h : (-I : ℂ) ∈ closedBall (0 : ℂ) 1) : v ⟨-I, h⟩ = u ⟨-I, h⟩ := by
  obtain ⟨c, hc, rfl⟩ := isTranslate_iff.1 huv
  exact congrArg u (Subtype.ext (diskTranslationFun_neg_I hc))

/-- Value. A translate of a map has the same value at `i`, the end `t = +∞` of the strip. -/
theorem isTranslate_apply_I {u v : C(closedBall (0 : ℂ) 1, X)} (huv : IsTranslate u v)
    (h : (I : ℂ) ∈ closedBall (0 : ℂ) 1) : v ⟨I, h⟩ = u ⟨I, h⟩ := by
  obtain ⟨c, hc, rfl⟩ := isTranslate_iff.1 huv
  exact congrArg u (Subtype.ext (diskTranslationFun_I hc))

/-- Value. The only translate of a constant map is the map itself. -/
theorem isTranslate_const_iff (x : X) {v : C(closedBall (0 : ℂ) 1, X)} :
    IsTranslate (ContinuousMap.const _ x) v ↔ v = ContinuousMap.const _ x := by
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := isTranslate_iff.1 h
    rfl
  · rintro rfl
    exact isTranslate_refl _

/-- Property. A translate of a Whitney disk from `x` to `y` is a Whitney disk from `x` to `y`. -/
theorem isTranslate_isWhitneyDisk {u v : C(closedBall (0 : ℂ) 1, X)} (huv : IsTranslate u v)
    {Tα Tβ : Set X} {x y : X} (hu : IsWhitneyDisk Tα Tβ x y u) : IsWhitneyDisk Tα Tβ x y v := by
  obtain ⟨c, hc, rfl⟩ := isTranslate_iff.1 huv
  exact hu.comp_diskTranslation hc

/-- Property. A translate of a Whitney disk from `x` to `y` lies in the class of the disk. -/
theorem isTranslate_whitneyClass_eq {u v : C(closedBall (0 : ℂ) 1, X)} (huv : IsTranslate u v)
    {Tα Tβ : Set X} {x y : X} (hu : IsWhitneyDisk Tα Tβ x y u)
    (hv : IsWhitneyDisk Tα Tβ x y v) :
    (Quot.mk _ ⟨u, hu⟩ : WhitneyClass Tα Tβ x y) = Quot.mk _ ⟨v, hv⟩ := by
  obtain ⟨c, hc, rfl⟩ := isTranslate_iff.1 huv
  exact (hu.whitneyClass_mk_comp_diskTranslation hc).symm

/-- The open unit disk is dense in the closed unit disk. -/
theorem dense_ball_closedBall :
    Dense {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} := by
  rw [Subtype.dense_iff]
  have h : ((↑) : closedBall (0 : ℂ) 1 → ℂ) '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} =
      ball 0 1 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact mem_ball_zero_iff.2 hw
    · intro hz
      exact ⟨⟨z, ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz, rfl⟩
  rw [h, closure_ball (0 : ℂ) one_ne_zero]

/-- The source's form. The translates of a map `u` of the disk are the maps that correspond to
the translates `(s, t) ↦ U (s, t + t₀)`, `t₀ ∈ ℝ`, of the corresponding map `U` of the strip
`[0, 1] × ℝ`. -/
theorem isTranslate_iff_strip [T2Space X] {u v : C(closedBall (0 : ℂ) 1, X)} :
    IsTranslate u v ↔ ∃ t₀ : ℝ, ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 →
      diskExtension v (stripMap w) = diskExtension u (stripMap (w + t₀ * I)) := by
  have hmem : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → stripMap w ∈ closedBall (0 : ℂ) 1 :=
    fun w h0 h1 => mem_closedBall_zero_iff.2 (norm_stripMap_le h0 h1)
  have hmem' : ∀ (t₀ : ℝ) (w : ℂ), 0 ≤ w.re → w.re ≤ 1 →
      stripMap (w + t₀ * I) ∈ closedBall (0 : ℂ) 1 := fun t₀ w h0 h1 =>
    hmem _ (by simpa using h0) (by simpa using h1)
  have hc : ∀ t₀ : ℝ, |-Real.tanh (π * t₀ / 2)| < 1 := fun t₀ => by
    rw [abs_neg]
    exact Real.abs_tanh_lt_one _
  have key : ∀ (t₀ : ℝ) (w : ℂ) (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1),
      diskExtension u (stripMap (w + t₀ * I)) =
        u (diskTranslation (-Real.tanh (π * t₀ / 2)) (hc t₀) ⟨stripMap w, hmem w h0 h1⟩) := by
    intro t₀ w h0 h1
    rw [diskExtension_of_mem u (hmem' t₀ w h0 h1)]
    exact congrArg u (Subtype.ext (stripMap_add_mul_I t₀ h0 h1))
  constructor
  · intro h
    obtain ⟨c, hc', rfl⟩ := isTranslate_iff.1 h
    have hc'' : c ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 hc'
    refine ⟨-(2 / π) * Real.artanh c, fun w h0 h1 => ?_⟩
    have ht : -Real.tanh (π * (-(2 / π) * Real.artanh c) / 2) = c := by
      have : π * (-(2 / π) * Real.artanh c) / 2 = -Real.artanh c := by
        field_simp
      rw [this, Real.tanh_neg, Real.tanh_artanh hc'', neg_neg]
    rw [key _ w h0 h1, diskExtension_of_mem _ (hmem w h0 h1)]
    simp only [ht]
    rfl
  · rintro ⟨t₀, h⟩
    refine isTranslate_iff.2 ⟨-Real.tanh (π * t₀ / 2), hc t₀, ?_⟩
    refine DFunLike.coe_injective (Continuous.ext_on dense_ball_closedBall v.continuous
      (u.comp (diskTranslation _ (hc t₀))).continuous fun z hz => ?_)
    have hz' : ‖(z : ℂ)‖ < 1 := hz
    have h0 := re_stripInv_pos hz'
    have h1 := re_stripInv_lt_one hz'
    have hzw : (⟨stripMap (stripInv z), hmem _ h0.le h1.le⟩ : closedBall (0 : ℂ) 1) = z :=
      Subtype.ext (stripMap_stripInv hz')
    have h2 := h (stripInv z) h0.le h1.le
    rw [key t₀ _ h0.le h1.le, diskExtension_of_mem v (hmem _ h0.le h1.le), hzw] at h2
    exact h2

/-- Value. The translates of the inclusion of the disk by different automorphisms are
different: on a map that is not constant the translations act freely. -/
theorem incl_comp_diskTranslation_injective {c d : ℝ} (hc : |c| < 1) (hd : |d| < 1)
    (h : incl.comp (diskTranslation c hc) = incl.comp (diskTranslation d hd)) : c = d := by
  refine diskTranslation_injective hc hd (ContinuousMap.ext fun z => Subtype.ext ?_)
  exact congrArg (fun f : C(closedBall (0 : ℂ) 1, ℂ) => f z) h

/-- Property. The translations act freely on the maps of the disk that are not constant: a map that
has the same translate for two different automorphisms is constant. -/
theorem eq_const_of_comp_diskTranslation_eq [T2Space X] {u : C(closedBall (0 : ℂ) 1, X)} {c d : ℝ}
    (hc : |c| < 1) (hd : |d| < 1) (hcd : c ≠ d)
    (h : u.comp (diskTranslation c hc) = u.comp (diskTranslation d hd)) :
    ∃ x, u = ContinuousMap.const _ x := by
  have hI : (I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hnI : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hmem : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → stripMap w ∈ closedBall (0 : ℂ) 1 :=
    fun w h0 h1 => mem_closedBall_zero_iff.2 (norm_stripMap_le h0 h1)
  obtain ⟨-, -, hbot, htop⟩ := IsWhitneyDisk.strip (Tα := univ) (Tβ := univ)
    (x := u ⟨-I, hnI⟩) (y := u ⟨I, hI⟩) (u := u)
    ⟨fun z hz => congrArg u (Subtype.ext hz), fun z hz => congrArg u (Subtype.ext hz),
      fun _ _ _ => mem_univ _, fun _ _ _ => mem_univ _⟩
  -- a translation of the disk moves the points of the strip by a constant
  have key : ∀ (e : ℝ) (he : |e| < 1) (w : ℂ) (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1),
      u (diskTranslation e he ⟨stripMap w, hmem w h0 h1⟩) =
        diskExtension u (stripMap (w + (-(2 / π) * Real.artanh e : ℝ) * I)) := by
    intro e he w h0 h1
    have ht : -Real.tanh (π * (-(2 / π) * Real.artanh e) / 2) = e := by
      have : π * (-(2 / π) * Real.artanh e) / 2 = -Real.artanh e := by field_simp
      rw [this, Real.tanh_neg, Real.tanh_artanh (abs_lt.1 he), neg_neg]
    rw [diskExtension_of_mem u (hmem _ (by simpa using h0) (by simpa using h1))]
    refine congrArg u (Subtype.ext (Eq.symm ((stripMap_add_mul_I _ h0 h1).trans ?_)))
    rw [ht]
    rfl
  set T : ℝ := -(2 / π) * Real.artanh d - -(2 / π) * Real.artanh c with hT
  have hT0 : T ≠ 0 := by
    intro h0
    have h1 : Real.artanh c = Real.artanh d :=
      mul_left_cancel₀ (neg_ne_zero.2 (by positivity : (2 / π : ℝ) ≠ 0)) (by linarith)
    exact hcd (by rw [← Real.tanh_artanh (abs_lt.1 hc), h1, Real.tanh_artanh (abs_lt.1 hd)])
  have hper : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 →
      diskExtension u (stripMap (w + T * I)) = diskExtension u (stripMap w) := by
    intro w h0 h1
    have h2 := key c hc (w + ((2 / π) * Real.artanh c : ℝ) * I) (by simpa using h0)
      (by simpa using h1)
    have h3 := key d hd (w + ((2 / π) * Real.artanh c : ℝ) * I) (by simpa using h0)
      (by simpa using h1)
    have h4 := h2.symm.trans ((DFunLike.congr_fun h _).trans h3)
    have e1 : w + ((2 / π) * Real.artanh c : ℝ) * I + (-(2 / π) * Real.artanh c : ℝ) * I = w := by
      push_cast
      ring
    have e2 : w + ((2 / π) * Real.artanh c : ℝ) * I + (-(2 / π) * Real.artanh d : ℝ) * I =
        w + T * I := by
      rw [hT]
      push_cast
      ring
    rw [e1, e2] at h4
    exact h4.symm
  have hiter : ∀ (n : ℕ) (w : ℂ), 0 ≤ w.re → w.re ≤ 1 →
      diskExtension u (stripMap (w + ((n * T : ℝ) : ℂ) * I)) = diskExtension u (stripMap w) := by
    intro n
    induction n with
    | zero => intro w _ _; simp
    | succ n ih =>
      intro w h0 h1
      rw [← hper w h0 h1, ← ih (w + T * I) (by simpa using h0) (by simpa using h1)]
      congr 2
      push_cast
      ring
  obtain ⟨x, hx⟩ : ∃ x, ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → diskExtension u (stripMap w) = x := by
    rcases lt_or_gt_of_ne hT0 with hneg | hpos
    · exact ⟨_, fun w h0 h1 => tendsto_nhds_unique (l := atTop) tendsto_const_nhds
        (((hbot w h0 h1).comp (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hneg)).congr
          fun n : ℕ => hiter n w h0 h1)⟩
    · exact ⟨_, fun w h0 h1 => tendsto_nhds_unique (l := atTop) tendsto_const_nhds
        (((htop w h0 h1).comp (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)).congr
          fun n : ℕ => hiter n w h0 h1)⟩
  refine ⟨x, DFunLike.coe_injective (Continuous.ext_on dense_ball_closedBall u.continuous
    (ContinuousMap.const _ x).continuous fun z hz => ?_)⟩
  have hz' : ‖(z : ℂ)‖ < 1 := hz
  have h0 := hx (stripInv z) (re_stripInv_pos hz').le (re_stripInv_lt_one hz').le
  rw [stripMap_stripInv hz', diskExtension_of_mem u z.2] at h0
  exact h0

/-- Value. The inclusion of the disk has infinitely many translates. -/
theorem infinite_setOf_isTranslate_incl :
    {v : C(closedBall (0 : ℂ) 1, ℂ) | IsTranslate incl v}.Infinite := by
  have hmaps : ∀ c : Ioo (-1 : ℝ) 1, |(c : ℝ)| < 1 := fun c => abs_lt.2 c.2
  have hinj : Function.Injective fun c : Ioo (-1 : ℝ) 1 =>
      incl.comp (diskTranslation c (hmaps c)) := fun c d h =>
    Subtype.ext (incl_comp_diskTranslation_injective (hmaps c) (hmaps d) h)
  have hinf : Infinite (Ioo (-1 : ℝ) 1) := (Ioo_infinite (by norm_num)).to_subtype
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨c, rfl⟩
  exact isTranslate_iff.2 ⟨c, hmaps c, rfl⟩

end Translates

/-! ### Translates of holomorphic disks and the moduli spaces -/

section Moduli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p} {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y}

/-- Property. For a path of almost complex structures, a translate of a holomorphic disk is a
holomorphic disk: the translations of the strip preserve the equation `∂u/∂s + J_s ∂u/∂t = 0`. -/
theorem isTranslate_isHolomorphicDisk
    (hJ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ (p : X) (v : TangentSpace I p), J s p (J s p v) = -v)
    {u v : C(closedBall (0 : ℂ) 1, X)} (huv : IsTranslate u v) (hu : IsHolomorphicDisk I J u) :
    IsHolomorphicDisk I J v := by
  obtain ⟨c, hc, rfl⟩ := isTranslate_iff.1 huv
  obtain ⟨hs, heq⟩ := hu
  unfold IsHolomorphicDisk
  rw [diskExtension_comp]
  have hval : ∀ z ∈ ball (0 : ℂ) 1,
      diskExtension (incl.comp (diskTranslation c hc)) z = diskTranslationFun c z := fun z hz =>
    diskExtension_diskTranslation hc (ball_subset_closedBall hz)
  have hmaps : ∀ z ∈ ball (0 : ℂ) 1,
      diskExtension (incl.comp (diskTranslation c hc)) z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [hval z hz, mem_ball_zero_iff]
    exact norm_diskTranslationFun_lt hc (mem_ball_zero_iff.1 hz)
  have hder : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (diskExtension (incl.comp (diskTranslation c hc)))
      ((1 - c ^ 2) / (1 + Complex.I * c * z) ^ 2) z := fun z hz =>
    (hasDerivAt_diskTranslationFun c
      (one_add_I_mul_ne_zero hc (mem_ball_zero_iff.1 hz).le)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hval)
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (diskExtension (incl.comp (diskTranslation c hc)))
      (ball 0 1) :=
    ((DifferentiableOn.contDiffOn (fun z hz =>
      (hder z hz).differentiableAt.differentiableWithinAt) isOpen_ball).restrict_scalars
        ℝ).contMDiffOn
  refine ⟨hs.comp hsm hmaps, fun z hz => ?_⟩
  have hf : MDifferentiableAt 𝓘(ℝ, ℂ) I (diskExtension u)
      (diskExtension (incl.comp (diskTranslation c hc)) z) :=
    (hs.contMDiffAt (isOpen_ball.mem_nhds (hmaps z hz))).mdifferentiableAt (by simp)
  have hj := hJ (stripCoordinate z) (stripCoordinate_mem_Ioo (mem_ball_zero_iff.1 hz))
    ((diskExtension u ∘ diskExtension (incl.comp (diskTranslation c hc))) z)
  have h := heq _ (hmaps z hz)
  have hsc : stripCoordinate (diskExtension (incl.comp (diskTranslation c hc)) z) =
      stripCoordinate z := by
    rw [hval z hz, stripCoordinate_diskTranslationFun hc (mem_ball_zero_iff.1 hz).le]
  rw [hsc] at h
  exact mfderiv_comp_I_eq (j := J (stripCoordinate z)
    ((diskExtension u ∘ diskExtension (incl.comp (diskTranslation c hc))) z)) hj hf (hder z hz) h

variable [IsManifold I ∞ X]

/-- Property. Every holomorphic disk of a class lies in an element of the unparametrised moduli
space of the class, the set of its translates. -/
theorem setOf_isTranslate_mem_unparametrizedModuli {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ moduliSpace I J Tα Tβ x y φ) :
    {v | IsTranslate u v} ∈ unparametrizedModuli I J Tα Tβ x y φ ∧ u ∈ {v | IsTranslate u v} :=
  ⟨⟨u, hu, rfl⟩, isTranslate_refl u⟩

/-- Property. The unparametrised moduli space of a class is a partition of its moduli space:
the union of its elements is the set of the holomorphic disks of the class.  So the
translations of the strip act on the moduli space. -/
theorem sUnion_unparametrizedModuli :
    ⋃₀ unparametrizedModuli I J Tα Tβ x y φ = moduliSpace I J Tα Tβ x y φ := by
  apply Subset.antisymm
  · rintro v ⟨O, ⟨u, ⟨hJ, hu, hφ, hhol⟩, rfl⟩, huv⟩
    have hv := isTranslate_isWhitneyDisk huv hu
    exact ⟨hJ, hv, (isTranslate_whitneyClass_eq huv hu hv).symm.trans hφ,
      isTranslate_isHolomorphicDisk (fun s hs => hJ.1 s (Ioo_subset_Icc_self hs)) huv hhol⟩
  · intro u hu
    exact ⟨_, (setOf_isTranslate_mem_unparametrizedModuli hu).1, isTranslate_refl u⟩

/-- Property. The translations of the strip act on the moduli space of a class, and they act freely
on its disks that are not constant. -/
theorem comp_diskTranslation_mem_moduliSpace [T2Space X] {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ moduliSpace I J Tα Tβ x y φ) :
    (∀ (c : ℝ) (hc : |c| < 1), u.comp (diskTranslation c hc) ∈ moduliSpace I J Tα Tβ x y φ) ∧
      ((∀ p : X, u ≠ ContinuousMap.const _ p) → ∀ (c d : ℝ) (hc : |c| < 1) (hd : |d| < 1),
        u.comp (diskTranslation c hc) = u.comp (diskTranslation d hd) → c = d) := by
  refine ⟨fun c hc => ?_, fun hne c d hc hd h => ?_⟩
  · rw [← sUnion_unparametrizedModuli]
    exact ⟨_, (setOf_isTranslate_mem_unparametrizedModuli hu).1, isTranslate_iff.2 ⟨c, hc, rfl⟩⟩
  · by_contra hcd
    obtain ⟨p, hp⟩ := eq_const_of_comp_diskTranslation_eq hc hd hcd h
    exact hne p hp

/-- Property. Two elements of the unparametrised moduli space of a class that have a disk in
common are equal: the elements are pairwise disjoint. -/
theorem eq_of_mem_unparametrizedModuli_of_mem {O₁ O₂ : Set C(closedBall (0 : ℂ) 1, X)}
    (h₁ : O₁ ∈ unparametrizedModuli I J Tα Tβ x y φ)
    (h₂ : O₂ ∈ unparametrizedModuli I J Tα Tβ x y φ) {v : C(closedBall (0 : ℂ) 1, X)}
    (hv₁ : v ∈ O₁) (hv₂ : v ∈ O₂) : O₁ = O₂ := by
  obtain ⟨u₁, -, rfl⟩ := h₁
  obtain ⟨u₂, -, rfl⟩ := h₂
  ext w
  exact ⟨fun hw => isTranslate_trans (isTranslate_trans hv₂ (isTranslate_symm hv₁)) hw,
    fun hw => isTranslate_trans (isTranslate_trans hv₁ (isTranslate_symm hv₂)) hw⟩

/-- Property. An element of the unparametrised moduli space is the set of the translates of
each of its members; in particular it is not empty. -/
theorem eq_setOf_isTranslate_of_mem {O : Set C(closedBall (0 : ℂ) 1, X)}
    (h : O ∈ unparametrizedModuli I J Tα Tβ x y φ) :
    O.Nonempty ∧ ∀ u ∈ O, O = {v | IsTranslate u v} := by
  obtain ⟨u₀, -, rfl⟩ := h
  refine ⟨⟨u₀, isTranslate_refl u₀⟩, fun u hu => ?_⟩
  ext w
  exact ⟨fun hw => isTranslate_trans (isTranslate_symm hu) hw,
    fun hw => isTranslate_trans hu hw⟩

/-- Property. The unparametrised moduli space of a class is empty exactly when the class has no
holomorphic disk. -/
theorem unparametrizedModuli_eq_empty_iff :
    unparametrizedModuli I J Tα Tβ x y φ = ∅ ↔ moduliSpace I J Tα Tβ x y φ = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 hne
    have := (setOf_isTranslate_mem_unparametrizedModuli hu).1
    rw [h] at this
    exact this
  · intro h
    by_contra hne
    obtain ⟨O, u, hu, -⟩ := nonempty_iff_ne_empty.2 hne
    rw [h] at hu
    exact hu

/-- Property. The moduli spaces of two different classes of Whitney disks are disjoint. -/
theorem disjoint_moduliSpace {φ' : WhitneyClass Tα Tβ x y} (h : φ ≠ φ') :
    Disjoint (moduliSpace I J Tα Tβ x y φ) (moduliSpace I J Tα Tβ x y φ') := by
  rw [Set.disjoint_left]
  rintro u ⟨-, hu, hφ, -⟩ ⟨-, hu', hφ', -⟩
  exact h (hφ.symm.trans hφ')

/-- Property. The moduli space of a family of endomorphisms that is not a smooth path of almost
complex structures is empty, and so is its unparametrised moduli space. -/
theorem moduliSpace_eq_empty_of_not_isAlmostComplexPath (hJ : ¬ IsAlmostComplexPath I J) :
    moduliSpace I J Tα Tβ x y φ = ∅ ∧ unparametrizedModuli I J Tα Tβ x y φ = ∅ := by
  have h : moduliSpace I J Tα Tβ x y φ = ∅ := eq_empty_of_forall_notMem fun u hu => hJ hu.1
  exact ⟨h, unparametrizedModuli_eq_empty_iff.2 h⟩

/-- Property. For a smooth path of almost complex structures the moduli space of a class
consists of the holomorphic Whitney disks that represent the class. -/
theorem mem_moduliSpace_iff (hJ : IsAlmostComplexPath I J) {u : C(closedBall (0 : ℂ) 1, X)} :
    u ∈ moduliSpace I J Tα Tβ x y φ ↔
      ∃ h : IsWhitneyDisk Tα Tβ x y u, Quot.mk _ ⟨u, h⟩ = φ ∧ IsHolomorphicDisk I J u :=
  ⟨fun h => h.2, fun h => ⟨hJ, h⟩⟩

end Moduli

/-! ### Examples in the complex plane -/

section Examples

/-- The constant disk at the origin is a Whitney disk from `0` to `0` for the real and the
imaginary axis. -/
theorem isWhitneyDisk_zero_axes :
    IsWhitneyDisk {w : ℂ | w.im = 0} {w : ℂ | w.re = 0} 0 0 (0 : C(closedBall (0 : ℂ) 1, ℂ)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Value. For the real and the imaginary axis, a Whitney disk that is complex differentiable in
the open disk is the constant disk at the origin: its square is real on the unit circle. -/
theorem eq_zero_of_isWhitneyDisk_axes {x y : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 0} {w : ℂ | w.re = 0} x y u)
    (hd : DifferentiableOn ℂ (diskExtension u) (ball 0 1)) : u = 0 := by
  obtain ⟨-, -, h3, h4⟩ := hu
  have key := eqOn_zero_of_im_eq_zero_of_re_eq_zero (continuousOn_diskExtension u) hd
    (fun z hz hre => by
      have hz' : z ∈ closedBall (0 : ℂ) 1 := by simp [hz]
      rw [diskExtension_of_mem u hz']
      exact h3 ⟨z, hz'⟩ hz hre)
    (fun z hz hre => by
      have hz' : z ∈ closedBall (0 : ℂ) 1 := by simp [hz]
      rw [diskExtension_of_mem u hz']
      exact h4 ⟨z, hz'⟩ hz hre)
  ext z
  rw [← diskExtension_of_mem u z.2, key z z.2]
  rfl

/-- Value. For the real and the imaginary axis of the plane with its standard complex
structure, the unparametrised moduli space of every class of Whitney disks from the origin to
itself has exactly one element, which consists of the constant disk alone. -/
theorem unparametrizedModuli_axes (φ : WhitneyClass {w : ℂ | w.im = 0} {w : ℂ | w.re = 0} 0 0) :
    unparametrizedModuli 𝓘(ℝ, ℂ) (mulStructure I) {w : ℂ | w.im = 0} {w : ℂ | w.re = 0} 0 0 φ =
      {{0}} := by
  have hsub : Subsingleton (WhitneyClass {w : ℂ | w.im = 0} {w : ℂ | w.re = 0} 0 0) :=
    WhitneyClass.subsingleton_of_convex convex_im_eq_zero convex_re_eq_zero 0 0
  have h0 : (0 : C(closedBall (0 : ℂ) 1, ℂ)) ∈ moduliSpace 𝓘(ℝ, ℂ) (mulStructure I)
      {w : ℂ | w.im = 0} {w : ℂ | w.re = 0} 0 0 φ :=
    ⟨isAlmostComplexPath_mulStructure I_mul_I, isWhitneyDisk_zero_axes, hsub.elim _ _,
      isHolomorphicDisk_const (mulStructure I) 0⟩
  have htr : {v : C(closedBall (0 : ℂ) 1, ℂ) | IsTranslate 0 v} = {0} := by
    ext v
    exact isTranslate_const_iff (0 : ℂ)
  ext O
  simp only [unparametrizedModuli, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, ⟨-, hu, -, hhol⟩, rfl⟩
    rw [eq_zero_of_isWhitneyDisk_axes hu ((isHolomorphicDisk_mulStructure_I_iff u).1 hhol), htr]
  · rintro rfl
    exact ⟨0, h0, htr.symm⟩

/-- Non-example. Multiplication by `2` is not a path of almost complex structures, so its
moduli space of every class between the real and the imaginary axis is empty, although the
constant disk at the origin, a Whitney disk between them, satisfies the equation of a
holomorphic disk for it. -/
theorem moduliSpace_mulStructure_two_axes
    (φ : WhitneyClass {w : ℂ | w.im = 0} {w : ℂ | w.re = 0} 0 0) :
    moduliSpace 𝓘(ℝ, ℂ) (mulStructure 2) {w : ℂ | w.im = 0} {w : ℂ | w.re = 0} 0 0 φ = ∅ ∧
      IsHolomorphicDisk 𝓘(ℝ, ℂ) (mulStructure 2) (0 : C(closedBall (0 : ℂ) 1, ℂ)) :=
  ⟨(moduliSpace_eq_empty_of_not_isAlmostComplexPath not_isAlmostComplexPath_mulStructure_two).1,
    isHolomorphicDisk_const (mulStructure 2) 0⟩

/-- The map `z ↦ (1 + Im z) / 2` of the closed disk to the real axis. -/
noncomputable def heightDisk : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => (((1 + (z : ℂ).im) / 2 : ℝ) : ℂ), by fun_prop⟩

/-- Example. The map `z ↦ (1 + Im z) / 2` is a Whitney disk from `0` to `1` when both subsets
are the real axis. -/
theorem isWhitneyDisk_heightDisk :
    IsWhitneyDisk {w : ℂ | w.im = 0} {w : ℂ | w.im = 0} 0 1 heightDisk := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z _ _ => ?_, fun z _ _ => ?_⟩
  · simp [heightDisk, hz]
  · simp [heightDisk, hz]
  · exact ofReal_im _
  · exact ofReal_im _

/-- Non-example. When both subsets are the real axis of the plane with its standard complex
structure, the unparametrised moduli space of every class of Whitney disks from `0` to `1` is
empty, although there are Whitney disks from `0` to `1`: a holomorphic disk with real boundary
values is constant. -/
theorem unparametrizedModuli_real_axis
    (φ : WhitneyClass {w : ℂ | w.im = 0} {w : ℂ | w.im = 0} 0 1) :
    unparametrizedModuli 𝓘(ℝ, ℂ) (mulStructure I) {w : ℂ | w.im = 0} {w : ℂ | w.im = 0} 0 1 φ =
      ∅ := by
  rw [unparametrizedModuli_eq_empty_iff, eq_empty_iff_forall_notMem]
  rintro u ⟨-, ⟨h1, h2, h3, h4⟩, -, hhol⟩
  have hI : (I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hnI : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have key := eqOn_const_of_im_eq_zero_of_norm_eq_one (continuousOn_diskExtension u)
    ((isHolomorphicDisk_mulStructure_I_iff u).1 hhol) (fun z hz => by
      have hz' : z ∈ closedBall (0 : ℂ) 1 := by simp [hz]
      rw [diskExtension_of_mem u hz']
      rcases le_total 0 z.re with hre | hre
      · exact h3 ⟨z, hz'⟩ hz hre
      · exact h4 ⟨z, hz'⟩ hz hre)
  have e1 := key _ hI
  have e2 := key _ hnI
  rw [diskExtension_of_mem u hI, h2 ⟨I, hI⟩ rfl] at e1
  rw [diskExtension_of_mem u hnI, h1 ⟨-I, hnI⟩ rfl, ← e1] at e2
  exact zero_ne_one e2

/-- Example. The inclusion of the disk is a holomorphic disk of its class, from `-i` to `i`
between the right half and the left half of the unit circle, for the standard complex
structure of the plane; the set of its translates, the automorphisms
`z ↦ (z - i c) / (1 + i c z)` of the disk, is an element of the unparametrised moduli space of
this class, and it is an infinite set. -/
theorem setOf_isTranslate_incl_mem_unparametrizedModuli :
    {v | IsTranslate incl v} ∈ unparametrizedModuli 𝓘(ℝ, ℂ) (mulStructure I)
        {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} (-I) I
        (Quot.mk _ ⟨incl, isWhitneyDisk_incl⟩) ∧
      {v : C(closedBall (0 : ℂ) 1, ℂ) | IsTranslate incl v}.Infinite :=
  ⟨(setOf_isTranslate_mem_unparametrizedModuli
    ⟨isAlmostComplexPath_mulStructure I_mul_I, isWhitneyDisk_incl, rfl,
      isHolomorphicDisk_incl⟩).1, infinite_setOf_isTranslate_incl⟩

/-- Non-example. The sign in `du ∘ i = J ∘ du` matters for the moduli space: for the conjugate
structure of the plane, the set of the translates of the inclusion of the disk is not an element
of the unparametrised moduli space of the class of the inclusion. -/
theorem setOf_isTranslate_incl_notMem_unparametrizedModuli_neg_I :
    {v | IsTranslate incl v} ∉ unparametrizedModuli 𝓘(ℝ, ℂ) (mulStructure (-I))
        {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} (-I) I
        (Quot.mk _ ⟨incl, isWhitneyDisk_incl⟩) := by
  rintro ⟨u, ⟨-, -, -, hhol⟩, hO⟩
  have hincl : incl ∈ {v | IsTranslate u v} := hO ▸ isTranslate_refl incl
  exact not_isHolomorphicDisk_incl_neg_I (isTranslate_isHolomorphicDisk
    (fun s _ p v => mulStructure_apply_apply (by simp) s p v) hincl hhol)

/-- A family of endomorphisms of the tangent spaces of the plane that depends on the parameter
`s`: multiplication by `-i` at the points of positive real part when `s > 1 / 2`, and
multiplication by `i` otherwise. -/
noncomputable def rightStructure :
    ℝ → ∀ p : ℂ, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p :=
  fun s p => mulStructure (if 1 / 2 < s ∧ 0 < p.re then -I else I) s p

/-- Non-example. The parameter of the path at a point of the disk is its strip coordinate, which
is greater than `1 / 2` in the right half of the disk, the side of the first subset.  For the
family of endomorphisms that is multiplication by `-i` at the points of positive real part for
the parameters `s > 1 / 2`, and multiplication by `i` otherwise, the inclusion of the disk is
not holomorphic at the point `1 / 2`, and the set of its translates is not an element of the
unparametrised moduli space of its class. -/
theorem setOf_isTranslate_incl_notMem_unparametrizedModuli_rightStructure :
    {v | IsTranslate incl v} ∉ unparametrizedModuli 𝓘(ℝ, ℂ) rightStructure
        {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} (-I) I
        (Quot.mk _ ⟨incl, isWhitneyDisk_incl⟩) := by
  rintro ⟨u, ⟨-, -, -, hhol⟩, hO⟩
  have hincl : incl ∈ {v | IsTranslate u v} := hO ▸ isTranslate_refl incl
  have hJ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ (p : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) p),
      rightStructure s p (rightStructure s p v) = -v := by
    intro s _ p v
    refine mulStructure_apply_apply ?_ s p v
    split_ifs <;> simp
  obtain ⟨-, h⟩ := isTranslate_isHolomorphicDisk hJ hincl hhol
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have h0 := h (1 / 2) hhalf
  have hev : diskExtension incl =ᶠ[𝓝 (1 / 2 : ℂ)] id :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hhalf) fun z hz =>
      diskExtension_incl (ball_subset_closedBall hz)
  have hd : fderiv ℝ (diskExtension incl) (1 / 2) = ContinuousLinearMap.id ℝ ℂ := by
    rw [hev.fderiv_eq, fderiv_id]
  have hs : 1 / 2 < stripCoordinate (1 / 2) := by
    have hval : I * (1 + I * (1 / 2)) / (1 - I * (1 / 2)) = (-4 / 5 : ℝ) + (3 / 5 : ℝ) * I := by
      have hne : (1 : ℂ) - I * (1 / 2) ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
      rw [div_eq_iff hne]
      push_cast
      ring_nf
      rw [I_sq]
      ring
    have harg : ¬ arg ((-4 / 5 : ℝ) + (3 / 5 : ℝ) * I) ≤ π / 2 := by
      rw [arg_le_pi_div_two_iff]
      simp
      norm_num
    rw [stripCoordinate, hval, lt_div_iff₀ Real.pi_pos]
    linarith [not_le.1 harg]
  rw [mfderiv_eq_fderiv, hd, diskExtension_incl (ball_subset_closedBall hhalf)] at h0
  have hc : (if 1 / 2 < stripCoordinate (1 / 2) ∧ 0 < (1 / 2 : ℂ).re then -I else I) = -I :=
    if_pos ⟨hs, by norm_num⟩
  have h1 : (I : ℂ) = -I * 1 := by
    unfold rightStructure at h0
    rw [hc] at h0
    exact h0
  have h2 := congrArg Complex.im h1
  simp at h2
  norm_num at h2

/-- Non-example. The family that is multiplication by `-i` at the points of positive real part
for the parameters `s > 1 / 2`, and multiplication by `i` otherwise, consists of endomorphisms
of square `-1`, but it is not a smooth path of almost complex structures: at the point `1` it
jumps from `i` to `-i` when the parameter passes `1 / 2`. -/
theorem not_isAlmostComplexPath_rightStructure :
    (∀ (s : ℝ) (p : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) p),
        rightStructure s p (rightStructure s p v) = -v) ∧
      ¬ IsAlmostComplexPath 𝓘(ℝ, ℂ) (X := ℂ) rightStructure := by
  refine ⟨fun s p v => mulStructure_apply_apply (by split_ifs <;> simp) s p v, fun h => ?_⟩
  refine not_continuousOn_jump
    ((continuousOn_apply_of_isAlmostComplexPath h 1 1).congr fun s _ => ?_)
  change _ = (if 1 / 2 < s ∧ 0 < (1 : ℂ).re then -I else I) * 1
  simp

/-- The holomorphic map of the disk onto the upper half disk is a Whitney disk from `-1` to `1`
between the real axis and the unit circle. -/
theorem isWhitneyDisk_bigonDisk :
    IsWhitneyDisk {w : ℂ | w.im = 0} (sphere (0 : ℂ) 1) (-1) 1 bigonDisk := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_, fun z hz hre => ?_⟩
  · rw [bigonDisk_apply, hz, bigonMap_neg_I]
  · rw [bigonDisk_apply, hz, bigonMap_I]
  · exact im_bigonMap_of_re_nonneg hz hre
  · exact mem_sphere_zero_iff_norm.2 (norm_bigonMap_of_re_nonpos hz hre)

/-- Example. The bigon between the real axis and the unit circle with corners `-1` and `1`, the
upper half disk, is the image of a holomorphic disk for the standard complex structure of the
plane; the set of the translates of this disk is an element of the unparametrised moduli space
of its class, and it is an infinite set, since the disk is injective. -/
theorem setOf_isTranslate_bigonDisk_mem_unparametrizedModuli :
    {v | IsTranslate bigonDisk v} ∈ unparametrizedModuli 𝓘(ℝ, ℂ) (mulStructure I)
        {w : ℂ | w.im = 0} (sphere (0 : ℂ) 1) (-1) 1
        (Quot.mk _ ⟨bigonDisk, isWhitneyDisk_bigonDisk⟩) ∧
      {v : C(closedBall (0 : ℂ) 1, ℂ) | IsTranslate bigonDisk v}.Infinite := by
  have hhol : IsHolomorphicDisk 𝓘(ℝ, ℂ) (mulStructure I) bigonDisk := by
    rw [isHolomorphicDisk_mulStructure_I_iff]
    exact differentiableOn_bigonMap.congr fun z hz =>
      diskExtension_of_mem bigonDisk (ball_subset_closedBall hz)
  refine ⟨(setOf_isTranslate_mem_unparametrizedModuli
    ⟨isAlmostComplexPath_mulStructure I_mul_I, isWhitneyDisk_bigonDisk, rfl, hhol⟩).1, ?_⟩
  have hmaps : ∀ c : Ioo (-1 : ℝ) 1, |(c : ℝ)| < 1 := fun c => abs_lt.2 c.2
  have hinj : Function.Injective fun c : Ioo (-1 : ℝ) 1 =>
      bigonDisk.comp (diskTranslation c (hmaps c)) := fun c d h =>
    Subtype.ext (diskTranslation_injective (hmaps c) (hmaps d) (ContinuousMap.ext fun z =>
      injective_bigonDisk (congrArg (fun f : C(closedBall (0 : ℂ) 1, ℂ) => f z) h)))
  have hinf : Infinite (Ioo (-1 : ℝ) 1) := (Ioo_infinite (by norm_num)).to_subtype
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨c, rfl⟩
  exact isTranslate_iff.2 ⟨c, hmaps c, rfl⟩

/-- The holomorphic map of the disk onto the upper half disk is a Whitney disk from `-1` to `1`
between the real axis and the unit circle without the point `-i`. -/
theorem isWhitneyDisk_bigonDisk_puncturedCircle :
    IsWhitneyDisk {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} (-1) 1 bigonDisk := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_, fun z hz hre => ⟨?_, fun h => ?_⟩⟩
  · rw [bigonDisk_apply, hz, bigonMap_neg_I]
  · rw [bigonDisk_apply, hz, bigonMap_I]
  · exact im_bigonMap_of_re_nonneg hz hre
  · exact norm_bigonMap_of_re_nonpos hz hre
  · have h1 := im_bigonMap_nonneg_of_re_nonpos hz hre
    rw [bigonDisk_apply] at h
    rw [h] at h1
    simp at h1
    linarith

/-- Value. Between the real axis and the unit circle without the point `-i`, for the standard
complex structure of the plane, every holomorphic disk from `-1` to `1` is a translate of the
holomorphic map of the disk onto the upper half disk. -/
theorem isTranslate_bigonDisk_of_isHolomorphicDisk {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} (-1) 1 u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, ℂ) (mulStructure I) u) : IsTranslate bigonDisk u := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have hmem : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.le
  obtain ⟨c, hc, hf⟩ := exists_eq_bigonMap_comp_diskTranslationFun
    (continuousOn_diskExtension u) ((isHolomorphicDisk_mulStructure_I_iff u).1 hhol)
    (fun z hz hre => by
      rw [diskExtension_of_mem u (hmem z hz)]
      exact h3 ⟨z, hmem z hz⟩ hz hre)
    (fun z hz hre => by
      rw [diskExtension_of_mem u (hmem z hz)]
      exact h4 ⟨z, hmem z hz⟩ hz hre)
    (by
      rw [diskExtension_of_mem u (hmem (-I) (by simp))]
      exact h1 ⟨-I, _⟩ rfl)
    (by
      rw [diskExtension_of_mem u (hmem I (by simp))]
      exact h2 ⟨I, _⟩ rfl)
  refine isTranslate_iff.2 ⟨c, hc, ContinuousMap.ext fun z => ?_⟩
  have h := hf z z.2
  rw [diskExtension_of_mem u z.2] at h
  exact h

/-- Value. A bigon counts once: between the real axis and the unit circle without the point
`-i`, for the standard complex structure of the plane, the unparametrised moduli space of the
class of the upper half disk, a bigon from `-1` to `1`, has exactly one element, the set of the
translates of the holomorphic map of the disk onto it. -/
theorem unparametrizedModuli_bigonDisk :
    unparametrizedModuli 𝓘(ℝ, ℂ) (mulStructure I) {w : ℂ | w.im = 0}
        {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} (-1) 1
        (Quot.mk _ ⟨bigonDisk, isWhitneyDisk_bigonDisk_puncturedCircle⟩) =
      {{v | IsTranslate bigonDisk v}} := by
  have hhol : IsHolomorphicDisk 𝓘(ℝ, ℂ) (mulStructure I) bigonDisk := by
    rw [isHolomorphicDisk_mulStructure_I_iff]
    exact differentiableOn_bigonMap.congr fun z hz =>
      diskExtension_of_mem bigonDisk (ball_subset_closedBall hz)
  ext O
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, ⟨-, hu, -, hu'⟩, rfl⟩
    have htr := isTranslate_bigonDisk_of_isHolomorphicDisk hu hu'
    ext w
    exact ⟨fun hw => isTranslate_trans htr hw,
      fun hw => isTranslate_trans (isTranslate_symm htr) hw⟩
  · rintro rfl
    exact (setOf_isTranslate_mem_unparametrizedModuli
      ⟨isAlmostComplexPath_mulStructure I_mul_I, isWhitneyDisk_bigonDisk_puncturedCircle, rfl,
        hhol⟩).1

/-- Value. Between the real axis and the unit circle without the point `-i`, the class of the
upper half disk is the only class of Whitney disks from `-1` to `1` with a holomorphic disk for
the standard complex structure of the plane. -/
theorem eq_mk_bigonDisk_of_mem_moduliSpace
    {φ : WhitneyClass {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} (-1) 1}
    {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, ℂ) (mulStructure I) {w : ℂ | w.im = 0}
      {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} (-1) 1 φ) :
    φ = Quot.mk _ ⟨bigonDisk, isWhitneyDisk_bigonDisk_puncturedCircle⟩ := by
  obtain ⟨-, hu, hφ, hhol⟩ := hu
  rw [← hφ]
  exact (isTranslate_whitneyClass_eq (isTranslate_bigonDisk_of_isHolomorphicDisk hu hhol)
    isWhitneyDisk_bigonDisk_puncturedCircle hu).symm

/-- Non-example. The direction of a disk matters: between the real axis and the unit circle
without the point `-i`, the reflected map `z ↦ bigonMap (conj z)` is a Whitney disk from `1` to
`-1`, but for the standard complex structure of the plane no Whitney disk from `1` to `-1` is
holomorphic, and the unparametrised moduli space of every class from `1` to `-1` is empty. -/
theorem unparametrizedModuli_bigonDisk_reversed
    (φ : WhitneyClass {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} 1 (-1)) :
    IsWhitneyDisk {w : ℂ | w.im = 0} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} 1 (-1)
        (bigonDisk.comp conjDisk) ∧
      unparametrizedModuli 𝓘(ℝ, ℂ) (mulStructure I) {w : ℂ | w.im = 0}
        {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} 1 (-1) φ = ∅ := by
  refine ⟨isWhitneyDisk_bigonDisk_puncturedCircle.comp_conjDisk, ?_⟩
  rw [unparametrizedModuli_eq_empty_iff, eq_empty_iff_forall_notMem]
  rintro u ⟨-, ⟨h1, h2, h3, h4⟩, -, hhol⟩
  have hmem : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.le
  exact not_bigon_reversed (continuousOn_diskExtension u)
    ((isHolomorphicDisk_mulStructure_I_iff u).1 hhol)
    (fun z hz hre => by
      rw [diskExtension_of_mem u (hmem z hz)]
      exact h3 ⟨z, hmem z hz⟩ hz hre)
    (fun z hz hre => by
      rw [diskExtension_of_mem u (hmem z hz)]
      exact h4 ⟨z, hmem z hz⟩ hz hre)
    (by
      rw [diskExtension_of_mem u (hmem (-I) (by simp))]
      exact h1 ⟨-I, _⟩ rfl)
    (by
      rw [diskExtension_of_mem u (hmem I (by simp))]
      exact h2 ⟨I, _⟩ rfl)

/-- The mirror image `z ↦ -conj z` of the inclusion of the disk is a Whitney disk from `-i` to
`i` when both subsets are the unit circle. -/
theorem isWhitneyDisk_mirror :
    IsWhitneyDisk (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) (-I) I
      (incl.comp (negDisk.comp conjDisk)) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz _ => ?_, fun z hz _ => ?_⟩
  · change -(starRingEnd ℂ) (z : ℂ) = -I
    rw [hz]
    simp
  · change -(starRingEnd ℂ) (z : ℂ) = I
    rw [hz]
    simp
  · change -(starRingEnd ℂ) (z : ℂ) ∈ sphere (0 : ℂ) 1
    simpa using hz
  · change -(starRingEnd ℂ) (z : ℂ) ∈ sphere (0 : ℂ) 1
    simpa using hz

/-- Value. When both subsets are the unit circle, the inclusion of the disk is a holomorphic
disk of its own class from `-i` to `i` and not of the class of its mirror image: the moduli
space depends on the class.  A homotopy through Whitney disks would deform the right half of the
circle into the left half inside the circle. -/
theorem incl_mem_moduliSpace_sphere :
    incl ∈ moduliSpace 𝓘(ℝ, ℂ) (mulStructure I) (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) (-I) I
        (Quot.mk _ ⟨incl, isWhitneyDisk_incl.mono (fun _ h => mem_sphere_zero_iff_norm.2 h.1)
          fun _ h => mem_sphere_zero_iff_norm.2 h.1⟩) ∧
      incl ∉ moduliSpace 𝓘(ℝ, ℂ) (mulStructure I) (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) (-I) I
        (Quot.mk _ ⟨incl.comp (negDisk.comp conjDisk), isWhitneyDisk_mirror⟩) := by
  refine ⟨⟨isAlmostComplexPath_mulStructure I_mul_I, _, rfl, isHolomorphicDisk_incl⟩, ?_⟩
  rintro ⟨-, hu, hφ, -⟩
  obtain ⟨F⟩ := (whitneyClass_mk_eq_mk_iff _ _).1 hφ
  refine not_exists_homotopy_rightArc_leftArc ⟨⟨fun p => F (p.1, rightArc p.2), ?_⟩,
    fun p => ?_, fun t => ?_, fun t => ?_, fun s => ?_, fun s => ?_⟩
  · exact F.continuous.comp (continuous_fst.prodMk (continuous_rightArc.comp continuous_snd))
  · exact mem_sphere_zero_iff_norm.1
      ((F.prop p.1).2.2.1 _ (norm_rightArc p.2) (re_rightArc_nonneg p.2))
  · exact (F.prop t).1 _ coe_rightArc_zero
  · exact (F.prop t).2.1 _ coe_rightArc_one
  · change F (0, rightArc s) = _
    rw [F.apply_zero]
    rfl
  · change F (1, rightArc s) = _
    rw [F.apply_one]
    exact neg_conj_rightArc s

/-- Non-example. The class matters: when both subsets are the unit circle, the set of the
translates of the inclusion of the disk is an element of the unparametrised moduli space of the
class of the inclusion, and it is not an element of that of the class of its mirror image. -/
theorem setOf_isTranslate_incl_mem_unparametrizedModuli_sphere :
    {v | IsTranslate incl v} ∈ unparametrizedModuli 𝓘(ℝ, ℂ) (mulStructure I)
        (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) (-I) I
        (Quot.mk _ ⟨incl, isWhitneyDisk_incl.mono (fun _ h => mem_sphere_zero_iff_norm.2 h.1)
          fun _ h => mem_sphere_zero_iff_norm.2 h.1⟩) ∧
      {v | IsTranslate incl v} ∉ unparametrizedModuli 𝓘(ℝ, ℂ) (mulStructure I)
        (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) (-I) I
        (Quot.mk _ ⟨incl.comp (negDisk.comp conjDisk), isWhitneyDisk_mirror⟩) := by
  refine ⟨⟨incl, incl_mem_moduliSpace_sphere.1, rfl⟩, ?_⟩
  rintro ⟨u, ⟨hJ, hu, hφ, hhol⟩, hO⟩
  have hincl : incl ∈ {v | IsTranslate u v} := hO ▸ isTranslate_refl incl
  have hW := isTranslate_isWhitneyDisk hincl hu
  exact incl_mem_moduliSpace_sphere.2 ⟨hJ, hW,
    (isTranslate_whitneyClass_eq hincl hu hW).symm.trans hφ, isHolomorphicDisk_incl⟩

/-- Non-example, in short form. Between the unit circle and itself there are two classes of
Whitney disks from `-i` to `i` such that the set of the translates of the inclusion of the disk
is an element of the unparametrised moduli space of the first and not of the second: the
unparametrised moduli space depends on the class. -/
theorem exists_setOf_isTranslate_incl_mem_unparametrizedModuli_notMem :
    ∃ φ φ' : WhitneyClass (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) (-I) I,
      {v | IsTranslate incl v} ∈ unparametrizedModuli 𝓘(ℝ, ℂ) (mulStructure I)
          (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) (-I) I φ ∧
        {v | IsTranslate incl v} ∉ unparametrizedModuli 𝓘(ℝ, ℂ) (mulStructure I)
          (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) (-I) I φ' :=
  ⟨_, _, setOf_isTranslate_incl_mem_unparametrizedModuli_sphere⟩

end Examples

/-! ### A path of almost complex structures that varies with the parameter -/

section Varying

/-- Property. The inclusion of the disk in the plane is holomorphic for a family `J_s` exactly when
`J_s` sends `1` to `i` at every point of the open disk, for `s` the strip coordinate of that
point. -/
theorem isHolomorphicDisk_incl_iff
    {J : ℝ → ∀ p : ℂ, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p} :
    IsHolomorphicDisk 𝓘(ℝ, ℂ) J incl ↔
      ∀ z ∈ ball (0 : ℂ) 1, (J (stripCoordinate z) z (1 : ℂ) : ℂ) = I := by
  rw [isHolomorphicDisk_iff_of_eqOn incl (f := id) fun _ _ _ => rfl]
  refine (and_iff_right contMDiffOn_id).trans (forall₂_congr fun z _ => ?_)
  rw [mfderiv_id]
  exact eq_comm

/-- A smooth function of a parameter `s` and a point `p` of the plane. -/
noncomputable def shear (s : ℝ) (p : ℂ) : ℝ :=
  (1 - normSq p) * Real.cos (π * s) + 2 * p.re * Real.sin (π * s)

/-- Value. At a point of the open disk the function `shear` vanishes for the strip coordinate of the
point, and for no other parameter between `0` and `1`. -/
theorem shear_eq_zero_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : ℂ} (hp : ‖p‖ < 1) :
    shear s p = 0 ↔ s = stripCoordinate p := by
  have h0 := stripCoordinate_mem_Ioo hp
  have hne : 1 - I * p ≠ 0 := one_sub_I_mul_ne_zero fun h => by simp [h] at hp
  have hpos := normSq_pos.2 hne
  have harg : arg (halfPlanePoint p) = π * stripCoordinate p := by
    rw [stripCoordinate, ← halfPlanePoint, mul_div_cancel₀ _ Real.pi_ne_zero]
  have hre := norm_mul_cos_arg (halfPlanePoint p)
  have him := norm_mul_sin_arg (halfPlanePoint p)
  rw [harg, re_halfPlanePoint, eq_div_iff hpos.ne'] at hre
  rw [harg, im_halfPlanePoint, eq_div_iff hpos.ne'] at him
  have hw : halfPlanePoint p ≠ 0 := fun h => by simpa [h] using im_halfPlanePoint_pos hp
  have key : shear s p = ‖halfPlanePoint p‖ * normSq (1 - I * p) *
      Real.sin (π * (stripCoordinate p - s)) := by
    rw [mul_sub, Real.sin_sub, shear]
    linear_combination Real.cos (π * s) * him.symm - Real.sin (π * s) * hre.symm
  rw [key, mul_eq_zero, or_iff_right (mul_ne_zero (norm_ne_zero_iff.2 hw) hpos.ne'),
    Real.sin_eq_zero_iff_of_lt_of_lt
    (by nlinarith [Real.pi_pos, h0.1, h0.2, hs.1, hs.2])
    (by nlinarith [Real.pi_pos, h0.1, h0.2, hs.1, hs.2]), mul_eq_zero,
    or_iff_right Real.pi_ne_zero, sub_eq_zero, eq_comm]

/-- A family of endomorphisms of the tangent spaces of the plane that depends on the parameter `s`
and on the point: for the value `f` of `shear` it sends `1` to `f + i` and `i` to
`-(1 + f ^ 2) - f i`. -/
noncomputable def shearStructure :
    ℝ → ∀ p : ℂ, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p :=
  fun s p => (reCLM.smulRight ⟨shear s p, 1⟩ +
    imCLM.smulRight ⟨-(1 + shear s p ^ 2), -shear s p⟩ : ℂ →L[ℝ] ℂ)

/-- The value of `shearStructure` at a tangent vector. -/
theorem shearStructure_apply (s : ℝ) (p v : ℂ) :
    (shearStructure s p v : ℂ) =
      ⟨v.re * shear s p - v.im * (1 + shear s p ^ 2), v.re - v.im * shear s p⟩ := by
  change v.re • (⟨shear s p, 1⟩ : ℂ) + v.im • (⟨-(1 + shear s p ^ 2), -shear s p⟩ : ℂ) = _
  apply Complex.ext <;> simp <;> ring

/-- Example. The family `shearStructure` is a smooth path of almost complex structures. -/
theorem isAlmostComplexPath_shearStructure :
    IsAlmostComplexPath 𝓘(ℝ, ℂ) (X := ℂ) shearStructure := by
  refine ⟨fun s _ p v => ?_, ContMDiff.contMDiffOn fun a => ?_⟩
  · have key : ∀ v : ℂ, (shearStructure s p (shearStructure s p v) : ℂ) = -v := fun v => by
      rw [shearStructure_apply, shearStructure_apply]
      apply Complex.ext <;> simp <;> ring
    exact key v
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ).tangent) 𝓘(ℝ, ℂ) ∞
        (fun a : ℝ × TangentBundle 𝓘(ℝ, ℂ) ℂ => a.2.proj) :=
      (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, ℂ))).comp contMDiff_snd
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ).tangent) 𝓘(ℝ, ℂ) ∞
        (fun a : ℝ × TangentBundle 𝓘(ℝ, ℂ) ℂ => (a.2.2 : ℂ)) :=
      (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ)).comp contMDiff_snd
    have h3 : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℂ => (shearStructure x.1 x.2.1 x.2.2 : ℂ) := by
      simp only [shearStructure_apply, mk_eq_add_mul_I, shear, normSq_apply]
      have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := reCLM.contDiff
      have him : ContDiff ℝ ∞ fun z : ℂ => z.im := imCLM.contDiff
      have hof : ContDiff ℝ ∞ fun r : ℝ => (r : ℂ) := ofRealCLM.contDiff
      fun_prop
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨h1.contMDiffAt, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact (h3.contMDiff.comp (contMDiff_fst.prodMk_space (h1.prodMk_space h2))).contMDiffAt

/-- The family sends `1` to `i` exactly where the function `shear` vanishes. -/
theorem shearStructure_one_eq_I_iff (s : ℝ) (p : ℂ) :
    (shearStructure s p (1 : ℂ) : ℂ) = I ↔ shear s p = 0 := by
  have h := shearStructure_apply s p 1
  refine ⟨fun h1 => ?_, fun h1 => h.trans ?_⟩
  · simpa using congrArg Complex.re (h.symm.trans h1)
  · rw [h1]
    apply Complex.ext <;> simp

/-- Value. The strip coordinate of the point `1 / 2` of the disk is not `1 / 2`. -/
theorem stripCoordinate_half_ne : (1 / 2 : ℝ) ≠ stripCoordinate (1 / 2) := by
  intro h
  have h1 := (shear_eq_zero_iff (by norm_num) (p := 1 / 2) (by norm_num)).2 h
  have h2 : π * (1 / 2) = π / 2 := by ring
  rw [shear, h2, Real.cos_pi_div_two, Real.sin_pi_div_two] at h1
  norm_num at h1

/-- Example. A path `J_s` that varies with `s`, for which a disk that is not constant is in a moduli
space: `shearStructure` is a smooth path of almost complex structures of the plane, and for it the
inclusion of the disk is a holomorphic disk from `-i` to `i` between the right half and the left
half of the unit circle.  It is the member for the strip coordinate that enters the equation: the
inclusion is in no moduli space for the constant path that is the member `J_r` for a fixed `r`, and
in none for the path `J_{1 - s}` that runs backwards. -/
theorem incl_mem_moduliSpace_shearStructure :
    (∃ φ, incl ∈ moduliSpace 𝓘(ℝ, ℂ) shearStructure {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re}
        {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} (-I) I φ) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, IsAlmostComplexPath 𝓘(ℝ, ℂ) (X := ℂ) (fun _ => shearStructure r) ∧
        ∀ φ, incl ∉ moduliSpace 𝓘(ℝ, ℂ) (fun _ => shearStructure r) {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re}
          {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} (-I) I φ) ∧
      ∀ φ, incl ∉ moduliSpace 𝓘(ℝ, ℂ) (fun s => shearStructure (1 - s))
        {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} {z : ℂ | ‖z‖ = 1 ∧ z.re ≤ 0} (-I) I φ := by
  have hJ := isAlmostComplexPath_shearStructure
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  refine ⟨⟨_, hJ, isWhitneyDisk_incl, rfl, isHolomorphicDisk_incl_iff.2 fun z hz => ?_⟩,
    fun r hr => ⟨⟨fun _ _ => hJ.1 r hr, hJ.2.comp (contMDiff_const.prodMk contMDiff_snd).contMDiffOn
      fun _ _ => ⟨hr, mem_univ _⟩⟩, ?_⟩, ?_⟩
  · have hz' := mem_ball_zero_iff.1 hz
    exact (shearStructure_one_eq_I_iff _ z).2
      ((shear_eq_zero_iff (Ioo_subset_Icc_self (stripCoordinate_mem_Ioo hz')) hz').2 rfl)
  · rintro φ ⟨-, -, -, hhol⟩
    have key : ∀ z ∈ ball (0 : ℂ) 1, r = stripCoordinate z := fun z hz =>
      (shear_eq_zero_iff hr (mem_ball_zero_iff.1 hz)).1
        ((shearStructure_one_eq_I_iff r z).1 (isHolomorphicDisk_incl_iff.1 hhol z hz))
    exact stripCoordinate_half_ne (stripCoordinate_zero ▸ (key 0 h0).symm.trans (key _ hhalf))
  · rintro φ ⟨-, -, -, hhol⟩
    have h1 := (shearStructure_one_eq_I_iff _ _).1 (isHolomorphicDisk_incl_iff.1 hhol _ hhalf)
    have h2 := stripCoordinate_mem_Ioo (mem_ball_zero_iff.1 hhalf)
    have h3 := (shear_eq_zero_iff ⟨by linarith [h2.2], by linarith [h2.1]⟩
      (mem_ball_zero_iff.1 hhalf)).1 h1
    exact stripCoordinate_half_ne (by linarith)

end Varying

/-! ### A closed surface: the torus with a meridian and a longitude -/

section Torus

/-- Multiplication by the complex number `c` on every tangent space of the torus of two angles,
in the complex coordinate `x + i y` of the two angles `x`, `y` of a point, as a constant family
of endomorphisms: for `c = i` the complex structure of the torus, for `c = -i` the conjugate
structure. -/
noncomputable def torusStructure (c : ℂ) :
    ℝ → ∀ p : AngleTorus, TangentSpace 𝓘(ℝ, ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) p :=
  fun _ _ => (c • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ)

/-- The meridian of the torus of two angles: the circle of the points whose second angle
is `π`. -/
def meridian : Set AngleTorus := Set.range fun u : Circle => AngleTorus.mk u (Circle.exp π)

/-- The longitude of the torus of two angles: the circle of the points whose first angle
is `π`. -/
def longitude : Set AngleTorus := Set.range fun u : Circle => AngleTorus.mk (Circle.exp π) u

/-- The point of the torus of two angles where the meridian and the longitude cross: both of
its angles are `π`. -/
noncomputable def crossing : AngleTorus := AngleTorus.mk (Circle.exp π) (Circle.exp π)

/-- The projection to the torus of two angles of the inclusion of the closed unit disk in the
plane. -/
noncomputable def torusIncl : C(closedBall (0 : ℂ) 1, AngleTorus) :=
  ⟨fun z => AngleTorus.proj z, AngleTorus.continuous_proj.comp continuous_subtype_val⟩

/-- The disk `z ↦ proj (π + i π + 1 - |z|²)` in the torus of two angles: it sends the unit
circle to the crossing point of the meridian and the longitude and bulges along the meridian
inside. -/
noncomputable def bulgeDisk : C(closedBall (0 : ℂ) 1, AngleTorus) :=
  ⟨fun z => AngleTorus.proj (π + π * I + (1 - ‖(z : ℂ)‖ ^ 2 : ℝ)),
    AngleTorus.continuous_proj.comp (by fun_prop)⟩

/-- The meridian is the set of the points whose second angle is `π`. -/
theorem meridian_eq : meridian = {p : AngleTorus | p.2 = Circle.exp π} := by
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    rfl
  · intro h
    exact ⟨p.1, Prod.ext rfl h.symm⟩

/-- The longitude is the set of the points whose first angle is `π`. -/
theorem longitude_eq : longitude = {p : AngleTorus | p.1 = Circle.exp π} := by
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    rfl
  · intro h
    exact ⟨p.2, Prod.ext h.symm rfl⟩

/-- The meridian and the longitude of the torus cross at one point only. -/
theorem meridian_inter_longitude : meridian ∩ longitude = {crossing} := by
  rw [meridian_eq, longitude_eq]
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    exact Prod.ext h2 h1
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- The crossing point is the projection of the point `π + i π` of the plane. -/
theorem crossing_eq_proj : crossing = AngleTorus.proj (π + π * I) := by
  simp [crossing, AngleTorus.proj]

/-- Example. The complex structure of the torus is a smooth path of almost complex
structures. -/
theorem isAlmostComplexPath_torusStructure : IsAlmostComplexPath 𝓘(ℝ, ℂ) (torusStructure I) :=
  ComplexStructurePath.isAlmostComplexPath_smul_I

/-- Value, on a closed surface. A disk in the torus of two angles is holomorphic for the complex
structure of the torus exactly when a lift of it to the plane, of which the torus is the
quotient by the lattice of the numbers `2π (m + i n)`, is complex differentiable in the open
disk. -/
theorem isHolomorphicDisk_torusStructure_iff {u : C(closedBall (0 : ℂ) 1, AngleTorus)}
    {v : C(closedBall (0 : ℂ) 1, ℂ)} (hv : ∀ z, AngleTorus.proj (v z) = u z) :
    IsHolomorphicDisk 𝓘(ℝ, ℂ) (torusStructure I) u ↔
      DifferentiableOn ℂ (diskExtension v) (ball 0 1) :=
  TorusDisk.isHolomorphicDisk_iff (fun _ _ _ => rfl) hv

/-- Example, on a closed surface. The projection to the torus of the inclusion of the disk is a
holomorphic disk for the complex structure of the torus, and it is not one for the conjugate
structure. -/
theorem isHolomorphicDisk_torusIncl :
    IsHolomorphicDisk 𝓘(ℝ, ℂ) (torusStructure I) torusIncl ∧
      ¬ IsHolomorphicDisk 𝓘(ℝ, ℂ) (torusStructure (-I)) torusIncl := by
  have hext : diskExtension torusIncl = fun z => AngleTorus.proj (diskExtension incl z) :=
    funext (TorusDisk.diskExtension_eq_proj (v := incl) fun _ => rfl)
  refine ⟨(isHolomorphicDisk_torusStructure_iff (v := incl) fun _ => rfl).2
    (differentiableOn_id.congr fun z hz => diskExtension_incl (ball_subset_closedBall hz)), ?_⟩
  rintro ⟨-, h⟩
  have h0 := h 0 (mem_ball_self one_pos)
  have hd : HasFDerivAt (diskExtension incl) (ContinuousLinearMap.id ℝ ℂ) 0 :=
    (hasFDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (closedBall_mem_nhds (0 : ℂ) one_pos)
        fun z hz => diskExtension_incl hz)
  rw [hext, (TorusDisk.hasMFDerivAt_proj_comp hd).mfderiv] at h0
  have h1 : (I : ℂ) = -I * 1 := h0
  have h2 : (I : ℂ) = 0 := by linear_combination (1 / 2 : ℂ) * h1
  exact I_ne_zero h2

/-- The constant disk at the crossing point is a Whitney disk from that point to itself for the
meridian and the longitude. -/
theorem isWhitneyDisk_const_crossing :
    IsWhitneyDisk meridian longitude crossing crossing
      (ContinuousMap.const (closedBall (0 : ℂ) 1) crossing) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => ⟨_, rfl⟩, fun _ _ _ => ⟨_, rfl⟩⟩

/-- Value, on a closed surface. The torus of two angles is a closed Riemann surface, and its
meridian and longitude, which cross once and at a right angle, are the two circles of the
Heegaard diagram of genus one of the three-sphere.  For the complex structure of the torus,
the moduli space of every class of Whitney disks from the crossing point to itself consists of
the constant disk alone: a holomorphic disk between the two circles lifts to the plane, where
it is real on one half of the unit circle and imaginary on the other, up to a translation. -/
theorem moduliSpace_torus (φ : WhitneyClass meridian longitude crossing crossing) :
    moduliSpace 𝓘(ℝ, ℂ) (torusStructure I) meridian longitude crossing crossing φ =
      {ContinuousMap.const (closedBall (0 : ℂ) 1) crossing} := by
  have hsub : Subsingleton (WhitneyClass meridian longitude crossing crossing) := by
    rw [meridian_eq, longitude_eq]
    exact TorusDisk.subsingleton_whitneyClass π π crossing crossing
  ext u
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, hu, -, hhol⟩
    rw [meridian_eq, longitude_eq] at hu
    rw [crossing_eq_proj]
    exact TorusDisk.eq_const_of_isHolomorphicDisk (fun _ _ _ => rfl) hu hhol
  · rintro rfl
    exact ⟨isAlmostComplexPath_torusStructure, isWhitneyDisk_const_crossing, hsub.elim _ _,
      isHolomorphicDisk_const (torusStructure I) crossing⟩

/-- Value, on a closed surface. For the meridian and the longitude of the torus of two angles
with its complex structure, the unparametrised moduli space of every class of Whitney disks
from the crossing point to itself has exactly one element, which consists of the constant disk
alone; so it has one point. -/
theorem unparametrizedModuli_torus (φ : WhitneyClass meridian longitude crossing crossing) :
    unparametrizedModuli 𝓘(ℝ, ℂ) (torusStructure I) meridian longitude crossing crossing φ =
        {{ContinuousMap.const (closedBall (0 : ℂ) 1) crossing}} ∧
      (unparametrizedModuli 𝓘(ℝ, ℂ) (torusStructure I) meridian longitude crossing crossing
        φ).ncard = 1 := by
  have htr : {v : C(closedBall (0 : ℂ) 1, AngleTorus) |
      IsTranslate (ContinuousMap.const (closedBall (0 : ℂ) 1) crossing) v} =
      {ContinuousMap.const (closedBall (0 : ℂ) 1) crossing} := by
    ext v
    exact isTranslate_const_iff crossing
  have key : unparametrizedModuli 𝓘(ℝ, ℂ) (torusStructure I) meridian longitude crossing
      crossing φ = {{ContinuousMap.const (closedBall (0 : ℂ) 1) crossing}} := by
    ext O
    simp only [unparametrizedModuli, Set.mem_ofPred_eq, Set.mem_singleton_iff, moduliSpace_torus]
    constructor
    · rintro ⟨u, rfl, rfl⟩
      exact htr
    · rintro rfl
      exact ⟨_, rfl, htr.symm⟩
  exact ⟨key, by rw [key, Set.ncard_singleton]⟩

/-- Non-example, on a closed surface. The disk `z ↦ proj (π + i π + 1 - |z|²)`, which bulges
along the meridian, is a Whitney disk from the crossing point to itself for the meridian and
the longitude, and it is not in the moduli space of any class: it is not holomorphic. -/
theorem bulgeDisk_notMem_moduliSpace_torus
    (φ : WhitneyClass meridian longitude crossing crossing) :
    IsWhitneyDisk meridian longitude crossing crossing bulgeDisk ∧
      bulgeDisk ∉ moduliSpace 𝓘(ℝ, ℂ) (torusStructure I) meridian longitude crossing crossing
        φ := by
  have hb : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → bulgeDisk z = crossing := by
    intro z hz
    change AngleTorus.proj (π + π * I + (1 - ‖(z : ℂ)‖ ^ 2 : ℝ)) = crossing
    rw [hz, crossing_eq_proj]
    simp
  refine ⟨⟨fun z hz => hb z (by rw [hz]; simp), fun z hz => hb z (by rw [hz]; simp),
    fun z hz _ => ?_, fun z hz _ => ?_⟩, fun h => ?_⟩
  · rw [hb z hz]
    exact ⟨_, rfl⟩
  · rw [hb z hz]
    exact ⟨_, rfl⟩
  · rw [moduliSpace_torus, Set.mem_singleton_iff] at h
    have h0 := congrArg (fun u : C(closedBall (0 : ℂ) 1, AngleTorus) =>
      (u ⟨0, mem_closedBall_self zero_le_one⟩).1) h
    have h1 : Circle.exp (π + 1) = Circle.exp π := by
      have e : ((π : ℂ) + π * I + ((1 - ‖(0 : ℂ)‖ ^ 2 : ℝ) : ℂ)).re = π + 1 := by simp
      have h0' : Circle.exp ((π : ℂ) + π * I + ((1 - ‖(0 : ℂ)‖ ^ 2 : ℝ) : ℂ)).re =
          Circle.exp π := h0
      rwa [e] at h0'
    rw [Circle.exp_eq_exp] at h1
    obtain ⟨m, hm⟩ := h1
    have hm' : (1 : ℝ) = m * (2 * π) := by linarith
    rcases le_or_gt m 0 with h0m | h0m
    · have hm0 : (m : ℝ) ≤ 0 := by exact_mod_cast h0m
      nlinarith [Real.two_le_pi]
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_iff.2 h0m
      nlinarith [Real.two_le_pi]

/-- The projection of the inclusion of the disk is a Whitney disk from `proj (-i)` to `proj i`
when both subsets are the image in the torus of the unit circle. -/
theorem isWhitneyDisk_torusIncl :
    IsWhitneyDisk (AngleTorus.proj '' sphere (0 : ℂ) 1) (AngleTorus.proj '' sphere (0 : ℂ) 1)
      (AngleTorus.proj (-I)) (AngleTorus.proj I) torusIncl :=
  ⟨fun _ hz => congrArg AngleTorus.proj hz, fun _ hz => congrArg AngleTorus.proj hz,
    fun z hz _ => ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩,
    fun z hz _ => ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩⟩

/-- Example, on a closed surface. The torus of two angles is a compact and connected Riemann
surface.  Between the image in it of the unit circle of the plane and itself, the projection of
the inclusion of the disk is a holomorphic disk of its own class, for the complex structure of
the torus, and the set of its translates is an element of the unparametrised moduli space of
that class. -/
theorem torusIncl_mem_moduliSpace :
    (CompactSpace AngleTorus ∧ ConnectedSpace AngleTorus ∧ RiemannSurface AngleTorus) ∧
      torusIncl ∈ moduliSpace 𝓘(ℝ, ℂ) (torusStructure I) (AngleTorus.proj '' sphere (0 : ℂ) 1)
        (AngleTorus.proj '' sphere (0 : ℂ) 1) (AngleTorus.proj (-I)) (AngleTorus.proj I)
        (Quot.mk _ ⟨torusIncl, isWhitneyDisk_torusIncl⟩) ∧
      {v | IsTranslate torusIncl v} ∈ unparametrizedModuli 𝓘(ℝ, ℂ) (torusStructure I)
        (AngleTorus.proj '' sphere (0 : ℂ) 1) (AngleTorus.proj '' sphere (0 : ℂ) 1)
        (AngleTorus.proj (-I)) (AngleTorus.proj I)
        (Quot.mk _ ⟨torusIncl, isWhitneyDisk_torusIncl⟩) := by
  have h : torusIncl ∈ moduliSpace 𝓘(ℝ, ℂ) (torusStructure I)
      (AngleTorus.proj '' sphere (0 : ℂ) 1) (AngleTorus.proj '' sphere (0 : ℂ) 1)
      (AngleTorus.proj (-I)) (AngleTorus.proj I)
      (Quot.mk _ ⟨torusIncl, isWhitneyDisk_torusIncl⟩) :=
    ⟨isAlmostComplexPath_torusStructure, isWhitneyDisk_torusIncl, rfl,
      isHolomorphicDisk_torusIncl.1⟩
  exact ⟨⟨inferInstance, inferInstance, inferInstance⟩, h, torusIncl, h, rfl⟩

end Torus

end ModuliSanity

end HeegaardFloer
