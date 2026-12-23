/-
Framed links of an oriented three-manifold are its ribbon graphs without coupons.
-/
import Canon.RibbonGraph.InManifold
import Canon.Lemmas.CassonGordon.Filling.Direction
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Union
import Canon.Lemmas.RibbonGraph.LoopSystem
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.Skein.CoreTube

/-!
# Framed links are the ribbon graphs without coupons

A ribbon graph of an oriented 3-manifold (`RibbonGraphB.InManifold`) is asked to be the image of a
diagram of the cube.  Every framed link of the manifold with coloured components is one: around
each component there is a tube, which is the image of a neighbourhood of a round annulus of the
cube, and disjoint ribbon graphs form a ribbon graph.  Conversely a ribbon graph without coupons
is a framed link with coloured components.

## Main definitions

* `Checks.RibbonInManifold.IsFramedLink`: framed links, by closed curves and vector fields.
* `Checks.RibbonInManifold.curveStrands`: the coloured points of a framed closed curve.

## Main results

* `Checks.RibbonInManifold.IsFramedLink.existsUnique_inManifold`: the ribbon graph of a framed
  link with coloured components.
* `Checks.RibbonInManifold.support_eq_iUnion_range`: its points are those of the link.
* `Checks.RibbonInManifold.exists_isFramedLink`: ribbon graphs without coupons are framed links.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace Checks.RibbonInManifold

/-! ### Coordinates about the round circle -/

/-- The horizontal part of a point of space, seen from the axis of the round circle. -/
def planePart (p : ℝ × ℝ × ℝ) : ℂ :=
  ⟨p.1 - 1 / 2, p.2.1 - 1 / 2⟩

/-- Coordinates about the round circle: the turn, the height and the distance from the circle. -/
def ring (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + (1 / 4 + q.2.2) * Real.cos (2 * Real.pi * q.1),
    1 / 2 + (1 / 4 + q.2.2) * Real.sin (2 * Real.pi * q.1), 1 / 2 + q.2.1)

/-- The point with given coordinates depends smoothly on them. -/
theorem contDiff_ring : ContDiff ℝ ∞ ring := by
  unfold ring
  fun_prop

/-- The coordinates of a point whose turn is nearest to `a`. -/
def ringBack (a : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a + (planePart p * Complex.exp (-(2 * Real.pi * a : ℝ) * Complex.I)).arg / (2 * Real.pi),
    p.2.2 - 1 / 2, ‖planePart p‖ - 1 / 4)

/-- The horizontal part of a point in polar coordinates. -/
theorem planePart_ring (q : ℝ × ℝ × ℝ) : planePart (ring q) =
    (1 / 4 + q.2.2 : ℝ) * Complex.exp ((2 * Real.pi * q.1 : ℝ) * Complex.I) := by
  refine Complex.ext ?_ ?_
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    simp [planePart, ring]
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    simp [planePart, ring]

/-- Every point has the coordinates `ringBack a`. -/
theorem ring_ringBack (a : ℝ) (p : ℝ × ℝ × ℝ) : ring (ringBack a p) = p := by
  have h : planePart (ring (ringBack a p)) = planePart p := by
    rw [planePart_ring]
    set z := planePart p * Complex.exp (-(2 * Real.pi * a : ℝ) * Complex.I) with hz
    have hn : ‖z‖ = ‖planePart p‖ := by
      rw [hz, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1 : (2 * Real.pi * (ringBack a p).1 : ℝ) = 2 * Real.pi * a + z.arg := by
      have := Real.pi_ne_zero
      simp only [ringBack]
      rw [← hz]
      field_simp
    have h2 : (1 / 4 + (ringBack a p).2.2 : ℝ) = ‖z‖ := by
      rw [hn]
      simp [ringBack]
    rw [h1, h2, Complex.ofReal_add, add_mul, Complex.exp_add, mul_left_comm,
      Complex.norm_mul_exp_arg_mul_I, hz, mul_left_comm, ← Complex.exp_add]
    simp
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa [planePart] using congrArg Complex.re h
  · simpa [planePart] using congrArg Complex.im h
  · simp [ring, ringBack]

/-- Two points with the same image differ by full turns. -/
theorem exists_int_of_ring_eq {q q' : ℝ × ℝ × ℝ} (h : ring q = ring q') (hq : 0 < 1 / 4 + q.2.2)
    (hq' : 0 < 1 / 4 + q'.2.2) : ∃ k : ℤ, q' = (q.1 + k, q.2) := by
  have h1 := congrArg planePart h
  rw [planePart_ring, planePart_ring] at h1
  have h2 := congrArg norm h1
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one,
    mul_one, Complex.norm_of_nonneg hq.le, Complex.norm_of_nonneg hq'.le] at h2
  have h3 : q.2.1 = q'.2.1 := by simpa [ring] using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  rw [h2] at h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hq'.ne') h1)
  refine ⟨-k, Prod.ext ?_ (Prod.ext h3.symm (by linarith))⟩
  have h4 := congrArg Complex.im hk
  have := Real.pi_pos
  simp at h4
  have h5 : 2 * Real.pi * q'.1 = 2 * Real.pi * (q.1 + (-k : ℤ)) := by
    push_cast
    linarith
  exact mul_left_cancel₀ (by positivity) h5

/-- The coordinates are smooth off the axis, near the turn that they are nearest to. -/
theorem contDiffAt_ringBack (q : ℝ × ℝ × ℝ) (hq : 0 < 1 / 4 + q.2.2) :
    ContDiffAt ℝ ∞ (ringBack q.1) (ring q) := by
  have hp : ContDiff ℝ ∞ planePart := by
    have : planePart = fun p : ℝ × ℝ × ℝ =>
        ((p.1 - 1 / 2 : ℝ) : ℂ) + ((p.2.1 - 1 / 2 : ℝ) : ℂ) * Complex.I :=
      funext fun p => Complex.ext (by simp [planePart]) (by simp [planePart])
    rw [this]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_fst.sub contDiff_const)).add
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_fst.comp contDiff_snd).sub contDiff_const)).mul
        contDiff_const)
  have h0 : planePart (ring q) * Complex.exp (-(2 * Real.pi * q.1 : ℝ) * Complex.I) =
      ((1 / 4 + q.2.2 : ℝ) : ℂ) := by
    rw [planePart_ring, mul_assoc, ← Complex.exp_add]
    simp
  have h1 : ContDiffAt ℝ ∞ (fun p =>
      (planePart p * Complex.exp (-(2 * Real.pi * q.1 : ℝ) * Complex.I)).arg) (ring q) :=
    (Complex.contDiffAt_arg (by
      rw [h0]
      exact Complex.ofReal_mem_slitPlane.2 hq)).comp (ring q)
        (hp.contDiffAt.mul contDiffAt_const)
  have h2 : ContDiffAt ℝ ∞ (fun p => ‖planePart p‖) (ring q) :=
    hp.contDiffAt.norm ℝ (by
      rw [planePart_ring]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hq.ne') (Complex.exp_ne_zero _))
  exact (contDiffAt_const.add (h1.div_const _)).prodMk
    (((contDiff_snd.comp contDiff_snd).contDiffAt.sub contDiffAt_const).prodMk
      (h2.sub contDiffAt_const))

/-- The coordinates about the round circle preserve orientation. -/
theorem preservesAt_ring (q : ℝ × ℝ × ℝ) (hq : 0 < 1 / 4 + q.2.2) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) ring q := by
  have hd := (contDiff_ring.differentiable (by simp) q).hasFDerivAt
  have hθ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := fun s => by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have h1 : fderiv ℝ ring q (1, 0, 0) =
      ((1 / 4 + q.2.2) * (-Real.sin (2 * Real.pi * q.1) * (2 * Real.pi)),
        (1 / 4 + q.2.2) * (Real.cos (2 * Real.pi * q.1) * (2 * Real.pi)), 0) :=
    (hd.comp_hasDerivAt (f := fun s : ℝ => (s, q.2)) q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).unique
      (((((hθ q.1).cos).const_mul (1 / 4 + q.2.2)).const_add (1 / 2)).prodMk
        (((((hθ q.1).sin).const_mul (1 / 4 + q.2.2)).const_add (1 / 2)).prodMk
          (hasDerivAt_const q.1 (1 / 2 + q.2.1))))
  have h2 : fderiv ℝ ring q (0, 1, 0) = (0, 0, 1) :=
    (hd.comp_hasDerivAt (f := fun s : ℝ => (q.1, s, q.2.2)) q.2.1
      ((hasDerivAt_const q.2.1 q.1).prodMk ((hasDerivAt_id q.2.1).prodMk
        (hasDerivAt_const q.2.1 q.2.2)))).unique
      ((hasDerivAt_const q.2.1 (1 / 2 + (1 / 4 + q.2.2) * Real.cos (2 * Real.pi * q.1))).prodMk
        ((hasDerivAt_const q.2.1 (1 / 2 + (1 / 4 + q.2.2) * Real.sin (2 * Real.pi * q.1))).prodMk
          ((hasDerivAt_id q.2.1).const_add (1 / 2))))
  have h3 : fderiv ℝ ring q (0, 0, 1) =
      (1 * Real.cos (2 * Real.pi * q.1), 1 * Real.sin (2 * Real.pi * q.1), 0) :=
    (hd.comp_hasDerivAt (f := fun s : ℝ => (q.1, q.2.1, s)) q.2.2
      ((hasDerivAt_const q.2.2 q.1).prodMk ((hasDerivAt_const q.2.2 q.2.1).prodMk
        (hasDerivAt_id q.2.2)))).unique
      (((((hasDerivAt_id q.2.2).const_add (1 / 4)).mul_const
          (Real.cos (2 * Real.pi * q.1))).const_add (1 / 2)).prodMk
        (((((hasDerivAt_id q.2.2).const_add (1 / 4)).mul_const
          (Real.sin (2 * Real.pi * q.1))).const_add (1 / 2)).prodMk
          (hasDerivAt_const q.2.2 (1 / 2 + q.2.1))))
  refine preservesAt_space_of_det3_pos ?_
  rw [h1, h2, h3]
  have hpi := Real.pi_pos
  have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * q.1)
  have e : det3 ((1 / 4 + q.2.2) * (-Real.sin (2 * Real.pi * q.1) * (2 * Real.pi)),
        (1 / 4 + q.2.2) * (Real.cos (2 * Real.pi * q.1) * (2 * Real.pi)), 0) (0, 0, 1)
      (1 * Real.cos (2 * Real.pi * q.1), 1 * Real.sin (2 * Real.pi * q.1), 0) =
      (1 / 4 + q.2.2) * (2 * Real.pi) := by
    simp only [det3]
    linear_combination (1 / 4 + q.2.2) * (2 * Real.pi) * hcs
  rw [e]
  positivity

/-- Full turns do not change the point. -/
theorem ring_add_int (q : ℝ × ℝ × ℝ) (k : ℤ) : ring (q.1 + k, q.2) = ring q := by
  have h : 2 * Real.pi * (q.1 + k) = 2 * Real.pi * q.1 + k * (2 * Real.pi) := by ring
  simp only [ring, h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-! ### One framed curve -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable {I} in
/-- A map of period `1` in the first variable that embeds a tube modulo the period gives a chart
of a neighbourhood of the round circle. -/
theorem exists_isSpaceChart_ring {o : Manifold.Orientation I M} {Φ : ℝ × ℝ × ℝ → M}
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ)
    (hper : ∀ (q : ℝ × ℝ × ℝ) (k : ℤ), Φ (q.1 + k, q.2) = Φ q) {r : ℝ} (hr : 0 < r)
    (hpres : ∀ q : ℝ × ℝ × ℝ, |q.2.1| ≤ r → |q.2.2| ≤ r →
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o Φ q)
    (hinj : ∀ q q' : ℝ × ℝ × ℝ, |q.2.1| ≤ r → |q.2.2| ≤ r → |q'.2.1| ≤ r → |q'.2.2| ≤ r →
      Φ q = Φ q' → ∃ k : ℤ, q' = (q.1 + k, q.2)) :
    ∃ (F : ℝ × ℝ × ℝ → M) (N : Set (ℝ × ℝ × ℝ)), LatticeConjectures.Skein.IsSpaceChart o F N ∧
      (∀ s, roundStrand s ∈ N) ∧ ∀ q : ℝ × ℝ × ℝ, 0 < 1 / 4 + q.2.2 → F (ring q) = Φ q := by
  have hnorm : ∀ q : ℝ × ℝ × ℝ, 0 < 1 / 4 + q.2.2 → ‖planePart (ring q)‖ = 1 / 4 + q.2.2 :=
    fun q hq => by
      rw [planePart_ring, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_of_nonneg hq.le]
  have hback : ∀ a p, 1 / 4 + (ringBack a p).2.2 = ‖planePart p‖ := fun a p => by simp [ringBack]
  have hF : ∀ a (q : ℝ × ℝ × ℝ), 0 < 1 / 4 + q.2.2 → Φ (ringBack a (ring q)) = Φ q :=
    fun a q hq => by
      obtain ⟨k, hk⟩ := exists_int_of_ring_eq (ring_ringBack a (ring q)).symm hq (by
        rw [hback, hnorm q hq]
        exact hq)
      rw [hk, hper]
  have hcont : Continuous planePart := by
    have h : planePart = Complex.equivRealProdCLM.symm ∘ fun p : ℝ × ℝ × ℝ =>
        (p.1 - 1 / 2, p.2.1 - 1 / 2) := funext fun p => Complex.ext (by simp [planePart]) (by
          simp [planePart])
    rw [h]
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)
  set ρ : ℝ := min r (1 / 4)
  have hρ : 0 < ρ := lt_min hr (by norm_num)
  set N : Set (ℝ × ℝ × ℝ) := {p | |‖planePart p‖ - 1 / 4| < ρ ∧ |p.2.2 - 1 / 2| < ρ}
  have hN : IsOpen N :=
    (isOpen_lt (hcont.norm.sub continuous_const).abs continuous_const).inter
      (isOpen_lt ((continuous_snd.comp continuous_snd).sub continuous_const).abs continuous_const)
  have hpos : ∀ p ∈ N, 0 < ‖planePart p‖ := fun p hp => by
    have h := (abs_lt.1 hp.1).1
    have := min_le_right r (1 / 4)
    linarith
  have hbox : ∀ p ∈ N, |(ringBack 0 p).2.1| ≤ r ∧ |(ringBack 0 p).2.2| ≤ r := fun p hp =>
    ⟨hp.2.le.trans (min_le_left _ _), hp.1.le.trans (min_le_left _ _)⟩
  have hsm : ∀ q : ℝ × ℝ × ℝ, 0 < 1 / 4 + q.2.2 →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun p => Φ (ringBack 0 p)) (ring q) := fun q hq => by
    refine (hΦ.contMDiffAt.comp (ring q)
      (contDiffAt_ringBack q hq).contMDiffAt).congr_of_eventuallyEq ?_
    have h0 : ∀ᶠ p in 𝓝 (ring q), 0 < ‖planePart p‖ :=
      (isOpen_lt continuous_const hcont.norm).mem_nhds (by
        show 0 < ‖planePart (ring q)‖
        rwa [hnorm q hq])
    filter_upwards [h0] with p hp
    have h := hF 0 (ringBack q.1 p) (by rwa [hback])
    rwa [ring_ringBack] at h
  refine ⟨fun p => Φ (ringBack 0 p), N, ⟨hN, fun p hp => ?_, fun p hp p' hp' h => ?_,
    fun p hp => ?_⟩, fun s => ?_, hF 0⟩
  · have h := hsm (ringBack 0 p) (by rw [hback]; exact hpos p hp)
    rw [ring_ringBack] at h
    exact h.contMDiffWithinAt
  · obtain ⟨k, hk⟩ := hinj _ _ (hbox p hp).1 (hbox p hp).2 (hbox p' hp').1 (hbox p' hp').2 h
    rw [← ring_ringBack 0 p, ← ring_ringBack 0 p', hk, ring_add_int]
  · have hq : 0 < 1 / 4 + (ringBack 0 p).2.2 := by rw [hback]; exact hpos p hp
    have h1 := (hpres _ (hbox p hp).1 (hbox p hp).2).congr_of_eventuallyEq
      (g := (fun p => Φ (ringBack 0 p)) ∘ ring) (by
        have h0 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (ringBack 0 p), 0 < 1 / 4 + q.2.2 :=
          (isOpen_lt continuous_const (by fun_prop)).mem_nhds hq
        filter_upwards [h0] with q hq
        exact (hF 0 q hq).symm)
    have h2 := Manifold.Orientation.PreservesAt.of_comp_right (preservesAt_ring _ hq) h1
      ((hsm _ hq).mdifferentiableAt (by simp))
      (contDiff_ring.contMDiff.mdifferentiableAt (by simp))
    rwa [ring_ringBack] at h2
  · have h : roundStrand s = ring (s, 0, 0) := by simp [roundStrand, ring]
    rw [h]
    refine ⟨?_, ?_⟩
    · show |‖planePart (ring (s, 0, 0))‖ - 1 / 4| < ρ
      rw [hnorm _ (by norm_num)]
      simpa using hρ
    · simpa [ring] using hρ

/-- The points of the closed curve `s ↦ b (s, 0)` with the colour `X`, each with the positive
multiples of its velocity and with the framing vectors: the positive multiples of the derivative
of `b` across the curve, up to multiples of the velocity. -/
def curveStrands (b : ℝ × ℝ → M) (X : C) : Set (Σ x : M, TangentSpace I x × TangentSpace I x × C) :=
  {z | ∃ s : ℝ, ∃ a > (0 : ℝ), ∃ β > (0 : ℝ), ∃ c : ℝ,
    z = ⟨b (s, 0), a • mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s, 0) (1, 0),
      β • mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s, 0) (0, 1) + c • mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s, 0) (1, 0), X⟩}

variable {I}

omit [IsManifold I ∞ M] in
/-- The differential, at the core, of the band that the framing of a curve of space sweeps out. -/
theorem mfderiv_band_apply {F : ℝ × ℝ × ℝ → M} {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hν : ContDiff ℝ ∞ ν) {φ : ℝ → ℝ} {κ : ℝ} (hφ0 : φ 0 = 0) (hφ : HasDerivAt φ κ 0) {s : ℝ}
    (hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I F (γ s)) (w : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun v : ℝ × ℝ => F (γ v.1 + φ v.2 • ν v.1)) (s, 0) w : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I F (γ s) (w.1 • deriv γ s + w.2 • κ • ν s) := by
  let A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] E := fun p => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I F p
  have h0 : γ s + φ 0 • ν s = γ s := by rw [hφ0, zero_smul, add_zero]
  have h1 : HasFDerivAt (fun v : ℝ × ℝ => γ v.1) ((ContinuousLinearMap.toSpanSingleton ℝ
      (deriv γ s)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (s, 0) := by
    have h : HasFDerivAt γ (ContinuousLinearMap.toSpanSingleton ℝ (deriv γ s)) (s, (0 : ℝ)).1 :=
      ((hγ.differentiable (by simp)) s).hasDerivAt.hasFDerivAt
    exact h.comp (s, (0 : ℝ)) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun v : ℝ × ℝ => ν v.1) ((ContinuousLinearMap.toSpanSingleton ℝ
      (deriv ν s)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (s, 0) := by
    have h : HasFDerivAt ν (ContinuousLinearMap.toSpanSingleton ℝ (deriv ν s)) (s, (0 : ℝ)).1 :=
      ((hν.differentiable (by simp)) s).hasDerivAt.hasFDerivAt
    exact h.comp (s, (0 : ℝ)) hasFDerivAt_fst
  have h3 : HasFDerivAt (fun v : ℝ × ℝ => φ v.2) ((ContinuousLinearMap.toSpanSingleton ℝ κ).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) := by
    have h : HasFDerivAt φ (ContinuousLinearMap.toSpanSingleton ℝ κ) (s, (0 : ℝ)).2 :=
      hφ.hasFDerivAt
    exact h.comp (s, (0 : ℝ)) hasFDerivAt_snd
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (fun v : ℝ × ℝ => F (γ v.1 + φ v.2 • ν v.1)) (s, 0) _ :=
    HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (s, (0 : ℝ))
      (h0.symm ▸ hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I F (γ s + φ 0 • ν s)).hasMFDerivAt
      (h1.add (h3.smul h2)).hasMFDerivAt
  refine (DFunLike.congr_fun h4.mfderiv w).trans
    ((DFunLike.congr_fun (congrArg A h0) _).trans (congrArg (A (γ s)) ?_))
  show w.1 • deriv γ s + (φ 0 • w.1 • deriv ν s + (w.2 • κ) • ν s) = _
  rw [hφ0, zero_smul, zero_add, smul_assoc]

omit [IsManifold I ∞ M] [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a framed closed curve of space is the framed closed curve of the band that the
framing sweeps out. -/
theorem image_curveFigure {F : ℝ × ℝ × ℝ → M} {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hν : ContDiff ℝ ∞ ν) (hγp : Periodic γ 1) (hνp : Periodic ν 1) {φ : ℝ → ℝ} {κ : ℝ}
    (hφ0 : φ 0 = 0) (hφ : HasDerivAt φ κ 0) (hκ : 0 < κ)
    (hF : ∀ s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I F (γ s)) (X : C) :
    Figure.image I F (curveFigure γ ν 1 X) =
      (curveStrands I (fun v => F (γ v.1 + φ v.2 • ν v.1)) X, ∅) := by
  let A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] E := fun p => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I F p
  let B : ℝ → ℝ × ℝ →L[ℝ] E := fun s =>
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun v : ℝ × ℝ => F (γ v.1 + φ v.2 • ν v.1)) (s, 0)
  have h0 : ∀ s, γ s + φ 0 • ν s = γ s := fun s => by rw [hφ0, zero_smul, add_zero]
  have hD : ∀ (s : ℝ) (w : ℝ × ℝ), B s w = A (γ s) (w.1 • deriv γ s + w.2 • κ • ν s) :=
    fun s w => mfderiv_band_apply hγ hν hφ0 hφ (hF s) w
  have hγp' : Periodic (deriv γ) 1 := fun s => by
    conv_rhs => rw [← show (fun y => γ (y + 1)) = γ from funext hγp]
    exact (deriv_comp_add_const γ 1 s).symm
  have hfr : ∀ {V : Type} {f : ℝ → V}, Periodic f 1 → ∀ s, f (Int.fract s) = f s :=
    fun hf s => by
      have h := hf.sub_int_mul_eq (x := s) ⌊s⌋
      rwa [mul_one] at h
  have hv : ∀ s a : ℝ, a • B s (1, 0) = A (γ s) ((a * 1) • deriv γ s) := fun s a => by
    rw [hD, one_smul, zero_smul, add_zero, mul_one, map_smul]
  have hn : ∀ s β c : ℝ, β • B s (0, 1) + c • B s (1, 0) =
      A (γ s) ((β * κ) • ν s + c • deriv γ s) := fun s β c => by
    rw [hD, hD, one_smul, one_smul, zero_smul, zero_smul, zero_add, add_zero, map_add, map_smul,
      map_smul, map_smul, smul_smul]
  refine Prod.ext (Set.ext fun z => ?_) (eq_empty_of_forall_notMem ?_)
  · constructor
    · rintro ⟨_, ⟨s, -, a, ha, β, hβ, c, rfl⟩, rfl⟩
      refine ⟨s, a, ha, β / κ, div_pos hβ hκ, c, sigma_tangent_ext (congrArg F (h0 s).symm)
        (Prod.ext (hv s a).symm (Prod.ext ((hn s (β / κ) c).trans ?_).symm rfl))⟩
      rw [div_mul_cancel₀ β hκ.ne']
      rfl
    · rintro ⟨s, a, ha, β, hβ, c, rfl⟩
      refine ⟨_, ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, a, ha, β * κ,
        mul_pos hβ hκ, c, rfl⟩, sigma_tangent_ext (congrArg F ((hfr hγp s).trans (h0 s).symm))
          (Prod.ext ((hv s a).trans ?_).symm (Prod.ext ((hn s β c).trans ?_).symm rfl))⟩
      · rw [← hfr hγp s, ← hfr hγp' s]
        rfl
      · rw [← hfr hγp s, ← hfr hγp' s, ← hfr hνp s]
        rfl
  · rintro w ⟨w₀, h, -⟩
    exact h

/-- **A framed closed curve is a ribbon graph.** -/
theorem exists_inManifold_curve [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {b : ℝ × ℝ → M} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    (hper : ∀ s t, b (s + 1, t) = b (s, t))
    (hinj : ∀ s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s, 0)))
    (hcore : ∀ s s', b (s, 0) = b (s', 0) → ∃ k : ℤ, s' = s + k)
    (hint : ∀ s, I.IsInteriorPoint (b (s, 0))) (X : C) :
    ∃ T : InManifold C o, T.figure = (curveStrands I b X, ∅) := by
  obtain ⟨Ψ, hΨ, hΨper, hΨb, hpres⟩ := Skein.CoreTube.exists_preservesAt_axis o hE hb hper hinj hint
  obtain ⟨r, hr0, hbox, hinjbox⟩ := Skein.CoreTube.exists_pos_forall_preservesAt_box hΨ hΨper
    (fun s => by simpa using hΨb !₂[s, 0, 0] (by simp)) hpres hcore isOpen_univ fun _ => mem_univ _
  have hco : ∀ q : ℝ × ℝ × ℝ, Skein.ofCoords3 q = !₂[q.1, q.2.1, q.2.2] := Skein.ofCoords3_apply
  obtain ⟨F, N, hF, hround, hring⟩ := exists_isSpaceChart_ring (o := o)
    (Φ := fun q => Ψ (Skein.ofCoords3 q)) (hΨ.comp Skein.ofCoords3.contDiff.contMDiff)
    (fun q k => by
      rw [← Skein.CoreTube.apply_add_int_smul hΨper k (Skein.ofCoords3 q)]
      congr 1
      ext j
      rw [Skein.CoreTube.add_zsmul_single_apply, hco, hco]
      fin_cases j <;> simp) hr0
    (fun q h1 h2 => by
      refine Manifold.Orientation.PreservesAt.comp (hbox _ ?_ ?_).1 (preserves_ofCoords3 q)
        (hΨ.mdifferentiableAt (by simp)) Skein.ofCoords3.differentiableAt.mdifferentiableAt
      · simpa [hco] using h1
      · simpa [hco] using h2)
    (fun q q' h1 h2 h1' h2' h => by
      obtain ⟨k, hk⟩ := hinjbox _ _ (by simpa [hco] using h1) (by simpa [hco] using h2)
        (by simpa [hco] using h1') (by simpa [hco] using h2') h
      refine ⟨k, ?_⟩
      have e : ∀ j, Skein.ofCoords3 q' j = Skein.ofCoords3 q j + if j = 0 then (k : ℝ) else 0 :=
        fun j => by rw [hk, Skein.CoreTube.add_zsmul_single_apply]
      have e0 := e 0
      have e1 := e 1
      have e2 := e 2
      rw [hco, hco] at e0 e1 e2
      simp at e0 e1 e2
      exact Prod.ext e0 (Prod.ext e1 e2))
  have hFb : (fun v : ℝ × ℝ => F (roundStrand v.1 + v.2 • (0, 0, 1))) = b := funext fun v => by
    have h : roundStrand v.1 + v.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) = ring (v.1, v.2, 0) := by
      simp [ring, roundStrand]
    rw [h, hring _ (by norm_num), hco, hΨb _ (by simp)]
    simp
  let P : InManifold.Drawing C o := InManifold.Drawing.mk (Diagram.roundAnnulus X true) N F
    hF.isOpen (by
      rw [Diagram.roundAnnulus_support]
      exact range_subset_iff.2 hround) hF.contMDiffOn hF.injOn hF.preservesAt
  have hfig : (Diagram.roundAnnulus X true).figure =
      curveFigure roundStrand (fun _ => (0, 0, 1)) 1 X := by
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (eq_empty_of_forall_notMem ?_)
    · rintro ⟨r, h⟩
      exact h
    · exact fun h => ⟨(0 : Fin 1), h⟩
    · rintro _ ⟨c, -⟩
      exact c.elim0
  refine ⟨P.graph, ?_⟩
  rw [← hFb, ← image_curveFigure contDiff_roundStrand contDiff_const periodic_roundStrand
    (fun _ => rfl) (φ := fun t => t) rfl (hasDerivAt_id 0) one_pos
    (fun s => hF.mdifferentiableAt (hround s)), ← hfig]
  rfl

/-! ### Framed links -/

variable (I) in
/-- The maps `b i` describe a framed link of the manifold: disjoint smooth simple closed curves
`s ↦ b i (s, 0)` of its interior, with period `1`, and along them the vector fields given by the
derivatives of the maps in the second variable, which are nowhere tangent to the curves. -/
structure IsFramedLink {n : ℕ} (b : Fin n → ℝ × ℝ → M) : Prop where
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)
  periodic : ∀ i s t, b i (s + 1, t) = b i (s, t)
  injective_mfderiv : ∀ i s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0))
  core : ∀ i j s s', b i (s, 0) = b j (s', 0) → i = j ∧ ∃ k : ℤ, s' = s + k
  isInteriorPoint : ∀ i s, I.IsInteriorPoint (b i (s, 0))

/-- The points of a ribbon graph without coupons are those of its ribbons. -/
theorem support_eq_iUnion_range {o : Manifold.Orientation I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    {col : Fin n → C} {T : InManifold C o} (hT : T.strands = ⋃ i, curveStrands I (b i) (col i))
    (hc : T.coupons = ∅) : T.support = ⋃ i, range fun s => b i (s, 0) := by
  rw [T.support_eq_figure, hc, hT, image_iUnion]
  simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty, union_empty]
  refine iUnion_congr fun i => Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨s, a, -, β, -, c, rfl⟩, rfl⟩
    exact ⟨s, rfl⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨_, ⟨s, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- **Every framed link is a ribbon graph**, for any colours of its components: the ribbon graph
without coupons whose ribbons are the components. -/
theorem IsFramedLink.existsUnique_inManifold [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsFramedLink I b)
    (col : Fin n → C) :
    ∃! T : InManifold C o, T.strands = ⋃ i, curveStrands I (b i) (col i) ∧ T.coupons = ∅ := by
  refine existsUnique_of_exists_of_unique ?_ fun T T' h h' => InManifold.ext_figure
    (Prod.ext (h.1.trans h'.1.symm) (h.2.trans h'.2.symm))
  induction n with
  | zero => exact ⟨InManifold.void o, (iUnion_of_empty _).symm, rfl⟩
  | succ n ih =>
    obtain ⟨T, hT⟩ := exists_inManifold_curve o hE (hb.contMDiff 0) (hb.periodic 0)
      (hb.injective_mfderiv 0) (fun s s' h => (hb.core 0 0 s s' h).2) (hb.isInteriorPoint 0) (col 0)
    obtain ⟨T', hT', hc'⟩ := ih (b := fun i => b i.succ) ⟨fun i => hb.contMDiff i.succ,
      fun i => hb.periodic i.succ, fun i => hb.injective_mfderiv i.succ, fun i j s s' h =>
        ⟨Fin.succ_injective n (hb.core _ _ s s' h).1, (hb.core _ _ s s' h).2⟩,
      fun i => hb.isInteriorPoint i.succ⟩ fun i => col i.succ
    have hs : T.strands = curveStrands I (b 0) (col 0) := congrArg Prod.fst hT
    have hc : T.coupons = ∅ := congrArg Prod.snd hT
    obtain ⟨G, hG⟩ := LatticeConjectures.Skein.exists_union (T := T) (K := T') (by
      rw [support_eq_iUnion_range (n := 1) (b := fun _ => b 0) (col := fun _ => col 0)
        (hs.trans (iUnion_const _).symm) hc, support_eq_iUnion_range hT' hc', iUnion_const]
      refine disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ h
      obtain ⟨i, s', h'⟩ := mem_iUnion.1 h
      exact Fin.succ_ne_zero i (hb.core _ _ _ _ h').1)
    refine ⟨G, (congrArg Prod.fst hG).trans ?_, (congrArg Prod.snd hG).trans ?_⟩
    · show T.strands ∪ T'.strands = _
      rw [hs, hT']
      ext z
      simp only [mem_union, mem_iUnion, Fin.exists_fin_succ]
    · show T.coupons ∪ T'.coupons = _
      rw [hc, hc', union_empty]

/-- **Every ribbon graph without coupons is a framed link** with coloured components. -/
theorem exists_isFramedLink {o : Manifold.Orientation I M} {T : InManifold C o}
    (hT : T.coupons = ∅) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (col : Fin n → C), IsFramedLink I b ∧
      T.strands = ⋃ i, curveStrands I (b i) (col i) := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact ⟨0, Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩, (iUnion_of_empty _).symm⟩
  have hP : P.diagram.figure.2 = ∅ := eq_empty_of_forall_notMem fun w hw => by
    have h : (P.chart ∘ w.1, w.2) ∈ P.graph.coupons := ⟨w, hw, rfl, IsSameCoupon.refl _⟩
    rw [hT] at h
    exact h
  obtain ⟨m, γ, ν, h, col, hfig⟩ := Diagram.exists_ofLoops_figure_eq P.diagram hP
  have hfr : ∀ {f : ℝ → ℝ × ℝ × ℝ}, Periodic f 1 → ∀ s, f (Int.fract s) = f s := fun hf s => by
    have h := hf.sub_int_mul_eq (x := s) ⌊s⌋
    rwa [mul_one] at h
  have hI : ∀ s : ℝ, Int.fract s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hγU : ∀ i s, γ i s ∈ P.nhd := fun i s => P.support_subset_nhd (by
    rw [Diagram.support_eq_figure, ← hfig, ← Diagram.support_eq_figure, ← hfr (h.periodic i).1 s]
    exact Or.inl (mem_iUnion.2 ⟨i, mem_image_of_mem _ (hI s)⟩))
  have hK : IsCompact (⋃ i, range (γ i)) := isCompact_iUnion fun i =>
    (h.periodic i).1.compact_of_continuous one_ne_zero (h.strand_contDiff i).continuous
  have hK' : IsCompact (⋃ i, range (ν i)) := isCompact_iUnion fun i =>
    (h.periodic i).2.compact_of_continuous one_ne_zero (h.framing_contDiff i).continuous
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open P.isOpen_nhd
    (iUnion_subset fun i => range_subset_iff.2 (hγU i))
  obtain ⟨B, hB⟩ := hK'.isBounded.exists_norm_le
  set ε : ℝ := δ / (|B| + 1)
  have hε : 0 < ε := by positivity
  have hU : ∀ i (v : ℝ × ℝ), γ i v.1 + (ε * Real.sin v.2) • ν i v.1 ∈ P.nhd := fun i v =>
    hδU (Metric.mem_thickening_iff.2 ⟨γ i v.1, mem_iUnion.2 ⟨i, v.1, rfl⟩, by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
      calc ε * |Real.sin v.2| * ‖ν i v.1‖ ≤ ε * 1 * |B| := by
            gcongr
            · exact Real.abs_sin_le_one _
            · exact (hB _ (mem_iUnion.2 ⟨i, v.1, rfl⟩)).trans (le_abs_self B)
        _ < δ := by
            rw [mul_one, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [abs_nonneg B]⟩)
  have hφ : HasDerivAt (fun t : ℝ => ε * Real.sin t) ε 0 := by
    simpa using (Real.hasDerivAt_sin 0).const_mul ε
  have hPd : ∀ i s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (γ i s) := fun i s =>
    ((P.contMDiffOn_chart _ (hγU i s)).contMDiffAt (P.isOpen_nhd.mem_nhds (hγU i s))
      ).mdifferentiableAt (by simp)
  have hγ0 : ∀ i s, γ i s + (ε * Real.sin 0) • ν i s = γ i s := fun i s => by simp
  refine ⟨m, fun i v => P.chart (γ i v.1 + (ε * Real.sin v.2) • ν i v.1), col,
    ⟨fun i => P.contMDiffOn_chart.comp_contMDiff (ContDiff.contMDiff
      (((h.strand_contDiff i).comp contDiff_fst).add ((contDiff_const.mul
        (Real.contDiff_sin.comp contDiff_snd)).smul ((h.framing_contDiff i).comp contDiff_fst))))
        (hU i), fun i s t => ?_, fun i s x y hxy => ?_, fun i j s s' e => ?_, fun i s => ?_⟩, ?_⟩
  · show P.chart (γ i (s + 1) + _ • ν i (s + 1)) = P.chart (γ i s + _ • ν i s)
    rw [(h.periodic i).1 s, (h.periodic i).2 s]
  · obtain ⟨A, hA, -⟩ := P.preservesAt_chart _ (hγU i s)
    have h1 := A.injective ((hA _).trans ((mfderiv_band_apply (h.strand_contDiff i)
      (h.framing_contDiff i) (by simp) hφ (hPd i s) x).symm.trans (hxy.trans
        ((mfderiv_band_apply (h.strand_contDiff i) (h.framing_contDiff i) (by simp) hφ (hPd i s)
          y).trans (hA _).symm))))
    have hγ' : Periodic (deriv (γ i)) 1 := fun s => by
      conv_rhs => rw [← show (fun y => γ i (y + 1)) = γ i from funext (h.periodic i).1]
      exact (deriv_comp_add_const (γ i) 1 s).symm
    have hind := h.independent i _ (hI s)
    rw [hfr hγ', hfr (h.periodic i).2, LinearIndependent.pair_iff] at hind
    have key : ∀ x y : ℝ × ℝ, x.1 • deriv (γ i) s + x.2 • ε • ν i s =
        y.1 • deriv (γ i) s + y.2 • ε • ν i s → x = y := fun x y h1 => by
      obtain ⟨h2, h3⟩ := hind (x.1 - y.1) ((x.2 - y.2) * ε) (by
        linear_combination (norm := module) h1)
      exact Prod.ext (sub_eq_zero.1 h2)
        (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hε.ne'))
    exact key x y h1
  · have e1 := P.injOn_chart (hU i (s, 0)) (hU j (s', 0)) e
    rw [hγ0, hγ0, ← hfr (h.periodic i).1 s, ← hfr (h.periodic j).1 s'] at e1
    obtain ⟨rfl, h2⟩ := h.injective i j _ (hI s) _ (hI s') e1
    refine ⟨rfl, ⌊s'⌋ - ⌊s⌋, ?_⟩
    have h3 : Int.fract s = Int.fract s' := h2.resolve_right fun h3 => by
      have h4 : |Int.fract s - Int.fract s'| < 1 := abs_lt.2
        ⟨by linarith [Int.fract_nonneg s, Int.fract_lt_one s'],
          by linarith [Int.fract_lt_one s, Int.fract_nonneg s']⟩
      exact h4.ne h3
    push_cast
    linarith [Int.fract_add_floor s, Int.fract_add_floor s']
  · have hp := hU i (s, 0)
    obtain ⟨A, hA, -⟩ := P.preservesAt_chart _ hp
    exact (((P.contMDiffOn_chart _ hp).contMDiffAt (P.isOpen_nhd.mem_nhds hp)).mdifferentiableAt
      (by simp)).isInteriorPoint_of_surjective_mfderiv (fun w => by
        obtain ⟨v, hv⟩ := A.surjective w
        exact ⟨v, (hA v).symm.trans hv⟩)
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ × ℝ × ℝ)))
  · have e : P.graph.strands = (Figure.image I P.chart P.diagram.figure).1 := rfl
    rw [e, ← hfig, Diagram.figure_ofLoops]
    refine (image_iUnion).trans (iUnion_congr fun i => ?_)
    exact congrArg Prod.fst (image_curveFigure (h.strand_contDiff i) (h.framing_contDiff i)
      (h.periodic i).1 (h.periodic i).2 (by simp) hφ hε (hPd i) (col i))

end Checks.RibbonInManifold
