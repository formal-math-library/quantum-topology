/-
The relative invariants of the plane bounded by a round orbit.
-/
import Canon.EmbeddedContact.Index
import Canon.Lemmas.EmbeddedContact.DiscPlane
import Canon.Lemmas.ContinuousLog.SignedZeros
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Invariants of the plane over the round orbit

For the plane `DiscPlane.plane` a section of the contact planes is a plane map, given by its
horizontal part, and an intersection with the plane is a zero of `DiscPlane.equation`.  So the
relative Chern number and the relative intersection number are winding numbers on large circles,
and hence each has only one value.

## Main results

* `DiscPlane.eq_of_hasRelativeChernNumber`, `DiscPlane.hasRelativeChernNumber_of_zeros`.
* `DiscPlane.hasRelativeIntersection_pushField_iff`: pushed along `(1, 0, y)` the plane has
  self-intersection number `-1` and no other.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 Manifold3.RadialForm ContinuousLog

noncomputable section

namespace EmbeddedContact.DiscPlane

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The coordinate `w` is smooth as a map to the sphere. -/
theorem contMDiff_coe : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((↑) : ℂ → OnePoint ℂ) := fun w => by
  rw [contMDiffAt_iff]
  refine ⟨OnePoint.continuous_coe.continuousAt, ?_⟩
  have e : chartAt ℂ (w : OnePoint ℂ) = Canon.Models.RiemannSphereOnePoint.chartZero := rfl
  simp [extChartAt, e, Function.comp_def, chartAt_self_eq]
  exact contDiffAt_id

/-- A smooth vector field of three-space is a smooth section. -/
theorem contMDiff_section {F : Space3 → Space3} (hF : ContDiff ℝ ∞ F) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun p => (⟨p, F p⟩ : TangentBundle (𝓡 3) Space3)) := by
  intro p
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  simpa [tangentBundleCore_coordChange_model_space] using hF.contMDiff.contMDiffAt

/-- A smooth field in the contact planes without zeros on the circle frames the plane. -/
theorem isFramedSurface_plane {F : Space3 → Space3} (hF : ContDiff ℝ ∞ F)
    (hker : ∀ p, form p (fun _ => F p) = 0)
    (hne : ∀ p : Space3, p 0 ^ 2 + p 1 ^ 2 = 1 → p 2 = 0 → F p ≠ 0) :
    IsFramedSurface form F plane := by
  refine ⟨Canon.Models.RiemannSphereOnePoint.sphere_isManifold,
    inferInstanceAs (CompactSpace (OnePoint ℂ)), inferInstanceAs (T2Space (OnePoint ℂ)),
    contMDiffOn_map, fun p hp => ⟨1, range orbit, 1, ?_, ?_,
      fun y _ => (contMDiff_section hF).continuous.continuousAt⟩⟩
  · obtain rfl := Finset.mem_singleton.1 hp
    exact isEnd_plane
  · rintro _ ⟨t, rfl⟩
    exact ⟨hker _, hne _ (sq_orbit t) (by simp [orbit])⟩

/-- The horizontal part of a vector. -/
def horizontal : Space3 →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 3) : Space3 →L[ℝ] ℝ).smulRight Complex.I

theorem horizontal_apply (v : Space3) : horizontal v = ⟨v 0, v 1⟩ := by
  apply Complex.ext <;> simp [horizontal]

/-- A vector of a contact plane is fixed by its horizontal part. -/
theorem eq_zero_iff_horizontal {p v : Space3} (hv : form p (fun _ => v) = 0) :
    v = 0 ↔ horizontal v = 0 := by
  rw [horizontal_apply]
  refine ⟨fun h => by simp [h, Complex.ext_iff], fun h => ?_⟩
  have h2 := (form_eq_zero_iff p v).1 hv
  have h0 : v 0 = 0 := congrArg Complex.re h
  have h1 : v 1 = 0 := congrArg Complex.im h
  ext i
  fin_cases i <;> simp_all

/-- A section of the contact planes along the plane has at a zero the sign of its horizontal
part. -/
theorem zeroSign_plane {s : OnePoint ℂ → Space3} {w : ℂ} {L : ℂ →L[ℝ] Space3}
    (hker : ∀ v : ℂ, form (discMap v) (fun _ => s v) = 0)
    (hd : HasFDerivAt (fun v : ℂ => s v) L w) (h0 : s w = 0) :
    zeroSign form (fun z => (plane.map z).2) s (w : OnePoint ℂ) =
      orientationSign (horizontal.comp L) := by
  have hsd : sectionDeriv (fun z => (plane.map z).2) s (w : OnePoint ℂ) = L := by
    have e : (fun z' : OnePoint ℂ => tangentCoordChange (𝓡 3) (plane.map z').2
        (plane.map (w : OnePoint ℂ)).2 (plane.map z').2 (s z')) = s := by
      funext z'
      simp [tangentCoordChange]
    rw [sectionDeriv, e]
    exact (StandardTube.hasMFDerivAt_of_coe hd.hasMFDerivAt).mfderiv
  have hdisc := (contDiff_planeFun.snd.differentiable (by simp) w).hasFDerivAt
  have hc : ∀ i : Fin 3, HasFDerivAt (fun v : ℂ => s v i)
      ((EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).comp L) w := fun i =>
    (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp w hd
  have hp : ∀ i : Fin 3, HasFDerivAt (fun v : ℂ => discMap v i)
      ((EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).comp (fderiv ℝ (fun v => (planeFun v).2) w))
      w := fun i => (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp w hdisc
  have h2 : HasFDerivAt (fun v : ℂ => s v 2) _ w :=
    (((hp 1).mul (hc 0)).fun_sub ((hp 0).mul (hc 1))).congr_of_eventuallyEq
      (Eventually.of_forall fun v => (form_eq_zero_iff (discMap v) (s v)).1 (hker v))
  have hL : ∀ v, L v 2 = discMap w 1 * L v 0 - discMap w 0 * L v 1 := fun v => by
    simpa [h0] using congrArg (fun T : ℂ →L[ℝ] ℝ => T v) ((hc 2).unique h2)
  rw [zeroSign, hsd]
  show ((SignType.sign (Manifold.extDeriv (𝓡 3) form (discMap w) ![L 1, L Complex.I]) :
    SignType) : ℤ) = _
  rw [extDeriv_form_plane _ _ _ (hL 1) (hL Complex.I), orientationSign, sign_mul,
    sign_pos (mul_pos two_pos (weight_pos _)), one_mul]
  simp [planeDet, horizontal]

/-- A smooth section along the plane is a smooth function of the coordinate. -/
theorem contDiff_of_section {s : OnePoint ℂ → Space3}
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun z => (⟨(plane.map z).2, s z⟩ : TangentBundle (𝓡 3) Space3)) plane.interior) :
    ContDiff ℝ ∞ fun w : ℂ => s w := by
  refine contMDiff_iff_contDiff.1 fun w => ?_
  have h := (hs.comp contMDiff_coe.contMDiffOn
    (fun v (_ : v ∈ univ) => coe_mem_interior v)).contMDiffAt (x := w) univ_mem
  have h2 := (Bundle.contMDiffAt_totalSpace.1 h).2
  simpa [tangentBundleCore_coordChange_model_space, Function.comp_def] using h2

/-- A compact set of the punctured sphere lies over a bounded part of the plane. -/
theorem exists_radius {K : Set (OnePoint ℂ)} (hK : IsCompact K) (hKi : K ⊆ plane.interior) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ w : ℂ, (w : OnePoint ℂ) ∈ K → ‖w‖ < R := by
  have hc : IsCompact (((↑) : ℂ → OnePoint ℂ) ⁻¹' K) := by
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff,
      image_preimage_eq_of_subset fun x hx => mem_interior_iff.1 (hKi hx)]
    exact hK
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  refine ⟨max 1 (R + 1), le_max_left _ _, fun w hw => ?_⟩
  have := hR hw
  rw [Metric.mem_closedBall, dist_zero_right] at this
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- The finite subset of the plane under a finite subset of the punctured sphere. -/
def coordinates (Z : Finset (OnePoint ℂ)) : Finset ℂ :=
  Z.preimage ((↑) : ℂ → OnePoint ℂ) OnePoint.coe_injective.injOn

theorem sum_coordinates {Z : Finset (OnePoint ℂ)} (hZ : ↑Z ⊆ plane.interior)
    (f : OnePoint ℂ → ℤ) : ∑ z ∈ Z, f z = ∑ w ∈ coordinates Z, f w := by
  classical
  exact (Finset.sum_preimage _ _ OnePoint.coe_injective.injOn f
    fun x hx hxr => absurd (mem_interior_iff.1 (hZ hx)) hxr).symm

/-- **Only one relative Chern number**: it is the winding number of the horizontal part of the
field over large circles. -/
theorem eq_of_hasRelativeChernNumber {F : Space3 → Space3} {c d : ℤ}
    (h : HasRelativeChernNumber form F plane c)
    (hd : ∀ R : ℝ, 1 ≤ R → HasLogOn (fun w : ℂ => horizontal (F (discMap w)) * w ^ (-d))
      (Metric.sphere 0 R)) : c = d := by
  obtain ⟨-, s, K, hK, hKi, hs, hker, hout, Z, hZ, hsign, hsum⟩ := h
  have hker' : ∀ v : ℂ, form (discMap v) (fun _ => s v) = 0 := fun v =>
    hker (v : OnePoint ℂ) (coe_mem_interior v)
  have hcd := contDiff_of_section hs
  obtain ⟨R, hR1, hR⟩ := exists_radius hK hKi
  have hZi : (Z : Set (OnePoint ℂ)) ⊆ plane.interior := fun z hz => by
    rw [hZ] at hz
    exact hz.1
  obtain ⟨R', hR'1, hR'⟩ := exists_radius Z.finite_toSet.isCompact hZi
  set ρ := max R R' with hρ
  have hρ1 : 1 ≤ ρ := hR1.trans (le_max_left _ _)
  let f : ℂ → ℂ := fun v => horizontal (s v)
  let L : ℂ → ℂ →L[ℝ] ℂ := fun v => horizontal.comp (fderiv ℝ (fun u : ℂ => s u) v)
  have hL : ∀ v, HasFDerivAt f (L v) v := fun v =>
    horizontal.hasFDerivAt.comp v (hcd.differentiable (by simp) v).hasFDerivAt
  have hmem : ∀ v : ℂ, v ∈ coordinates Z ↔ s v = 0 := fun v => by
    rw [coordinates, Finset.mem_preimage, ← Finset.mem_coe, hZ]
    exact and_iff_right (coe_mem_interior v)
  have hsgn : ∀ v ∈ coordinates Z,
      zeroSign form (fun z => (plane.map z).2) s (v : OnePoint ℂ) = orientationSign (L v) :=
    fun v hv => zeroSign_plane hker' (hcd.differentiable (by simp) v).hasFDerivAt ((hmem v).1 hv)
  have hnd : ∀ v ∈ coordinates Z, planeDet (L v) ≠ 0 := fun v hv h0 => by
    have h1 : (v : OnePoint ℂ) ∈ Z := Finset.mem_preimage.1 hv
    have h2 := hsgn v hv
    have h3 : orientationSign (L v) = 0 := by simp [orientationSign, h0]
    exact hsign (v : OnePoint ℂ) h1 (h2.trans h3)
  have key := hasLogOn_mul_zpow_neg_sum (zero_lt_one.trans_le hρ1)
    (f := f) (horizontal.continuous.comp hcd.continuous).continuousOn (coordinates Z)
    (fun v hv => (hR' v (Finset.mem_preimage.1 hv)).trans_le (le_max_right _ _))
    (fun v _ hv => (hmem v).2 ((eq_zero_iff_horizontal (hker' v)).2 hv)) L
    (fun v hv => ⟨(eq_zero_iff_horizontal (hker' v)).1 ((hmem v).1 hv), hL v, hnd v hv⟩)
  have hF : HasLogOn (fun w : ℂ => f w * w ^ (-d)) (Metric.sphere 0 ρ) :=
    (hd ρ hρ1).congr fun w hw => by
      have hwK : (w : OnePoint ℂ) ∉ K := fun hwK => by
        have := hR w hwK
        rw [mem_sphere_zero_iff_norm.1 hw] at this
        exact (le_max_left R R').not_gt this
      show horizontal (s w) * _ = _
      rw [hout (w : OnePoint ℂ) ⟨coe_mem_interior w, hwK⟩]
      rfl
  rw [← hsum, sum_coordinates hZi, Finset.sum_congr rfl hsgn]
  exact winding_unique (zero_lt_one.trans_le hρ1) key hF

/-- A field with one non-degenerate zero on the plane, at the centre, has the sign of that zero as
relative Chern number. -/
theorem hasRelativeChernNumber_of_zeros {F : Space3 → Space3} (hF : ContDiff ℝ ∞ F)
    (hfr : IsFramedSurface form F plane) (hker : ∀ p, form p (fun _ => F p) = 0) (Z : Finset ℂ)
    (hz : ∀ w, F (discMap w) = 0 ↔ w ∈ Z) (L : ℂ → ℂ →L[ℝ] Space3)
    (hL : ∀ w ∈ Z, HasFDerivAt (fun v => F (discMap v)) (L w) w ∧
      planeDet (horizontal.comp (L w)) ≠ 0) :
    HasRelativeChernNumber form F plane
      (∑ w ∈ Z, orientationSign (horizontal.comp (L w))) := by
  classical
  let s : OnePoint ℂ → Space3 := fun z => F (plane.map z).2
  have hsign : ∀ w ∈ Z, zeroSign form (fun z => (plane.map z).2) s (w : OnePoint ℂ) =
      orientationSign (horizontal.comp (L w)) := fun w hw =>
    zeroSign_plane (s := s) (fun v => hker (discMap v)) (hL w hw).1 ((hz w).2 hw)
  refine ⟨hfr, s, ∅, isCompact_empty, empty_subset _, ?_, fun z _ => hker _, fun z _ => rfl,
    Z.image (↑), ?_, fun z hz' => ?_, ?_⟩
  · exact (contMDiff_section hF).comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn contMDiffOn_map)
  · ext x
    simp only [Finset.coe_image, mem_image, Finset.mem_coe, mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨coe_mem_interior w, (hz w).2 hw⟩
    · rintro ⟨hx, hx0⟩
      obtain ⟨w, rfl⟩ := mem_interior_iff.1 hx
      exact ⟨w, (hz w).1 hx0, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz'
    rw [hsign w hw, orientationSign]
    refine fun h => (hL w hw).2 (sign_eq_zero_iff.1 ?_)
    cases e : SignType.sign (planeDet (horizontal.comp (L w))) <;> simp [e] at h ⊢
  · rw [Finset.sum_image OnePoint.coe_injective.injOn]
    exact Finset.sum_congr rfl hsign

/-- The volume of three-space and the line in this form. -/
theorem volume_form (p : Space3) (a b c d : ℝ × Space3) :
    volume form p ![a, b, c, d] =
      2 * weight (p 0 ^ 2 + p 1 ^ 2) ^ 2 *
        (a.1 * (b.2 0 * (c.2 1 * d.2 2 - c.2 2 * d.2 1) - b.2 1 * (c.2 0 * d.2 2 - c.2 2 * d.2 0) +
          b.2 2 * (c.2 0 * d.2 1 - c.2 1 * d.2 0)) -
        b.1 * (a.2 0 * (c.2 1 * d.2 2 - c.2 2 * d.2 1) - a.2 1 * (c.2 0 * d.2 2 - c.2 2 * d.2 0) +
          a.2 2 * (c.2 0 * d.2 1 - c.2 1 * d.2 0)) +
        c.1 * (a.2 0 * (b.2 1 * d.2 2 - b.2 2 * d.2 1) - a.2 1 * (b.2 0 * d.2 2 - b.2 2 * d.2 0) +
          a.2 2 * (b.2 0 * d.2 1 - b.2 1 * d.2 0)) -
        d.1 * (a.2 0 * (b.2 1 * c.2 2 - b.2 2 * c.2 1) - a.2 1 * (b.2 0 * c.2 2 - b.2 2 * c.2 0) +
          a.2 2 * (b.2 0 * c.2 1 - b.2 1 * c.2 0))) := by
  have h : ∀ (i : Fin 4) (u v w : Space3),
      (fun j => (![a, b, c, d] (i.succAbove j)).2) = ![u, v, w] →
      Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) form
        (Manifold.extDeriv (𝓡 3) form) p (fun j => (![a, b, c, d] (i.succAbove j)).2) =
      2 * weight (p 0 ^ 2 + p 1 ^ 2) ^ 2 * (u 0 * (v 1 * w 2 - v 2 * w 1) -
        u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)) := fun i u v w e =>
    (congrArg (fun f : Fin 3 → Space3 => (show Space3 [⋀^Fin 3]→L[ℝ] ℝ from
      Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) form
        (Manifold.extDeriv (𝓡 3) form) p) f) e).trans (wedge_form p u v w)
  simp only [volume, Fin.sum_univ_four]
  erw [h 0 b.2 c.2 d.2 (by funext j; fin_cases j <;> rfl),
    h 1 a.2 c.2 d.2 (by funext j; fin_cases j <;> rfl),
    h 2 a.2 b.2 d.2 (by funext j; fin_cases j <;> rfl),
    h 3 a.2 b.2 c.2 (by funext j; fin_cases j <;> rfl)]
  simp
  ring

/-- An intersection with the plane is a zero of the equation, of the opposite sign. -/
theorem intersectionSign_plane {g : OnePoint ℂ → ℝ × Space3} {w v : ℂ} {D : ℂ →L[ℝ] ℝ × Space3}
    (hD : HasFDerivAt (fun u : ℂ => g u) D v) :
    intersectionSign form plane.map g (w : OnePoint ℂ) (v : OnePoint ℂ) =
      -orientationSign ((equationDeriv w).comp D) := by
  have hP := (contDiff_planeFun.differentiable (by simp) w).hasFDerivAt
  have hu : ∀ h : ℂ, pairDeriv plane.map (w : OnePoint ℂ) h = fderiv ℝ planeFun w h := fun h =>
    Prod.ext
      (congrArg (fun L : ℂ →L[ℝ] ℝ => L h)
        (StandardTube.hasMFDerivAt_of_coe (g := fun z => (plane.map z).1)
          hP.fst.hasMFDerivAt).mfderiv)
      (congrArg (fun L : ℂ →L[ℝ] Space3 => L h)
        (StandardTube.hasMFDerivAt_of_coe (g := fun z => (plane.map z).2)
          hP.snd.hasMFDerivAt).mfderiv)
  have hv : ∀ h : ℂ, pairDeriv g (v : OnePoint ℂ) h = D h := fun h =>
    Prod.ext
      (congrArg (fun L : ℂ →L[ℝ] ℝ => L h)
        (StandardTube.hasMFDerivAt_of_coe (g := fun z => (g z).1) hD.fst.hasMFDerivAt).mfderiv)
      (congrArg (fun L : ℂ →L[ℝ] Space3 => L h)
        (StandardTube.hasMFDerivAt_of_coe (g := fun z => (g z).2) hD.snd.hasMFDerivAt).mfderiv)
  show ((SignType.sign (volume form (discMap w) ![_, _, _, _]) : SignType) : ℤ) = _
  rw [hu, hu, hv, hv, volume_form, (fderiv_planeFun w).1, (fderiv_planeFun w).2]
  have hσ := shrink_sq w
  rw [Complex.normSq_apply] at hσ
  have key : ∀ a b : ℝ × Space3,
      2 * weight (discMap w 0 ^ 2 + discMap w 1 ^ 2) ^ 2 *
        ((2 * w.re * shrink w ^ 2) * (-(w.re * w.im * shrink w ^ 3) * (a.2 1 * b.2 2 - a.2 2 * b.2 1)
          - (shrink w - w.im ^ 2 * shrink w ^ 3) * (a.2 0 * b.2 2 - a.2 2 * b.2 0)) -
        (2 * w.im * shrink w ^ 2) * ((shrink w - w.re ^ 2 * shrink w ^ 3) *
          (a.2 1 * b.2 2 - a.2 2 * b.2 1) -
          -(w.re * w.im * shrink w ^ 3) * (a.2 0 * b.2 2 - a.2 2 * b.2 0)) +
        a.1 * ((shrink w - w.re ^ 2 * shrink w ^ 3) * ((shrink w - w.im ^ 2 * shrink w ^ 3) * b.2 2) -
          -(w.re * w.im * shrink w ^ 3) * (-(w.re * w.im * shrink w ^ 3) * b.2 2)) -
        b.1 * ((shrink w - w.re ^ 2 * shrink w ^ 3) * ((shrink w - w.im ^ 2 * shrink w ^ 3) * a.2 2) -
          -(w.re * w.im * shrink w ^ 3) * (-(w.re * w.im * shrink w ^ 3) * a.2 2))) =
      (2 * weight (discMap w 0 ^ 2 + discMap w 1 ^ 2) ^ 2 * shrink w ^ 2) *
        -((equationDeriv w a).re * (equationDeriv w b).im -
          (equationDeriv w a).im * (equationDeriv w b).re) := fun a b => by
    rw [equationDeriv_apply, equationDeriv_apply]
    simp only [discMap, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-2 * weight ((shrink w * w.re) ^ 2 + (shrink w * w.im) ^ 2) ^ 2 *
      shrink w ^ 2 * (a.1 * b.2 2 - b.1 * a.2 2)) * hσ
  have hW : 0 < 2 * weight (discMap w 0 ^ 2 + discMap w 1 ^ 2) ^ 2 * shrink w ^ 2 :=
    mul_pos (mul_pos two_pos (pow_pos (weight_pos _) 2)) (pow_pos (shrink_pos w) 2)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, sub_zero,
    add_zero]
  rw [key, sign_mul, sign_pos hW, one_mul, Left.sign_neg, SignType.coe_neg]
  rfl

theorem isFramedSurface_pushField : IsFramedSurface form pushField plane :=
  isFramedSurface_plane contDiff_pushField form_pushField fun p _ _ h => by
    simpa [pushField] using congrArg (fun v : Space3 => v 0) h

/-- The equation at the height of a point of the disc and a moved point. -/
def pushedEquation (P : ℝ → Space3 → Space3) (r : ℝ × Space3) : ℂ :=
  ⟨P r.1 r.2 0 ^ 2 + P r.1 r.2 1 ^ 2 - r.2 0 ^ 2 - r.2 1 ^ 2, P r.1 r.2 2⟩

theorem equation_pushed (P : ℝ → Space3 → Space3) (t : ℝ) (w : ℂ) :
    equation (height w, P t (discMap w)) = pushedEquation P (t, discMap w) := by
  refine Complex.ext ?_ rfl
  have := sq_discMap w
  simp only [equation, pushedEquation]
  linarith

/-- Moved a little along `(1, 0, y)`, a large circle of the plane winds once round the plane. -/
theorem eventually_hasLogOn_equation {P : ℝ → Space3 → Space3}
    (hP : ContDiff ℝ ∞ fun r : ℝ × Space3 => P r.1 r.2) (hP0 : ∀ p, P 0 p = p)
    (hP' : ∀ p, HasDerivAt (fun t => P t p) (pushField p) 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ R : ℝ, 1 ≤ R →
      HasLogOn (fun w : ℂ => equation (height w, P ε (discMap w)) * w ^ (-(1 : ℤ)))
        (Metric.sphere 0 R) := by
  have hE : ContDiff ℝ ∞ (pushedEquation P) := by
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun r : ℝ × Space3 => P r.1 r.2 i := fun i =>
      (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff.comp hP
    have hq : ∀ i : Fin 3, ContDiff ℝ ∞ fun r : ℝ × Space3 => r.2 i := fun i =>
      (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
    have e : pushedEquation P = Complex.equivRealProdCLM.symm ∘ fun r =>
        (P r.1 r.2 0 ^ 2 + P r.1 r.2 1 ^ 2 - r.2 0 ^ 2 - r.2 1 ^ 2, P r.1 r.2 2) := by
      funext r
      apply Complex.ext <;> simp [pushedEquation, pow_two, -Complex.ofReal_pow]
    rw [e]
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((((((hc 0).pow 2).add ((hc 1).pow 2)).sub ((hq 0).pow 2)).sub ((hq 1).pow 2)).prodMk (hc 2))
  let slope : ℝ × Space3 → ℂ := fun r => fderiv ℝ (pushedEquation P) r (1, 0)
  have hslope : Continuous slope := (hE.continuous_fderiv (by simp)).clm_apply continuous_const
  have hderiv : ∀ t p, HasDerivAt (fun t => pushedEquation P (t, p)) (slope (t, p)) t := fun t p =>
    (hE.differentiable (by simp) (t, p)).hasFDerivAt.comp_hasDerivAt (f := fun t => (t, p)) t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))
  let twice : Space3 → ℂ := fun p => ⟨2 * p 0, p 1⟩
  have hzero : ∀ p, slope (0, p) = twice p := fun p => by
    have hd : ∀ i : Fin 3, HasDerivAt (fun t => P t p i) (pushField p i) 0 := fun i =>
      (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 (hP' p)
    have h := ((((((hd 0).pow 2).add ((hd 1).pow 2)).sub_const (p 0 ^ 2)).sub_const
      (p 1 ^ 2)).ofReal_comp).add ((hd 2).ofReal_comp.mul_const Complex.I)
    refine ((hderiv 0 p).unique (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))).trans
      ?_
    · apply Complex.ext <;> simp [pushedEquation, pow_two, -Complex.ofReal_pow]
    · apply Complex.ext <;> simp [twice, pushField, hP0]
  let B : Set Space3 := Metric.closedBall 0 1 ∩ {p | 1 / 4 ≤ p 0 ^ 2 + p 1 ^ 2 ∧ p 2 = 0}
  have htwice : Continuous twice := by
    have : Continuous fun p : Space3 => Complex.equivRealProdCLM.symm (2 * p 0, p 1) := by fun_prop
    refine this.congr fun p => ?_
    apply Complex.ext <;> simp [twice]
  have hB : IsCompact B := (isCompact_closedBall 0 1).inter_right
    ((isClosed_le (f := fun _ : Space3 => (1 / 4 : ℝ)) (g := fun p : Space3 => p 0 ^ 2 + p 1 ^ 2)
      continuous_const (by fun_prop)).inter
        (isClosed_eq (f := fun p : Space3 => p 2) (g := fun _ => 0) (by fun_prop) continuous_const))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ B, ‖slope (t, p) - twice p‖ < 1 / 4 := by
    refine hB.eventually_forall_of_forall_eventually fun p _ => ?_
    exact ((hslope.sub (htwice.comp continuous_snd)).norm.continuousAt).eventually_lt
      continuousAt_const (by simp [hzero])
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε, hεδ⟩ R hR
  have hclose : ∀ p ∈ B, ‖pushedEquation P (ε, p) - ε • twice p‖ ≤ 1 / 4 * ε := by
    intro p hp
    have hf : ∀ t ∈ Icc (0 : ℝ) ε, HasDerivWithinAt
        (fun t => pushedEquation P (t, p) - t • twice p) (slope (t, p) - twice p) (Icc 0 ε) t :=
      fun t _ => (((hderiv t p).sub ((hasDerivAt_id t).smul_const (twice p))).congr_deriv
        (by rw [one_smul])).hasDerivWithinAt
    have hb : ∀ t ∈ Icc (0 : ℝ) ε, ‖slope (t, p) - twice p‖ ≤ 1 / 4 := fun t ht =>
      (hδ' (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hεδ) p hp).le
    have h := (convex_Icc (0 : ℝ) ε).norm_image_sub_le_of_norm_hasDerivWithin_le hf hb
      (left_mem_Icc.2 hε.le) (right_mem_Icc.2 hε.le)
    have h0 : pushedEquation P (0, p) = 0 := by
      apply Complex.ext <;> simp [pushedEquation, hP0, hp.2.2]
    simpa [h0, Real.norm_eq_abs, abs_of_nonneg hε.le] using h
  let T : ℂ →L[ℝ] ℂ :=
    Complex.reCLM.smulRight (2 : ℂ) + Complex.imCLM.smulRight Complex.I
  have hT : planeDet T = 2 := by simp [planeDet, T]
  have htw : ∀ w : ℂ, twice (discMap w) = (shrink w : ℂ) * T w := fun w => by
    apply Complex.ext <;> simp [twice, T, discMap]
    ring
  have hmem : ∀ w ∈ Metric.sphere (0 : ℂ) R, discMap w ∈ B := fun w hw => by
    have hn : 1 ≤ Complex.normSq w := by
      rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hw]
      exact one_le_pow₀ hR
    have h1 := sq_discMap w
    have hz : discMap w 2 = 0 := by simp [discMap]
    rw [exp_neg_height] at h1
    have h2 := shrink_sq w
    have h3 : shrink w ^ 2 ≤ 1 / 2 := by nlinarith [sq_nonneg (shrink w)]
    refine ⟨?_, show 1 / 4 ≤ _ by linarith, hz⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three,
      Real.sqrt_le_one]
    simp only [Real.norm_eq_abs, sq_abs, hz]
    nlinarith [sq_nonneg (shrink w)]
  have hlower : ∀ p ∈ B, 1 / 2 ≤ ‖twice p‖ := fun p hp => by
    have := hp.2.1
    rw [Complex.norm_def, Real.le_sqrt (by norm_num) (Complex.normSq_nonneg _),
      Complex.normSq_apply]
    simp only [twice]
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have hne : ∀ w ∈ Metric.sphere (0 : ℂ) R, ε • twice (discMap w) ≠ 0 := fun w hw =>
    smul_ne_zero hε.ne' fun h => by
      have := hlower _ (hmem w hw)
      rw [h, norm_zero] at this
      norm_num at this
  have hu : HasLogOn (fun w : ℂ => 1 + (pushedEquation P (ε, discMap w) - ε • twice (discMap w)) /
      (ε • twice (discMap w))) (Metric.sphere 0 R) := by
    refine hasLogOn_one_add (((hE.continuous.comp (continuous_const.prodMk
      contDiff_planeFun.snd.continuous)).sub ((htwice.comp contDiff_planeFun.snd.continuous
        ).const_smul ε)).continuousOn.div ((htwice.comp contDiff_planeFun.snd.continuous
        ).const_smul ε).continuousOn hne) fun w hw => ?_
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hne w hw)), norm_smul, Real.norm_of_nonneg hε.le]
    calc ‖pushedEquation P (ε, discMap w) - ε • twice (discMap w)‖ ≤ 1 / 4 * ε :=
          hclose _ (hmem w hw)
      _ < ε * ‖twice (discMap w)‖ := by nlinarith [hlower _ (hmem w hw)]
  have hscal : HasLogOn (fun w : ℂ => ((ε * shrink w : ℝ) : ℂ)) (Metric.sphere 0 R) :=
    ⟨fun w => (Real.log (ε * shrink w) : ℂ), (Complex.continuous_ofReal.comp
      (Continuous.log (continuous_const.mul contDiff_shrink.continuous)
        fun w => (mul_pos hε (shrink_pos w)).ne')).continuousOn, fun w _ => by
      rw [← Complex.ofReal_exp, Real.exp_log (mul_pos hε (shrink_pos w))]⟩
  have hlin := hasLogOn_differential_sphere (L := T) (by rw [hT]; norm_num) (z := 0) (R := R)
    (by simpa using zero_lt_one.trans_le hR)
  refine ((hscal.mul hlin).mul hu).congr fun w hw => ?_
  rw [equation_pushed, orientationSign, hT, sign_pos two_pos]
  simp only [SignType.coe_one, sub_zero]
  have h0 := hne w hw
  rw [one_add_div h0, add_sub_cancel]
  rw [htw, Complex.real_smul] at h0 ⊢
  simp only [mul_ne_zero_iff] at h0
  obtain ⟨h1, h2, h3⟩ := h0
  push_cast
  field_simp

/-- A motion in the sense of the relative intersection number, as a smooth function. -/
theorem contDiff_of_motion {P : ℝ → Space3 → Space3}
    (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun r : ℝ × Space3 => P r.1 r.2)) :
    ContDiff ℝ ∞ fun r : ℝ × Space3 => P r.1 r.2 := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hP
  exact hP.contDiff

/-- **Only one self-intersection number**: it is `-1`. -/
theorem eq_of_hasRelativeIntersection {q : ℤ}
    (h : HasRelativeIntersection form pushField plane plane q) : q = -1 := by
  classical
  obtain ⟨-, -, P, hP, hP0, hP', hev⟩ := h
  have hd : ∀ p, HasDerivAt (fun t => P t p) (pushField p) 0 := fun p => by
    have h1 : HasFDerivAt (fun t => P t p)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (pushField p)) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hP' p)
    exact h1.hasDerivAt.congr_deriv
      (show (1 : ℝ) • pushField p = pushField p from one_smul ℝ _)
  obtain ⟨ε, ⟨g, S, ⟨hg, K, H, hK, hKi, -, hH, hout⟩, hS, hsign, hsum⟩, hlog⟩ :=
    (hev.and (eventually_hasLogOn_equation (contDiff_of_motion hP) hP0 hd)).exists
  let G : ℂ → ℝ × Space3 := fun v => g (v : OnePoint ℂ)
  have hGm : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ G :=
    contMDiffOn_univ.1 (hg.comp contMDiff_coe.contMDiffOn fun v _ => coe_mem_interior v)
  have hG : ContDiff ℝ ∞ G := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hGm
    exact hGm.contDiff
  obtain ⟨R, hR1, hR⟩ := exists_radius hK hKi
  let snd : OnePoint ℂ × OnePoint ℂ → OnePoint ℂ := fun r => r.2
  let T : Finset (OnePoint ℂ) := Finset.image snd S
  have hSi : ∀ r ∈ S, (r.1 ∈ plane.interior ∧ r.2 ∈ plane.interior) ∧ plane.map r.1 = g r.2 :=
    fun r hr => by
      rw [← Finset.mem_coe, hS] at hr
      exact hr
  have hTi : (T : Set (OnePoint ℂ)) ⊆ plane.interior := fun z hz => by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hz
    exact (hSi r hr).1.2
  obtain ⟨R', -, hR'⟩ := exists_radius T.finite_toSet.isCompact hTi
  set ρ := max R R' with hρ
  have hρ1 : 1 ≤ ρ := hR1.trans (le_max_left _ _)
  let pre : ℂ → ℂ := fun v =>
    (Real.exp ((G v).1 / 2) : ℂ) * (((G v).2 0 : ℂ) + ((G v).2 1 : ℂ) * Complex.I)
  let F : ℂ → ℂ := fun v => equation (G v)
  have hcoord : ∀ v : ℂ, v ∈ coordinates T ↔ F v = 0 := fun v => by
    rw [coordinates, Finset.mem_preimage, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, y⟩, hr, hv⟩
      obtain rfl : y = (v : OnePoint ℂ) := hv
      obtain ⟨w, rfl⟩ := mem_interior_iff.1 (hSi _ hr).1.1
      exact ((planeFun_eq_iff w (G v)).1 (hSi _ hr).2).1
    · intro hv
      refine ⟨((pre v : OnePoint ℂ), (v : OnePoint ℂ)), ?_, rfl⟩
      rw [← Finset.mem_coe, hS]
      exact ⟨⟨coe_mem_interior _, coe_mem_interior _⟩, (planeFun_eq_iff _ _).2 ⟨hv, rfl⟩⟩
  let L : ℂ → ℂ →L[ℝ] ℂ := fun v => (equationDeriv (pre v)).comp (fderiv ℝ G v)
  have hpair : ∀ r ∈ S, ∃ v ∈ coordinates T, r = ((pre v : OnePoint ℂ), (v : OnePoint ℂ)) ∧
      planeFun (pre v) = G v ∧
      intersectionSign form plane.map g r.1 r.2 = -orientationSign (L v) := by
    rintro ⟨x, y⟩ hr
    obtain ⟨v, rfl⟩ := mem_interior_iff.1 (hSi _ hr).1.2
    obtain ⟨w, rfl⟩ := mem_interior_iff.1 (hSi _ hr).1.1
    have hv : v ∈ coordinates T :=
      Finset.mem_preimage.2 (Finset.mem_image.2 ⟨_, hr, rfl⟩)
    have hw : planeFun w = G v := (hSi _ hr).2
    have e : w = pre v := ((planeFun_eq_iff w (G v)).1 hw).2
    refine ⟨v, hv, by rw [e], e ▸ hw, ?_⟩
    rw [e]
    exact intersectionSign_plane (hG.differentiable (by simp) v).hasFDerivAt
  have hzero : ∀ v ∈ coordinates T, F v = 0 ∧ HasFDerivAt F (L v) v ∧ planeDet (L v) ≠ 0 := by
    intro v hv
    obtain ⟨r, hr, hrv⟩ := Finset.mem_image.1 (Finset.mem_preimage.1 hv)
    obtain ⟨v', -, hr', hmeet, hs⟩ := hpair r hr
    obtain rfl : v' = v := OnePoint.coe_injective ((congrArg snd hr').symm.trans hrv)
    refine ⟨(hcoord v').1 hv, ?_, fun h0 => hsign r hr (hs.trans ?_)⟩
    · have he := hasFDerivAt_equation (pre v')
      rw [hmeet] at he
      exact he.comp v' (hG.differentiable (by simp) v').hasFDerivAt
    · simp [orientationSign, h0]
  have hFc : Continuous F := by
    refine Continuous.comp (g := equation) ?_ hG.continuous
    have : Continuous fun q : ℝ × Space3 => Complex.equivRealProdCLM.symm
        (q.2 0 ^ 2 + q.2 1 ^ 2 - 1 + Real.exp (-q.1), q.2 2) := by fun_prop
    refine this.congr fun q => ?_
    apply Complex.ext <;> simp [equation, pow_two, -Complex.ofReal_exp]
  have key := hasLogOn_mul_zpow_neg_sum (zero_lt_one.trans_le hρ1) (f := F) hFc.continuousOn
    (coordinates T) (fun v hv => (hR' v (Finset.mem_preimage.1 hv)).trans_le (le_max_right _ _))
    (fun v _ hv => (hcoord v).2 hv) L hzero
  have hF : HasLogOn (fun v : ℂ => F v * v ^ (-(1 : ℤ))) (Metric.sphere 0 ρ) :=
    (hlog ρ hρ1).congr fun v hv => by
      have hvK : (v : OnePoint ℂ) ∉ K := fun hvK => by
        have := hR v hvK
        rw [mem_sphere_zero_iff_norm.1 hv] at this
        exact (le_max_left R R').not_gt this
      have h1 := hout 1 (right_mem_Icc.2 zero_le_one) (v : OnePoint ℂ) ⟨coe_mem_interior v, hvK⟩
      rw [(hH (v : OnePoint ℂ) (coe_mem_interior v)).2] at h1
      show equation (g (v : OnePoint ℂ)) * _ = _
      rw [h1]
      rfl
  have hcount : q = -∑ v ∈ coordinates T, orientationSign (L v) := by
    rw [← hsum, ← Finset.sum_neg_distrib]
    symm
    refine Finset.sum_bij (fun v _ => ((pre v : OnePoint ℂ), (v : OnePoint ℂ))) (fun v hv => ?_)
      (fun a _ b _ hab => OnePoint.coe_injective (congrArg snd hab)) (fun r hr => ?_)
      fun v hv => ?_
    · rw [← Finset.mem_coe, hS]
      exact ⟨⟨coe_mem_interior _, coe_mem_interior _⟩,
        (planeFun_eq_iff _ _).2 ⟨(hcoord v).1 hv, rfl⟩⟩
    · obtain ⟨v, hv, hr', -, -⟩ := hpair r hr
      exact ⟨v, hv, hr'.symm⟩
    · exact (intersectionSign_plane (hG.differentiable (by simp) v).hasFDerivAt).symm
  rw [hcount, winding_unique (zero_lt_one.trans_le hρ1) key hF]

/-- Translation along `(1, 0, y)`. -/
def push (t : ℝ) (p : Space3) : Space3 := p + t • pushField p

theorem push_spec :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun r : ℝ × Space3 => push r.1 r.2) ∧
    (∀ x, push 0 x = x) ∧
    ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => push t x) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (show Space3 from pushField x)) := by
  refine ⟨?_, fun x => by simp [push], fun x => HasFDerivAt.hasMFDerivAt ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_snd.add (contDiff_fst.smul (contDiff_pushField.comp contDiff_snd))).contMDiff
  · exact ((hasFDerivAt_id (0 : ℝ)).smul_const (pushField x)).const_add x

/-- Pushed along `(1, 0, y)` the plane meets itself once, negatively. -/
theorem hasRelativeIntersection_pushField :
    HasRelativeIntersection form pushField plane plane (-1) := by
  classical
  refine ⟨isFramedSurface_pushField, isFramedSurface_pushField, push, push_spec.1, push_spec.2.1,
    push_spec.2.2, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε ⟨hε, hε1⟩
  let G : ℂ → ℝ × Space3 := fun v => (height v, push ε (discMap v))
  have hG : ContDiff ℝ ∞ G := contDiff_planeFun.fst.prodMk
    (contDiff_planeFun.snd.add ((contDiff_pushField.comp contDiff_planeFun.snd).const_smul ε))
  let g : OnePoint ℂ → ℝ × Space3 := fun z => ((plane.map z).1, push ε (plane.map z).2)
  have hgs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g plane.interior :=
    (contMDiff_fst.comp_contMDiffOn contMDiffOn_map).prodMk
      ((push_spec.1.comp (contMDiff_const.prodMk contMDiff_id)).comp_contMDiffOn
        (contMDiff_snd.comp_contMDiffOn contMDiffOn_map))
  have hrad : (0 : ℝ) < 1 - ε ^ 2 / 4 := by nlinarith
  let p₀ : ℝ × Space3 := (-Real.log (1 - ε ^ 2 / 4), !₂[-ε / 2, 0, 0])
  let v₀ : ℂ := (Real.exp (p₀.1 / 2) : ℂ) * ((p₀.2 0 : ℂ) + (p₀.2 1 : ℂ) * Complex.I)
  have hv₀ : planeFun v₀ = p₀ := by
    refine (planeFun_eq_iff v₀ p₀).2 ⟨Complex.ext ?_ ?_, rfl⟩
    · simp [equation, p₀, Real.exp_log hrad]
      ring
    · simp [equation, p₀]
  have heq : ∀ v, equation (G v) = ⟨ε * (2 * discMap v 0) + ε ^ 2, ε * discMap v 1⟩ := fun v => by
    have := sq_discMap v
    apply Complex.ext
    · simp only [equation, G, push, pushField, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    · simp [equation, G, push, pushField, discMap]
  let w₀ : ℂ :=
    (Real.exp ((G v₀).1 / 2) : ℂ) * (((G v₀).2 0 : ℂ) + ((G v₀).2 1 : ℂ) * Complex.I)
  have hd₀ : discMap v₀ = !₂[-ε / 2, 0, 0] := congrArg Prod.snd hv₀
  have hzero : ∀ v, equation (G v) = 0 ↔ v = v₀ := fun v => by
    refine ⟨fun h => planeFun_injective (hv₀ ▸ ?_), fun h => ?_⟩
    · rw [heq] at h
      have h0 : ε * (2 * discMap v 0 + ε) = 0 := by
        have := congrArg Complex.re h
        simp at this
        linarith [this]
      have h1 : discMap v 1 = 0 := by
        simpa [hε.ne'] using congrArg Complex.im h
      have hx : discMap v 0 = -ε / 2 := by
        have := (mul_eq_zero.1 h0).resolve_left hε.ne'
        linarith
      have hh : height v = p₀.1 := by
        have := sq_discMap v
        rw [hx, h1] at this
        have h4 : Real.exp (-height v) = 1 - ε ^ 2 / 4 := by linarith
        show _ = -Real.log (1 - ε ^ 2 / 4)
        rw [← h4, Real.log_exp, neg_neg]
      refine Prod.ext hh ?_
      show discMap v = _
      ext i
      fin_cases i
      · exact hx
      · exact h1
      · simp [discMap, p₀]
    · rw [h, heq, hd₀]
      refine Complex.ext ?_ (by simp)
      simp [pow_two]
      ring
  have hw₀ : planeFun w₀ = G v₀ := (planeFun_eq_iff w₀ (G v₀)).2 ⟨(hzero v₀).2 rfl, rfl⟩
  have hdet : orientationSign ((equationDeriv w₀).comp (fderiv ℝ G v₀)) = 1 := by
    have he := hasFDerivAt_equation w₀
    rw [hw₀] at he
    have h1 : HasFDerivAt (fun v => equation (G v))
        ((equationDeriv w₀).comp (fderiv ℝ G v₀)) v₀ :=
      he.comp v₀ (hG.differentiable (by simp) v₀).hasFDerivAt
    have hdisc := (contDiff_planeFun.differentiable (by simp) v₀).hasFDerivAt.snd
    have hp : ∀ i : Fin 3, HasFDerivAt (fun v => discMap v i)
        ((EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ Space3).comp (fderiv ℝ planeFun v₀))) v₀ := fun i =>
      (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp v₀ hdisc
    have h2 := ((((hp 0).const_mul 2).const_mul ε).add_const (ε ^ 2)).smul_const (1 : ℂ) |>.fun_add
      (((hp 1).const_mul ε).smul_const Complex.I)
    have e := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun v => by
      simp only [heq]
      apply Complex.ext <;> simp [pow_two, -Complex.ofReal_pow]))
    have him : v₀.im = 0 := by simp [v₀, p₀, -Complex.ofReal_exp]
    have hσ := shrink_sq v₀
    rw [Complex.normSq_apply, him] at hσ
    have hpos : 0 < shrink v₀ - v₀.re ^ 2 * shrink v₀ ^ 3 := by
      have : shrink v₀ - v₀.re ^ 2 * shrink v₀ ^ 3 = shrink v₀ ^ 3 := by
        linear_combination (-shrink v₀) * hσ
      rw [this]
      exact pow_pos (shrink_pos _) 3
    rw [orientationSign, e, sign_pos]
    · rfl
    · simp [planeDet, (fderiv_planeFun v₀).1, (fderiv_planeFun v₀).2, him, -Complex.ofReal_pow]
      exact mul_pos (mul_pos hε (mul_pos two_pos hpos)) (mul_pos hε (shrink_pos _))
  refine ⟨g, ({((w₀ : OnePoint ℂ), (v₀ : OnePoint ℂ))} : Finset (OnePoint ℂ × OnePoint ℂ)),
    ⟨hgs, ∅, fun _ z => g z, isCompact_empty, empty_subset _,
      hgs.continuousOn.comp continuousOn_snd fun _ hq => hq.2,
      fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl⟩, ?_, ?_, ?_⟩
  · rw [Finset.coe_singleton]
    ext ⟨x, y⟩
    constructor
    · rintro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ Set.mem_singleton_iff.1 h
      exact ⟨⟨coe_mem_interior _, coe_mem_interior _⟩, hw₀⟩
    · rintro ⟨⟨hx, hy⟩, h⟩
      obtain ⟨w, rfl⟩ := mem_interior_iff.1 hx
      obtain ⟨v, rfl⟩ := mem_interior_iff.1 hy
      obtain ⟨h0, e⟩ := (planeFun_eq_iff w (G v)).1 h
      obtain rfl := (hzero v).1 h0
      exact Set.mem_singleton_iff.2 (by rw [e])
  · intro r hr
    rw [Finset.mem_singleton.1 hr,
      intersectionSign_plane (g := g) (hG.differentiable (by simp) v₀).hasFDerivAt, hdet]
    norm_num
  · refine (Finset.sum_singleton _ _).trans ?_
    rw [intersectionSign_plane (g := g) (hG.differentiable (by simp) v₀).hasFDerivAt, hdet]

/-- Pushed along `(1, 0, y)` the plane has self-intersection number `-1` and no other. -/
theorem hasRelativeIntersection_pushField_iff (q : ℤ) :
    HasRelativeIntersection form pushField plane plane q ↔ q = -1 :=
  ⟨eq_of_hasRelativeIntersection, fun h => h ▸ hasRelativeIntersection_pushField⟩

end EmbeddedContact.DiscPlane

end
