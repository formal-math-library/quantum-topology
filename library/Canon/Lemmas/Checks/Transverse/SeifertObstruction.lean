/-
The self-linking number of a transverse link by the zeros of a section over a Seifert surface.
-/
import Canon.Lemmas.Knot.ContactPushoff
import Canon.Lemmas.Knot.GordonLitherland.EulerSum
import Canon.Lemmas.Knot.GordonLitherland.SectionExistence
import Canon.Lemmas.Knot.SeifertMatrixSurface

/-!
# The self-linking number as an obstruction

Along a transverse link `L` with Seifert surface `F` there is a non-zero field that is tangent to
`F`, lies in the contact planes and points out of `F`.  It extends over `F` as a section of the
contact planes with finitely many non-degenerate zeros, and the number of these zeros, counted with
signs, is the obstruction to extending it without zeros.  The self-linking number, which the library
defines by a push-off, is minus this number: the round circle bounds a flat disc over which the
outward field has one zero, of index `1`, and its self-linking number is `-1`.

The winding of the Seifert normal about the push-off direction is minus the linking number with the
push-off, it is the winding of the outward field in the contact planes, and by Stokes the latter
counts the zeros.

## Main results

* `Checks.TransverseObstruction.isTransverseSelfLinkingNumber_neg_sum`: the count of zeros.
* `Checks.TransverseObstruction.exists_nondegenerate`: such an extension exists.
* `Checks.TransverseObstruction.isTransverseSelfLinkingNumber_iff`: the self-linking number is minus
  the obstruction, for any Seifert surface.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter

noncomputable section

namespace Checks.TransverseObstruction

open Knot

/-- Let `N` be a unit normal of a surface at a boundary point, `T` the velocity of the transverse
boundary and `w` an outward vector of the surface in the contact plane.  The components of the
normal in the frame of the normal plane of `T` given by `∂_x + y ∂_z` are a positive multiple of
`(w 1, -w 0)` as soon as they are a multiple of it. -/
theorem normal_components {p N T w : EuclideanSpace ℝ (Fin 3)} (hT : 0 < standardContactForm p T)
    (hN : ‖N‖ = 1) (hNT : ⟪N, T⟫_ℝ = 0) (hw : standardContactForm p w = 0) (hNw : ⟪N, w⟫_ℝ = 0)
    (hout : ⟪N, cross T w⟫_ℝ < 0) {r : ℝ} (hr : 0 < r) :
    0 < ⟪N, contactSection p⟫_ℝ ^ 2 + (r * ⟪N, cross T (contactSection p)⟫_ℝ) ^ 2 ∧
      0 < w 1 ^ 2 + (-w 0) ^ 2 ∧
      (⟪N, contactSection p⟫_ℝ * -w 0 = r * ⟪N, cross T (contactSection p)⟫_ℝ * w 1 →
        0 < ⟪N, contactSection p⟫_ℝ * w 1 +
          r * ⟪N, cross T (contactSection p)⟫_ℝ * -w 0) := by
  have h1 : N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2 = 1 := by
    have := real_inner_self_eq_norm_sq N
    rw [inner_eq_three, hN] at this
    linarith
  rw [inner_eq_three] at hNT hNw
  rw [standardContactForm_apply] at hT hw
  have hA : ⟪N, contactSection p⟫_ℝ = N 0 + N 2 * p 1 := by
    rw [inner_eq_three]; simp [contactSection]
  have hB : ⟪N, cross T (contactSection p)⟫_ℝ =
      N 0 * (T 1 * p 1) + N 1 * (T 2 - T 0 * p 1) - N 2 * T 1 := by
    rw [inner_eq_three]; simp [contactSection, cross]; ring
  set A := ⟪N, contactSection p⟫_ℝ
  set B := ⟪N, cross T (contactSection p)⟫_ℝ
  set C := N 1 - N 2 * p 0 with hC
  set G := -(N 0 * (T 1 * p 0 + T 2)) + N 1 * (T 0 * p 0) + N 2 * T 0 with hG
  have hO : C * B - A * G = T 2 + p 0 * T 1 - p 1 * T 0 := by
    rw [hA, hB, hC, hG]
    linear_combination (T 2 + p 0 * T 1 - p 1 * T 0) * h1 - (N 2 + p 0 * N 1 - p 1 * N 0) * hNT
  have hR : w 0 * A + w 1 * C = 0 := by
    rw [hA, hC]
    linear_combination hNw - N 2 * hw
  have hR2 : w 0 * B + w 1 * G < 0 := by
    have : ⟪N, cross T w⟫_ℝ = w 0 * B + w 1 * G := by
      rw [inner_eq_three, hB, hG]
      simp [cross]
      have h2 : w 2 = p 1 * w 0 - p 0 * w 1 := by linarith
      rw [h2]
      ring
    rwa [← this]
  clear_value A B C G
  refine ⟨?_, ?_, fun h => ?_⟩
  · rcases eq_or_ne A 0 with ha | ha
    · have hb : B ≠ 0 := fun hb => by
        rw [ha, hb] at hO
        linarith
      have := mul_ne_zero hr.ne' hb
      positivity
    · positivity
  · rcases eq_or_ne (w 1) 0 with ha | ha
    · have hb : w 0 ≠ 0 := fun hb => by
        rw [ha, hb] at hR2
        linarith
      have := neg_ne_zero.2 hb
      positivity
    · positivity
  · rcases eq_or_ne (w 1) 0 with h1' | h1'
    · rw [h1'] at h hR2 ⊢
      nlinarith [mul_pos hr (neg_pos.2 hR2)]
    · have hCB : C = r * B := mul_left_cancel₀ h1' (by linear_combination hR + h)
      rw [hCB] at hO
      have hpos : 0 < r * B * B - A * G := by rw [hO]; exact hT
      have hkey : (A * w 1 + r * B * -w 0) * -(w 0 * B + w 1 * G) =
          (w 0 ^ 2 + w 1 ^ 2) * (r * B * B - A * G) := by
        linear_combination (w 1 * B - w 0 * G) * h
      have hw2 : 0 < w 0 ^ 2 + w 1 ^ 2 := by positivity
      exact (mul_pos_iff_of_pos_right (neg_pos.2 hR2)).1 (hkey ▸ mul_pos hw2 hpos)

/-- The exterior derivative of the contact form at `p`, which orients the contact planes. -/
def contactArea (p u v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ standardContactForm p u v - fderiv ℝ standardContactForm p v u

/-- In coordinates the exterior derivative of the contact form is twice `dx ∧ dy`. -/
theorem contactArea_eq (p u v : EuclideanSpace ℝ (Fin 3)) :
    contactArea p u v = 2 * (u 0 * v 1 - u 1 * v 0) := by
  have h : HasFDerivAt standardContactForm
      ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) -
        (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p := by
    have h0 := ((EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)).smul_const
        (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    have h1 := ((EuclideanSpace.proj (1 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := p)).smul_const
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    exact (h0.const_add _).sub h1
  rw [contactArea, h.fderiv]
  simp
  ring

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The field `w` is a section of the contact planes over the surface `F` with boundary `L` that
along `L` is non-zero, tangent to `F` and points out of `F`. -/
def IsOutwardSection (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3)))
    (w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContDiff ℝ ∞ w ∧ (∀ p ∈ F, standardContactForm p (w p) = 0) ∧
    ∀ i t, w (L i t) ≠ 0 ∧ -w (L i t) ∈ posTangentConeAt F (L i t)

/-- The sign `k` is the index of the zero `z` of the section `w` of the contact planes over the
surface `F` with positive normal `ν`: the derivative of `w` carries positive frames of the surface
to frames of the contact plane of the sign `k`. -/
def HasIndex (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (z : EuclideanSpace ℝ (Fin 3))
    (k : ℤ) : Prop :=
  (k = 1 ∨ k = -1) ∧ ∀ a ∈ tangentConeAt ℝ F z, ∀ b ∈ tangentConeAt ℝ F z,
    0 < ⟪ν z, cross a b⟫_ℝ → 0 < k * contactArea z (fderiv ℝ w z a) (fderiv ℝ w z b)

/-- The derivative of a coordinate of a field. -/
theorem fderiv_coord (hw : ContDiff ℝ ∞ w) (z a : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fderiv ℝ (fun x => w x i) z a = fderiv ℝ w z a i := by
  have h := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp z
    (hw.differentiable (by simp) z).hasFDerivAt
  exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => A a) h.fderiv

/-- At a zero the index density of the pair formed by the normal field `w 0 • ν` and by `w 1` has
the sign of the zero. -/
theorem HasIndex.jac_pos {z : EuclideanSpace ℝ (Fin 3)} {k : ℤ} (h : HasIndex F ν w z k)
    (hw : ContDiff ℝ ∞ w) (hν : ContDiff ℝ ∞ ν) (hz : z ∈ F) (hwz : w z = 0) (hunit : ‖ν z‖ = 1)
    (hperp : ∀ v ∈ tangentConeAt ℝ F z, ⟪ν z, v⟫_ℝ = 0) (c : EdgeParam F L.carrier)
    (hc : z ∈ c.chart.source) :
    0 < k * c.jac (fun x => w x 0 • ν x) (fun x => w x 1) (c.coord z) := by
  obtain ⟨hqd, hq0, hqp⟩ := c.coord_mem_dom hc hz
  set q := c.coord z
  have htan : ∀ ξ, fderiv ℝ c.param q ξ ∈ tangentConeAt ℝ F z := fun ξ =>
    hqp ▸ (c.mem_tangentConeAt_iff hqd hq0).2 (mem_range_self ξ)
  set a := fderiv ℝ c.param q (1, 0) with ha
  set b := fderiv ℝ c.param q (0, 1) with hb
  have hUd : ∀ v, fderiv ℝ (fun x => w x 0 • ν x) z v = fderiv ℝ w z v 0 • ν z := fun v => by
    have h0 : DifferentiableAt ℝ (fun x => w x 0) z :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp z
        (hw.differentiable (by simp) z)
    rw [fderiv_fun_smul h0 (hν.differentiable (by simp) z)]
    simp [hwz, fderiv_coord hw]
  have hσ := c.eq_smul_normal hqd (a := ν z) fun ξ => hperp _ (htan ξ)
  set σ := ⟪ν z, c.normal q⟫_ℝ with hσdef
  have hσ1 : |σ| = 1 := by
    have := congrArg norm hσ
    rwa [norm_smul, c.norm_normal hqd, mul_one, hunit, eq_comm] at this
  have hraw : 0 < ‖c.rawNormal q‖ := norm_pos_iff.2 (c.rawNormal_ne_zero hqd)
  have hcross : ⟪ν z, cross a b⟫_ℝ = σ * ‖c.rawNormal q‖ := by
    have h1 : cross a b = ‖c.rawNormal q‖ • c.normal q := by
      rw [EdgeParam.normal, smul_inv_smul₀ hraw.ne']
      rfl
    rw [h1, inner_smul_right, mul_comm]
  have hjac : c.jac (fun x => w x 0 • ν x) (fun x => w x 1) q =
      σ * (contactArea z (fderiv ℝ w z a) (fderiv ℝ w z b) / 2) := by
    rw [EdgeParam.jac, hqp, ← ha, ← hb, hUd, hUd, fderiv_coord hw, fderiv_coord hw,
      inner_smul_left, inner_smul_left, contactArea_eq, ← hσdef]
    simp
    ring
  rw [hjac]
  rcases (abs_eq zero_le_one).1 hσ1 with h1 | h1
  · have := h.2 a (htan _) b (htan _) (by rw [hcross, h1, one_mul]; exact hraw)
    rw [h1]
    linarith
  · have := h.2 b (htan _) a (htan _) (by
      have h2 : cross b a = -cross a b := by
        ext i
        fin_cases i <;> simp [cross] <;> ring
      rw [h2, inner_neg_right, hcross, h1]
      linarith)
    rw [contactArea_eq] at this ⊢
    rw [h1]
    linarith

/-- The winding of the Seifert normal about the section `∂_x + y ∂_z` along a component is the
winding of an outward section of the contact planes. -/
theorem integral_angVel_eq (hL : L.IsTransverse)
    (hF : IsSphereSeifertMatrix.IsOrientedSurface L F ν) (hw : IsOutwardSection L F w) (j : Fin n) :
    ∫ t in (0 : ℝ)..2 * Real.pi, Link.AngularForm.angVel
        (fun t => ⟪ν (L j t), normalPart (deriv (L j) t) (contactSection (L j t))⟫_ℝ)
        (fun t => ⟪ν (L j t), normalQuarter (deriv (L j) t)
          (normalPart (deriv (L j) t) (contactSection (L j t)))⟫_ℝ) t =
      ∫ t in (0 : ℝ)..2 * Real.pi, Link.AngularForm.angVel
        (fun t => w (L j t) 0) (fun t => w (L j t) 1) t := by
  have hunit := hF.unit_normal_link j
  obtain ⟨⟨-, hint, hedge, -⟩, hν, hone, hor⟩ := hF
  have hLF : ∀ t, L j t ∈ F := fun t =>
    (hedge _ (mem_iUnion.2 ⟨j, t, rfl⟩)).mem (mem_iUnion.2 ⟨j, t, rfl⟩)
  have hA : (fun t => ⟪ν (L j t), normalPart (deriv (L j) t) (contactSection (L j t))⟫_ℝ) =
      fun t => ⟪ν (L j t), contactSection (L j t)⟫_ℝ := funext fun t => by
    rw [normalPart, inner_sub_right, inner_smul_right, (hunit t).2, mul_zero, sub_zero]
  have hB : (fun t => ⟪ν (L j t), normalQuarter (deriv (L j) t)
      (normalPart (deriv (L j) t) (contactSection (L j t)))⟫_ℝ) =
      fun t => ‖deriv (L j) t‖⁻¹ * ⟪ν (L j t), cross (deriv (L j) t) (contactSection (L j t))⟫_ℝ :=
    funext fun t => by
      rw [normalQuarter, inner_smul_right]
      congr 2
      ext i
      fin_cases i <;> simp [normalPart, cross] <;> ring
  rw [hA, hB]
  have hin : ∀ t, ⟪ν (L j t), w (L j t)⟫_ℝ = 0 ∧
      ⟪ν (L j t), cross (deriv (L j) t) (w (L j t))⟫_ℝ < 0 := fun t => by
    obtain ⟨h0, hpos⟩ := hw.2.2 j t
    have h1 := inner_normal_eq_zero_of_orientedSurface hint hedge
      (fun γ w a b => (hor γ w a b).1) (hLF t) (tangentConeAt_mono_field hpos)
    have h2 := inner_cross_pos_of_edge hint hedge hone hor hpos fun c hc => by
      have h3 := congrArg (standardContactForm (L j t)) hc
      rw [map_neg, map_smul, hw.2.1 _ (hLF t), neg_zero, smul_eq_mul, eq_comm, mul_eq_zero] at h3
      refine h3.elim (fun h3 => h0 ?_) (hL j t).ne'
      rw [← neg_eq_zero, hc, h3, zero_smul]
    have h3 : cross (deriv (L j) t) (-w (L j t)) = -cross (deriv (L j) t) (w (L j t)) := by
      ext i
      fin_cases i <;> simp [cross] <;> ring
    rw [h3, inner_neg_right] at h2
    rw [inner_neg_right] at h1
    exact ⟨neg_eq_zero.1 h1, by linarith⟩
  have hcomp := fun t => normal_components (p := L j t) (N := ν (L j t)) (T := deriv (L j) t)
    (w := w (L j t)) (hL j t) (hunit t).1 (hunit t).2 (hw.2.1 _ (hLF t)) (hin t).1
    (hin t).2
    (inv_pos.2 (norm_pos_iff.2 (L.deriv_ne_zero j t)))
  have hswap : ∀ t, Link.AngularForm.angVel (fun t => w (L j t) 0) (fun t => w (L j t) 1) t =
      Link.AngularForm.angVel (fun t => w (L j t) 1) (fun t => -w (L j t) 0) t := fun t => by
    rw [Link.AngularForm.angVel, Link.AngularForm.angVel, deriv.fun_neg]
    ring
  rw [intervalIntegral.integral_congr fun t _ => hswap t]
  have hLs : ContDiff ℝ ∞ (L j) := L.contDiff j
  have hds : ContDiff ℝ ∞ (deriv (L j)) := (contDiff_infty_iff_deriv.1 hLs).2
  have hνL : ContDiff ℝ ∞ fun t => ν (L j t) := hν.comp hLs
  have heL : ContDiff ℝ ∞ fun t => contactSection (L j t) := contDiff_contactSection.comp hLs
  have hwL : ∀ i, ContDiff ℝ ∞ fun t => w (L j t) i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp (hw.1.comp hLs)
  refine Link.AngularForm.integral_angVel_eq_of_not_antipodal (hνL.inner ℝ heL)
    (((hds.norm ℝ (L.deriv_ne_zero j)).inv fun t => norm_ne_zero_iff.2 (L.deriv_ne_zero j t)).mul
      (hνL.inner ℝ (contDiff_cross hds heL))) (hwL 1) (hwL 0).neg ?_ ?_ ?_ ?_
    (fun t => (hcomp t).1) (fun t => (hcomp t).2.1) fun t => (hcomp t).2.2
  · exact fun t => by simp only [L.periodic j t]
  · exact fun t => by
      simp only [L.periodic j t, Link.deriv_periodic_of_periodic (L.periodic j) t]
  · exact fun t => by simp only [L.periodic j t]
  · exact fun t => by simp only [L.periodic j t]

/-- **The self-linking number counts zeros.**  An outward field of a Seifert surface of a
transverse link in the contact planes, extended over the surface as a section of the contact planes
with non-degenerate zeros, has minus the self-linking number of zeros, counted with signs. -/
theorem isTransverseSelfLinkingNumber_neg_sum (hL : L.IsTransverse)
    (hF : IsSphereSeifertMatrix.IsOrientedSurface L F ν) (hw : IsOutwardSection L F w)
    {Z : Finset (EuclideanSpace ℝ (Fin 3))} (hZ : ∀ z, z ∈ Z ↔ z ∈ F ∧ w z = 0)
    {k : EuclideanSpace ℝ (Fin 3) → ℤ} (hk : ∀ z ∈ Z, HasIndex F ν w z (k z)) :
    L.IsTransverseSelfLinkingNumber (-∑ z ∈ Z, k z) := by
  have hS := hF.1
  obtain ⟨-, hν, hone, hor⟩ := id hF
  have hspan : L.IsSpanningSurface F :=
    ⟨hS.1, fun p hp => hS.nonempty_connectedComponentIn_inter_carrier hp, hS.2.1, hS.2.2.1⟩
  have hperp : ∀ x ∈ F, ∀ v ∈ tangentConeAt ℝ F x, ⟪ν x, v⟫_ℝ = 0 := fun x hx v hv =>
    inner_normal_eq_zero_of_orientedSurface hS.2.1 hS.2.2.1 (fun γ w a b => (hor γ w a b).1) hx hv
  have hcoord : ∀ i, ContDiff ℝ ∞ fun x => w x i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hw.1
  have hsum := sum_integral_angVel_eq_two_pi_mul_sum_sign (L := L) hspan isOpen_univ
    (subset_univ F) (U := fun x => w x 0 • ν x) (b := fun x => w x 1)
    ((hcoord 0).smul hν).contDiffOn (hcoord 1).contDiffOn
    (fun x hx v hv => by rw [inner_smul_left, hperp x hx v hv, mul_zero])
    (Z := Z) (fun x => by
      rw [hZ]
      refine and_congr_right fun hx => ⟨fun h => by simp [h], fun ⟨h1, h0⟩ => ?_⟩
      have hν0 : ν x ≠ 0 := fun h => by simpa [h] using hone x hx
      replace h0 := (smul_eq_zero.1 h0).resolve_right hν0
      have h2 := hw.2.1 x hx
      rw [standardContactForm_apply, h0, h1] at h2
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · simpa using h2)
    (fun x hx hxL => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hxL
      exact (hw.2.2 i t).1 ((hZ _).1 hx).2) (k := k)
    (fun z hz => by
      obtain ⟨hzF, hz0⟩ := (hZ z).1 hz
      obtain ⟨c, hc⟩ := exists_edgeParam L.isClosed_carrier hS.2.1 hS.2.2.1 hzF
      have h := (hk z hz).jac_pos hw.1 hν hzF hz0 (hone z hzF) (hperp z hzF) c hc
      refine ⟨c, hc, ?_⟩
      rcases (hk z hz).1 with h1 | h1 <;> rw [h1] at h ⊢
      · exact Or.inl ⟨by simpa using h, rfl⟩
      · exact Or.inr ⟨by simpa using h, rfl⟩)
    (ν := fun j t => ν (L j t)) (fun j => hν.comp (L.contDiff j))
    (fun j t => ⟨(hF.unit_normal_link j t).1, hperp _ (hspan.apply_mem j t)⟩)
    (fun j t v hv hvT => inner_cross_pos_of_edge hS.2.1 hS.2.2.1 hone hor hv hvT)
  have hνν : ∀ j t, ⟪w (L j t) 0 • ν (L j t), ν (L j t)⟫_ℝ = w (L j t) 0 := fun j t => by
    rw [inner_smul_left, real_inner_self_eq_norm_sq, (hF.unit_normal_link j t).1]
    simp
  simp only [hνν] at hsum
  have hlk := sum_integral_angVel_framing_eq hF hν (fun j t => hF.unit_normal_link j t)
    (v := fun j t => contactSection (L j t))
    (fun j => ⟨contDiff_contactSection.comp (L.contDiff j), fun t => by simp only [L.periodic j t]⟩)
    hL.not_tangent
  simp only [integral_angVel_eq hL hF hw, hsum] at hlk
  obtain ⟨ε₀, hε₀, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hlk
  refine (Link.isTransverseSelfLinkingNumber_iff hL).2 ⟨ε₀, hε₀, fun ε hε hle => ?_⟩
  have h1 : 2 * Real.pi * ∑ z ∈ Z, (k z : ℝ) = _ := h ⟨hε, hle⟩
  rw [← mul_neg] at h1
  have h2 : ∑ z ∈ Z, k z = -∑ i, ∑ j, L.contactLinking ε i j := by
    exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' h1
  rw [h2, neg_neg]

/-- A zero at which the derivative of the section is non-degenerate has an index. -/
theorem exists_hasIndex {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ F) (c : EdgeParam F L.carrier)
    (hc : z ∈ c.chart.source)
    (hne : contactArea z (fderiv ℝ w z (fderiv ℝ c.param (c.coord z) (1, 0)))
      (fderiv ℝ w z (fderiv ℝ c.param (c.coord z) (0, 1))) ≠ 0) :
    ∃ k, HasIndex F ν w z k := by
  obtain ⟨hqd, hq0, hqp⟩ := c.coord_mem_dom hc hz
  set D := fderiv ℝ c.param (c.coord z)
  set X := contactArea z (fderiv ℝ w z (D (1, 0))) (fderiv ℝ w z (D (0, 1))) with hX
  set Y := ⟪ν z, cross (D (1, 0)) (D (0, 1))⟫_ℝ with hY
  have hD : ∀ ξ : ℝ × ℝ, D ξ = ξ.1 • D (1, 0) + ξ.2 • D (0, 1) := fun ξ => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have key : ∀ k : ℤ, (Y ≠ 0 → 0 < k * (X * Y)) → ∀ a ∈ tangentConeAt ℝ F z,
      ∀ b ∈ tangentConeAt ℝ F z, 0 < ⟪ν z, cross a b⟫_ℝ →
        0 < k * contactArea z (fderiv ℝ w z a) (fderiv ℝ w z b) := by
    intro k hk a ha b hb hab
    obtain ⟨α, rfl⟩ := (c.mem_tangentConeAt_iff hqd hq0).1 (hqp.symm ▸ ha)
    obtain ⟨β, rfl⟩ := (c.mem_tangentConeAt_iff hqd hq0).1 (hqp.symm ▸ hb)
    have h1 : ⟪ν z, cross (D α) (D β)⟫_ℝ = (α.1 * β.2 - α.2 * β.1) * Y := by
      rw [hY, ← inner_smul_right]
      congr 1
      rw [hD α, hD β]
      ext i
      fin_cases i <;> simp [cross] <;> ring
    have h2 : contactArea z (fderiv ℝ w z (D α)) (fderiv ℝ w z (D β)) =
        (α.1 * β.2 - α.2 * β.1) * X := by
      rw [hX, hD α, hD β]
      simp only [contactArea_eq, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have h3 : 0 < (α.1 * β.2 - α.2 * β.1) * Y := h1 ▸ hab
    have hY0 : Y ≠ 0 := fun h => by simp [h] at h3
    refine (mul_pos_iff_of_pos_right (pow_pos (abs_pos.2 hY0) 2)).1 ?_
    rw [h2, sq_abs]
    have h4 := mul_pos (hk hY0) h3
    linarith
  rcases lt_trichotomy (X * Y) 0 with h | h | h
  · exact ⟨-1, Or.inr rfl, key _ fun _ => by push_cast; linarith⟩
  · exact ⟨1, Or.inl rfl, key _ fun hY0 => absurd h (mul_ne_zero hne hY0)⟩
  · exact ⟨1, Or.inl rfl, key _ fun _ => by push_cast; linarith⟩

/-- The field that directs the characteristic foliation of a surface with normal `ν`: the cross
product of the normal `(-y, x, 1)` of the contact planes with `ν`. -/
def characteristicField (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  cross !₂[-p 1, p 0, 1] (ν p)

/-- On a Seifert surface of a transverse link the field that directs the characteristic foliation
points out of the surface along the link. -/
theorem isOutwardSection_characteristicField (hL : L.IsTransverse)
    (hF : IsSphereSeifertMatrix.IsOrientedSurface L F ν) :
    IsOutwardSection L F (characteristicField ν) := by
  have hS := hF.1
  have hlink := hF.unit_normal_link
  obtain ⟨-, hν, hone, hor⟩ := hF
  have hspan : L.IsSpanningSurface F :=
    ⟨hS.1, fun p hp => hS.nonempty_connectedComponentIn_inter_carrier hp, hS.2.1, hS.2.2.1⟩
  have hperp : ∀ x ∈ F, ∀ v ∈ tangentConeAt ℝ F x, ⟪ν x, v⟫_ℝ = 0 := fun x hx v hv =>
    inner_normal_eq_zero_of_orientedSurface hS.2.1 hS.2.2.1 (fun γ w a b => (hor γ w a b).1) hx hv
  obtain ⟨f, hf, hf0, -, hfd⟩ := hspan.exists_depth
  have hform : ∀ p v, ⟪(!₂[-p 1, p 0, 1] : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ =
      standardContactForm p v := fun p v => by
    rw [inner_eq_three, standardContactForm_apply]
    simp
    ring
  refine ⟨contDiff_cross ?_ hν, fun p _ => ?_, fun i t => ?_⟩
  · rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (contDiff_piLp_apply (p := 2) (E := fun _ : Fin 3 => ℝ) (i := (1 : Fin 3))).neg
    · exact contDiff_piLp_apply (p := 2) (E := fun _ : Fin 3 => ℝ) (i := (0 : Fin 3))
    · exact contDiff_const
  · rw [← hform, characteristicField, real_inner_comm, inner_cross_left]
  · set p := L i t
    set T := deriv (L i) t
    set A : EuclideanSpace ℝ (Fin 3) := !₂[-p 1, p 0, 1]
    obtain ⟨v, hv, hvT⟩ := hspan.exists_mem_posTangentConeAt i t
    have hpos := inner_cross_pos_of_edge hS.2.1 hS.2.2.1 hone hor hv hvT
    have hpF : p ∈ F := hspan.apply_mem i t
    set u := -characteristicField ν p with hu
    have hu' : u = cross (ν p) A := by
      rw [hu, characteristicField]
      ext i
      fin_cases i <;> simp [cross, A] <;> ring
    have hνu : ⟪ν p, u⟫_ℝ = 0 := by rw [hu', real_inner_comm, inner_cross_left]
    have htan : u ∈ tangentConeAt ℝ F p := by
      obtain ⟨c, hc⟩ := exists_edgeParam L.isClosed_carrier hS.2.1 hS.2.2.1 hpF
      obtain ⟨hqd, hq0, hqp⟩ := c.coord_mem_dom hc hpF
      have hiff := fun v => c.mem_tangentConeAt_iff (w := v) hqd hq0
      rw [hqp] at hiff
      have hσ := c.eq_smul_normal hqd (a := ν p) fun ξ =>
        hperp _ hpF _ ((hiff _).2 (mem_range_self ξ))
      have hσ0 : ⟪ν p, c.normal (c.coord p)⟫_ℝ ≠ 0 := fun h => by
        have h1 := hone p hpF
        rw [hσ, h, zero_smul, norm_zero] at h1
        exact zero_ne_one h1
      rw [hσ, inner_smul_left, mul_eq_zero] at hνu
      exact (hiff _).2 (c.mem_range_fderiv_param_of_inner_normal hqd (hνu.resolve_left hσ0))
    have hdf : 0 < fderiv ℝ f p u := by
      have hX := inner_cross_self_pos (L.deriv_ne_zero i t) hvT
      have hc := eq_smul_cross_of_inner_eq_zero hX.ne' (hlink i t).2
        (hperp _ hpF _ (tangentConeAt_mono_field hv))
      have hcu : ⟪cross T v, u⟫_ℝ = 0 := by
        rw [hc, inner_smul_left, mul_eq_zero] at hνu
        refine hνu.resolve_left fun h => ?_
        have h1 : ⟪ν p, cross T v⟫_ℝ / ⟪cross T v, cross T v⟫_ℝ = 0 := by simpa using h
        exact (div_ne_zero hpos.ne' hX.ne') h1
      have hT0 : fderiv ℝ f p T = 0 := Link.fderiv_deriv_eq_zero hf hf0 i t
      have hexp := congrArg (fderiv ℝ f p) (inner_cross_self_smul T v u)
      simp only [hcu, zero_smul, zero_add, map_smul, map_add, smul_eq_mul, hT0, mul_zero] at hexp
      have hcoef : ⟪T, T⟫_ℝ * ⟪u, v⟫_ℝ - ⟪T, v⟫_ℝ * ⟪u, T⟫_ℝ =
          standardContactForm p T * ⟪ν p, cross T v⟫_ℝ := by
        have h0 : ⟪ν p, T⟫_ℝ = 0 := (hlink i t).2
        rw [inner_eq_three] at h0
        rw [hu', ← hform]
        simp only [inner_eq_three]
        simp [cross, A]
        linear_combination (-(-p 1 * (T 1 * v 2 - T 2 * v 1) + p 0 * (T 2 * v 0 - T 0 * v 2) +
          (T 0 * v 1 - T 1 * v 0))) * h0
      rw [hcoef] at hexp
      exact (mul_pos_iff_of_pos_left hX).1
        (hexp ▸ mul_pos (mul_pos (hL i t) hpos) (hfd i t v hv hvT))
    refine ⟨fun h => ?_, hspan.mem_posTangentConeAt_of_fderiv_pos hf hf0 hfd htan hdf⟩
    rw [hu, h, neg_zero, map_zero] at hdf
    exact lt_irrefl _ hdf

/-- The section `w` of the contact planes moved by the function `f` times a section with constant
coordinates. -/
def perturbed (w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (κ : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  w x + f x • (κ.1 • contactSection x + κ.2 • !₂[0, 1, -x 0])

/-- The moved section is smooth. -/
theorem contDiff_perturbed (hw : ContDiff ℝ ∞ w) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ ∞ f) (κ : ℝ × ℝ) : ContDiff ℝ ∞ (perturbed w f κ) := by
  refine hw.add (hf.smul ((contDiff_contactSection.const_smul _).add (ContDiff.const_smul _ ?_)))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact (contDiff_piLp_apply (p := 2) (E := fun _ : Fin 3 => ℝ) (i := (0 : Fin 3))).neg

/-- For almost all constants the zeros of the moved section in a chart are non-degenerate. -/
theorem exists_null_forall_contactArea_ne_zero (c : EdgeParam F L.carrier) (hw : ContDiff ℝ ∞ w)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfpos : ∀ p ∈ F \ L.carrier, 0 < f p) :
    ∃ S : Set (ℝ × ℝ), MeasureTheory.volume S = 0 ∧ ∀ κ ∉ S, ∀ q ∈ c.upper,
      perturbed w f κ (c.param q) = 0 →
        contactArea (c.param q)
          (fderiv ℝ (perturbed w f κ) (c.param q) (fderiv ℝ c.param q (1, 0)))
          (fderiv ℝ (perturbed w f κ) (c.param q) (fderiv ℝ c.param q (0, 1))) ≠ 0 := by
  set G : ℝ × ℝ → ℝ × ℝ := fun q =>
    -(f (c.param q))⁻¹ • (w (c.param q) 0, w (c.param q) 1) with hG
  have hfq : ∀ q ∈ c.upper, 0 < f (c.param q) := fun q hq =>
    hfpos _ ⟨c.param_mem hq.1 hq.2.le, fun h => hq.2.ne' ((c.param_mem_edge_iff hq.1).1 h)⟩
  have hps : ContDiffOn ℝ ∞ c.param c.upper := c.contDiffOn_param.mono inter_subset_left
  have hcoord : ∀ i, ContDiff ℝ ∞ fun x => w x i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hw
  have hGs : ContDiffOn ℝ ∞ G c.upper :=
    ((hf.comp_contDiffOn hps).inv fun q hq => (hfq q hq).ne').neg.smul
      (((hcoord 0).comp_contDiffOn hps).prodMk ((hcoord 1).comp_contDiffOn hps))
  have hGd : ∀ q ∈ c.upper, HasFDerivAt G (fderiv ℝ G q) q := fun q hq =>
    ((hGs.contDiffAt (c.isOpen_upper.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨G '' {q ∈ c.upper | (fderiv ℝ G q).det = 0},
    MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
      (fun q hq => (hGd q hq.1).hasFDerivWithinAt) fun q hq => hq.2, fun κ hκ q hq hz hA => hκ ?_⟩
  have hf0 := (hfq q hq).ne'
  have hval : G q = κ := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hz
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hz
    simp [perturbed, contactSection] at h0 h1
    refine Prod.ext ?_ ?_
    · simp only [hG, Prod.smul_fst, smul_eq_mul]
      field_simp
      linarith
    · simp only [hG, Prod.smul_snd, smul_eq_mul]
      field_simp
      linarith
  refine ⟨q, ⟨hq, ?_⟩, hval⟩
  have hW : ContDiff ℝ ∞ (perturbed w f κ) := contDiff_perturbed hw hf κ
  have hWd := (hW.differentiable (by simp) (c.param q)).hasFDerivAt.comp q
    (c.hasFDerivAt_param hq.1)
  have hfd := ((hf.differentiable (by simp) (c.param q)).hasFDerivAt.comp q
    (c.hasFDerivAt_param hq.1)).smul ((hGd q hq).const_sub κ)
  have hev : (fun r => ((perturbed w f κ (c.param r)) 0, (perturbed w f κ (c.param r)) 1)) =ᶠ[𝓝 q]
      fun r => (f ∘ c.param) r • (κ - G r) := by
    filter_upwards [c.isOpen_upper.mem_nhds hq] with r hr
    have hr0 := (hfq r hr).ne'
    refine Prod.ext ?_ ?_
    · simp [perturbed, contactSection, hG]
      field_simp
      ring
    · simp [perturbed, contactSection, hG]
      field_simp
      ring
  have hWc : ∀ i, HasFDerivAt (fun r => perturbed w f κ (c.param r) i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
        ((fderiv ℝ (perturbed w f κ) (c.param q)).comp (fderiv ℝ c.param q))) q := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp q hWd
  have huniq := ((hWc 0).prodMk (hWc 1)).unique (hfd.congr_of_eventuallyEq hev)
  have hval' : ∀ ξ, (fderiv ℝ (perturbed w f κ) (c.param q) (fderiv ℝ c.param q ξ) 0,
      fderiv ℝ (perturbed w f κ) (c.param q) (fderiv ℝ c.param q ξ) 1) =
        -f (c.param q) • fderiv ℝ G q ξ := fun ξ => by
    have := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ × ℝ => A ξ) huniq
    simpa [hval] using this
  have h10 := Prod.ext_iff.1 (hval' (1, 0))
  have h01 := Prod.ext_iff.1 (hval' (0, 1))
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h10 h01
  rw [contactArea_eq, h10.1, h10.2, h01.1, h01.2] at hA
  rw [EdgeParam.det_plane]
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero (pow_ne_zero 2 hf0)) ?_
  linear_combination hA

/-- A zero at which the derivative of the section is non-degenerate is isolated. -/
theorem eventually_ne_zero (hw : ContDiff ℝ ∞ w) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ F)
    (c : EdgeParam F L.carrier) (hc : z ∈ c.chart.source)
    (hne : contactArea z (fderiv ℝ w z (fderiv ℝ c.param (c.coord z) (1, 0)))
      (fderiv ℝ w z (fderiv ℝ c.param (c.coord z) (0, 1))) ≠ 0) :
    ∀ᶠ x in 𝓝[≠] z, x ∈ F → w x ≠ 0 := by
  obtain ⟨hqd, hq0, hqp⟩ := c.coord_mem_dom hc hz
  have hd := (hw.differentiable (by simp) (c.param (c.coord z))).hasFDerivAt.comp (c.coord z)
    (c.hasFDerivAt_param hqd)
  set M := (fderiv ℝ w (c.param (c.coord z))).comp (fderiv ℝ c.param (c.coord z)) with hM
  have hinj : LinearMap.ker (M : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun ξ hξ => ?_
    have h1 : M ξ = ξ.1 • M (1, 0) + ξ.2 • M (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    have h2 : M ξ = 0 := hξ
    rw [h1] at h2
    have h3 : ∀ i : Fin 3, ξ.1 * M (1, 0) i + ξ.2 * M (0, 1) i = 0 := fun i => by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h2
    have hne' : contactArea z (M (1, 0)) (M (0, 1)) ≠ 0 := by
      rw [hM, hqp]
      exact hne
    rw [contactArea_eq] at hne'
    refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right hne') ((mul_eq_zero.1 ?_).resolve_right hne')
    · linear_combination 2 * M (0, 1) 1 * h3 0 - 2 * M (0, 1) 0 * h3 1
    · linear_combination 2 * M (1, 0) 0 * h3 1 - 2 * M (1, 0) 1 * h3 0
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith _ hinj
  have hev := eventually_nhdsWithin_iff.1 (hd.eventually_ne ⟨K, hK⟩ (c := 0))
  have hcont : ContinuousAt c.coord z :=
    c.contDiffOn_coord.continuousOn.continuousAt (c.chart.open_source.mem_nhds hc)
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [hcont.eventually hev, c.chart.open_source.mem_nhds hc] with x hx hxc hxz hxF
  obtain ⟨-, -, hxp⟩ := c.coord_mem_dom hxc hxF
  have := hx fun h => hxz (by rw [mem_singleton_iff, ← hxp, h, hqp])
  rwa [Function.comp_apply, hxp] at this

/-- Every outward section has the values along the link of one whose zeros are non-degenerate. -/
theorem exists_nondegenerate (hF : L.IsSpanningSurface F) (hw : IsOutwardSection L F w) :
    ∃ (w' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Z : Finset (EuclideanSpace ℝ (Fin 3))) (k : EuclideanSpace ℝ (Fin 3) → ℤ),
      IsOutwardSection L F w' ∧ (∀ i t, w' (L i t) = w (L i t)) ∧
        (∀ z, z ∈ Z ↔ z ∈ F ∧ w' z = 0) ∧ ∀ z ∈ Z, HasIndex F ν w' z (k z) := by
  obtain ⟨f, hf, hf0, hfpos, -⟩ := hF.exists_depth
  have hfL : ∀ i t, f (L i t) = 0 := fun i t => hf0 _ (mem_iUnion.2 ⟨i, t, rfl⟩)
  rcases F.eq_empty_or_nonempty with hFe | ⟨p₀, hp₀⟩
  · exact ⟨w, ∅, 0, hw, fun _ _ => rfl, by simp [hFe], by simp⟩
  have hchart : ∀ x ∈ F, ∃ c : EdgeParam F L.carrier, x ∈ c.chart.source := fun x hx =>
    exists_edgeParam L.isClosed_carrier hF.2.2.1 hF.2.2.2 hx
  have : Nonempty (EdgeParam F L.carrier) := ⟨(hchart p₀ hp₀).choose⟩
  choose! d hd using hchart
  obtain ⟨s, hsF, hcov⟩ := hF.1.elim_nhds_subcover (fun x => (d x).chart.source) fun x hx =>
    (d x).chart.open_source.mem_nhds (hd x hx)
  choose S hS0 hS using fun x : EuclideanSpace ℝ (Fin 3) =>
    exists_null_forall_contactArea_ne_zero (d x) hw.1 hf fun p hp => (hfpos p hp).1
  obtain ⟨κ, hκ⟩ : ∃ κ, κ ∉ ⋃ x ∈ s, S x := by
    by_contra h
    push Not at h
    have h0 : MeasureTheory.volume (⋃ x ∈ s, S x) = 0 :=
      (MeasureTheory.measure_biUnion_null_iff s.countable_toSet).2 fun x _ => hS0 x
    rw [eq_univ_of_forall h] at h0
    exact (MeasureTheory.Measure.measure_univ_ne_zero.2 (NeZero.ne _)) h0
  set w' := perturbed w f κ with hw'
  have hw's : ContDiff ℝ ∞ w' := contDiff_perturbed hw.1 hf κ
  have hwL : ∀ i t, w' (L i t) = w (L i t) := fun i t => by simp [hw', perturbed, hfL]
  have hout : IsOutwardSection L F w' := by
    refine ⟨hw's, fun p hp => ?_, fun i t => by rw [hwL]; exact hw.2.2 i t⟩
    have h1 := hw.2.1 p hp
    rw [standardContactForm_apply] at h1 ⊢
    simp [hw', perturbed, contactSection]
    linear_combination h1
  have hgood : ∀ z ∈ {z | z ∈ F ∧ w' z = 0}, ∃ c : EdgeParam F L.carrier, z ∈ c.chart.source ∧
      contactArea z (fderiv ℝ w' z (fderiv ℝ c.param (c.coord z) (1, 0)))
        (fderiv ℝ w' z (fderiv ℝ c.param (c.coord z) (0, 1))) ≠ 0 := by
    rintro z ⟨hzF, hz0⟩
    obtain ⟨x, hxs, hzx⟩ := mem_iUnion₂.1 (hcov hzF)
    obtain ⟨hqd, hq0, hqp⟩ := (d x).coord_mem_dom hzx hzF
    have hu : (d x).coord z ∈ (d x).upper := ⟨hqd, lt_of_le_of_ne hq0 fun h => by
      have hzL : z ∈ L.carrier := hqp ▸ ((d x).param_mem_edge_iff hqd).2 h.symm
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hzL
      exact (hout.2.2 i t).1 hz0⟩
    have := hS x κ (fun h => hκ (mem_biUnion hxs h)) _ hu (by rw [hqp]; exact hz0)
    rw [hqp] at this
    exact ⟨d x, hzx, this⟩
  have hfin : {z | z ∈ F ∧ w' z = 0}.Finite := by
    by_contra hinf
    have hcl : IsCompact {z | z ∈ F ∧ w' z = 0} :=
      hF.1.inter_right (isClosed_singleton.preimage hw's.continuous)
    obtain ⟨z, hz, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hcl subset_rfl
    obtain ⟨c, hc, hne⟩ := hgood z hz
    refine (accPt_iff_frequently_nhdsNE.1 hacc) ?_
    filter_upwards [eventually_ne_zero hw's hz.1 c hc hne] with x hx hxz
    exact hx hxz.1 hxz.2
  have hk : ∀ z ∈ {z | z ∈ F ∧ w' z = 0}, ∃ k, HasIndex F ν w' z k := fun z hz => by
    obtain ⟨c, hc, hne⟩ := hgood z hz
    exact exists_hasIndex hz.1 c hc hne
  choose! k hk using hk
  exact ⟨w', hfin.toFinset, k, hout, hwL, fun z => hfin.mem_toFinset,
    fun z hz => hk z (hfin.mem_toFinset.1 hz)⟩

/-- The integer `e` is the obstruction to extending over the surface `F` with boundary `L` and
positive normal `ν`, as a section of the contact planes without zeros, a field along `L` that is
tangent to `F` and points out of it: the number of zeros of an extension, counted with signs. -/
def IsObstruction (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (e : ℤ) : Prop :=
  ∃ (w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Z : Finset (EuclideanSpace ℝ (Fin 3))) (k : EuclideanSpace ℝ (Fin 3) → ℤ),
    IsOutwardSection L F w ∧ (∀ z, z ∈ Z ↔ z ∈ F ∧ w z = 0) ∧ (∀ z ∈ Z, HasIndex F ν w z (k z)) ∧
      e = ∑ z ∈ Z, k z

/-- **The self-linking number is the obstruction.**  For any Seifert surface of a transverse link
the self-linking number is minus the obstruction to extending an outward field over the surface in
the contact planes without zeros. -/
theorem isTransverseSelfLinkingNumber_iff (hL : L.IsTransverse)
    (hF : IsSphereSeifertMatrix.IsOrientedSurface L F ν) {m : ℤ} :
    L.IsTransverseSelfLinkingNumber m ↔ IsObstruction L F ν (-m) := by
  constructor
  · intro hm
    have hS := hF.1
    obtain ⟨w, Z, k, hw, -, hZ, hk⟩ := exists_nondegenerate (ν := ν)
      ⟨hS.1, fun p hp => hS.nonempty_connectedComponentIn_inter_carrier hp, hS.2.1, hS.2.2.1⟩
      (isOutwardSection_characteristicField hL hF)
    refine ⟨w, Z, k, hw, hZ, hk, ?_⟩
    rw [hm.unique (isTransverseSelfLinkingNumber_neg_sum hL hF hw hZ hk), neg_neg]
  · rintro ⟨w, Z, k, hw, hZ, hk, h⟩
    rw [eq_comm, ← neg_eq_iff_eq_neg] at h
    exact h ▸ isTransverseSelfLinkingNumber_neg_sum hL hF hw hZ hk

end Checks.TransverseObstruction
