/-
The relative invariants of the plane of the hyperboloid form.
-/
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Winding
import Canon.Lemmas.EmbeddedContact.DiscPlaneIndex

/-!
# Invariants of the plane of the hyperboloid form

For a field of the contact planes that winds `j` times round the orbit the plane has relative
Chern number `j + 1` and relative self-intersection number `j`, and no other values.

## Main results

* `EmbeddedContact.Hyperboloid.eq_of_hasRelativeChernNumber`.
* `EmbeddedContact.Hyperboloid.eq_of_hasRelativeIntersection`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 Manifold3.RadialForm ContinuousLog
open EmbeddedContact.DiscPlane (contMDiff_coe horizontal horizontal_apply
  coordinates sum_coordinates
  contDiff_of_motion contMDiff_section)

noncomputable section

namespace EmbeddedContact.Hyperboloid

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- A smooth field in the contact planes without zeros on the circle frames the plane. -/
theorem isFramedSurface_plane {F : Space3 → Space3} (hF : ContDiff ℝ ∞ F)
    (hker : ∀ p, form p (fun _ => F p) = 0)
    (hne : ∀ p : Space3, radiusSq p = 1 → p 2 = 0 → F p ≠ 0) :
    IsFramedSurface form F plane := by
  refine ⟨Canon.Models.RiemannSphereOnePoint.sphere_isManifold,
    inferInstanceAs (CompactSpace (OnePoint ℂ)), inferInstanceAs (T2Space (OnePoint ℂ)),
    contMDiffOn_map, fun p hp => ⟨1, range circle, 1, ?_, ?_,
      fun y _ => (contMDiff_section hF).continuous.continuousAt⟩⟩
  · obtain rfl := Finset.mem_singleton.1 hp
    exact isEnd_plane
  · rintro _ ⟨t, rfl⟩
    exact ⟨hker _, hne _ (radiusSq_circle t) (by simp [circle])⟩

/-- A compact set of the punctured sphere lies over a bounded part of the plane. -/
theorem exists_radius {K : Set (OnePoint ℂ)} (hK : IsCompact K) (hKi : K ⊆ plane.interior) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ w : ℂ, (w : OnePoint ℂ) ∈ K → ‖w‖ < R :=
  DiscPlane.exists_radius hK hKi

/-- Over the plane a vector of a contact plane is fixed by its horizontal part. -/
theorem eq_zero_iff_horizontal {w : ℂ} {v : Space3} (hv : form (discMap w) (fun _ => v) = 0) :
    v = 0 ↔ horizontal v = 0 := by
  refine ⟨fun h => by simp [h], fun h => ?_⟩
  rw [horizontal_apply] at h
  have h0 : v 0 = 0 := congrArg Complex.re h
  have h1 : v 1 = 0 := congrArg Complex.im h
  rw [form_discMap, h0, h1] at hv
  simp [(size_pos w).ne'] at hv
  ext i
  fin_cases i <;> simp_all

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

theorem contDiff_discMap : ContDiff ℝ ∞ discMap := contDiff_planeFun.snd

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
  have hS := size_pos w
  have hd' : ∀ i : Fin 3, HasFDerivAt (fun v : ℂ => s v i)
      ((EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).comp L) w := fun i =>
    (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp w hd
  have hc : ∀ i : Fin 3, HasFDerivAt (fun v : ℂ => coeff i (discMap v))
      ((fderiv ℝ (coeff i) (discMap w)).comp (fderiv ℝ discMap w)) w := fun i =>
    ((contDiff_coeff i).differentiable (by simp) _).hasFDerivAt.comp w
      (contDiff_discMap.differentiable (by simp) w).hasFDerivAt
  have hsum := (((hc 0).mul (hd' 0)).fun_add ((hc 1).mul (hd' 1))).fun_add ((hc 2).mul (hd' 2))
  have hzero := hsum.unique ((hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq
    (Eventually.of_forall fun v => (form_eq (discMap v) (s v)).symm.trans (hker v)))
  have hL : ∀ v, form (discMap w) (fun _ => L v) = 0 := fun v => by
    rw [form_eq]
    simpa [h0] using congrArg (fun T : ℂ →L[ℝ] ℝ => T v) hzero
  have key : ∀ a b : Space3, form (discMap w) (fun _ => a) = 0 →
      form (discMap w) (fun _ => b) = 0 →
      triple (reeb (discMap w)) a b = size w * (a 0 * b 1 - a 1 * b 0) := fun a b ha hb => by
    have hR := form_reeb (discMap w)
    rw [form_discMap] at ha hb hR
    have ha2 : a 2 = -((1 + size w) / size w * (w.re * a 1 - w.im * a 0)) := by
      field_simp at ha ⊢
      linarith
    have hb2 : b 2 = -((1 + size w) / size w * (w.re * b 1 - w.im * b 0)) := by
      field_simp at hb ⊢
      linarith
    rw [triple, ha2, hb2]
    field_simp at hR ⊢
    linear_combination (a 0 * b 1 - a 1 * b 0) * hR
  rw [zeroSign, hsd]
  show ((SignType.sign (Manifold.extDeriv (𝓡 3) form (discMap w) ![L 1, L Complex.I]) :
    SignType) : ℤ) = _
  rw [show Manifold.extDeriv (𝓡 3) form (discMap w) ![L 1, L Complex.I] = _ from
    extDeriv_form (discMap w) (L 1) (L Complex.I), key _ _ (hL 1) (hL _), ← mul_assoc, sign_mul,
    sign_pos (mul_pos (density_pos _) hS), one_mul, orientationSign]
  simp [planeDet, horizontal_apply]

/-- The exterior product of the form and its derivative. -/
theorem wedge_form (p u v w : Space3) :
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) form
      (Manifold.extDeriv (𝓡 3) form) p ![u, v, w] = density p * triple u v w := by
  refine (Manifold.wedgeOne_apply_two (I := 𝓘(ℝ, Space3)) (M := Space3)
    (ContinuousLinearMap.mul ℝ ℝ) form (Manifold.extDeriv 𝓘(ℝ, Space3) form) p _ _ _).trans ?_
  have hα : ∀ y : Space3, (form p : Space3 [⋀^Fin 1]→L[ℝ] ℝ) ![y] =
      coeff 0 p * y 0 + coeff 1 p * y 1 + coeff 2 p * y 2 := form_apply coeff p
  simp only [ContinuousLinearMap.mul_apply']
  erw [extDeriv_form, extDeriv_form, extDeriv_form, hα, hα, hα]
  have h1 := form_reeb p
  rw [form_eq] at h1
  simp [triple]
  linear_combination density p * (u 0 * (v 1 * w 2 - v 2 * w 1) + u 1 * (v 2 * w 0 - v 0 * w 2) +
    u 2 * (v 0 * w 1 - v 1 * w 0)) * h1

/-- The volume of three-space and the line in this form. -/
theorem volume_form (p : Space3) (a b c d : ℝ × Space3) :
    volume form p ![a, b, c, d] =
      density p * (a.1 * triple b.2 c.2 d.2 - b.1 * triple a.2 c.2 d.2 +
        c.1 * triple a.2 b.2 d.2 - d.1 * triple a.2 b.2 c.2) := by
  have h : ∀ (i : Fin 4) (u v w : Space3),
      (fun j => (![a, b, c, d] (i.succAbove j)).2) = ![u, v, w] →
      Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) form
        (Manifold.extDeriv (𝓡 3) form) p (fun j => (![a, b, c, d] (i.succAbove j)).2) =
      density p * triple u v w := fun i u v w e =>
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

theorem contDiff_equation : ContDiff ℝ ∞ equation := by
  have e : equation = fun q : ℝ × Space3 => level q.2 - (Real.exp (-q.1) : ℂ) :=
    funext equation_eq
  rw [e]
  exact (contDiff_level.comp contDiff_snd).sub
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_fst.neg))

/-- The differential of the equation at the point of the plane over `w`. -/
def equationDeriv (w : ℂ) : ℝ × Space3 →L[ℝ] ℂ := fderiv ℝ equation (planeFun w)

theorem hasFDerivAt_equation (w : ℂ) :
    HasFDerivAt equation (equationDeriv w) (planeFun w) :=
  (contDiff_equation.differentiable (by simp) _).hasFDerivAt

theorem equationDeriv_apply (w : ℂ) (a : ℝ × Space3) :
    equationDeriv w a =
      ⟨a.1 / size w - (1 + size w) / size w ^ 2 * (w.re * a.2 0 + w.im * a.2 1), a.2 2⟩ := by
  have hS := size_pos w
  have hq : ∀ i : Fin 3, HasFDerivAt (fun q : ℝ × Space3 => q.2 i)
      ((EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Space3))
      (planeFun w) := fun i =>
    (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).hasFDerivAt.comp _ hasFDerivAt_snd
  have hu := ((hq 0).pow 2).fun_add ((hq 1).pow 2)
  have hfrac := (hu.const_sub 1).mul ((hasDerivAt_inv (one_add_radiusSq_pos (discMap w)).ne'
    ).comp_hasFDerivAt_of_eq (planeFun w) (hu.const_add 1) rfl)
  have he := Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp (planeFun w)
    ((hfrac.fun_sub ((Real.hasDerivAt_exp _).comp_hasFDerivAt (planeFun w)
      hasFDerivAt_fst.fun_neg)).prodMk (hq 2))
  rw [(hasFDerivAt_equation w).unique (he.congr_of_eventuallyEq (Eventually.of_forall fun q => by
    apply Complex.ext <;> simp [equation, radiusSq, div_eq_mul_inv]))]
  have hexp : Real.exp (-(planeFun w).1) = (size w)⁻¹ := by
    rw [Real.exp_neg, show (planeFun w).1 = Real.log (size w) from rfl, Real.exp_log hS]
  have hD := one_add_radiusSq_discMap w
  rw [radiusSq] at hD
  have hu' : discMap w 0 ^ 2 + discMap w 1 ^ 2 = 2 * size w / (1 + size w) - 1 := by linarith
  refine Complex.ext ?_ ?_
  · simp [hexp, show (planeFun w).2 = discMap w from rfl, hu', radiusSq]
    simp [discMap]
    field_simp
    ring
  · simp

/-- An intersection with the plane is a zero of the equation, of the same sign. -/
theorem intersectionSign_plane {g : OnePoint ℂ → ℝ × Space3} {w v : ℂ} {D : ℂ →L[ℝ] ℝ × Space3}
    (hD : HasFDerivAt (fun u : ℂ => g u) D v) :
    intersectionSign form plane.map g (w : OnePoint ℂ) (v : OnePoint ℂ) =
      orientationSign ((equationDeriv w).comp D) := by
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
  rw [hu, hu, hv, hv, volume_form, fderiv_planeFun, fderiv_planeFun]
  have hS := size_pos w
  have key : ∀ a b : ℝ × Space3,
      (((w.re * (1 : ℂ).re + w.im * (1 : ℂ).im) / size w ^ 2) *
          triple ((1 + size w)⁻¹ • !₂[Complex.I.re, Complex.I.im, 0] -
            ((w.re * Complex.I.re + w.im * Complex.I.im) / (size w * (1 + size w) ^ 2)) •
              !₂[w.re, w.im, 0]) a.2 b.2 -
        ((w.re * Complex.I.re + w.im * Complex.I.im) / size w ^ 2) *
          triple ((1 + size w)⁻¹ • !₂[(1 : ℂ).re, (1 : ℂ).im, 0] -
            ((w.re * (1 : ℂ).re + w.im * (1 : ℂ).im) / (size w * (1 + size w) ^ 2)) •
              !₂[w.re, w.im, 0]) a.2 b.2 +
        a.1 * triple ((1 + size w)⁻¹ • !₂[(1 : ℂ).re, (1 : ℂ).im, 0] -
            ((w.re * (1 : ℂ).re + w.im * (1 : ℂ).im) / (size w * (1 + size w) ^ 2)) •
              !₂[w.re, w.im, 0]) ((1 + size w)⁻¹ • !₂[Complex.I.re, Complex.I.im, 0] -
            ((w.re * Complex.I.re + w.im * Complex.I.im) / (size w * (1 + size w) ^ 2)) •
              !₂[w.re, w.im, 0]) b.2 -
        b.1 * triple ((1 + size w)⁻¹ • !₂[(1 : ℂ).re, (1 : ℂ).im, 0] -
            ((w.re * (1 : ℂ).re + w.im * (1 : ℂ).im) / (size w * (1 + size w) ^ 2)) •
              !₂[w.re, w.im, 0]) ((1 + size w)⁻¹ • !₂[Complex.I.re, Complex.I.im, 0] -
            ((w.re * Complex.I.re + w.im * Complex.I.im) / (size w * (1 + size w) ^ 2)) •
              !₂[w.re, w.im, 0]) a.2) =
      (1 / (1 + size w) ^ 2) * ((equationDeriv w a).re * (equationDeriv w b).im -
          (equationDeriv w a).im * (equationDeriv w b).re) := fun a b => by
    rw [equationDeriv_apply, equationDeriv_apply]
    simp [triple]
    field_simp
    linear_combination (size w ^ 2 * (1 + size w) * (a.1 * b.2 2 - b.1 * a.2 2)) * sq_size w
  rw [key, sign_mul, sign_mul, sign_pos (density_pos _), sign_pos (by positivity :
    (0 : ℝ) < 1 / (1 + size w) ^ 2), one_mul, one_mul]
  rfl

/-- **Only one relative Chern number**: one more than the winding of the field. -/
theorem eq_of_hasRelativeChernNumber {F : Space3 → Space3} (hF : Continuous F)
    (hker : ∀ p, form p (fun _ => F p) = 0)
    (hne : ∀ p : Space3, radiusSq p = 1 → p 2 = 0 → F p ≠ 0) {j : ℤ} (hj : IsWinding F j) {c : ℤ}
    (h : HasRelativeChernNumber form F plane c) : c = j + 1 := by
  obtain ⟨-, s, K, hK, hKi, hs, hsker, hout, Z, hZ, hsign, hsum⟩ := h
  have hker' : ∀ v : ℂ, form (discMap v) (fun _ => s v) = 0 := fun v =>
    hsker (v : OnePoint ℂ) (coe_mem_interior v)
  have hcd := contDiff_of_section hs
  obtain ⟨R, hR1, hR⟩ := exists_radius hK hKi
  have hZi : (Z : Set (OnePoint ℂ)) ⊆ plane.interior := fun z hz => by
    rw [hZ] at hz
    exact hz.1
  obtain ⟨R', -, hR'⟩ := exists_radius Z.finite_toSet.isCompact hZi
  obtain ⟨ρ, hlog, hρ⟩ := ((eventually_hasLogOn_horizontal hF hker hne hj).and
    (eventually_ge_atTop (max R R'))).exists
  have hρ0 : 0 < ρ := (zero_lt_one.trans_le hR1).trans_le ((le_max_left _ _).trans hρ)
  let L : ℂ → ℂ →L[ℝ] ℂ := fun v => horizontal.comp (fderiv ℝ (fun u : ℂ => s u) v)
  have hL : ∀ v, HasFDerivAt (fun v : ℂ => horizontal (s v)) (L v) v := fun v =>
    horizontal.hasFDerivAt.comp v (hcd.differentiable (by simp) v).hasFDerivAt
  have hmem : ∀ v : ℂ, v ∈ coordinates Z ↔ s v = 0 := fun v => by
    rw [coordinates, Finset.mem_preimage, ← Finset.mem_coe, hZ]
    exact and_iff_right (coe_mem_interior v)
  have hsgn : ∀ v ∈ coordinates Z,
      zeroSign form (fun z => (plane.map z).2) s (v : OnePoint ℂ) = orientationSign (L v) :=
    fun v hv => zeroSign_plane hker' (hcd.differentiable (by simp) v).hasFDerivAt ((hmem v).1 hv)
  have hnd : ∀ v ∈ coordinates Z, planeDet (L v) ≠ 0 := fun v hv h0 => by
    have h3 : orientationSign (L v) = 0 := by simp [orientationSign, h0]
    exact hsign (v : OnePoint ℂ) (Finset.mem_preimage.1 hv) ((hsgn v hv).trans h3)
  have key := hasLogOn_mul_zpow_neg_sum hρ0 (f := fun v : ℂ => horizontal (s v))
    (horizontal.continuous.comp hcd.continuous).continuousOn (coordinates Z)
    (fun v hv => (hR' v (Finset.mem_preimage.1 hv)).trans_le ((le_max_right _ _).trans hρ))
    (fun v _ hv => (hmem v).2 ((eq_zero_iff_horizontal (hker' v)).2 hv)) L
    (fun v hv => ⟨(eq_zero_iff_horizontal (hker' v)).1 ((hmem v).1 hv), hL v, hnd v hv⟩)
  rw [← hsum, sum_coordinates hZi, Finset.sum_congr rfl hsgn]
  refine winding_unique hρ0 key (hlog.congr fun w hw => ?_)
  have hwK : (w : OnePoint ℂ) ∉ K := fun hwK => by
    have := hR w hwK
    rw [mem_sphere_zero_iff_norm.1 hw] at this
    exact ((le_max_left R R').trans hρ).not_gt this
  rw [hout (w : OnePoint ℂ) ⟨coe_mem_interior w, hwK⟩, horizontal_apply]
  rfl

/-- **Only one relative self-intersection number**: the winding of the field. -/
theorem eq_of_hasRelativeIntersection {F : Space3 → Space3} (hF : Continuous F)
    (hker : ∀ p, form p (fun _ => F p) = 0)
    (hne : ∀ p : Space3, radiusSq p = 1 → p 2 = 0 → F p ≠ 0) {j : ℤ} (hj : IsWinding F j) {q : ℤ}
    (h : HasRelativeIntersection form F plane plane q) : q = j := by
  classical
  obtain ⟨-, -, P, hP, hP0, hP', hev⟩ := h
  have hd : ∀ p, HasDerivAt (fun t => P t p) (F p) 0 := fun p => by
    have h1 : HasFDerivAt (fun t => P t p)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (F p)) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hP' p)
    exact h1.hasDerivAt.congr_deriv (show (1 : ℝ) • F p = F p from one_smul ℝ _)
  obtain ⟨ε, ⟨g, S, ⟨hg, K, H, hK, hKi, -, hH, hout⟩, hS, hsign, hsum⟩, hlog⟩ :=
    (hev.and (eventually_hasLogOn_equation hF hker hne hj (contDiff_of_motion hP) hP0 hd)).exists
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
  obtain ⟨ρ, hlogρ, hρ⟩ := (hlog.and (eventually_ge_atTop (max R R'))).exists
  have hρ0 : 0 < ρ := (zero_lt_one.trans_le hR1).trans_le ((le_max_left _ _).trans hρ)
  let pre : ℂ → ℂ := fun v =>
    ((1 + Real.exp (G v).1 : ℝ) : ℂ) * (((G v).2 0 : ℂ) + ((G v).2 1 : ℂ) * Complex.I)
  have hcoord : ∀ v : ℂ, v ∈ coordinates T ↔ equation (G v) = 0 := fun v => by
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
      intersectionSign form plane.map g r.1 r.2 = orientationSign (L v) := by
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
  have hzero : ∀ v ∈ coordinates T,
      equation (G v) = 0 ∧ HasFDerivAt (fun v => equation (G v)) (L v) v ∧ planeDet (L v) ≠ 0 := by
    intro v hv
    obtain ⟨r, hr, hrv⟩ := Finset.mem_image.1 (Finset.mem_preimage.1 hv)
    obtain ⟨v', -, hr', hmeet, hs⟩ := hpair r hr
    obtain rfl : v' = v := OnePoint.coe_injective ((congrArg snd hr').symm.trans hrv)
    refine ⟨(hcoord v').1 hv, ?_, fun h0 => hsign r hr (hs.trans ?_)⟩
    · have he := hasFDerivAt_equation (pre v')
      rw [hmeet] at he
      exact he.comp v' (hG.differentiable (by simp) v').hasFDerivAt
    · simp [orientationSign, h0]
  have key := hasLogOn_mul_zpow_neg_sum hρ0 (f := fun v => equation (G v))
    (contDiff_equation.continuous.comp hG.continuous).continuousOn
    (coordinates T)
    (fun v hv => (hR' v (Finset.mem_preimage.1 hv)).trans_le ((le_max_right _ _).trans hρ))
    (fun v _ hv => (hcoord v).2 hv) L hzero
  have hF' : HasLogOn (fun v : ℂ => equation (G v) * v ^ (-j)) (Metric.sphere 0 ρ) :=
    hlogρ.congr fun v hv => by
      have hvK : (v : OnePoint ℂ) ∉ K := fun hvK => by
        have := hR v hvK
        rw [mem_sphere_zero_iff_norm.1 hv] at this
        exact ((le_max_left R R').trans hρ).not_gt this
      have h1 := hout 1 (right_mem_Icc.2 zero_le_one) (v : OnePoint ℂ) ⟨coe_mem_interior v, hvK⟩
      rw [(hH (v : OnePoint ℂ) (coe_mem_interior v)).2] at h1
      show equation (g (v : OnePoint ℂ)) * _ = _
      rw [h1]
      rfl
  have hcount : q = ∑ v ∈ coordinates T, orientationSign (L v) := by
    rw [← hsum]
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
  rw [hcount, winding_unique hρ0 key hF']

end EmbeddedContact.Hyperboloid

end
