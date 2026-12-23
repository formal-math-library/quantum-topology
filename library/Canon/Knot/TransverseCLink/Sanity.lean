import Canon.Braid.Closure.Sanity
import Canon.Knot.TransverseCLink
import Canon.Knot.Torus.Witnesses.Linking
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.CliffordCurves
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Tests for transverse ℂ-links
-/

noncomputable section

namespace Knot

namespace TransverseCLinkSanity

open scoped Manifold ComplexConjugate ContDiff
open Metric MvPolynomial Complex TransverseCLink


/-! ### The coordinates, the differential and the radial component -/

/-- The coordinates of `ℂ²` are `z = x₀ + i x₁` and `w = x₂ + i x₃`. -/
theorem toC2_apply (x : EuclideanSpace ℝ (Fin 4)) :
    toC2 x 0 = ⟨x 0, x 1⟩ ∧ toC2 x 1 = ⟨x 2, x 3⟩ :=
  ⟨rfl, rfl⟩

/-- The radial component is the inner product of `ℝ⁴`. -/
theorem radial_toC2 (x v : EuclideanSpace ℝ (Fin 4)) :
    radial (toC2 x) (toC2 v) = inner ℝ x v := by
  simp [radial, toC2, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  ring

/-- A point of the sphere has radial component `1` on itself. -/
theorem radial_self (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : radial (toC2 x) (toC2 x) = 1 := by
  rw [radial_toC2, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
  norm_num

theorem radial_add (p v v' : Fin 2 → ℂ) : radial p (v + v') = radial p v + radial p v' := by
  simp [radial, Fin.sum_univ_two]; ring

theorem radial_smul (p v : Fin 2 → ℂ) (r : ℝ) : radial p ((r : ℂ) • v) = r * radial p v := by
  simp [radial, Fin.sum_univ_two]; ring

theorem differential_add (f : MvPolynomial (Fin 2) ℂ) (p v v' : Fin 2 → ℂ) :
    differential f p (v + v') = differential f p v + differential f p v' := by
  simp [differential, mul_add, Finset.sum_add_distrib]

theorem differential_smul (f : MvPolynomial (Fin 2) ℂ) (p v : Fin 2 → ℂ) (c : ℂ) :
    differential f p (c • v) = c * differential f p v := by
  simp [differential, Fin.sum_univ_two]; ring

/-- The differential is the complex derivative of the polynomial function. -/
theorem differential_eq_fderiv (f : MvPolynomial (Fin 2) ℂ) (p v : Fin 2 → ℂ) :
    differential f p v = fderiv ℂ (fun q : Fin 2 → ℂ => eval q f) p v := by
  let D : MvPolynomial (Fin 2) ℂ → ((Fin 2 → ℂ) →L[ℂ] ℂ) := fun g =>
    ∑ j, eval p (pderiv j g) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j
  suffices h : HasFDerivAt (fun q : Fin 2 → ℂ => eval q f) (D f) p by
    rw [h.fderiv]; simp [D, differential]
  induction f using MvPolynomial.induction_on with
  | C a =>
    have e : D (C a) = 0 := by ext u; simp [D]
    rw [e]
    simp only [eval_C]
    exact hasFDerivAt_const (𝕜 := ℂ) a p
  | add g g' hg hg' =>
    have e : D (g + g') = D g + D g' := by ext u; simp [D]; ring
    rw [e]
    simp only [map_add]
    exact hg.fun_add hg'
  | mul_X g i hg =>
    have h := hg.mul (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 2 => ℂ) i p)
    simp only [map_mul, eval_X]
    refine h.congr_fderiv ?_
    ext u
    fin_cases i <;> simp [D, pderiv_X] <;> ring

/-- The differentials of the two coordinates are the two coordinates. -/
theorem differential_X (p v : Fin 2 → ℂ) (j : Fin 2) : differential (X j) p v = v j := by
  fin_cases j <;> simp [differential, Fin.sum_univ_two, pderiv_X]

/-- Transversality says that at every point of the curve on the sphere the differential, restricted
to the vectors tangent to the sphere, is onto `ℂ`. -/
theorem isTransverseToSphere_iff_surjective (f : MvPolynomial (Fin 2) ℂ) :
    IsTransverseToSphere f ↔ ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, eval (toC2 x) f = 0 →
      ∀ c : ℂ, ∃ v, radial (toC2 x) v = 0 ∧ differential f (toC2 x) v = c := by
  constructor
  · intro h x hx c
    obtain ⟨⟨w, hw⟩, v, hv, hr⟩ := h x hx
    set w' := (c / differential f (toC2 x) w) • w with hw'
    refine ⟨w' + ((-radial (toC2 x) w' / radial (toC2 x) v : ℝ) : ℂ) • v, ?_, ?_⟩
    · rw [radial_add, radial_smul, div_mul_cancel₀ _ hr, add_neg_cancel]
    · rw [differential_add, differential_smul _ _ v, hv, mul_zero, add_zero, hw',
        differential_smul, div_mul_cancel₀ _ hw]
  · intro h x hx
    refine ⟨?_, ?_⟩
    · obtain ⟨v, -, hv⟩ := h x hx 1
      exact ⟨v, by simp [hv]⟩
    · obtain ⟨u, hu, hd⟩ := h x hx (differential f (toC2 x) (toC2 x))
      refine ⟨toC2 x + ((-1 : ℝ) : ℂ) • u, ?_, ?_⟩
      · rw [differential_add, differential_smul, hd]; push_cast; ring
      · rw [radial_add, radial_smul, hu, radial_self]; norm_num

/-! ### Transverse ℂ-links run positively along the contact structure -/

/-- At a point of the link, a vector tangent to the curve that points out of the ball. -/
theorem exists_outward {f : MvPolynomial (Fin 2) ℂ} (h : IsTransverseToSphere f) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hx : eval (toC2 x) f = 0) :
    ∃ v, differential f (toC2 x) v = 0 ∧ 0 < radial (toC2 x) v := by
  obtain ⟨-, v, hv, hr⟩ := h x hx
  rcases hr.lt_or_gt with hlt | hgt
  · exact ⟨((-1 : ℝ) : ℂ) • v, by rw [differential_smul, hv, mul_zero],
      by rw [radial_smul]; linarith⟩
  · exact ⟨v, hv, hgt⟩

/-- A component of a link of the sphere is a smooth curve in `ℂ²`. -/
theorem differentiableAt_toC2_comp {m : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (i : Fin m) (t : ℝ) :
    DifferentiableAt ℝ (fun s => toC2 (L i s)) t := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fun s => (L i s).1 :=
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).comp (L.contMDiff i)
  have hd : DifferentiableAt ℝ (fun s => (L i s).1) t :=
    ((contMDiff_iff_contDiff.1 h).differentiable (by simp)) t
  have hk : ∀ k : Fin 4, DifferentiableAt ℝ (fun s => (L i s).1 k) t := fun k =>
    (differentiableAt_euclidean.1 hd) k
  refine differentiableAt_pi.2 fun j => ?_
  have e : ∀ a b : ℝ → ℝ, DifferentiableAt ℝ a t → DifferentiableAt ℝ b t →
      DifferentiableAt ℝ (fun s => (⟨a s, b s⟩ : ℂ)) t := by
    intro a b ha hb
    have : (fun s => (⟨a s, b s⟩ : ℂ)) = fun s => (a s : ℂ) + (b s : ℂ) * I := by
      funext s; apply Complex.ext <;> simp
    rw [this]
    exact (ha.hasDerivAt.ofReal_comp.add
      (hb.hasDerivAt.ofReal_comp.mul_const I)).differentiableAt
  fin_cases j
  · exact e _ _ (hk 0) (hk 1)
  · exact e _ _ (hk 2) (hk 3)

/-- The velocity of a link of the sphere is tangent to the sphere. -/
theorem radial_velocity {m : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (i : Fin m) (t : ℝ) :
    radial (toC2 (L i t)) (deriv (fun s => toC2 (L i s)) t) = 0 := by
  have hd := (differentiableAt_toC2_comp L i t).hasDerivAt
  have hj := fun j : Fin 2 => (hasDerivAt_pi.1 hd) j
  have h1 : HasDerivAt (fun s => radial (toC2 (L i s)) (toC2 (L i s)))
      (∑ j, (conj ((deriv (fun s => toC2 (L i s)) t) j) * toC2 (L i t) j +
        conj (toC2 (L i t) j) * (deriv (fun s => toC2 (L i s)) t) j).re) t :=
    HasDerivAt.fun_sum fun j _ =>
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hj j).star.mul (hj j))
  have h2 := h1.unique (by
    simp only [radial_self]
    exact hasDerivAt_const t (1 : ℝ))
  simp [radial, Fin.sum_univ_two] at h2 ⊢
  linarith

/-- The velocity `τ` of a transverse ℂ-link at its point `p` has `Im ∑ conj pⱼ τⱼ > 0`: the link
is positively transverse to the complex tangencies of the sphere. -/
theorem im_inner_velocity_pos {f : MvPolynomial (Fin 2) ℂ} {m : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsTransverseCLinkOf f L) (i : Fin m) (t : ℝ) :
    0 < (∑ j, conj (toC2 (L i t) j) * deriv (fun s => toC2 (L i s)) t j).im := by
  have hx : eval (toC2 (L i t)) f = 0 := by
    have : L i t ∈ L.carrier := Set.mem_iUnion.2 ⟨i, t, rfl⟩
    rwa [h.carrier_eq] at this
  obtain ⟨v, hv, hr⟩ := exists_outward h.transverse (L i t) hx
  obtain ⟨a, b, hb, hab⟩ := h.boundary_orientation i t v hv hr
  have h0 := radial_velocity L i t
  rw [hab] at h0 ⊢
  set p := toC2 (L i t) with hp
  have hS : (∑ j, conj (p j) * (((a : ℂ) + b * I) • v) j) =
      ((a : ℂ) + b * I) * ∑ j, conj (p j) * v j := by
    simp [Fin.sum_univ_two]; ring
  have hre : ∀ u : Fin 2 → ℂ, radial p u = (∑ j, conj (p j) * u j).re := fun u => by
    simp [radial, Fin.sum_univ_two]
  rw [hre, hS] at h0
  rw [hS]
  rw [hre] at hr
  generalize (∑ j, conj (p j) * v j) = S at h0 hr ⊢
  simp at h0 ⊢
  have hbs : b * S.im = a * S.re := by linarith
  have key : 0 < b * (a * S.im + b * S.re) := by
    have : b * (a * S.im + b * S.re) = (a ^ 2 + b ^ 2) * S.re := by
      linear_combination a * hbs
    rw [this]
    positivity
  exact pos_of_mul_pos_right key hb.le

/-! ### The curves of the coordinate circles -/

/-- The point `e^{it}` in coordinates moves with velocity `i e^{it}`. -/
theorem hasDerivAt_circle (t : ℝ) :
    HasDerivAt (fun s => (⟨Real.cos s, Real.sin s⟩ : ℂ))
      (I * ⟨Real.cos t, Real.sin t⟩) t := by
  have e : (fun s => (⟨Real.cos s, Real.sin s⟩ : ℂ)) =
      fun s => ((Real.cos s : ℝ) : ℂ) + ((Real.sin s : ℝ) : ℂ) * I := by
    funext s
    exact Complex.mk_eq_add_mul_I _ _
  rw [e]
  refine ((Real.hasDerivAt_cos t).ofReal_comp.add
    ((Real.hasDerivAt_sin t).ofReal_comp.mul_const I)).congr_deriv ?_
  rw [Complex.mk_eq_add_mul_I]
  push_cast
  ring_nf
  simp [I_sq]

/-- A vector on a complex line with positive radial component is turned into `i` times the point
by a factor `a + b i` with `b > 0`. -/
theorem exists_coefficient (u v : ℂ) (hr : 0 < (conj u * v).re) :
    ∃ a b : ℝ, 0 < b ∧ I * u = ((a : ℂ) + b * I) * v := by
  have hv : v ≠ 0 := by rintro rfl; simp at hr
  refine ⟨(I * u / v).re, (I * u / v).im, ?_, ?_⟩
  · have hn : 0 < normSq v := normSq_pos.2 hv
    rw [div_im]
    simp at hr ⊢
    exact div_lt_div_of_pos_right (by linarith) hn
  · rw [re_add_im, div_mul_cancel₀ _ hv]

/-- The great circle `w = 0`, run counterclockwise, is the transverse ℂ-link of `w`. -/
theorem isTransverseCLinkOf_unknot : IsTransverseCLinkOf (X 1) unknot.toSphere := by
  have hc : ∀ t, toC2 (unknot.toSphere 0 t) = ![⟨Real.cos t, Real.sin t⟩, 0] := fun t => by
    rw [Link.coe_unknot_toSphere_apply]
    funext j; fin_cases j <;> apply Complex.ext <;> simp [toC2]
  have hd : ∀ p v, differential (X 1) p v = v 1 := fun p v => by
    simp [differential, Fin.sum_univ_two, pderiv_X]
  refine ⟨fun c h => ?_, fun x hx => ⟨⟨![0, 1], by simp [hd]⟩, ?_⟩, ?_, ?_⟩
  · have := congrArg (pderiv 1) h
    simp [pderiv_X] at this
  · refine ⟨![toC2 x 0, 0], by simp [hd], ?_⟩
    have h1 : toC2 x 1 = 0 := by simpa using hx
    have h := radial_self x
    simp [radial, Fin.sum_univ_two, h1] at h ⊢
    linarith
  · ext x
    simp only [Link.carrier, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq, eval_X]
    constructor
    · rintro ⟨i, t, rfl⟩
      rw [Subsingleton.elim i 0, hc]
      simp
    · intro h1
      have h2 : x.1 2 = 0 := congrArg Complex.re h1
      have h3 : x.1 3 = 0 := congrArg Complex.im h1
      have hs := sum_sq_apply_sphere x
      rw [h2, h3] at hs
      refine ⟨0, Complex.arg ⟨x.1 0, x.1 1⟩, Subtype.ext ?_⟩
      rw [Link.coe_unknot_toSphere_apply]
      have hn : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, normSq_mk, Real.sqrt_eq_one]
        nlinarith
      have hne : (⟨x.1 0, x.1 1⟩ : ℂ) ≠ 0 := by intro h; simp [h] at hn
      ext k
      fin_cases k <;> simp [Complex.cos_arg hne, Complex.sin_arg, hn, h2, h3]
  · intro i t v hv hr
    rw [Subsingleton.elim i 0] at hr ⊢
    rw [hd] at hv
    rw [hc] at hr
    simp [radial, Fin.sum_univ_two, hv] at hr
    obtain ⟨a, b, hb, hab⟩ := exists_coefficient ⟨Real.cos t, Real.sin t⟩ (v 0)
      (by simpa using hr)
    refine ⟨a, b, hb, ?_⟩
    have hderiv : HasDerivAt (fun s => toC2 (unknot.toSphere 0 s))
        ![I * ⟨Real.cos t, Real.sin t⟩, 0] t := by
      simp only [hc]
      refine hasDerivAt_pi.2 fun j => ?_
      fin_cases j
      · simpa using hasDerivAt_circle t
      · simpa using hasDerivAt_const t (0 : ℂ)
    rw [hderiv.deriv]
    funext j
    fin_cases j <;> simp [hv, hab]

/-- The great circle is a transverse ℂ-link. -/
theorem isTransverseCLink_unknot : IsTransverseCLink unknot.toSphere :=
  ⟨X 1, isTransverseCLinkOf_unknot⟩

/-- The great circle with the clockwise orientation is not a transverse ℂ-link of any polynomial. -/
theorem not_isTransverseCLink_unknot_reverse : ¬ IsTransverseCLink unknot.toSphere.reverse := by
  rintro ⟨f, hf⟩
  have h := im_inner_velocity_pos hf 0 0
  have hfun : (fun s => toC2 (unknot.toSphere.reverse 0 s)) =
      fun s => ![(⟨Real.cos (-s), Real.sin (-s)⟩ : ℂ), 0] := by
    funext s
    show toC2 (unknot.toSphere 0 (-s)) = _
    rw [Link.coe_unknot_toSphere_apply]
    funext j; fin_cases j <;> apply Complex.ext <;> simp [toC2]
  have hderiv : HasDerivAt (fun s => toC2 (unknot.toSphere.reverse 0 s)) ![-I, 0] 0 := by
    rw [hfun]
    refine hasDerivAt_pi.2 fun j => ?_
    fin_cases j
    · have := (hasDerivAt_circle (-0)).scomp (0 : ℝ) (hasDerivAt_neg 0)
      simpa [Function.comp_def, show (⟨1, 0⟩ : ℂ) = 1 from rfl] using this
    · simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  have h0 : toC2 (unknot.toSphere.reverse 0 0) = ![1, 0] := by
    rw [congrFun hfun 0]
    funext j; fin_cases j <;> simp [Complex.ext_iff]
  rw [h0, hderiv.deriv] at h
  simp [Fin.sum_univ_two] at h
  linarith

/-- The great circle `w = 0` is not the link of `z`: it is not the zero set of `z` on the sphere. -/
theorem not_isTransverseCLinkOf_other_circle : ¬ IsTransverseCLinkOf (X 0) unknot.toSphere := by
  intro h
  have hm : unknot.toSphere 0 0 ∈ unknot.toSphere.carrier := Set.mem_iUnion.2 ⟨0, 0, rfl⟩
  rw [h.carrier_eq, Set.mem_ofPred_eq, Link.coe_unknot_toSphere_apply] at hm
  simp [toC2, Complex.ext_iff] at hm

/-- The link without components is not the link of `w`, whose zero set meets the sphere. -/
theorem not_isTransverseCLinkOf_empty
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    ¬ IsTransverseCLinkOf (X 1) L := by
  intro h
  let x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨!₂[1, 0, 0, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]⟩
  have hx : x ∈ L.carrier := by
    rw [h.carrier_eq]
    simp [x, toC2, Complex.ext_iff]
  simp [Link.carrier] at hx

/-- The link without components is a transverse ℂ-link: the line `z = 2` misses the sphere. -/
theorem isTransverseCLink_empty
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) : IsTransverseCLink L := by
  have hne : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      eval (toC2 x) (X 0 - C 2) ≠ 0 := fun x hx => by
    have hs := sum_sq_apply_sphere x
    have h0 : x.1 0 = 2 := by
      simpa [toC2] using congrArg Complex.re (sub_eq_zero.1 (by simpa using hx) : toC2 x 0 = 2)
    rw [h0] at hs
    nlinarith [sq_nonneg (x.1 1), sq_nonneg (x.1 2), sq_nonneg (x.1 3)]
  refine ⟨X 0 - C 2, fun c h => ?_, fun x hx => absurd hx (hne x), ?_, fun i => i.elim0⟩
  · have := congrArg (pderiv 0) h
    simp [pderiv_X] at this
  · ext x
    simpa [Link.carrier] using hne x

/-! ### The Hopf link of `zw` -/

/-- The two coordinate circles, both counterclockwise, are the transverse ℂ-link of `zw`, a curve
with a singular point inside the ball. -/
theorem isTransverseCLinkOf_hopf :
    IsTransverseCLinkOf (X 0 * X 1) TorusHopf.coordinateHopf := by
  have hd : ∀ p v, differential (X 0 * X 1) p v = p 1 * v 0 + p 0 * v 1 := fun p v => by
    simp [differential, Fin.sum_univ_two, pderiv_X]
  have hc0 : ∀ t, toC2 (TorusHopf.coordinateHopf 0 t) = ![⟨Real.cos t, Real.sin t⟩, 0] :=
    fun t => by
      rw [TorusHopf.coordinateHopf_zero]
      funext j; fin_cases j <;> apply Complex.ext <;> simp [toC2]
  have hc1 : ∀ t, toC2 (TorusHopf.coordinateHopf 1 t) = ![0, ⟨Real.cos t, Real.sin t⟩] :=
    fun t => by
      rw [TorusHopf.coordinateHopf_one]
      funext j; fin_cases j <;> apply Complex.ext <;> simp [toC2]
  refine ⟨fun c h => ?_, fun x hx => ?_, ?_, ?_⟩
  · have h1 := congrArg (eval ![(1 : ℂ), 1]) h
    have h2 := congrArg (eval ![(0 : ℂ), 0]) h
    simp at h1 h2
    exact one_ne_zero (h1.trans h2.symm)
  · have h := radial_self x
    simp at hx
    rcases hx with hz | hw
    · simp [radial, Fin.sum_univ_two, hz] at h
      refine ⟨⟨![1, 0], ?_⟩, ![0, toC2 x 1], ?_, ?_⟩
      · simp [hd]
        intro h1
        simp [h1] at h
      · simp [hd, hz]
      · simp [radial, Fin.sum_univ_two]
        linarith
    · simp [radial, Fin.sum_univ_two, hw] at h
      refine ⟨⟨![0, 1], ?_⟩, ![toC2 x 0, 0], ?_, ?_⟩
      · simp [hd]
        intro h1
        simp [h1] at h
      · simp [hd, hw]
      · simp [radial, Fin.sum_univ_two]
        linarith
  · ext x
    simp only [Link.carrier, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq, map_mul, eval_X,
      mul_eq_zero]
    have hs := sum_sq_apply_sphere x
    constructor
    · rintro ⟨i, t, rfl⟩
      fin_cases i <;> simp [hc0, hc1]
    · rintro (hz | hw)
      · have h0 : x.1 0 = 0 := congrArg Complex.re hz
        have h1 : x.1 1 = 0 := congrArg Complex.im hz
        rw [h0, h1] at hs
        refine ⟨1, Complex.arg ⟨x.1 2, x.1 3⟩, Subtype.ext ?_⟩
        rw [TorusHopf.coordinateHopf_one]
        have hn : ‖(⟨x.1 2, x.1 3⟩ : ℂ)‖ = 1 := by
          rw [Complex.norm_def, normSq_mk, Real.sqrt_eq_one]
          nlinarith
        have hne : (⟨x.1 2, x.1 3⟩ : ℂ) ≠ 0 := by intro h; simp [h] at hn
        ext k
        fin_cases k <;> simp [Complex.cos_arg hne, Complex.sin_arg, hn, h0, h1]
      · have h2 : x.1 2 = 0 := congrArg Complex.re hw
        have h3 : x.1 3 = 0 := congrArg Complex.im hw
        rw [h2, h3] at hs
        refine ⟨0, Complex.arg ⟨x.1 0, x.1 1⟩, Subtype.ext ?_⟩
        rw [TorusHopf.coordinateHopf_zero]
        have hn : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ = 1 := by
          rw [Complex.norm_def, normSq_mk, Real.sqrt_eq_one]
          nlinarith
        have hne : (⟨x.1 0, x.1 1⟩ : ℂ) ≠ 0 := by intro h; simp [h] at hn
        ext k
        fin_cases k <;> simp [Complex.cos_arg hne, Complex.sin_arg, hn, h2, h3]
  · intro i t v hv hr
    have hne : (⟨Real.cos t, Real.sin t⟩ : ℂ) ≠ 0 := by
      intro h
      have := Real.sin_sq_add_cos_sq t
      simp [Complex.ext_iff] at h
      simp [h] at this
    fin_cases i
    · simp [hd, hc0, hne] at hv
      simp [radial, Fin.sum_univ_two, hc0, hv] at hr
      obtain ⟨a, b, hb, hab⟩ := exists_coefficient ⟨Real.cos t, Real.sin t⟩ (v 0)
        (by simpa using hr)
      refine ⟨a, b, hb, ?_⟩
      have hderiv : HasDerivAt (fun s => toC2 (TorusHopf.coordinateHopf 0 s))
          ![I * ⟨Real.cos t, Real.sin t⟩, 0] t := by
        simp only [hc0]
        refine hasDerivAt_pi.2 fun j => ?_
        fin_cases j
        · simpa using hasDerivAt_circle t
        · simpa using hasDerivAt_const t (0 : ℂ)
      refine hderiv.deriv.trans ?_
      funext j
      fin_cases j <;> simp [hv, hab]
    · simp [hd, hc1, hne] at hv
      simp [radial, Fin.sum_univ_two, hc1, hv] at hr
      obtain ⟨a, b, hb, hab⟩ := exists_coefficient ⟨Real.cos t, Real.sin t⟩ (v 1)
        (by simpa using hr)
      refine ⟨a, b, hb, ?_⟩
      have hderiv : HasDerivAt (fun s => toC2 (TorusHopf.coordinateHopf 1 s))
          ![0, I * ⟨Real.cos t, Real.sin t⟩] t := by
        simp only [hc1]
        refine hasDerivAt_pi.2 fun j => ?_
        fin_cases j
        · simpa using hasDerivAt_const t (0 : ℂ)
        · simpa using hasDerivAt_circle t
      refine hderiv.deriv.trans ?_
      funext j
      fin_cases j <;> simp [hv, hab]

/-- The transverse ℂ-link of `zw` is the positive Hopf link. -/
theorem sphereLinkingNumber_hopf :
    IsTransverseCLinkOf (X 0 * X 1) TorusHopf.coordinateHopf ∧
      TorusHopf.coordinateHopf.sphereLinkingNumber 0 1 = 1 :=
  ⟨isTransverseCLinkOf_hopf, TorusHopf.sphereLinkingNumber_coordinateHopf⟩

/-- Some transverse ℂ-links have two components: the Hopf link of `zw` is one. -/
theorem exists_isTransverseCLink_two_components :
    ∃ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2, IsTransverseCLink L :=
  ⟨TorusHopf.coordinateHopf, X 0 * X 1, isTransverseCLinkOf_hopf⟩

/-- The linking number of the link of `zw` agrees with that of every closure of `σ₀²`: a generator
of the braid group closes to a crossing that is positive for the orientation of `S³ = ∂B⁴`. -/
theorem sphereLinkingNumber_hopf_eq_closure
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
    (hK : Braid.IsClosure (Braid.BraidGroup.σ 0 ^ 2 : Braid.BraidGroup 2) K) :
    K.toSphere.sphereLinkingNumber 0 1 =
      TorusHopf.coordinateHopf.sphereLinkingNumber 0 1 := by
  rw [TorusHopf.sphereLinkingNumber_coordinateHopf, Link.sphereLinkingNumber_toSphere]
  exact Braid.ClosureSanity.linkingNumber_of_isClosure_sq hK

/-! ### Curves that are not transverse -/

/-- The hyperbola `2zw = 1` meets the sphere in a circle along which it is tangent to it. -/
theorem not_isTransverseToSphere_hyperbola :
    ¬ IsTransverseToSphere (C 2 * (X 0 * X 1) - 1) := by
  intro h
  set r : ℝ := Real.sqrt (1 / 2) with hrdef
  have hr : r * r = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  let x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨!₂[r, 0, r, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_four]
    nlinarith⟩
  have hx : toC2 x = ![(r : ℂ), (r : ℂ)] := by
    funext j; fin_cases j <;> apply Complex.ext <;> simp [x, toC2]
  have h2 : (r : ℂ) * r = 1 / 2 := by rw [← Complex.ofReal_mul, hr]; norm_num
  obtain ⟨-, v, hv, hne⟩ := h x (by simp [hx, h2])
  apply hne
  have hrne : (r : ℂ) ≠ 0 := by intro h0; simp [h0] at h2
  simp [differential, Fin.sum_univ_two, pderiv_X, hx] at hv
  have hsum : v 0 + v 1 = 0 := by
    have : (2 * (r : ℂ)) * (v 0 + v 1) = 0 := by linear_combination hv
    simpa [hrne] using this
  have hre := congrArg Complex.re hsum
  simp at hre
  simp [radial, Fin.sum_univ_two, hx]
  linear_combination r * hre

/-- So the hyperbola `2zw = 1` has no transverse ℂ-link, with either orientation of its circle. -/
theorem not_isTransverseCLinkOf_hyperbola {m : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ¬ IsTransverseCLinkOf (C 2 * (X 0 * X 1) - 1) L := fun h =>
  not_isTransverseToSphere_hyperbola h.transverse

/-- A line tangent to the sphere is not transverse to it. -/
theorem not_isTransverseToSphere_tangentLine : ¬ IsTransverseToSphere (X 0 - 1) := by
  intro h
  let x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨!₂[1, 0, 0, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]⟩
  obtain ⟨-, v, hv, hne⟩ := h x (by simp [x, toC2, Complex.ext_iff])
  apply hne
  simp [differential, Fin.sum_univ_two, pderiv_X] at hv
  simp [radial, Fin.sum_univ_two, x, toC2, hv]

/-- The zero polynomial is not transverse to the sphere. -/
theorem not_isTransverseToSphere_zero : ¬ IsTransverseToSphere 0 := by
  intro h
  let x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨!₂[1, 0, 0, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]⟩
  obtain ⟨⟨v, hv⟩, -⟩ := h x (by simp)
  simp [differential] at hv

/-- Constants cut out no transverse ℂ-link. -/
theorem not_isTransverseCLinkOf_const (c : ℂ) {m : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ¬ IsTransverseCLinkOf (C c) L := fun h => h.nonconstant c rfl

end TransverseCLinkSanity

end Knot

end
