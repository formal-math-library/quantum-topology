/-
Tests for the class of an open book through its two-handle.
-/
import Canon.HeegaardFloer.ContactClass.Cobordism
import Canon.FloerAnalysis.Naturality.IntegralLift.Sanity
import Canon.FloerAnalysis.TurnedTwoHandle.Sanity
import Canon.Lemmas.ContactCurves.CobordismReduction
import Canon.Lemmas.FloerTheory.ContactIsotopy.Supporting
import Canon.Lemmas.FloerTheory.ContactIndependenceTests.GenusDomain
import Canon.Lemmas.FloerTheory.UnknotSurgery
import Canon.Lemmas.FloerTheory.UnknotSurgeryNormal
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.HeegaardFloer.FlavourValues
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.PageFramedBook
import Canon.Lemmas.FurtherNotions.ContactClass.UniqueClass
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.DualTube
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic

/-!
# Tests for the cobordism class

The canonical class is that of every positive normal field of the fibres; on the surgery on the
great circle it is not that of their negatives.

In a model with group `ℤ` reduced modulo two the identity carries the classes `± 1` to the class
`1` and to nothing else, the zero map gives `0`, and without a class to start from, or where two
values arise, there is nothing.

On the sphere the generator reduces modulo two to a class that is not zero and to it alone, and
its double to zero alone: reduction is the map from the integers to the integers modulo two.

The standard closed surfaces of genus two and three are fibres of the kind asked for, the spheres
and tori are not; so the surgery on the great circle, whose fibres are spheres, has no cobordism
class, in agreement with the source's restriction to genus at least two.

The cobordism class is one class, for all systems of orientations: it is the value of every map of
the triple at every reduction of a homogeneous class that generates the plus group.  Where the
signed counts give complexes with infinite cyclic plus groups, as at generic paths, these classes
have one reduction modulo two, and its image is the cobordism class.  Every additive lift of the
triangle map carries such a class to one that reduces to it.  Isotopic contact structures have the
same classes, and a form that is no positive contact form has none.

A map to the plane has a surgery on a knot framed by its level sets exactly if it is an open book
with this binding and the base point is off the knot.

The zero surgery on the great circle of the three-sphere with the disc pages is a surgery on a
binding: the trace of the unknot, the circle factor of `S² × S¹` as the continued fibration and
the rotation of that factor as the normal field.  For a map of modulus two there is no surgery, and
a constant map on `S² × S¹` does not continue the pages.

On the line `t ↦ exp (i t)` continues itself over the interval `[0, 1]`, and any map that differs
from it on the interval alone; a map with other values outside, one of another modulus, a
constant and the winding by the angle `t + t |t|`, which is not smooth, do not.  The field `1`
crosses its fibres
positively, the field `-1` does not.
-/

namespace HeegaardFloer

namespace CobordismClassSanity

/-- The classes `± 1` reduce to `1`, which the identity fixes: it is the only class. -/
theorem model_values (e : ZMod 2) :
    IsCobordismClass.model (fun (_ : Unit) (h : ℤ) => h = 1 ∨ h = -1)
        (fun _ (h : ℤ) (g : ZMod 2) => (h : ZMod 2) = g) (fun f => f = id) () e ↔ e = 1 := by
  constructor
  · rintro ⟨-, H⟩
    exact (H () 1 1 id (Or.inl rfl) Int.cast_one rfl).symm
  · rintro rfl
    refine ⟨⟨1, 1, id, Or.inl rfl, Int.cast_one, rfl⟩, ?_⟩
    rintro - h g m hh rfl rfl
    rcases hh with rfl | rfl <;> simp

/-- The zero map gives zero alone, and without a class to start from there is nothing. -/
theorem model_zero (e : ZMod 2) :
    (IsCobordismClass.model (fun (_ : Unit) (h : ℤ) => h = 1)
        (fun _ (h : ℤ) (g : ZMod 2) => (h : ZMod 2) = g) (fun f => f = 0) () e ↔ e = 0) ∧
      ¬ IsCobordismClass.model (fun (_ : Unit) (_ : ℤ) => False) (fun _ _ (_ : ZMod 2) => True)
        (fun _ => True) () e := by
  refine ⟨⟨fun ⟨_, H⟩ => (H () 1 1 0 rfl Int.cast_one rfl).symm, ?_⟩,
    fun ⟨⟨_, _, _, h, _⟩, _⟩ => h⟩
  rintro rfl
  exact ⟨⟨1, 1, 0, rfl, Int.cast_one, rfl⟩, fun _ _ _ _ _ _ hm => hm ▸ rfl⟩

/-- Where two values arise there is no class: with the identity and the zero map, and with a second
system whose class reduces to zero. -/
theorem not_model_of_two_values (e : ZMod 2) :
    ¬ IsCobordismClass.model (fun (_ : Unit) (h : ℤ) => h = 1)
        (fun _ (h : ℤ) (g : ZMod 2) => (h : ZMod 2) = g) (fun f => f = id ∨ f = 0) () e ∧
      ¬ IsCobordismClass.model (fun (i : Bool) (h : ℤ) => h = if i then 1 else 2)
        (fun _ (h : ℤ) (g : ZMod 2) => (h : ZMod 2) = g) (fun f => f = id) true e := by
  constructor
  · rintro ⟨-, H⟩
    exact one_ne_zero ((H () 1 1 id rfl Int.cast_one (Or.inl rfl)).trans
      (H () 1 1 0 rfl Int.cast_one (Or.inr rfl)).symm)
  · rintro ⟨-, H⟩
    exact one_ne_zero ((H true 1 1 id rfl Int.cast_one rfl).trans
      (H false 2 0 id rfl (by decide) rfl).symm)

open scoped Manifold ContDiff

/-- The winding of the line on the circle. -/
noncomputable def wind (t : ℝ) : ℂ := Complex.exp (Complex.I * t)

/-- Its derivative. -/
theorem hasDerivAt_wind (t : ℝ) : HasDerivAt wind (wind t * Complex.I) t := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).cexp
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at h
  exact h

/-- Example and non-examples of an extended fibration on the line. -/
theorem isExtendedFibration_values :
    IsExtendedFibration.model 𝓘(ℝ, ℝ) id id (Set.Icc (0 : ℝ) 1) wind wind ∧
      ¬ IsExtendedFibration.model 𝓘(ℝ, ℝ) id id (Set.Icc (0 : ℝ) 1) (fun t => -wind t) wind ∧
      ¬ IsExtendedFibration.model 𝓘(ℝ, ℝ) id id (Set.Icc (0 : ℝ) 1) (fun t => 2 * wind t)
        (fun t => 2 * wind t) ∧
      ¬ IsExtendedFibration.model 𝓘(ℝ, ℝ) id id (Set.univ : Set ℝ) wind (fun _ => (1 : ℂ)) := by
  have hn : ∀ t, ‖wind t‖ = 1 := fun t => Complex.norm_exp_I_mul_ofReal t
  refine ⟨⟨contMDiff_iff_contDiff.2
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp, fun t => ⟨hn t, fun h => ?_⟩,
    fun x _ x₀ h => congrArg wind h⟩, ?_, ?_, ?_⟩
  · rw [mfderiv_eq_fderiv] at h
    have hz : deriv wind t = 0 := by
      rw [← fderiv_apply_one_eq_deriv]
      exact DFunLike.congr_fun h (1 : ℝ)
    rw [(hasDerivAt_wind t).deriv] at hz
    exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero hz
  · rintro ⟨-, -, h⟩
    have h2 := h 2 (by norm_num) 2 rfl
    have hw : wind 2 = 0 := by linear_combination h2 / 2
    simp [wind] at hw
  · rintro ⟨-, h, -⟩
    have := (h 0).1
    rw [norm_mul, hn] at this
    norm_num at this
  · rintro ⟨-, h, -⟩
    exact (h 0).2 mfderiv_const

/-- The derivative of `t ↦ t |t|`. -/
theorem hasDerivAt_mul_abs (t : ℝ) : HasDerivAt (fun s : ℝ => s * |s|) (2 * |t|) t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · refine ((hasDerivAt_pow 2 t).neg.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [gt_mem_nhds h] with s hs
      rw [abs_of_neg hs, Pi.neg_apply]
      ring
    · rw [abs_of_neg h]
      ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, sub_zero, abs_zero, mul_zero, smul_eq_mul]
    refine (continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds |>.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [inv_mul_cancel_left₀ hs]
  · refine ((hasDerivAt_pow 2 t).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds h] with s hs
      rw [abs_of_pos hs]
      ring
    · rw [abs_of_pos h]
      ring

/-- The line wound on the circle by the angle `t + t |t|`, whose speed has a corner at zero. -/
noncomputable def bentWind (t : ℝ) : ℂ := wind (t + t * |t|)

/-- The derivative of that winding. -/
theorem hasDerivAt_bentWind (t : ℝ) :
    HasDerivAt bentWind (((1 + 2 * |t| : ℝ) : ℂ) * (bentWind t * Complex.I)) t :=
  (hasDerivAt_wind _).scomp t ((hasDerivAt_id t).add (hasDerivAt_mul_abs t))

/-- A map to the circle without critical points does not continue the pages if it is not smooth. -/
theorem not_isExtendedFibration_bentWind (S : Set ℝ) (π : ℝ → ℂ) :
    ¬ IsExtendedFibration.model 𝓘(ℝ, ℝ) id id S π bentWind := by
  rintro ⟨h, -⟩
  have h1 : Differentiable ℝ (deriv bentWind) :=
    ((contDiff_infty_iff_deriv.1 (contMDiff_iff_contDiff.1 h)).2).differentiable (by simp)
  have h2 : deriv bentWind = fun t : ℝ => ((1 + 2 * |t| : ℝ) : ℂ) * (bentWind t * Complex.I) :=
    funext fun t => (hasDerivAt_bentWind t).deriv
  have h3 : ∀ t, bentWind t * Complex.I ≠ 0 := fun t =>
    mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero
  have h4 : DifferentiableAt ℝ (fun t : ℝ => deriv bentWind t / (bentWind t * Complex.I)) 0 :=
    (h1 0).div ((hasDerivAt_bentWind 0).differentiableAt.mul_const _) (h3 0)
  have h5 : (fun t : ℝ => deriv bentWind t / (bentWind t * Complex.I)) =
      fun t : ℝ => ((1 + 2 * |t| : ℝ) : ℂ) := funext fun t => by
    rw [h2]
    exact mul_div_cancel_right₀ _ (h3 t)
  rw [h5] at h4
  have h6 : DifferentiableAt ℝ (fun t : ℝ => 1 + 2 * |t|) 0 :=
    (Complex.reCLM.differentiableAt.comp 0 h4)
  have h7 := (h6.sub_const 1).const_mul (1 / 2)
  exact not_differentiableAt_abs_zero (by simpa using h7)

/-- The field `1` is positive for the winding of the line and `-1` is not. -/
theorem isPositive_values :
    BindingSurgery.IsPositive 𝓘(ℝ, ℝ) wind (fun _ => (1 : ℝ)) ∧
      ¬ BindingSurgery.IsPositive 𝓘(ℝ, ℝ) wind (fun _ => (-1 : ℝ)) := by
  have hd : ∀ t, (show ℂ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) wind t (1 : ℝ)) = wind t * Complex.I :=
    fun t => by
      have h : fderiv ℝ wind t (1 : ℝ) = wind t * Complex.I :=
        fderiv_apply_one_eq_deriv.trans (hasDerivAt_wind t).deriv
      rw [mfderiv_eq_fderiv]
      exact h
  have hp : ∀ t, (starRingEnd ℂ (wind t) * (wind t * Complex.I)).im = 1 := fun t => by
    rw [← mul_assoc, Complex.conj_mul', show ‖wind t‖ = 1 from Complex.norm_exp_I_mul_ofReal t]
    simp
  refine ⟨fun t => ?_, fun h => ?_⟩
  · simp only [hd, hp]
    norm_num
  · have h0 := h 0
    simp only [show ∀ t, (show ℂ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) wind t (-1 : ℝ)) =
      -(wind t * Complex.I) from fun t => by rw [← hd t]; exact map_neg _ _] at h0
    rw [mul_neg, Complex.neg_im, hp] at h0
    norm_num at h0

/-- The values on the solid torus are of no importance for the continuation. -/
theorem isExtendedFibration_inside :
    IsExtendedFibration.model 𝓘(ℝ, ℝ) id id (Set.Icc (0 : ℝ) 1)
      ((Set.Icc (0 : ℝ) 1)ᶜ.indicator wind) wind := by
  refine ⟨isExtendedFibration_values.1.1, isExtendedFibration_values.1.2.1, fun x hx x₀ h => ?_⟩
  obtain rfl : x₀ = x := h
  exact (Set.indicator_of_mem hx _).symm

section Surgery

open Set Filter Knot.Tube
open scoped Topology

variable {X : FloerAnalysis.BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
  {π : X.carrier → ℂ}

/-- In a page framed tube the map to the circle is a submersion off the knot. -/
theorem isSubmersion_of_isPageFramed {T : Knot.Tube K} (hT : Manifold3.IsPageFramed K π T)
    {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π (T 0 p) ∧ ‖π (T 0 p)‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (T 0 p) ≠ 0 := by
  have hn : (‖p.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp)
  have hsm : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π (T 0 p) :=
    Manifold.contMDiffAt_of_comp_eventuallyEq (f' := fun q : ℝ × ℂ => q.2 * (‖q.2‖ : ℂ)⁻¹)
      (by simp) (T.contMDiff_self 0 _) (T.mfderiv_self_bijective 0 _)
      (contDiffAt_snd.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp p
        (contDiffAt_snd.norm ℝ hp)).inv hn)).contMDiffAt
      ((continuousAt_snd.eventually_ne hp).mono fun q hq =>
        (hT 0 q.1 q.2 hq).trans (div_eq_mul_inv _ _))
  refine ⟨hsm, ?_, fun h0 => ?_⟩
  · rw [hT 0 p.1 p.2 hp, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hp)]
  · let γ : ℝ → ℝ × ℂ := fun s => (p.1, Complex.exp (s * Complex.I) * p.2)
    have hγ : ContDiff ℝ ∞ γ := contDiff_const.prodMk
      (((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).mul contDiff_const)
    have h1 : γ 0 = p := by simp [γ]
    have hπ : π ∘ (T 0 ∘ γ) = fun s : ℝ => Complex.exp (s * Complex.I) * (p.2 / (‖p.2‖ : ℂ)) := by
      funext s
      rw [Function.comp_apply, Function.comp_apply,
        hT 0 _ _ (mul_ne_zero (Complex.exp_ne_zero _) hp), norm_mul, Complex.norm_exp_ofReal_mul_I,
        one_mul, mul_div_assoc]
    have hd : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) * (p.2 / (‖p.2‖ : ℂ)))
        (Complex.exp ((0 : ℝ) * Complex.I) * (1 * Complex.I) * (p.2 / (‖p.2‖ : ℂ))) 0 :=
      ((Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).cexp).mul_const _
    have h := mfderiv_comp_apply (I' := 𝓡 3) (0 : ℝ) (g := π) (f := T 0 ∘ γ)
      (by rw [Function.comp_apply, h1]; exact hsm.mdifferentiableAt (by simp))
      (((T.contMDiff_self 0).comp hγ.contMDiff).mdifferentiableAt (by simp)) (1 : ℝ)
    rw [hπ, mfderiv_eq_fderiv, Function.comp_apply, h1, h0] at h
    exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (by simp)) (div_ne_zero hp hn)
      (hd.deriv.symm.trans h)

/-- **The maps with a surgery are the open books**: there is a surgery on `K` framed by the level
sets of `π` exactly if `π` is an open book with binding `K` and the base point is off `K`. -/
theorem nonempty_bindingSurgery_iff :
    Nonempty (BindingSurgery X K π) ↔
      Manifold3.IsSupportingOpenBook.IsOpenBook X.orientation K π ∧
        X.basepoint ∉ range (K 0) := by
  refine ⟨?_, fun h => FurtherProofs.ContactClass.nonempty_bindingSurgery h.1 h.2⟩
  rintro ⟨S⟩
  obtain ⟨D, hD⟩ := FurtherProofs.ContactClass.exists_dualTube_of_isTwoHandle S.isTwoHandle
  refine ⟨FurtherTheorems.ZeroSurgery.isOpenBook_of_isPageFramed S.isTwoHandle.1 (fun x hx => ?_)
    S.tube.2, fun h => S.isTwoHandle.2.1 ?_⟩
  · have hx0 : x ∉ range (K 0) := fun h => hx (mem_iUnion.2 ⟨0, h⟩)
    by_cases hT : x ∈ S.tube.1.closedTube
    · obtain ⟨p, -, rfl⟩ := S.tube.1.mem_closedTube_iff_one.1 hT
      exact isSubmersion_of_isPageFramed S.tube.2 fun h =>
        hx0 (S.tube.1.apply_mem_range_core_iff.2 h)
    · obtain ⟨y, rfl⟩ := D.toBase.surjective x
      have hK : y ∉ range (D.knot 0) := fun h => hx0 ((D.toBase_mem_core_iff y).2 h)
      have he : ∀ᶠ z in 𝓝 y, π (D.toBase z) = S.fibration z := by
        filter_upwards [(D.contMDiffAt_toBase y hK).continuousAt.preimage_mem_nhds
          (S.tube.1.isClosed_closedTube.isOpen_compl.mem_nhds hT)] with z hz
        exact (S.isExtended.2.2 _ hz _ (hD z hz)).symm
      have hl := D.isLocalDiffeomorphAt_toBase hK
      have hsm := Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (D.contMDiffAt_toBase y hK)
        (hl.mfderivToContinuousLinearEquiv (by simp)).bijective S.isExtended.1.contMDiffAt he
      refine ⟨hsm, ?_, fun h0 => (S.isExtended.2.1 y).2 ?_⟩
      · rw [he.self_of_nhds]
        exact (S.isExtended.2.1 y).1
      · have he' : S.fibration =ᶠ[𝓝 y] π ∘ D.toBase := he.mono fun z hz => hz.symm
        rw [he'.mfderiv_eq, mfderiv_comp y (hsm.mdifferentiableAt (by simp))
          (hl.mdifferentiableAt (by simp)), h0]
        exact ContinuousLinearMap.zero_comp _
  · obtain ⟨t, ht⟩ := h
    exact S.tube.1.mem_closedTube_iff_one.2 ⟨(t, 0), by simp, (S.tube.1.core 0 t).trans ht⟩

end Surgery

/-- The canonical class is that of a field that crosses the fibres positively and so vanishes
nowhere. -/
theorem canonicalClass_spec {X : FloerAnalysis.BasedThreeManifold}
    {K : Knot.Link (𝓡 3) X.carrier 1} {π : X.carrier → ℂ} (S : BindingSurgery X K π) :
    ∃ u hu, S.canonicalClass = SmoothEulerStructure.mk u hu ∧
      BindingSurgery.IsPositive (𝓡 3) S.fibration u ∧ ∀ x, u x ≠ 0 := by
  refine ⟨S.normal.1, S.normal.2.1, rfl, S.normal.2.2, fun x hx => ?_⟩
  have h := S.normal.2.2 x
  rw [hx, map_zero] at h
  exact absurd h (by simp [show (0 : TangentSpace 𝓘(ℝ, ℂ) (S.fibration x)) = (0 : ℂ) from rfl])

/-- The canonical class depends on the fibration alone: it is the class of every field that
crosses the fibres positively, two such fields being joined by the straight homotopy. -/
theorem canonicalClass_eq_mk_of_isPositive {X : FloerAnalysis.BasedThreeManifold}
    {K : Knot.Link (𝓡 3) X.carrier 1} {π : X.carrier → ℂ} (S : BindingSurgery X K π)
    (u : ∀ x : S.result.carrier, TangentSpace (𝓡 3) x)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hpos : BindingSurgery.IsPositive (𝓡 3) S.fibration u) :
    S.canonicalClass = SmoothEulerStructure.mk u hu := by
  refine Quotient.sound fun x => ⟨fun t y => (1 - t) • S.normal.1 y + t • u y, ?_, ?_, ?_⟩
  · exact Manifold.continuousOn_tangent_smul_add_smul (p := fun q : ℝ × S.result.carrier => q.2)
      (S.normal.2.1.1.comp continuous_snd).continuousOn (hu.1.comp continuous_snd).continuousOn
      (by fun_prop) (by fun_prop)
  · intro t ht y _
    refine ⟨fun h0 => ?_, fun hb => absurd hb
      (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty])⟩
    let D : TangentSpace (𝓡 3) y →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) S.fibration y
    let L : TangentSpace (𝓡 3) y →L[ℝ] ℝ :=
      (Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (S.fibration y)))).comp D
    have ha : 0 < L (S.normal.1 y) := S.normal.2.2 y
    have hb : 0 < L (u y) := hpos y
    have h1 : (1 - t) * L (S.normal.1 y) + t * L (u y) = 0 := by
      simpa using congrArg L h0
    rcases eq_or_lt_of_le ht.1 with rfl | h
    · simp at h1; linarith
    · nlinarith [ht.2, mul_pos h hb]
  · exact fun y _ => ⟨by simp, by simp⟩

section Classes

open FloerAnalysis
open scoped Polynomial

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {π : X.carrier → ℂ}
  {S : BindingSurgery X K π} {D₀ : AnalyticDiagram (-S.result.orientation)}
  {J₀ : D₀.StructurePath} {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  {σ : TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ D J} {or₀ : D₀.Orientations}
  {e e' : D.homology J Flavour.hat Set.univ}
  {α α' : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The generators of `-Y₀` in the canonical structure. -/
abbrev canonical (S : BindingSurgery X K π) (D₀ : AnalyticDiagram (-S.result.orientation)) :
    Set D₀.Generator :=
  D₀.spinGenerators S.canonicalClass

/-- The class `g` is the reduction of a homogeneous class whose image generates the plus group. -/
def IsReducedGenerator (S : BindingSurgery X K π) {D₀ : AnalyticDiagram (-S.result.orientation)}
    (or₀ : D₀.Orientations) {J₀ : D₀.StructurePath}
    (g : D₀.homology J₀ Flavour.hat (canonical S D₀)) : Prop :=
  ∃ a, D₀.IsHomogeneousGenerator or₀ J₀ (canonical S D₀) a ∧ AnalyticDiagram.ReducesModTwo a g

/-- The open book supports the contact structure of `α`, its capped pages have genus at least two
and the two paths are generic. -/
def IsAllowed (α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (_ : TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ D J) : Prop :=
  Manifold3.IsSupportingOpenBook X.orientation α K π ∧
    IsCobordismClass.HasHighGenus ↥{q | S.fibration q = 1} ∧
      J₀ ∈ GenericPaths D₀ ∧ J ∈ GenericPaths D

/-- **The canonical class modulo two is one class**: all homogeneous classes whose images generate
the plus group have one reduction, where the signed counts give a complex, as at generic paths. -/
theorem existsUnique_isReducedGenerator
    (hc : FurtherNotions.ContactClass.IsSignedComplex or₀ J₀ (canonical S D₀))
    (hex : ∃ a, D₀.IsHomogeneousGenerator or₀ J₀ (canonical S D₀) a) :
    ∃! g : D₀.homology J₀ Flavour.hat (canonical S D₀), IsReducedGenerator S or₀ g := by
  have := AnalyticBridge.finite_generator D₀
  obtain ⟨a, ha⟩ := hex
  obtain ⟨g, hg, -⟩ := ContactCurves.CobordismReduction.existsUnique_reducesModTwo hc.1 a
  exact ⟨g, ⟨a, ha, hg⟩, fun g' ⟨a', ha', hg'⟩ =>
    FurtherNotions.ContactClass.eq_of_isHomogeneousGenerator_of_isSignedComplex hc ha' ha hg' hg⟩

/-- **The cobordism class is one class**, whatever homogeneous class, reduction, map and system of
orientations give it. -/
theorem eq_of_isCobordismClass {or₀' : D₀.Orientations} (h : IsCobordismClass α σ or₀ e)
    (h' : IsCobordismClass α' σ or₀' e') : e = e' := by
  obtain ⟨-, -, -, -, -, H⟩ := h
  obtain ⟨-, -, -, -, ⟨a, g, f, ha, hg, hf⟩, H'⟩ := h'
  exact (H _ a g f ha hg hf).symm.trans (H' _ a g f ha hg hf)

/-- The class is the source's value: each map of the triple carries each canonical class modulo two
to it, for all systems of orientations. -/
theorem map_eq_of_isCobordismClass {or : D₀.Orientations} (h : IsCobordismClass α σ or₀ e)
    {g : D₀.homology J₀ Flavour.hat (canonical S D₀)} (hg : IsReducedGenerator S or g) {m}
    (hm : σ.IsMap (canonical S D₀) Set.univ m) : m g = e := by
  obtain ⟨a, ha, hag⟩ := hg
  exact h.2.2.2.2.2 or a g m ha hag ⟨m, hm, rfl⟩

/-- Where the signed counts give complexes with infinite cyclic plus groups, as for the source's
`Y₀`, the canonical class `g` modulo two and the map `m` of the triple give the class `m g`. -/
theorem isCobordismClass_iff_eq (hσ : IsAllowed α σ)
    (hc : ∀ or, FurtherNotions.ContactClass.IsSignedComplex or J₀ (canonical S D₀))
    (i : ∀ or, D₀.integralHomology or J₀ Flavour.plus (canonical S D₀) ≃+ ℤ)
    {g : D₀.homology J₀ Flavour.hat (canonical S D₀)} (hg : IsReducedGenerator S or₀ g) {m}
    (hm : σ.IsMap (canonical S D₀) Set.univ m) : IsCobordismClass α σ or₀ e ↔ e = m g := by
  refine ⟨fun h => (map_eq_of_isCobordismClass h hg hm).symm, ?_⟩
  rintro rfl
  obtain ⟨a, ha, hag⟩ := hg
  refine ⟨hσ.1, hσ.2.2.1, hσ.2.2.2, hσ.2.1, ⟨a, g, m, ha, hag, m, hm, rfl⟩, ?_⟩
  rintro or a' g' _ ha' hg' ⟨m', hm', rfl⟩
  rw [TurnedTwoHandleSanity.isMap_unique σ hm' hm,
    FurtherNotions.ContactClass.eq_of_isHomogeneousGenerator_of_equiv (hc or) (hc or₀) (i or) (i or₀)
      ha' ha hg' hag]

/-- Non-example: with no homogeneous class whose image generates the plus group there is no
cobordism class, whatever the map. -/
theorem not_isCobordismClass_of_no_generator
    (h : ∀ a, ¬ D₀.IsHomogeneousGenerator or₀ J₀ (D₀.spinGenerators S.canonicalClass) a) :
    ¬ IsCobordismClass α σ or₀ e := by
  rintro ⟨-, -, -, -, ⟨a, -, -, ha, -⟩, -⟩
  exact h a ha

/-- Existence: under the same conditions, where a homogeneous class generates the plus group and the
triple has a map, exactly one class is the contact class of a structure that the open book
supports, for fibres of genus at least two. -/
theorem existsUnique_isCobordismClass (hσ : IsAllowed α σ)
    (hc : ∀ or, FurtherNotions.ContactClass.IsSignedComplex or J₀ (canonical S D₀))
    (i : ∀ or, D₀.integralHomology or J₀ Flavour.plus (canonical S D₀) ≃+ ℤ)
    (hex : ∃ a, D₀.IsHomogeneousGenerator or₀ J₀ (canonical S D₀) a)
    (hm : ∃ m, σ.IsMap (canonical S D₀) Set.univ m) : ∃! e, IsCobordismClass α σ or₀ e := by
  obtain ⟨m, hm⟩ := hm
  obtain ⟨g, hg, -⟩ := existsUnique_isReducedGenerator (hc or₀) hex
  exact ⟨m g, (isCobordismClass_iff_eq hσ hc i hg hm).2 rfl,
    fun _ h => (isCobordismClass_iff_eq hσ hc i hg hm).1 h⟩

/-- Isotopic contact structures have the same classes. -/
theorem isCobordismClass_iff_of_isContactIsotopic
    (h : Manifold3.IsContactIsotopic X.orientation α α') :
    IsCobordismClass α σ or₀ e ↔ IsCobordismClass α' σ or₀ e :=
  and_congr_left' (FloerTheory.ContactIsotopy.isSupportingOpenBook_iff h K π)

/-- Non-example: a form that is no positive contact form has no class. -/
theorem not_isCobordismClass_of_not_isContactForm
    (h : ¬ Manifold3.IsContactForm X.orientation α) : ¬ IsCobordismClass α σ or₀ e := by
  rintro ⟨⟨-, -, α', ⟨-, -, A, -, hA, rfl, -⟩, -⟩, -⟩
  exact h (hA 0)

/-- A path that is not generic, whose counts need not be those of a Floer complex, has no class. -/
theorem not_isCobordismClass_of_not_generic (h : J₀ ∉ GenericPaths D₀ ∨ J ∉ GenericPaths D) :
    ¬ IsCobordismClass α σ or₀ e :=
  fun H => h.elim (· H.2.1) (· H.2.2.1)

/-- Reduction of the classes of a diagram forgets signs. -/
theorem reducesModTwo_neg {or : D.Orientations} {c : D.integralHomology or J Flavour.hat Set.univ}
    (h : AnalyticDiagram.ReducesModTwo c e) : AnalyticDiagram.ReducesModTwo (-c) e :=
  IntegralLiftSanity.isModTwoReduction_neg h

/-- The additive map `F` of the groups over the integers lifts the maps of the triple modulo two. -/
def LiftsMaps (σ : TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ D J) {or₀ : D₀.Orientations}
    {or : D.Orientations}
    (F : D₀.integralHomology or₀ J₀ Flavour.hat (canonical S D₀) →+
      D.integralHomology or J Flavour.hat Set.univ) : Prop :=
  ∀ m, σ.IsMap (canonical S D₀) Set.univ m →
    ∀ a g, IsModTwoReduction a g → IsModTwoReduction (F a) (m g)

/-- An additive lift of the triangle maps carries the class it starts from to a class that
reduces to the cobordism class. -/
theorem exists_lift_reduces {or : D.Orientations} (h : IsCobordismClass α σ or₀ e) {F}
    (hF : LiftsMaps σ (or := or) F) :
    ∃ a, D₀.IsHomogeneousGenerator or₀ J₀ (canonical S D₀) a ∧
      IsModTwoReduction (F a) e ∧ IsModTwoReduction (-F a) e := by
  obtain ⟨-, -, -, -, ⟨a, g, _, ha, hg, m, hm, rfl⟩, H⟩ := h
  obtain rfl := H _ a g m ha hg ⟨m, hm, rfl⟩
  exact ⟨a, ha, hF m hm a g hg, IntegralLiftSanity.isModTwoReduction_neg (hF m hm a g hg)⟩

end Classes

open FloerAnalysis in
/-- Value and non-examples: on the diagram of genus zero of the three-sphere the generator
reduces to a class that is not zero and to that alone, and its double to zero and not to that
class. -/
theorem reducesModTwo_sphere :
    ∃ or : SphereDiagram.analyticDiagram.Orientations,
      ∀ J : SphereDiagram.analyticDiagram.StructurePath,
        ∃ (c : SphereDiagram.analyticDiagram.integralHomology or J Flavour.hat Set.univ)
          (e : SphereDiagram.analyticDiagram.homology J Flavour.hat Set.univ),
          AnalyticDiagram.ReducesModTwo c e ∧ e ≠ 0 ∧
            (∀ e', AnalyticDiagram.ReducesModTwo c e' → e' = e) ∧
            AnalyticDiagram.ReducesModTwo (c + c)
              (0 : SphereDiagram.analyticDiagram.homology J Flavour.hat Set.univ) ∧
            ¬ AnalyticDiagram.ReducesModTwo (c + c) e :=
  ContactCurves.CobordismReduction.exists_reducesModTwo_sphereDiagram

/-- A relation of an infinite cyclic group and one of order two that is the graph of an additive map
that is not zero is reduction. -/
theorem graph_eq_cast {A B : Type*} [AddCommGroup A] [AddCommGroup B] {R : A → B → Prop}
    (hu : ∀ a, ∃! b, R a b) (hadd : ∀ {a a' b b'}, R a b → R a' b' → R (a + a') (b + b'))
    (hne : ∃ a b, R a b ∧ b ≠ 0) (Φ : A ≃+ ℤ) (Ψ : B ≃+ ZMod 2) (a : A) (b : B) :
    R a b ↔ Ψ b = Φ a := by
  choose r hr using fun a => (hu a).exists
  let f : ℤ →+ ZMod 2 := AddMonoidHom.mk' (fun n => Ψ (r (Φ.symm n))) fun m n => by
    rw [← map_add Ψ, map_add Φ.symm, (hu _).unique (hr _) (hadd (hr (Φ.symm m)) (hr (Φ.symm n)))]
  have hf : ∀ a, Ψ (r a) = Φ a * f 1 := fun a => by
    rw [← zsmul_eq_mul, ← map_zsmul, smul_eq_mul, mul_one]
    exact congrArg (fun a => Ψ (r a)) (Φ.symm_apply_apply a).symm
  obtain ⟨c, e, hce, he⟩ := hne
  have h1 : f 1 = 1 := by
    have hne : f 1 ≠ 0 := fun h1 => he <| Ψ.map_eq_zero_iff.1 <| by
      rw [(hu c).unique hce (hr c), hf, h1, mul_zero]
    generalize f 1 = t at hne ⊢
    revert t
    decide
  rw [← mul_one (Φ a : ZMod 2), ← h1, ← hf, Ψ.injective.eq_iff]
  exact ⟨fun h => (hu a).unique h (hr a), fun h => h ▸ hr a⟩

open ContactCurves.CobordismReduction in
/-- Value: on the diagram of genus zero of the three-sphere both groups are cyclic, and reduction is
that of the integers. -/
theorem reducesModTwo_sphere_iff :
    ∃ or : SphereDiagram.analyticDiagram.Orientations,
      ∀ J : SphereDiagram.analyticDiagram.StructurePath,
        ∃ (Φ : SphereDiagram.analyticDiagram.integralHomology or J Flavour.hat Set.univ ≃+ ℤ)
          (Ψ : SphereDiagram.analyticDiagram.homology J Flavour.hat Set.univ ≃+ ZMod 2),
          ∀ c e, AnalyticDiagram.ReducesModTwo c e ↔ Ψ e = Φ c := by
  obtain ⟨or, hor⟩ := exists_reducesModTwo_sphereDiagram
  refine ⟨or, fun J => ?_⟩
  have hS : Subsingleton SphereDiagram.analyticDiagram.SymProduct :=
    SphereDiagram.subsingleton_symmetricProduct (OnePoint ℂ)
  let _ : Unique ↥(Set.univ : Set SphereDiagram.analyticDiagram.Generator) :=
    { default := ⟨⟨SymmetricProductSpace.mk fun k => k.elim0,
        ⟨fun k => k.elim0, fun k => k.elim0, hS.elim _ _⟩,
        fun k => k.elim0, fun k => k.elim0, hS.elim _ _⟩, trivial⟩
      uniq := fun _ => Subtype.ext (Subtype.ext (hS.elim _ _)) }
  let _ : Unique Flavour.hat.levels := Set.uniqueSingleton (0 : ℤ)
  have h0 := count_eq_zero_of_genus (D := SphereDiagram.analyticDiagram) (or := or) (J := J) rfl
  obtain ⟨Φ, -⟩ := FlavourValues.exists_addEquiv (L := Flavour.hat.levels)
    fun (x y : ↥(Set.univ : Set SphereDiagram.analyticDiagram.Generator)) n => (h0 x.1 y.1 n).1
  obtain ⟨Ψ, -⟩ := FlavourValues.exists_addEquiv (L := Flavour.hat.levels)
    fun (x y : ↥(Set.univ : Set SphereDiagram.analyticDiagram.Generator)) n => (h0 x.1 y.1 n).2
  have hu := existsUnique_reducesModTwo (G := Set.univ)
    (countsReduce_of_genus (D := SphereDiagram.analyticDiagram) (or := or) (J := J) rfl)
  obtain ⟨c, e, hce, he, -⟩ := hor J
  exact ⟨Φ.trans (Finsupp.uniqueLinearEquiv ℤ ℤ (default : Flavour.hat.levels)).toAddEquiv,
    Ψ.trans (Finsupp.uniqueLinearEquiv (ZMod 2) (ZMod 2) (default : Flavour.hat.levels)).toAddEquiv,
    graph_eq_cast hu reducesModTwo_add ⟨c, e, hce, he⟩ _ _⟩

open FloerAnalysis.UnknotTrace FloerTheory.UnknotSurgery
open Manifold3.ContactSanity (pageAngle)

theorem isPositive_rotation : BindingSurgery.IsPositive (𝓡 3) sideFibration rotation := fun y => by
  rw [derivative_rotation, mul_comm Complex.I, ← mul_assoc, Complex.conj_mul',
    show ‖sideFibration y‖ = 1 from Circle.norm_coe _]
  simp

/-- The zero surgery on the great circle with the disc pages, continued by the circle factor of
`S² × S¹` and crossed by the rotation of that factor. -/
noncomputable def circleSurgery :
    BindingSurgery sphereBased Knot.SphereTube.greatCircle pageAngle :=
  have hne : ∀ y, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) sideFibration y ≠ 0 := fun y h => by
    have h1 := derivative_rotation y
    rw [h] at h1
    exact mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero _) h1.symm
  { result := sideBased
    cobordism := cobordism
    tube := ⟨_, isPageFramed_tube⟩
    cylinder := cyl
    isTwoHandle := isTwoHandle_cobordism
    fibration := sideFibration
    isExtended := ⟨contMDiff_sideFibration, fun y => ⟨Circle.norm_coe _, hne y⟩,
      fun x _ y h => sideFibration_eq h⟩
    normal := ⟨rotation, ⟨continuous_rotation, fun y h => by
      have h1 := derivative_rotation y
      rw [h, map_zero] at h1
      exact mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero _) h1.symm,
      fun y hy => by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy⟩,
      isPositive_rotation⟩ }

/-- Example and non-example: the great circle with the disc pages has a surgery on it; its fibres
are spheres, so nothing is a cobordism class of it, at any diagrams and orientations. -/
theorem exists_bindingSurgery_without_class :
    ∃ S : BindingSurgery sphereBased Knot.SphereTube.greatCircle pageAngle,
      ∀ (D₀ : AnalyticDiagram (-S.result.orientation)) (J₀ : D₀.StructurePath)
        (D : AnalyticDiagram (-sphereBased.orientation)) (J : D.StructurePath)
        (σ : FloerAnalysis.TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ D J) or₀ e α,
        ¬ IsCobordismClass α σ or₀ e :=
  ⟨circleSurgery, fun _ _ _ _ _ _ _ _ h =>
    FloerTheory.ContactIndependenceTests.not_two_le_factorFibre h.2.2.2.1⟩

/-- The side of the normal matters: for the surgery on the great circle no negative of a field that
crosses the fibres positively has the canonical class. -/
theorem exists_canonicalClass_ne_neg :
    ∃ S : BindingSurgery sphereBased Knot.SphereTube.greatCircle pageAngle,
      ∀ u hu, BindingSurgery.IsPositive (𝓡 3) S.fibration u →
        S.canonicalClass ≠ SmoothEulerStructure.mk (fun x => -u x) hu := by
  refine ⟨circleSurgery, fun u hu hpos h => not_homologous_rotation_neg ?_⟩
  have hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u := by
    simpa using hu.neg
  have h1 : SmoothEulerStructure.Homologous (𝓡 3) rotation u :=
    Quotient.exact (canonicalClass_eq_mk_of_isPositive circleSurgery u hu' hpos)
  exact (show SmoothEulerStructure.Homologous (𝓡 3) rotation _ from Quotient.exact h).trans
    h1.neg.symm

/-- Examples and non-examples of the fibres asked for: genus two and three qualify, genus zero
and one do not. -/
theorem hasHighGenus_standard :
    IsCobordismClass.HasHighGenus (Surface.standard 2) ∧
      IsCobordismClass.HasHighGenus (Surface.standard 3) ∧
      ¬ IsCobordismClass.HasHighGenus (Surface.standard 0) ∧
      ¬ IsCobordismClass.HasHighGenus (Surface.standard 1) :=
  ⟨FloerTheory.ContactIndependenceTests.exists_two_le_standard.1,
    FloerTheory.ContactIndependenceTests.exists_two_le_standard.2,
    FloerTheory.ContactIndependenceTests.not_exists_two_le
      (Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)) zero_lt_two,
    FloerTheory.ContactIndependenceTests.not_exists_two_le
      (Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)) one_lt_two⟩

/-- Non-example: where the pages are constant near the binding no surgery is framed by them,
although the circle factor still continues them outside the tube. -/
theorem isEmpty_bindingSurgery_muted :
    IsEmpty (BindingSurgery sphereBased Knot.SphereTube.greatCircle mutedAngle) ∧
      IsExtendedFibration cobordism (Knot.SphereTube.tube 0) cyl mutedAngle sideFibration := by
  refine ⟨⟨fun S => not_isPageFramed_mutedAngle S.tube.1 S.tube.2⟩, contMDiff_sideFibration,
    fun y => ⟨Circle.norm_coe _, fun h => ?_⟩,
    fun x hx y h => (sideFibration_eq h).trans (mutedAngle_of_notMem hx).symm⟩
  have h1 := derivative_rotation y
  rw [h] at h1
  exact mul_ne_zero Complex.I_ne_zero (Circle.coe_ne_zero _) h1.symm

/-- Non-examples: a map of modulus two has no surgery on the great circle, and a constant map
continues the disc pages over no surgered manifold. -/
theorem isEmpty_bindingSurgery :
    IsEmpty (BindingSurgery sphereBased Knot.SphereTube.greatCircle fun _ => (2 : ℂ)) ∧
      ¬ IsExtendedFibration cobordism (Knot.SphereTube.tube 0) cyl pageAngle fun _ => (1 : ℂ) := by
  refine ⟨⟨fun S => ?_⟩, fun h => ?_⟩
  · have h := S.tube.2 0 0 1 one_ne_zero
    norm_num at h
  · exact (h.2.1 sideBased.basepoint).2 mfderiv_const

end CobordismClassSanity

end HeegaardFloer
