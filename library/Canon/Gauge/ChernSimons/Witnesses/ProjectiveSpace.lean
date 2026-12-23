/-
The Chern–Simons invariant of the flat SU(2)-connection of real projective three-space.
-/
import Canon.Gauge.ChernSimons.Witnesses.Unitary
import Canon.Gauge.GaugeEquivalence.Witnesses.MaurerCartan
import Canon.Lemmas.Analysis.RadialIntegral
import Canon.Lemmas.Gauge.ChernSimons.Form
import Canon.Lemmas.Gauge.QuaternionGnomonic
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.VolumeForm
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold3.ProjectiveSpace
import Canon.Manifold.Integral.Sanity

/-!
# The Chern–Simons invariant of real projective three-space

Real projective three-space is the orbit space of the unit quaternions under `{1, -1}`.  The
Maurer–Cartan form of the unit quaternions descends to a flat `SU(2)`-connection on it
(`Gauge.MaurerCartan.quotientForm`), whose holonomy sends the generator of the fundamental group
to `-1`.  The group being unitary, its Chern–Simons form is real: the form
`Re trace (A ∧ dA + (2 / 3) A ∧ A ∧ A)` is four times the volume form of the round metric, so
the Chern–Simons functional is `4 π² / (8 π²) = 1 / 2` for the orientation of this form, and
`1 / 2` modulo the integers for every orientation.
-/

open Metric Set Matrix MeasureTheory
open scoped Quaternion Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Gauge.MaurerCartan

open Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-! ### Central projections onto hemispheres of the unit quaternions -/

/-- The central projection of `ℝ³` onto the unit quaternions, followed by left multiplication by
a unit quaternion `p`: a parametrization of the open hemisphere of centre `p`. -/
def hemisphereParam (p : sphere (0 : ℍ[ℝ]) 1) (y : EuclideanSpace ℝ (Fin 3)) :
    sphere (0 : ℍ[ℝ]) 1 :=
  ⟨(p : ℍ[ℝ]) * Quaternion.gnomonic y, mem_sphere_zero_iff_norm.2 (by
    rw [norm_mul, Quaternion.norm_gnomonic, mem_sphere_zero_iff_norm.1 p.2, mul_one])⟩

/-- The parametrization of a hemisphere is smooth. -/
theorem contMDiff_hemisphereParam (p : sphere (0 : ℍ[ℝ]) 1) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ (hemisphereParam p) :=
  ContMDiff.codRestrict_sphere
    (((ContinuousLinearMap.mul ℝ ℍ[ℝ] (p : ℍ[ℝ])).contDiff.comp
      Quaternion.contDiff_gnomonic).contMDiff) _

/-- The derivative of the parametrization of the hemisphere of centre `1`, seen in the
quaternions, is the derivative of the central projection. -/
theorem mvfderiv_coe_mfderiv_hemisphereParam_one (y v : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) (hemisphereParam 1 y)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (hemisphereParam 1) y v) =
      fderiv ℝ Quaternion.gnomonic y v := by
  have h1 := mfderiv_comp y (mdifferentiableAt_coe (hemisphereParam 1 y))
    ((contMDiff_hemisphereParam 1 y).mdifferentiableAt (by simp))
  have h2 : (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) ∘ hemisphereParam 1 =
      Quaternion.gnomonic := by
    funext z
    simp [hemisphereParam]
  rw [h2, mfderiv_eq_fderiv] at h1
  exact (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] => T v) h1).symm

/-! ### Parametrizations of real projective three-space -/

/-- A parametrization of part of real projective three-space by `ℝ³`: the central projection
onto the hemisphere of centre `p`, followed by the orbit projection. -/
def projectiveParam (p : sphere (0 : ℍ[ℝ]) 1) (y : EuclideanSpace ℝ (Fin 3)) :
    SphereQuotient Quaternion.signSubgroup :=
  SphereQuotient.mk Quaternion.signSubgroup (hemisphereParam p y)

/-- The parametrizations of real projective three-space are differentiable. -/
theorem mdifferentiableAt_projectiveParam (p : sphere (0 : ℍ[ℝ]) 1)
    (y : EuclideanSpace ℝ (Fin 3)) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (projectiveParam p) y :=
  (((SphereQuotient.isLocalDiffeomorph_mk Quaternion.signSubgroup)
    (hemisphereParam p y)).mdifferentiableAt (by simp)).comp y
      ((contMDiff_hemisphereParam p y).mdifferentiableAt (by simp))

/-- The derivative of a parametrization of real projective three-space is the derivative of the
parametrization of the hemisphere followed by that of the orbit projection. -/
theorem mfderiv_projectiveParam (p : sphere (0 : ℍ[ℝ]) 1) (y v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (projectiveParam p) y v =
      mfderiv (𝓡 3) (𝓡 3) (SphereQuotient.mk Quaternion.signSubgroup) (hemisphereParam p y)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (hemisphereParam p) y v) := by
  have h := mfderiv_comp y (((SphereQuotient.isLocalDiffeomorph_mk Quaternion.signSubgroup)
    (hemisphereParam p y)).mdifferentiableAt (by simp))
      ((contMDiff_hemisphereParam p y).mdifferentiableAt (by simp))
  exact congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => T v) h

/-- The parametrization of real projective three-space through the hemisphere of centre `1` is
injective. -/
theorem injective_projectiveParam_one : Function.Injective (projectiveParam 1) := by
  intro y y' h
  have hval : ∀ z, ((hemisphereParam 1 z : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) =
      Quaternion.gnomonic z := fun z => by simp [hemisphereParam]
  rcases SphereQuotient.mk_signSubgroup_eq_mk_iff.1 h with h1 | h1
  · have h2 := congrArg (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) h1
    rw [hval, hval] at h2
    exact (Quaternion.gnomonic_injective h2).symm
  · have h2 := congrArg (fun q : sphere (0 : ℍ[ℝ]) 1 => (q : ℍ[ℝ]).re) h1
    simp only [coe_neg_sphere, Quaternion.re_neg] at h2
    rw [hval, hval] at h2
    linarith [Quaternion.re_gnomonic_pos y, Quaternion.re_gnomonic_pos y']

/-- A quaternion whose squared norm is one has norm one. -/
theorem norm_eq_one_of_normSq_eq_one {q : ℍ[ℝ]} (h : Quaternion.normSq q = 1) : ‖q‖ = 1 := by
  have h1 := Quaternion.normSq_eq_norm_mul_self q
  nlinarith [norm_nonneg q]

/-- A quaternion of norm one has squared norm one. -/
theorem normSq_eq_one_of_mem_sphere (x : sphere (0 : ℍ[ℝ]) 1) :
    Quaternion.normSq (x : ℍ[ℝ]) = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, mem_sphere_zero_iff_norm.1 x.2, mul_one]

/-- **The hemisphere of centre `p` covers the points not orthogonal to `p`.**  If the unit
quaternion `x` is not orthogonal to `p`, the class of `x` in real projective three-space is the
image under the parametrization through the hemisphere of centre `p` of the point of `ℝ³` whose
coordinates are the imaginary parts of `p⁻¹ x` divided by its real part. -/
theorem projectiveParam_eq_mk (p x : sphere (0 : ℍ[ℝ]) 1)
    (h : (star (p : ℍ[ℝ]) * (x : ℍ[ℝ])).re ≠ 0) :
    projectiveParam p (WithLp.toLp 2
        ![(star (p : ℍ[ℝ]) * (x : ℍ[ℝ])).imI / (star (p : ℍ[ℝ]) * (x : ℍ[ℝ])).re,
          (star (p : ℍ[ℝ]) * (x : ℍ[ℝ])).imJ / (star (p : ℍ[ℝ]) * (x : ℍ[ℝ])).re,
          (star (p : ℍ[ℝ]) * (x : ℍ[ℝ])).imK / (star (p : ℍ[ℝ]) * (x : ℍ[ℝ])).re]) =
      SphereQuotient.mk Quaternion.signSubgroup x := by
  set q : ℍ[ℝ] := star (p : ℍ[ℝ]) * (x : ℍ[ℝ]) with hq
  have hqn : ‖q‖ = 1 := by
    rw [hq, norm_mul, Quaternion.norm_star, mem_sphere_zero_iff_norm.1 p.2,
      mem_sphere_zero_iff_norm.1 x.2, mul_one]
  have hpq : (p : ℍ[ℝ]) * q = x := by
    rw [hq, ← mul_assoc, Quaternion.self_mul_star, normSq_eq_one_of_mem_sphere]
    simp
  rcases lt_or_gt_of_ne h with hneg | hpos
  · have h1 := Quaternion.gnomonic_of_norm_eq_one (q := -q) (by rwa [norm_neg])
      (by rw [Quaternion.re_neg]; linarith)
    simp only [Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, Quaternion.re_neg,
      neg_div_neg_eq] at h1
    refine (SphereQuotient.mk_signSubgroup_eq_mk_iff.2 (Or.inr ?_)).symm
    apply Subtype.ext
    show (p : ℍ[ℝ]) * Quaternion.gnomonic _ = ((-x : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ])
    rw [h1, coe_neg_sphere, mul_neg, hpq]
  · have h1 := Quaternion.gnomonic_of_norm_eq_one hqn hpos
    refine congrArg (SphereQuotient.mk Quaternion.signSubgroup) ?_
    apply Subtype.ext
    show (p : ℍ[ℝ]) * Quaternion.gnomonic _ = (x : ℍ[ℝ])
    rw [h1, hpq]

/-- The parametrization through the hemisphere of centre `1` covers the classes of the unit
quaternions with nonzero real part. -/
theorem mk_mem_range_projectiveParam_one {x : sphere (0 : ℍ[ℝ]) 1} (h : (x : ℍ[ℝ]).re ≠ 0) :
    SphereQuotient.mk Quaternion.signSubgroup x ∈ range (projectiveParam 1) := by
  have h1 : (star ((1 : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) * (x : ℍ[ℝ])).re ≠ 0 := by
    simpa using h
  exact ⟨_, projectiveParam_eq_mk 1 x h1⟩

/-- The quaternions `i`, `j`, `k`. -/
def imaginaryQuaternion (i : Fin 3) : ℍ[ℝ] :=
  ⟨0, ![1, 0, 0] i, ![0, 1, 0] i, ![0, 0, 1] i⟩

/-- The real part of `i`, `j`, `k` is zero. -/
theorem re_imaginaryQuaternion (i : Fin 3) : (imaginaryQuaternion i).re = 0 :=
  rfl

/-- The first imaginary part of `i`, `j`, `k`. -/
theorem imI_imaginaryQuaternion (i : Fin 3) : (imaginaryQuaternion i).imI = ![1, 0, 0] i :=
  rfl

/-- The second imaginary part of `i`, `j`, `k`. -/
theorem imJ_imaginaryQuaternion (i : Fin 3) : (imaginaryQuaternion i).imJ = ![0, 1, 0] i :=
  rfl

/-- The third imaginary part of `i`, `j`, `k`. -/
theorem imK_imaginaryQuaternion (i : Fin 3) : (imaginaryQuaternion i).imK = ![0, 0, 1] i :=
  rfl

/-- The conjugate of `i`, `j`, `k` is its opposite. -/
theorem star_imaginaryQuaternion (i : Fin 3) :
    star (imaginaryQuaternion i) = -imaginaryQuaternion i :=
  Quaternion.star_eq_neg.2 (re_imaginaryQuaternion i)

/-- The unit quaternions `i`, `j`, `k`, as points of the sphere. -/
def imaginaryUnit (i : Fin 3) : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨imaginaryQuaternion i, mem_sphere_zero_iff_norm.2 (norm_eq_one_of_normSq_eq_one (by
    rw [Quaternion.normSq_def', re_imaginaryQuaternion, imI_imaginaryQuaternion,
      imJ_imaginaryQuaternion, imK_imaginaryQuaternion]
    fin_cases i <;> simp))⟩

/-- For a quaternion `x`, the real part of `i⁻¹ x`, `j⁻¹ x`, `k⁻¹ x` is the corresponding
imaginary part of `x`. -/
theorem re_star_imaginaryUnit_mul (i : Fin 3) (x : ℍ[ℝ]) :
    (star (imaginaryUnit i : ℍ[ℝ]) * x).re = ![x.imI, x.imJ, x.imK] i := by
  show (star (imaginaryQuaternion i) * x).re = _
  rw [star_imaginaryQuaternion]
  simp only [Quaternion.re_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
    Quaternion.imK_neg, re_imaginaryQuaternion, imI_imaginaryQuaternion,
    imJ_imaginaryQuaternion, imK_imaginaryQuaternion]
  fin_cases i <;> simp

/-- For a quaternion `x` with zero real part, the first imaginary part of `i⁻¹ x`, the second
of `j⁻¹ x` and the third of `k⁻¹ x` vanish. -/
theorem im_star_imaginaryUnit_mul (i : Fin 3) {x : ℍ[ℝ]} (hx : x.re = 0) :
    ![(star (imaginaryUnit i : ℍ[ℝ]) * x).imI, (star (imaginaryUnit i : ℍ[ℝ]) * x).imJ,
      (star (imaginaryUnit i : ℍ[ℝ]) * x).imK] i = 0 := by
  show ![(star (imaginaryQuaternion i) * x).imI, (star (imaginaryQuaternion i) * x).imJ,
    (star (imaginaryQuaternion i) * x).imK] i = 0
  rw [star_imaginaryQuaternion]
  simp only [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_neg,
    Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, re_imaginaryQuaternion,
    imI_imaginaryQuaternion, imJ_imaginaryQuaternion, imK_imaginaryQuaternion, hx]
  fin_cases i <;> simp

/-- **The points missed by the hemisphere of centre `1`.**  A point of real projective
three-space which is not in the image of the parametrization through the hemisphere of centre
`1` is the image of a point of a coordinate plane of `ℝ³` under the parametrization through
the hemisphere of centre `i`, `j` or `k`. -/
theorem compl_image_projectiveParam_one_subset :
    (projectiveParam 1 '' univ)ᶜ ⊆
      ⋃ i : Fin 3, projectiveParam (imaginaryUnit i) ''
        {y : EuclideanSpace ℝ (Fin 3) | y i = 0} := by
  intro m hm
  obtain ⟨x, rfl⟩ := SphereQuotient.mk_surjective Quaternion.signSubgroup m
  have hre : (x : ℍ[ℝ]).re = 0 := by
    by_contra h
    exact hm (image_univ ▸ mk_mem_range_projectiveParam_one h)
  have hn := normSq_eq_one_of_mem_sphere x
  rw [Quaternion.normSq_def', hre] at hn
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, ![(x : ℍ[ℝ]).imI, (x : ℍ[ℝ]).imJ, (x : ℍ[ℝ]).imK] i ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    rw [h0, h1, h2] at hn
    norm_num at hn
  refine mem_iUnion.2 ⟨i, _, ?_, projectiveParam_eq_mk (imaginaryUnit i) x
    (by rw [re_star_imaginaryUnit_mul]; exact hi)⟩
  have h3 := im_star_imaginaryUnit_mul i hre
  show (WithLp.toLp 2 _ : EuclideanSpace ℝ (Fin 3)) i = 0
  fin_cases i <;> simp_all

/-- A coordinate plane of `ℝ³` has measure zero. -/
theorem addHaar_coordinate_plane (μ : Measure (EuclideanSpace ℝ (Fin 3))) [μ.IsAddHaarMeasure]
    (i : Fin 3) : μ {y : EuclideanSpace ℝ (Fin 3) | y i = 0} = 0 := by
  have h1 : {y : EuclideanSpace ℝ (Fin 3) | y i = 0} =
      (LinearMap.ker (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    ext y
    simp
  rw [h1]
  refine Measure.addHaar_submodule μ _ fun htop => ?_
  have h2 : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ∈
      LinearMap.ker (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap := by
    rw [htop]
    exact Submodule.mem_top
  simp at h2

/-! ### The Chern–Simons form of the connection on an orbit space -/

section Quotient

variable (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [Finite G]

/-- The Chern–Simons form of the connection `quotientForm G`, on the images of three tangent
vectors `u`, `v`, `w` of the sphere, is `-Re trace (θ u (θ v θ w - θ w θ v))` for the
Maurer–Cartan form `θ`. -/
theorem csForm_quotientForm_apply (x : sphere (0 : ℍ[ℝ]) 1)
    (u v w : TangentSpace (𝓡 3) x) :
    (quotientForm G).csForm (2 / 3) (SphereQuotient.mk G x)
        ![mfderiv (𝓡 3) (𝓡 3) (SphereQuotient.mk G) x u,
          mfderiv (𝓡 3) (𝓡 3) (SphereQuotient.mk G) x v,
          mfderiv (𝓡 3) (𝓡 3) (SphereQuotient.mk G) x w] =
      -(form x ![u] * (form x ![v] * form x ![w] - form x ![w] * form x ![v])).trace.re := by
  have h : (quotientForm G).csForm (2 / 3) (SphereQuotient.mk G x) =
      ((2 / 3 : ℝ) - 1) • (quotientForm G).cubicForm (SphereQuotient.mk G x) :=
    (isFlat_quotientForm G).csForm_eq (2 / 3) _
  rw [h, ContinuousAlternatingMap.smul_apply, Connection.cubicForm_apply, reTrace_apply,
    smul_eq_mul, ← form_apply_eq, ← form_apply_eq, ← form_apply_eq]
  ring

/-- At every point of the sphere, every quaternion with zero real part is the value of
`x⁻¹ dx` on a tangent vector: the Maurer–Cartan form is onto the Lie algebra. -/
theorem exists_form_eq_toMatrix (x : sphere (0 : ℍ[ℝ]) 1) {e : ℍ[ℝ]} (he : e.re = 0) :
    ∃ w : TangentSpace (𝓡 3) x, form x ![w] = Quaternion.toMatrix e := by
  have hmem : (x : ℍ[ℝ]) * e ∈
      (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x).range := by
    rw [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_right,
      Quaternion.inner_def]
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, he]
    ring
  obtain ⟨w, hw⟩ := hmem
  refine ⟨w, ?_⟩
  rw [form_apply]
  have hw' : mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x w = (x : ℍ[ℝ]) * e :=
    hw
  rw [hw', ← mul_assoc, Quaternion.star_mul_self, normSq_eq_one_of_mem_sphere]
  simp

/-- The Chern–Simons form of the connection `quotientForm G` vanishes nowhere. -/
theorem csForm_quotientForm_ne_zero (q : SphereQuotient G) :
    (quotientForm G).csForm (2 / 3) q ≠ 0 := by
  obtain ⟨x, rfl⟩ := SphereQuotient.mk_surjective G q
  obtain ⟨w₀, h₀⟩ := exists_form_eq_toMatrix x (re_imaginaryQuaternion 0)
  obtain ⟨w₁, h₁⟩ := exists_form_eq_toMatrix x (re_imaginaryQuaternion 1)
  obtain ⟨w₂, h₂⟩ := exists_form_eq_toMatrix x (re_imaginaryQuaternion 2)
  intro h0
  have h := csForm_quotientForm_apply G x w₀ w₁ w₂
  rw [h0, h₀, h₁, h₂, ← map_mul, ← map_mul, ← map_sub, ← map_mul,
    Quaternion.trace_toMatrix] at h
  simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply, Complex.ofReal_re,
    Quaternion.re_mul,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, re_imaginaryQuaternion,
    imI_imaginaryQuaternion, imJ_imaginaryQuaternion, imK_imaginaryQuaternion] at h
  simp at h

end Quotient

/-! ### Real projective three-space -/

/-- **The Chern–Simons density.**  In the parametrization of real projective three-space
through the hemisphere of centre `1`, the Chern–Simons form of the connection
`quotientForm Quaternion.signSubgroup` has the coefficient `4 (1 + ‖y‖²)⁻²` on the images of
the standard basis: four times the volume density of the round three-sphere. -/
theorem csForm_projectiveParam (y : EuclideanSpace ℝ (Fin 3)) :
    (quotientForm Quaternion.signSubgroup).csForm (2 / 3) (projectiveParam 1 y)
        ![mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (projectiveParam 1) y
            (EuclideanSpace.single 0 1),
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (projectiveParam 1) y
            (EuclideanSpace.single 1 1),
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (projectiveParam 1) y
            (EuclideanSpace.single 2 1)] =
      4 * ((1 + ‖y‖ ^ 2)⁻¹) ^ 2 := by
  have hval : ((hemisphereParam 1 y : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = Quaternion.gnomonic y := by
    simp [hemisphereParam]
  have hform : ∀ v : EuclideanSpace ℝ (Fin 3),
      form (hemisphereParam 1 y)
          ![mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (hemisphereParam 1) y v] =
        Quaternion.toMatrix (star (Quaternion.gnomonic y) * fderiv ℝ Quaternion.gnomonic y v) := by
    intro v
    rw [form_apply, mvfderiv_coe_mfderiv_hemisphereParam_one, hval]
  rw [mfderiv_projectiveParam, mfderiv_projectiveParam, mfderiv_projectiveParam]
  refine (csForm_quotientForm_apply Quaternion.signSubgroup (hemisphereParam 1 y)
    _ _ _).trans ?_
  rw [hform, hform, hform, Quaternion.trace_gnomonic_triple]
  ring

/-- The Chern–Simons form of the connection `quotientForm Quaternion.signSubgroup` on real
projective three-space is continuous in charts. -/
theorem continuousInCharts_csForm_quotientForm :
    Manifold.ContinuousInCharts (𝓡 3)
      ((quotientForm Quaternion.signSubgroup).csForm (2 / 3)) :=
  (isSmoothForm_csForm (2 / 3) _).continuousInCharts

/-- The orientation of real projective three-space for which the Chern–Simons form of the
connection `quotientForm Quaternion.signSubgroup` is positive: a basis of a tangent space
defines it exactly when that form is positive on the basis. -/
def projectiveOrientation :
    Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup) :=
  Manifold.Orientation.ofForm (𝓡 3) finrank_euclideanSpace_fin.symm
    ((quotientForm Quaternion.signSubgroup).csForm (2 / 3))
    continuousInCharts_csForm_quotientForm
    (csForm_quotientForm_ne_zero Quaternion.signSubgroup)

/-- The integral over real projective three-space of the Chern–Simons form of the connection
`quotientForm Quaternion.signSubgroup`, for the orientation defined by this form, is `4 π²`:
four times half the volume `2 π²` of the round three-sphere. -/
theorem integral_csForm_quotientForm_signSubgroup :
    Manifold.integral (𝓡 3) projectiveOrientation
      ((quotientForm Quaternion.signSubgroup).csForm (2 / 3)) = 4 * Real.pi ^ 2 := by
  have h3 : 3 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  set b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr h3) with hb
  have hvol : b.addHaar = volume := by
    rw [hb, Module.Basis.addHaar_reindex]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume
  have hv : ∀ i : Fin 3, b (Fin.cast h3 i) = EuclideanSpace.single i (1 : ℝ) := by
    intro i
    rw [hb, Module.Basis.reindex_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    rfl
  have hnull : ∀ x : SphereQuotient Quaternion.signSubgroup,
      b.addHaar ((extChartAt (𝓡 3) x).target \
        (extChartAt (𝓡 3) x).symm ⁻¹' (projectiveParam 1 '' univ)) = 0 := fun x =>
    Manifold.addHaar_target_diff_preimage_eq_zero (𝓡 3) b.addHaar
      (Φ := fun i : Fin 3 => projectiveParam (imaginaryUnit i))
      (N := fun i : Fin 3 => {y : EuclideanSpace ℝ (Fin 3) | y i = 0})
      (fun i z _ => mdifferentiableAt_projectiveParam _ z)
      (fun i => addHaar_coordinate_plane _ i) compl_image_projectiveParam_one_subset x
  have hE : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have key := Manifold.integral_ofForm_eq_setIntegral (𝓡 3) h3 hE
    continuousInCharts_csForm_quotientForm
    (csForm_quotientForm_ne_zero Quaternion.signSubgroup) b
    (g := projectiveParam 1) MeasurableSet.univ
    (fun z _ => mdifferentiableAt_projectiveParam 1 z) injective_projectiveParam_one.injOn hnull
  refine key.trans ?_
  rw [Measure.restrict_univ, hvol]
  have hint : ∀ z : EuclideanSpace ℝ (Fin 3),
      |(quotientForm Quaternion.signSubgroup).csForm (2 / 3) (projectiveParam 1 z)
        (fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (projectiveParam 1) z
          (b (Fin.cast h3 i)))| = 4 * ((1 + ‖z‖ ^ 2)⁻¹) ^ 2 := by
    intro z
    have hfun : (fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (projectiveParam 1) z
        (b (Fin.cast h3 i))) =
        ![mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (projectiveParam 1) z
            (EuclideanSpace.single 0 1),
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (projectiveParam 1) z
            (EuclideanSpace.single 1 1),
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (projectiveParam 1) z
            (EuclideanSpace.single 2 1)] := by
      funext i
      rw [hv i]
      fin_cases i <;> rfl
    rw [hfun, csForm_projectiveParam, abs_of_nonneg (by positivity)]
  simp only [hint]
  rw [integral_const_mul, EuclideanSpace.integral_inv_one_add_norm_sq_sq]

/-- **The Chern–Simons invariant of real projective three-space.**  For the orientation defined
by its Chern–Simons form, the flat `SU(2)`-connection `quotientForm Quaternion.signSubgroup` has
Chern–Simons functional `1 / 2`. -/
theorem chernSimons_projectiveOrientation :
    chernSimons projectiveOrientation (quotientForm Quaternion.signSubgroup) = 1 / 2 := by
  rw [chernSimons_eq_ofReal_of_le_unitaryGroup Matrix.specialUnitaryGroup_le_unitaryGroup,
    integral_csForm_quotientForm_signSubgroup]
  have h : (1 / (8 * Real.pi ^ 2) * (4 * Real.pi ^ 2) : ℝ) = 1 / 2 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [h]
  norm_num

/-- For each orientation of real projective three-space the Chern–Simons functional of the flat
`SU(2)`-connection `quotientForm Quaternion.signSubgroup` is `1 / 2` or `-1 / 2`. -/
theorem chernSimons_quotientForm_signSubgroup
    (o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)) :
    chernSimons o (quotientForm Quaternion.signSubgroup) = 1 / 2 ∨
      chernSimons o (quotientForm Quaternion.signSubgroup) = -(1 / 2) := by
  rcases Manifold.Orientation.eq_or_eq_neg o projectiveOrientation with h | h
  · left
    rw [h, chernSimons_projectiveOrientation]
  · right
    rw [h]
    unfold chernSimons
    rw [Manifold.integral_neg_orientation, mul_neg]
    exact congrArg Neg.neg chernSimons_projectiveOrientation

/-- **The Chern–Simons invariant of real projective three-space modulo the integers.**  For
every orientation, the flat `SU(2)`-connection `quotientForm Quaternion.signSubgroup` has
Chern–Simons functional `1 / 2` modulo `1`. -/
theorem coe_chernSimons_quotientForm_signSubgroup
    (o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)) :
    (chernSimons o (quotientForm Quaternion.signSubgroup) : AddCircle (1 : ℂ)) =
      ((1 / 2 : ℂ) : AddCircle (1 : ℂ)) := by
  rcases chernSimons_quotientForm_signSubgroup o with h | h
  · rw [h]
  · rw [h]
    refine (QuotientAddGroup.eq (s := AddSubgroup.zmultiples (1 : ℂ))).2 ?_
    have h1 : -(-(1 / 2 : ℂ)) + 1 / 2 = 1 := by norm_num
    rw [h1]
    exact AddSubgroup.mem_zmultiples 1

/-- The class of `1 / 2` modulo the integers is not zero. -/
theorem coe_half_ne_zero : ((1 / 2 : ℂ) : AddCircle (1 : ℂ)) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℂ)).1 h
  have h2 : (2 * n : ℤ) = 1 := by
    have : (2 * (n : ℝ)) = 1 := by
      rw [zsmul_eq_mul, mul_one] at hn
      have h3 := congrArg Complex.re hn
      simp at h3
      linarith
    exact_mod_cast this
  omega

end Gauge.MaurerCartan

end
