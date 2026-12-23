/-
Tests for unit conormal tori and Legendrian isotopy.
-/
import Canon.Knot.ConormalTorus
import Canon.Knot.Standard
import Canon.Skein.AmbientIsotopyB
import Canon.Lemmas.CircleFibration.PeriodicLift
import Canon.Lemmas.Geometry.Conifold.Conormal
import Canon.Lemmas.Geometry.Conifold.NormalFrame
import Canon.Lemmas.Knot.ConormalTorusIsotopy
import Canon.Lemmas.Knot.OrientedSurfaceOfSphere
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Legendrian.TorusPhase
import Canon.Lemmas.Manifold.CircleExp
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# Tests for conormal tori

The conormal torus of the great circle is the Legendrian torus `(z, w) ↦ ((z, 0), (0, w))`; the
torus `(z, w) ↦ ((z, w), (i z, i w)) / √2` of orthonormal pairs is not Legendrian.  For every knot
the form `p dq` vanishes on the conormal torus, a linear isometry of `ℝ⁴` carries conormal tori to
conormal tori, and two great circles have Legendrian isotopic conormal tori.  For every knot the
conormal torus is the image of a Legendrian embedding of the torus.  Legendrian isotopy is
symmetric and transitive, and there are two Legendrian tori that are not isotopic: along a loop
the phase of one turns and that of the other does not.

The source's `S*ℝ³` is recovered: the inverse stereographic projection lifts to a map
`S*ℝ³ → U*S³` that carries the unit conormals of a knot of `ℝ³` onto the conormal torus of its
image, and Legendrian embeddings and isotopies to the same.  An ambient isotopy of knots lifts to
a Legendrian isotopy of their conormal tori.
-/

namespace Knot.ConormalTorusSanity

open scoped Manifold ContDiff RealInnerProductSpace

open Metric

noncomputable section

/-- Euclidean four-space. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The inclusion of the torus in `ℂ²`. -/
def incl : Circle × Circle → ℂ × ℂ :=
  Prod.map (fun z : Circle => (z : ℂ)) (fun z : Circle => (z : ℂ))

theorem incl_apply (x : Circle × Circle) : incl x = ((x.1 : ℂ), (x.2 : ℂ)) := rfl

attribute [local instance] finrank_real_complex_fact'

theorem contMDiff_incl : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ incl := by
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have := ContMDiff.prodMk_space (hc.comp (contMDiff_fst (I := 𝓡 1) (J := 𝓡 1)))
    (hc.comp (contMDiff_snd (I := 𝓡 1) (J := 𝓡 1)))
  exact this

theorem injective_mfderiv_incl (x : Circle × Circle) :
    Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) incl x) := by
  have hd : ∀ z : Circle, MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) z :=
    fun z =>
    (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞) z).mdifferentiableAt (by simp)
  rw [incl, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, mfderiv_prodMap (hd x.1) (hd x.2)]
  exact Function.Injective.prodMap (mfderiv_coe_sphere_injective (E := ℂ) x.1)
    (mfderiv_coe_sphere_injective (E := ℂ) x.2)

theorem injective_incl : Function.Injective incl :=
  Function.Injective.prodMap Subtype.val_injective Subtype.val_injective

/-- The point `(x₀, x₁, x₂, x₃)`. -/
def vec : (Fin 4 → ℝ) →L[ℝ] E4 := ((EuclideanSpace.equiv (Fin 4) ℝ).symm : (Fin 4 → ℝ) →L[ℝ] E4)

theorem inner_vec (x y : Fin 4 → ℝ) :
    ⟪vec x, vec y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp [vec, PiLp.inner_apply, Fin.sum_univ_four, mul_comm]

theorem norm_vec (x : Fin 4 → ℝ) (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1) :
    ‖vec x‖ = 1 := by
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
    ← real_inner_self_eq_norm_sq, inner_vec]
  linarith

theorem sq_circle (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  linarith

/-- The linear map `(z, w) ↦ ((z, 0), (0, w))`. -/
def conormalMap : ℂ × ℂ →L[ℝ] E4 × E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (vec ![x.1.re, x.1.im, 0, 0], vec ![0, 0, x.2.re, x.2.im])
      map_add' := fun x y => by ext i <;> fin_cases i <;> simp [vec]
      map_smul' := fun c x => by ext i <;> fin_cases i <;> simp [vec] }

theorem conormalMap_apply (x : ℂ × ℂ) :
    conormalMap x = (vec ![x.1.re, x.1.im, 0, 0], vec ![0, 0, x.2.re, x.2.im]) := rfl

/-- The conormal torus of the great circle. -/
def great : Circle × Circle → E4 × E4 := conormalMap ∘ incl

theorem mfderiv_linear (L : ℂ × ℂ →L[ℝ] E4 × E4) (x : Circle × Circle)
    (v : TangentSpace ((𝓡 1).prod (𝓡 1)) x) :
    (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E4 × E4) (L ∘ incl) x v : E4 × E4) =
      L (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) incl x v) := by
  rw [mfderiv_comp x (I' := 𝓘(ℝ, ℂ × ℂ))
    L.differentiableAt.mdifferentiableAt (contMDiff_incl.mdifferentiable (by simp) x),
    ContinuousLinearMap.mfderiv_eq]
  rfl

theorem contMDiff_linear (L : ℂ × ℂ →L[ℝ] E4 × E4) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E4 × E4) ∞ (L ∘ incl) :=
  L.contDiff.contMDiff.comp contMDiff_incl

theorem conormalMap_injective : Function.Injective conormalMap := fun x y h => by
  rw [conormalMap_apply, conormalMap_apply, Prod.ext_iff] at h
  have h0 := congrArg (fun v : E4 => v 0) h.1
  have h1 := congrArg (fun v : E4 => v 1) h.1
  have h2 := congrArg (fun v : E4 => v 2) h.2
  have h3 := congrArg (fun v : E4 => v 3) h.2
  simp [vec] at h0 h1 h2 h3
  exact Prod.ext (Complex.ext h0 h1) (Complex.ext h2 h3)

/-- Example. The conormal torus of the great circle is a Legendrian embedding. -/
theorem isLegendrianEmbedding_great : IsLegendrianEmbedding great := by
  refine ⟨contMDiff_linear _, fun x => ⟨?_, ?_, ?_⟩, conormalMap_injective.comp injective_incl,
    fun x => ?_, fun x v => ?_⟩
  · exact norm_vec _ (by simpa [incl_apply] using sq_circle x.1)
  · exact norm_vec _ (by simpa [incl_apply] using sq_circle x.2)
  · simp [great, conormalMap_apply, inner_vec]
  · intro v w h
    have h' : conormalMap _ = conormalMap _ :=
      (mfderiv_linear conormalMap x v).symm.trans (h.trans (mfderiv_linear conormalMap x w))
    exact injective_mfderiv_incl x (conormalMap_injective h')
  · show ⟪(great x).2, (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E4 × E4) great x v : E4 × E4).1⟫ = 0
    rw [great, mfderiv_linear]
    have key : ∀ u u' : ℂ × ℂ, ⟪(conormalMap u).2, (conormalMap u').1⟫ = 0 := fun u u' => by
      simp [conormalMap_apply, inner_vec]
    exact key _ _

theorem coe_unknot (t : ℝ) :
    (unknot.toSphere 0 t : E4) = vec ![Real.cos t, Real.sin t, 0, 0] := by
  have hn : ‖unknot 0 t‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp [unknot, unknotCurve, Real.cos_sq_add_sin_sq]
  rw [Link.coe_toSphere_apply_of_norm_eq_one _ hn]
  ext i
  fin_cases i <;> simp [unknot, unknotCurve, vec]

theorem deriv_unknot (t : ℝ) :
    deriv (fun s => (unknot.toSphere 0 s : E4)) t = vec ![-Real.sin t, Real.cos t, 0, 0] := by
  rw [funext coe_unknot]
  refine (vec.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 fun i => ?_)).deriv
  fin_cases i
  · simpa using Real.hasDerivAt_cos t
  · simpa using Real.hasDerivAt_sin t
  · simpa using hasDerivAt_const t (0 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)

/-- Value. The unit conormal torus of the great circle is `{((z, 0), (0, w))}`. -/
theorem unitConormalTorus_unknot : unitConormalTorus unknot.toSphere = Set.range great := by
  ext x
  constructor
  · rintro ⟨t, h1, h2, h3, h4⟩
    rw [deriv_unknot] at h4
    rw [h1, coe_unknot] at h3
    obtain ⟨y, hy⟩ : ∃ y, x.2 = vec y := ⟨fun i => x.2 i, by ext i; simp [vec]⟩
    rw [hy, inner_vec] at h3 h4
    simp at h3 h4
    have hs := Real.sin_sq_add_cos_sq t
    have hy0 : y 0 = 0 := by linear_combination Real.cos t * h3 - Real.sin t * h4 - y 0 * hs
    have hy1 : y 1 = 0 := by linear_combination Real.sin t * h3 + Real.cos t * h4 - y 1 * hs
    have hw : ‖(⟨y 2, y 3⟩ : ℂ)‖ = 1 := by
      rw [hy, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
        ← real_inner_self_eq_norm_sq, inner_vec, hy0, hy1] at h2
      rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow, Complex.sq_norm,
        Complex.normSq_apply]
      simpa using h2
    refine ⟨(Circle.exp t, ⟨_, mem_sphere_zero_iff_norm.2 hw⟩), Prod.ext ?_ ?_⟩
    · rw [h1, coe_unknot]
      simp [great, conormalMap_apply, incl_apply, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
    · rw [hy]
      ext i
      fin_cases i <;> simp [great, conormalMap_apply, incl_apply, vec, hy0, hy1]
  · rintro ⟨⟨z, w⟩, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    refine ⟨t, ?_, norm_vec _ (by simpa [incl_apply] using sq_circle w), ?_, ?_⟩
    · rw [coe_unknot]
      simp [great, conormalMap_apply, incl_apply, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
    · simp [great, conormalMap_apply, inner_vec]
    · rw [deriv_unknot]
      simp [great, conormalMap_apply, inner_vec]

/-- Example. The conormal torus of the great circle is Legendrian isotopic to itself. -/
theorem legendrianIsotopic_unknot :
    LegendrianIsotopic (unitConormalTorus unknot.toSphere)
      (unitConormalTorus unknot.toSphere) :=
  ⟨fun _ => great, isLegendrianEmbedding_great.1.comp contMDiff_snd,
    fun _ => isLegendrianEmbedding_great, unitConormalTorus_unknot.symm,
    unitConormalTorus_unknot.symm⟩

/-- Property. The conormal torus lies in the unit cotangent bundle. -/
theorem unitConormalTorus_subset (K : Link (𝓡 3) (sphere (0 : E4) 1) 1) :
    ∀ x ∈ unitConormalTorus K, ‖x.1‖ = 1 ∧ ‖x.2‖ = 1 ∧ ⟪x.1, x.2⟫ = 0 := by
  rintro x ⟨t, h1, h2, h3, -⟩
  exact ⟨by rw [h1]; exact mem_sphere_zero_iff_norm.1 (K 0 t).2, h2, h3⟩

/-- Property. The conormal torus forgets the orientation of the knot. -/
theorem unitConormalTorus_reverse (K : Link (𝓡 3) (sphere (0 : E4) 1) 1) :
    unitConormalTorus K.reverse = unitConormalTorus K := by
  have hd : ∀ t, deriv (fun s => (K.reverse 0 s : E4)) t =
      -deriv (fun s => (K 0 s : E4)) (-t) := fun t =>
    deriv_comp_neg (f := fun s => (K 0 s : E4)) (x := t)
  ext x
  constructor
  · rintro ⟨t, h1, h2, h3, h4⟩
    rw [hd, inner_neg_right, neg_eq_zero] at h4
    exact ⟨-t, h1, h2, h3, h4⟩
  · rintro ⟨t, h1, h2, h3, h4⟩
    refine ⟨-t, ?_, h2, h3, ?_⟩
    · show x.1 = (K 0 (- -t) : E4)
      rw [neg_neg]; exact h1
    · rw [hd, neg_neg, inner_neg_right, h4, neg_zero]

/-- Non-example. The tangent covector `(e₀, e₁)` of the great circle is not conormal. -/
theorem tangent_not_mem :
    (vec ![1, 0, 0, 0], vec ![0, 1, 0, 0]) ∉ unitConormalTorus unknot.toSphere := by
  rw [unitConormalTorus_unknot]
  rintro ⟨x, hx⟩
  have := congrArg (fun p : E4 × E4 => p.2 1) hx
  simp [great, conormalMap_apply, vec] at this

/-- The linear map `(z, w) ↦ ((z, w), (i z, i w)) / √2`. -/
def contactMap : ℂ × ℂ →L[ℝ] E4 × E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ((1 / √2 : ℝ) • vec ![x.1.re, x.1.im, x.2.re, x.2.im],
        (1 / √2 : ℝ) • vec ![-x.1.im, x.1.re, -x.2.im, x.2.re])
      map_add' := fun x y => by ext i <;> fin_cases i <;> simp [vec, mul_add] <;> ring
      map_smul' := fun c x => by ext i <;> fin_cases i <;> simp [vec] <;> ring }

theorem contactMap_apply (x : ℂ × ℂ) :
    contactMap x = ((1 / √2 : ℝ) • vec ![x.1.re, x.1.im, x.2.re, x.2.im],
      (1 / √2 : ℝ) • vec ![-x.1.im, x.1.re, -x.2.im, x.2.re]) := rfl

/-- Non-example. A torus of orthonormal pairs on which `p dq` does not vanish is not Legendrian. -/
theorem not_isLegendrianEmbedding_contact : ¬ IsLegendrianEmbedding (contactMap ∘ incl) := by
  intro h
  let c : ℝ → Circle × Circle := fun s => (Circle.exp s, 1)
  have hc : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ c :=
    contMDiff_circleExp.prodMk contMDiff_const
  have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E4 × E4) ((contactMap ∘ incl) ∘ c) 0 =
      (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E4 × E4) (contactMap ∘ incl) (c 0)).comp
        (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) c 0) :=
    mfderiv_comp 0 ((contMDiff_linear _).mdifferentiable (by simp) _)
      (hc.mdifferentiable (by simp) _)
  have hd : HasDerivAt ((contactMap ∘ incl) ∘ c) (contactMap (Complex.I, 0)) 0 := by
    refine contactMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_
    have h1 : HasDerivAt (fun s : ℝ => (Circle.exp s : ℂ)) Complex.I 0 := by
      simp only [Circle.coe_exp]
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp
    exact h1.prodMk (hasDerivAt_const (0 : ℝ) ((1 : Circle) : ℂ))
  have h2 := h.2.2.2.2 (c 0) (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) c 0 (1 : ℝ))
  have h3 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E4 × E4) ((contactMap ∘ incl) ∘ c) 0 (1 : ℝ) : E4 × E4) =
      contactMap (Complex.I, 0) := by
    rw [mfderiv_eq_fderiv]
    exact hd.deriv
  rw [hcomp] at h3
  have h4 : ⟪((contactMap ∘ incl) (c 0)).2, (contactMap (Complex.I, 0)).1⟫ = 0 := by
    rw [← h3]; exact h2
  simp [contactMap_apply, incl_apply, c, inner_smul_left, inner_smul_right, inner_vec] at h4

/-- Property. Legendrian isotopy is symmetric. -/
theorem legendrianIsotopic_symm {Λ Λ' : Set (E4 × E4)} (h : LegendrianIsotopic Λ Λ') :
    LegendrianIsotopic Λ' Λ := by
  obtain ⟨Φ, hs, hL, h0, h1⟩ := h
  have h : ContDiff ℝ ∞ fun t : ℝ => 1 - t := contDiff_const.sub contDiff_id
  refine ⟨fun t => Φ (1 - t), hs.comp ((h.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    fun t => hL _, ?_, ?_⟩
  · simpa using h1
  · simpa using h0

/-- Non-example. The empty set is Legendrian isotopic to nothing. -/
theorem not_legendrianIsotopic_empty (Λ : Set (E4 × E4)) : ¬ LegendrianIsotopic ∅ Λ := by
  rintro ⟨Φ, -, -, h, -⟩
  exact (Set.range_nonempty (Φ 0)).ne_empty h

/-- Non-example. A set with a point off the unit cotangent bundle is not Legendrian isotopic to
itself. -/
theorem not_legendrianIsotopic_origin :
    ¬ LegendrianIsotopic ({0} : Set (E4 × E4)) {0} := by
  rintro ⟨Φ, -, hL, h, -⟩
  have : Φ 0 (1, 1) ∈ ({0} : Set (E4 × E4)) := h ▸ Set.mem_range_self _
  have h1 := ((hL 0).2.1 (1, 1)).1
  rw [Set.mem_singleton_iff.1 this] at h1
  simp at h1

/-- Non-example, in coordinates. The velocity of the great circle at `(1, 0, 0, 0)` is a unit
covector there that is not conormal. -/
theorem velocity_not_mem :
    ((!₂[1, 0, 0, 0] : EuclideanSpace ℝ (Fin 4)), (!₂[0, 1, 0, 0] : EuclideanSpace ℝ (Fin 4))) ∉
      unitConormalTorus unknot.toSphere :=
  tangent_not_mem

/-- Non-example. A constant map to an orthonormal pair is no embedding. -/
theorem not_isLegendrianEmbedding_const :
    ¬ IsLegendrianEmbedding fun _ : Circle × Circle =>
      ((!₂[1, 0, 0, 0] : EuclideanSpace ℝ (Fin 4)), (!₂[0, 1, 0, 0] : EuclideanSpace ℝ (Fin 4))) := by
  intro h
  have h1 : (((1 : Circle), (1 : Circle)) : Circle × Circle) = (Circle.exp Real.pi, 1) :=
    h.2.2.1 rfl
  have h2 := congrArg (fun z : Circle => (z : ℂ)) (congrArg Prod.fst h1)
  simp only [Circle.coe_one, Circle.coe_exp] at h2
  rw [Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- The linear map `(z, w) ↦ ((z, 0), (3 i z / 5, 4 w / 5))`. -/
def mixedMap : ℂ × ℂ →L[ℝ] E4 × E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (vec ![x.1.re, x.1.im, 0, 0],
        vec ![-(3 / 5) * x.1.im, 3 / 5 * x.1.re, 4 / 5 * x.2.re, 4 / 5 * x.2.im])
      map_add' := fun x y => by ext i <;> fin_cases i <;> simp [vec] <;> ring
      map_smul' := fun c x => by ext i <;> fin_cases i <;> simp [vec] <;> ring }

/-- Non-example. A torus of orthonormal pairs over the great circle whose covectors pair with the
velocity of the circle to `3/5` is not Legendrian. -/
theorem not_isLegendrianEmbedding_mixed :
    ¬ IsLegendrianEmbedding fun x : Circle × Circle =>
      ((!₂[(x.1 : ℂ).re, (x.1 : ℂ).im, 0, 0] : EuclideanSpace ℝ (Fin 4)),
        (!₂[-(3 / 5) * (x.1 : ℂ).im, 3 / 5 * (x.1 : ℂ).re, 4 / 5 * (x.2 : ℂ).re,
          4 / 5 * (x.2 : ℂ).im] : EuclideanSpace ℝ (Fin 4))) := by
  intro h
  let c : ℝ → Circle × Circle := fun s => (Circle.exp s, 1)
  have hc : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ c :=
    contMDiff_circleExp.prodMk contMDiff_const
  have h' : IsLegendrianEmbedding (mixedMap ∘ incl) := h
  have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E4 × E4) ((mixedMap ∘ incl) ∘ c) 0 =
      (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E4 × E4) (mixedMap ∘ incl) (c 0)).comp
        (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) c 0) :=
    mfderiv_comp 0 ((contMDiff_linear _).mdifferentiable (by simp) _)
      (hc.mdifferentiable (by simp) _)
  have hd : HasDerivAt ((mixedMap ∘ incl) ∘ c) (mixedMap (Complex.I, 0)) 0 := by
    refine mixedMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_
    have h1 : HasDerivAt (fun s : ℝ => (Circle.exp s : ℂ)) Complex.I 0 := by
      simp only [Circle.coe_exp]
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp
    exact h1.prodMk (hasDerivAt_const (0 : ℝ) ((1 : Circle) : ℂ))
  have h2 := h'.2.2.2.2 (c 0) (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) c 0 (1 : ℝ))
  have h3 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E4 × E4) ((mixedMap ∘ incl) ∘ c) 0 (1 : ℝ) : E4 × E4) =
      mixedMap (Complex.I, 0) := by
    rw [mfderiv_eq_fderiv]
    exact hd.deriv
  rw [hcomp] at h3
  have h4 : ⟪((mixedMap ∘ incl) (c 0)).2, (mixedMap (Complex.I, 0)).1⟫ = 0 := by
    rw [← h3]; exact h2
  simp [mixedMap, incl_apply, c, inner_vec] at h4

/-- The conormal map of the great circle turned by the angle `a` in the plane of `x₁` and `x₂`. -/
def turnedMap (a : ℝ) : ℂ × ℂ →L[ℝ] E4 × E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (vec ![x.1.re, Real.cos a * x.1.im, Real.sin a * x.1.im, 0],
        vec ![0, -Real.sin a * x.2.re, Real.cos a * x.2.re, x.2.im])
      map_add' := fun x y => by ext i <;> fin_cases i <;> simp [vec] <;> ring
      map_smul' := fun c x => by ext i <;> fin_cases i <;> simp [vec] <;> ring }

theorem turnedMap_apply (a : ℝ) (x : ℂ × ℂ) :
    turnedMap a x = (vec ![x.1.re, Real.cos a * x.1.im, Real.sin a * x.1.im, 0],
      vec ![0, -Real.sin a * x.2.re, Real.cos a * x.2.re, x.2.im]) := rfl

theorem turnedMap_injective (a : ℝ) : Function.Injective (turnedMap a) := fun x y h => by
  rw [turnedMap_apply, turnedMap_apply, Prod.ext_iff] at h
  have h0 := congrArg (fun v : E4 => v 0) h.1
  have h1 := congrArg (fun v : E4 => v 1) h.1
  have h2 := congrArg (fun v : E4 => v 2) h.1
  have k1 := congrArg (fun v : E4 => v 1) h.2
  have k2 := congrArg (fun v : E4 => v 2) h.2
  have k3 := congrArg (fun v : E4 => v 3) h.2
  simp [vec, -mul_eq_mul_left_iff] at h0 h1 h2 k1 k2 k3
  have hs := Real.sin_sq_add_cos_sq a
  refine Prod.ext (Complex.ext h0 ?_) (Complex.ext ?_ k3)
  · linear_combination Real.cos a * h1 + Real.sin a * h2 - (x.1.im - y.1.im) * hs
  · linear_combination Real.cos a * k2 + Real.sin a * k1 - (x.2.re - y.2.re) * hs

/-- Example. A turned conormal torus is a Legendrian embedding. -/
theorem isLegendrianEmbedding_turned (a : ℝ) : IsLegendrianEmbedding (turnedMap a ∘ incl) := by
  have hs := Real.sin_sq_add_cos_sq a
  refine ⟨contMDiff_linear _, fun x => ⟨?_, ?_, ?_⟩, (turnedMap_injective a).comp injective_incl,
    fun x => ?_, fun x v => ?_⟩
  · exact norm_vec _ (by
      simp [incl_apply]
      linear_combination sq_circle x.1 + (x.1 : ℂ).im ^ 2 * hs)
  · exact norm_vec _ (by
      simp [incl_apply]
      linear_combination sq_circle x.2 + (x.2 : ℂ).re ^ 2 * hs)
  · simp [turnedMap_apply, inner_vec]
    ring
  · intro v w h
    have h' : turnedMap a _ = turnedMap a _ :=
      (mfderiv_linear (turnedMap a) x v).symm.trans (h.trans (mfderiv_linear (turnedMap a) x w))
    exact injective_mfderiv_incl x (turnedMap_injective a h')
  · rw [mfderiv_linear]
    have key : ∀ u u' : ℂ × ℂ, ⟪(turnedMap a u).2, (turnedMap a u').1⟫ = 0 := fun u u' => by
      simp [turnedMap_apply, inner_vec]
      ring
    exact key _ _

/-- The turned tori form a smooth family. -/
theorem contMDiff_turned :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, E4 × E4) ∞
      (fun p : ℝ × (Circle × Circle) => (turnedMap (p.1 * (Real.pi / 2)) ∘ incl) p.2) := by
  have hG : ContDiff ℝ ∞ fun p : ℝ × (ℂ × ℂ) =>
      (vec ![p.2.1.re, Real.cos (p.1 * (Real.pi / 2)) * p.2.1.im,
        Real.sin (p.1 * (Real.pi / 2)) * p.2.1.im, 0],
        vec ![0, -Real.sin (p.1 * (Real.pi / 2)) * p.2.2.re,
          Real.cos (p.1 * (Real.pi / 2)) * p.2.2.re, p.2.2.im]) := by
    have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
    have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
    refine (vec.contDiff.comp (contDiff_pi.2 fun i => ?_)).prodMk
      (vec.contDiff.comp (contDiff_pi.2 fun i => ?_)) <;> fin_cases i <;> simp <;> fun_prop
  exact hG.contMDiff.comp
    ((contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := (𝓡 1).prod (𝓡 1))).prodMk_space
      (contMDiff_incl.comp contMDiff_snd))

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Property. A linear isometry of `ℝ⁴` carries the conormal torus of a knot to the conormal torus
of the image knot. -/
theorem unitConormalTorus_rotate (K : Link (𝓡 3) (sphere (0 : E4) 1) 1) (A : E4 ≃ₗᵢ[ℝ] E4) :
    unitConormalTorus (K.rotate A) = Prod.map A A '' unitConormalTorus K := by
  have hd : ∀ t, deriv (fun s => (K.rotate A 0 s : E4)) t =
      A (deriv (fun s => (K 0 s : E4)) t) := fun t => by
    have h := (((K.contDiff_coe_sphere 0).differentiable (by simp)) t).hasDerivAt
    have h' := A.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t h
    rw [show (fun s => (K.rotate A 0 s : E4)) = fun s => A (K 0 s : E4) from
      funext fun s => Link.coe_rotate_apply ..]
    exact h'.deriv
  ext x
  constructor
  · rintro ⟨t, h1, h2, h3, h4⟩
    obtain ⟨p, hp⟩ := A.surjective x.2
    rw [hd, ← hp, A.inner_map_map] at h4
    rw [h1, Link.coe_rotate_apply, ← hp, A.inner_map_map] at h3
    rw [← hp, A.norm_map] at h2
    exact ⟨((K 0 t : E4), p), ⟨t, rfl, h2, h3, h4⟩,
      Prod.ext (by rw [h1, Link.coe_rotate_apply]; rfl) hp⟩
  · rintro ⟨y, ⟨t, h1, h2, h3, h4⟩, rfl⟩
    refine ⟨t, by simp [h1, Link.coe_rotate_apply], by simp [h2], ?_, ?_⟩
    · simpa using h3
    · rw [hd]
      simpa using h4

/-- Example. Two great circles, not equal as sets, have Legendrian isotopic conormal tori. -/
theorem exists_legendrianIsotopic_conormal :
    ∃ K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      unitConormalTorus K ≠ unitConormalTorus K' ∧
        LegendrianIsotopic (unitConormalTorus K) (unitConormalTorus K') := by
  let A := InnerProductGeometry.coordRotation (1 : Fin 4) 2 (by decide) (Real.pi / 2)
  have hmap : ∀ (a : ℝ) (x : ℂ × ℂ), Prod.map
      (InnerProductGeometry.coordRotation (1 : Fin 4) 2 (by decide) a)
      (InnerProductGeometry.coordRotation (1 : Fin 4) 2 (by decide) a) (conormalMap x) =
      turnedMap a x := fun a x => by
    refine Prod.ext ?_ ?_ <;> ext i <;>
      simp only [Prod.map_fst, Prod.map_snd, InnerProductGeometry.coordRotation_apply] <;>
      fin_cases i <;> simp [conormalMap_apply, turnedMap_apply, vec]
  have h0 : unitConormalTorus unknot.toSphere =
      Set.range (turnedMap (0 * (Real.pi / 2)) ∘ incl) := by
    rw [unitConormalTorus_unknot]
    refine congrArg Set.range (funext fun x => ?_)
    simp [great, conormalMap_apply, turnedMap_apply]
  have h1 : unitConormalTorus (unknot.toSphere.rotate A) =
      Set.range (turnedMap (1 * (Real.pi / 2)) ∘ incl) := by
    rw [unitConormalTorus_rotate, unitConormalTorus_unknot, ← Set.range_comp, one_mul]
    exact congrArg Set.range (funext fun x => hmap _ (incl x))
  refine ⟨unknot.toSphere, unknot.toSphere.rotate A, ?_, fun t => turnedMap (t * (Real.pi / 2)) ∘ incl,
    contMDiff_turned, fun t => isLegendrianEmbedding_turned _, h0.symm, h1.symm⟩
  rw [h0, h1]
  intro h
  obtain ⟨x, hx⟩ := h ▸ Set.mem_range_self
    (f := turnedMap (0 * (Real.pi / 2)) ∘ incl) (Circle.exp (Real.pi / 2), (1 : Circle))
  have := congrArg (fun p : E4 × E4 => p.1 1) hx
  simp [turnedMap_apply, incl_apply, vec, Complex.exp_ofReal_mul_I_im] at this

/-- Example. Turning the sphere moves the conormal torus of the great circle by a Legendrian
isotopy to another torus. -/
theorem exists_legendrianIsotopic_ne :
    ∃ Λ Λ' : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)),
      Λ ≠ Λ' ∧ LegendrianIsotopic Λ Λ' :=
  let ⟨_, _, h, h'⟩ := exists_legendrianIsotopic_conormal
  ⟨_, _, h, h'⟩

/-- Property. For every knot the form `p dq` vanishes on its conormal torus: along a
differentiable curve in the torus the velocity of the base point is orthogonal to the covector. -/
theorem inner_eq_zero_of_hasDerivAt (K : Link (𝓡 3) (sphere (0 : E4) 1) 1) {γ : ℝ → E4 × E4}
    (hγ : ∀ s, γ s ∈ unitConormalTorus K) {s : ℝ} {a : E4}
    (ha : HasDerivAt (fun r => (γ r).1) a s) : ⟪(γ s).2, a⟫ = 0 := by
  let c : ℝ → E4 := fun t => (K 0 t : E4)
  have hc : ContDiff ℝ ∞ c := K.contDiff_coe_sphere 0
  have hper : Function.Periodic c (2 * Real.pi) := fun t => congrArg Subtype.val (K.periodic 0 t)
  obtain ⟨t₀, ht₀, -, -, hp⟩ := hγ s
  have hc0 : HasDerivAt c (deriv c t₀) t₀ := ((hc.differentiable (by simp)) t₀).hasDerivAt
  have hne : deriv c t₀ ≠ 0 :=
    Link.deriv_comp_ne_zero_of_injective_mfderiv
      ((contMDiff_coe_sphere (E := E4) (n := 3) (m := ∞)).mdifferentiable (by simp) _)
      ((K.contMDiff 0).mdifferentiable (by simp) _) (mfderiv_coe_sphere_injective _)
      (K.mfderiv_ne_zero 0 t₀)
  have hτ : ∀ r, ∃ τ ∈ Set.Icc (t₀ - Real.pi) (t₀ + Real.pi), (γ r).1 = c τ := fun r => by
    obtain ⟨t, ht, -, -, -⟩ := hγ r
    obtain ⟨τ, hmem, hτ⟩ := hper.exists_mem_Ico (mul_pos two_pos Real.pi_pos) t (t₀ - Real.pi)
    exact ⟨τ, ⟨hmem.1, by linarith [hmem.2]⟩, ht.trans hτ⟩
  choose τ hmem hτc using hτ
  have hlim : Filter.Tendsto τ (nhds s) (nhds t₀) := by
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
      (Filter.Eventually.of_forall hmem) fun u hu hcl => ?_
    have h1 : MapClusterPt (c u) (nhds s) (fun r => (γ r).1) := by
      have := hcl.tendsto_comp (hc.continuous.tendsto u)
      simpa [Function.comp_def, ← hτc] using this
    have h2 : c u = (γ s).1 := by
      exact eq_of_nhds_neBot (ClusterPt.mono h1 ha.continuousAt)
    obtain ⟨-, n, hn⟩ := K.injective (i := 0) (j := 0) (s := u) (t := t₀)
      (Subtype.ext (h2.trans ht₀))
    have : n = 0 := by
      rcases Int.lt_trichotomy n 0 with h | h | h
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        nlinarith [hu.1, Real.pi_pos]
      · exact h
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith [hu.2, Real.pi_pos]
    rw [this] at hn
    simpa [sub_eq_zero] using hn
  have hq : ∀ r, (γ r).1 - (γ s).1 = c (τ r) - c t₀ := fun r => by rw [hτc r, ht₀]
  have hbig : (fun r => τ r - t₀) =O[nhds s] fun r => r - s := by
    refine ((hc0.isTheta_sub hne).isBigO_symm.comp_tendsto
      (hlim.prodMk (Filter.tendsto_pure.2 (Filter.Eventually.of_forall fun _ => rfl)))).trans ?_
    exact (ha.isBigO_sub.congr_left hq)
  have hsmall : (fun r => ⟪(γ s).2, (γ r).1 - (γ s).1⟫) =o[nhds s] fun r => r - s := by
    have h := ((hc0.isLittleO.comp_tendsto hlim).trans_isBigO hbig)
    refine (Asymptotics.IsBigO.of_bound ‖(γ s).2‖ (Filter.Eventually.of_forall fun r => ?_)).trans_isLittleO h
    simp only [Function.comp_apply]
    rw [hq, Real.norm_eq_abs]
    refine le_trans (le_of_eq ?_) (abs_real_inner_le_norm _ _)
    rw [inner_sub_right (y := c (τ r) - c t₀), inner_smul_right, hp, mul_zero, sub_zero]
  have hd : HasDerivAt (fun r => ⟪(γ s).2, (γ r).1⟫) 0 s := by
    rw [hasDerivAt_iff_isLittleO]
    simpa [inner_sub_right] using hsmall
  exact ((innerSL ℝ (γ s).2).hasFDerivAt.comp_hasDerivAt s ha).unique hd

/-- Property. A smooth injective immersion of the torus into the conormal torus of any knot is a
Legendrian embedding. -/
theorem isLegendrianEmbedding_of_mem (K : Link (𝓡 3) (sphere (0 : E4) 1) 1)
    {φ : Circle × Circle → E4 × E4}
    (hs : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E4 × E4) ∞ φ) (hi : Function.Injective φ)
    (hd : ∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E4 × E4) φ x))
    (hK : ∀ x, φ x ∈ unitConormalTorus K) : IsLegendrianEmbedding φ := by
  refine ⟨hs, fun x => unitConormalTorus_subset K _ (hK x), hi, hd, fun x v => ?_⟩
  set e := extChartAt ((𝓡 1).prod (𝓡 1)) x
  have hs' := (hs.mdifferentiable (by simp)) x
  have hw : DifferentiableAt ℝ (φ ∘ e.symm) (e x) := by
    have h := ((mdifferentiableAt_iff φ x).1 hs').2
    rw [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at h
    exact h
  obtain ⟨w, hwv⟩ : ∃ w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), w = v := ⟨v, rfl⟩
  have hm : (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E4 × E4) φ x v : E4 × E4) =
      fderiv ℝ (φ ∘ e.symm) (e x) w := by
    rw [hs'.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ, hwv]
    rfl
  have he : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  have hline := hw.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (e x)) (by simp)
  have h := inner_eq_zero_of_hasDerivAt K
    (γ := fun r => φ (e.symm (e x + id r • w))) (fun r => hK _)
    ((ContinuousLinearMap.fst ℝ E4 E4).hasFDerivAt.comp_hasDerivAt 0 hline)
  have h' : e.symm (e x + id (0 : ℝ) • w) = x := by
    rw [id, zero_smul, add_zero, he]
  rw [hm]
  simp only [h', one_smul] at h
  exact h

/-! ### A Legendrian embedding for every knot -/

/-- A periodic smooth curve, as a function of the first point of the torus, is smooth. -/
theorem contMDiff_periodic_fst {f : ℝ → E4} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E4) ∞
      fun x : Circle × Circle => f (Complex.arg (x.1 : ℂ)) := by
  have hg : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun x : Circle × Circle => (x.1 : ℂ) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp (contMDiff_fst (I := 𝓡 1) (J := 𝓡 1))
  have h : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Fin 4 → ℝ) ∞
      fun (x : Circle × Circle) i => f (Complex.arg (x.1 : ℂ)) i :=
    contMDiff_pi_space.2 fun i =>
      Circle.contMDiff_periodic_arg (fun t => congrArg (fun v : E4 => v i) (hp t))
        (contDiff_euclidean.1 hf i) hg
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm : (Fin 4 → ℝ) →L[ℝ] E4).contMDiff.comp h

/-- Example. For every knot of the three-sphere the unit conormal torus is the image of a
Legendrian embedding of the two-torus. -/
theorem exists_isLegendrianEmbedding_range_eq (K : Link (𝓡 3) (sphere (0 : E4) 1) 1) :
    ∃ φ : Circle × Circle → E4 × E4,
      IsLegendrianEmbedding φ ∧ Set.range φ = unitConormalTorus K := by
  obtain ⟨T, e₁, e₂, hF⟩ := ConifoldTransition.exists_isKnotFrame K
  set γ : ℝ → E4 := fun t => (K 0 t : E4) with hγ
  set G := ConifoldTransition.unitConormalTorus γ e₁ e₂ with hG
  let φ : Circle × Circle → E4 × E4 := fun x => (γ (Complex.arg (x.1 : ℂ)),
    (x.2 : ℂ).re • e₁ (Complex.arg (x.1 : ℂ)) + (x.2 : ℂ).im • e₂ (Complex.arg (x.1 : ℂ)))
  have harg : ∀ {f : ℝ → E4}, Function.Periodic f (2 * Real.pi) → ∀ a : ℝ,
      f (Complex.arg (Circle.exp a : ℂ)) = f a := fun {f} hp a => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp a))
    rw [hm]
    exact hp.int_mul m _
  have hφ : ∀ a b, φ (Circle.exp a, Circle.exp b) = G (a, b) := fun a b => by
    simp only [φ, hG, ConifoldTransition.unitConormalTorus]
    rw [harg hF.periodic_curve, harg hF.periodic_normal₁, harg hF.periodic_normal₂, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hexp : ∀ x : Circle × Circle, ∃ a b, (Circle.exp a, Circle.exp b) = x := fun x =>
    ⟨_, _, Prod.ext (Circle.exp_arg x.1) (Circle.exp_arg x.2)⟩
  have hrange : Set.range φ = Set.range G := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨a, b, rfl⟩ := hexp x
      exact ⟨(a, b), (hφ a b).symm⟩
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      exact ⟨_, hφ a b⟩
  have hset : Set.range φ = unitConormalTorus K := by
    rw [hrange, hG, hF.range_unitConormalTorus]
    ext x
    constructor
    · rintro ⟨⟨⟨-, h3⟩, t, h1, h4⟩, h2⟩
      exact ⟨t, h1, h2, h3, h4⟩
    · rintro ⟨t, h1, h2, h3, h4⟩
      exact ⟨⟨⟨(congrArg norm h1).trans (norm_eq_of_mem_sphere (K 0 t)), h3⟩, t, h1, h4⟩,
        h2⟩
  have hsmooth : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E4 × E4) ∞ φ := by
    have hw : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun x : Circle × Circle => (x.2 : ℂ) :=
      (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp (contMDiff_snd (I := 𝓡 1) (J := 𝓡 1))
    exact (contMDiff_periodic_fst hF.contDiff_curve hF.periodic_curve).prodMk_space
      (((Complex.reCLM.contMDiff.comp hw).smul
          (contMDiff_periodic_fst hF.contDiff_normal₁ hF.periodic_normal₁)).add
        ((Complex.imCLM.contMDiff.comp hw).smul
          (contMDiff_periodic_fst hF.contDiff_normal₂ hF.periodic_normal₂)))
  have hD : ∀ t, Function.Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) := fun t =>
    ((Manifold.isLocalDiffeomorph_circleExp (n := ∞) t).mfderivToContinuousLinearEquiv
      (by simp)).bijective
  have hd : ∀ (a b : ℝ) (u : ℝ × ℝ),
      (show E4 × E4 from
        mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E4 × E4) φ (Circle.exp a, Circle.exp b)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp a u.1, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp b u.2)) =
        fderiv ℝ G (a, b) u := by
    intro a b u
    have he : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t := fun t =>
      ((contMDiff_circleExp (m := ∞)) t).mdifferentiableAt (by simp)
    have hc := mfderiv_comp (a, b) (hsmooth.mdifferentiable (by simp) (Prod.map Circle.exp
      Circle.exp (a, b))) ((he a).prodMap (he b))
    rw [mfderiv_prodMap (he a) (he b), show φ ∘ Prod.map Circle.exp Circle.exp = G from
      funext fun z => hφ z.1 z.2] at hc
    simp only [Prod.map_apply] at hc
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv] at hc
    exact (DFunLike.congr_fun hc u).symm
  refine ⟨φ, ⟨hsmooth, fun x => ?_, fun x y h => ?_, fun x => ?_, fun x v => ?_⟩, hset⟩
  · obtain ⟨t, h1, h2, h3, -⟩ := hset.subset (Set.mem_range_self x)
    exact ⟨h1 ▸ norm_eq_of_mem_sphere (K 0 t), h2, h3⟩
  · obtain ⟨a, b, rfl⟩ := hexp x
    obtain ⟨c, d, rfl⟩ := hexp y
    rw [hφ, hφ] at h
    obtain ⟨k, l, hk, hl⟩ := hF.unitConormalTorus_facts.2.2 _ _ h
    exact Prod.ext (Circle.exp_eq_exp.2 ⟨k, by linarith⟩) (Circle.exp_eq_exp.2 ⟨l, by linarith⟩)
  · obtain ⟨a, b, rfl⟩ := hexp x
    intro v w hvw
    obtain ⟨v₁, hv₁⟩ := (hD a).2 v.1
    obtain ⟨v₂, hv₂⟩ := (hD b).2 v.2
    obtain ⟨w₁, hw₁⟩ := (hD a).2 w.1
    obtain ⟨w₂, hw₂⟩ := (hD b).2 w.2
    have h1 := hd a b ((v₁ : ℝ), (v₂ : ℝ))
    have h2 := hd a b ((w₁ : ℝ), (w₂ : ℝ))
    rw [hv₁, hv₂] at h1
    rw [hw₁, hw₂] at h2
    have := hF.unitConormalTorus_facts.2.1 (a, b) (h1.symm.trans (hvw.trans h2))
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 this
    exact Prod.ext (hv₁.symm.trans hw₁) (hv₂.symm.trans hw₂)
  · obtain ⟨a, b, rfl⟩ := hexp x
    obtain ⟨v₁, hv₁⟩ := (hD a).2 v.1
    obtain ⟨v₂, hv₂⟩ := (hD b).2 v.2
    have h1 := hd a b ((v₁ : ℝ), (v₂ : ℝ))
    rw [hv₁, hv₂] at h1
    have hfst : (fderiv ℝ G (a, b) ((v₁ : ℝ), (v₂ : ℝ))).1 = (show ℝ from v₁) • deriv γ a := by
      have hs : HasFDerivAt (fun z : ℝ × ℝ => (G z).1)
          (((ContinuousLinearMap.fst ℝ E4 E4).comp (fderiv ℝ G (a, b)))) (a, b) :=
        hasFDerivAt_fst.comp _
          ((hF.contDiff_unitConormalTorus.differentiable (by simp) _).hasFDerivAt)
      have hs' : HasFDerivAt (fun z : ℝ × ℝ => (G z).1)
          ((ContinuousLinearMap.toSpanSingleton ℝ (deriv γ a)).comp
            (ContinuousLinearMap.fst ℝ ℝ ℝ)) (a, b) :=
        (hF.contDiff_curve.differentiable (by simp) a).hasDerivAt.hasFDerivAt.comp
          ((a, b) : ℝ × ℝ) (f := Prod.fst) hasFDerivAt_fst
      exact DFunLike.congr_fun (hs.unique hs') ((v₁ : ℝ), (v₂ : ℝ))
    refine (congrArg (fun w : E4 × E4 => ⟪(φ (Circle.exp a, Circle.exp b)).2, w.1⟫) h1).trans ?_
    rw [hfst, hφ, real_inner_smul_right]
    exact mul_eq_zero_of_right _ (hF.inner_normal_deriv a _ _)

/-! ### Isotopy is transitive and does not join all tori -/

/-- Property. Legendrian isotopy is transitive, however the two families parametrize the torus in
the middle. -/
theorem legendrianIsotopic_trans {Λ Λ' Λ'' : Set (E4 × E4)} (h : LegendrianIsotopic Λ Λ')
    (h' : LegendrianIsotopic Λ' Λ'') : LegendrianIsotopic Λ Λ'' :=
  h.trans h'

open Legendrian.TorusPhase in
/-- Example. The twisted torus is a Legendrian embedding. -/
theorem isLegendrianEmbedding_twistedTorus : IsLegendrianEmbedding twistedTorus :=
  ⟨contMDiff_twistedTorus, twistedTorus_mem, injective_twistedTorus, twistedTorus_legendrian⟩

open Legendrian.TorusPhase in
/-- Non-example. No Legendrian isotopy joins the torus `((z, 0), (0, w))` to the twisted one: the
phase of every intermediate torus would have to vanish somewhere. -/
theorem not_legendrianIsotopic_great_twisted :
    ¬ LegendrianIsotopic (Set.range greatTorus) (Set.range twistedTorus) := by
  rintro ⟨Φ, hs, hL, h0, h1⟩
  exact false_of_family hs (fun t => (hL t).2.1) (fun t => (hL t).2.2.2.1)
    (fun t => (hL t).2.2.2.2) (hL 1).2.2.1 h0 h1

open Legendrian.TorusPhase in
/-- Non-example. Two Legendrian tori need not be Legendrian isotopic. -/
theorem exists_not_legendrianIsotopic :
    ∃ φ χ : Circle × Circle → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      IsLegendrianEmbedding φ ∧ IsLegendrianEmbedding χ ∧
        ¬ LegendrianIsotopic (Set.range φ) (Set.range χ) :=
  ⟨greatTorus, twistedTorus,
    ⟨contMDiff_greatTorus, greatTorus_mem, injective_greatTorus, greatTorus_legendrian⟩,
    isLegendrianEmbedding_twistedTorus, not_legendrianIsotopic_great_twisted⟩

open Legendrian.TorusPhase in
/-- Non-example. A Legendrian torus that is not isotopic to the conormal torus of the great
circle. -/
theorem not_legendrianIsotopic_unknot_twisted :
    ¬ LegendrianIsotopic (unitConormalTorus unknot.toSphere) (Set.range twistedTorus) := by
  rw [unitConormalTorus_unknot, show great = greatTorus from funext fun x =>
    Prod.ext (by ext i; fin_cases i <;> simp [great, conormalMap_apply, incl_apply, vec,
      greatTorus, emb_apply]) (by ext i; fin_cases i <;> simp [great, conormalMap_apply,
      incl_apply, vec, greatTorus, emb_apply])]
  exact not_legendrianIsotopic_great_twisted

/-! ### The source's `S*ℝ³` -/

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The inverse stereographic projection with values in `ℝ⁴`. -/
def stereoPoint (x : E3) : E4 := (stereoInv x : E4)

/-- The inverse stereographic projection is smooth. -/
theorem contDiff_stereoPoint : ContDiff ℝ ∞ stereoPoint := contDiff_coe_stereoInv

/-- The cotangent lift `S*ℝ³ → U*S³` of the inverse stereographic projection: a unit covector `ξ`
at `x` goes to the unit covector at the image point that has the same kernel and sign. -/
def stereoLift (x : E3 × E3) : E4 × E4 :=
  (stereoPoint x.1, ((‖x.1‖ ^ 2 + 1) / 2) • fderiv ℝ stereoPoint x.1 x.2)

/-- The lift is smooth. -/
theorem contDiff_stereoLift : ContDiff ℝ ∞ stereoLift := by
  have h : ContDiff ℝ ∞ fun x : E3 × E3 => fderiv ℝ stereoPoint x.1 x.2 :=
    ((contDiff_stereoPoint.fderiv_right le_rfl).comp contDiff_fst).clm_apply contDiff_snd
  exact (contDiff_stereoPoint.comp contDiff_fst).prodMk
    ((((contDiff_fst.norm_sq ℝ).add contDiff_const).div_const 2).smul h)

/-- Stereographic projection is conformal. -/
theorem inner_fderiv_stereoPoint (x a b : E3) :
    ⟪fderiv ℝ stereoPoint x a, fderiv ℝ stereoPoint x b⟫ = 4 / (‖x‖ ^ 2 + 1) ^ 2 * ⟪a, b⟫ :=
  inner_fderiv_stereoInv x a b

/-- Images of vectors are tangent to the sphere. -/
theorem inner_stereoPoint_fderiv (x a : E3) :
    ⟪stereoPoint x, fderiv ℝ stereoPoint x a⟫ = 0 :=
  inner_stereoInv_fderiv x a

/-- The covector of the lift pairs with the image of a vector as `ξ` does with the vector, up to
the positive factor `2 / (‖x‖² + 1)`. -/
theorem inner_stereoLift_snd (x : E3 × E3) (a : E3) :
    ⟪(stereoLift x).2, fderiv ℝ stereoPoint x.1 a⟫ = 2 / (‖x.1‖ ^ 2 + 1) * ⟪x.2, a⟫ := by
  have h : (0 : ℝ) < ‖x.1‖ ^ 2 + 1 := by positivity
  rw [stereoLift, real_inner_smul_left, inner_fderiv_stereoPoint]
  field_simp
  ring

/-- The lift keeps the length of covectors. -/
theorem norm_stereoLift_snd (x : E3 × E3) : ‖(stereoLift x).2‖ = ‖x.2‖ := by
  have h : (0 : ℝ) < ‖x.1‖ ^ 2 + 1 := by positivity
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, stereoLift, real_inner_smul_left,
    real_inner_smul_right, inner_fderiv_stereoPoint]
  field_simp
  ring

/-- The foot of the lift moves by the differential of the projection. -/
theorem fderiv_stereoLift_apply_fst (x v : E3 × E3) :
    (fderiv ℝ stereoLift x v).1 = fderiv ℝ stereoPoint x.1 v.1 := by
  have h := (contDiff_stereoLift.differentiable (by simp) x).hasFDerivAt
  have h' : HasFDerivAt (fun y : E3 × E3 => (stereoLift y).1)
      ((fderiv ℝ stereoPoint x.1).comp (ContinuousLinearMap.fst ℝ E3 E3)) x :=
    (contDiff_stereoPoint.differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst
  exact DFunLike.congr_fun ((hasFDerivAt_fst.comp x h).unique h') v

/-- The lift is injective. -/
theorem stereoLift_injective : Function.Injective stereoLift := by
  intro x y h
  have h1 : x.1 = y.1 := stereoInv_injective (Subtype.ext (congrArg Prod.fst h))
  refine Prod.ext h1 (fderiv_coe_stereoInv_injective x.1 ?_)
  have h2 : (stereoLift x).2 = (stereoLift y).2 := congrArg Prod.snd h
  have h0 : ((‖x.1‖ ^ 2 + 1) / 2 : ℝ) ≠ 0 := by positivity
  simp only [stereoLift, ← h1] at h2
  exact smul_right_injective E4 h0 h2

/-- The lift is an immersion. -/
theorem injective_fderiv_stereoLift (x : E3 × E3) :
    Function.Injective (fderiv ℝ stereoLift x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 : v.1 = 0 := by
    have := fderiv_stereoLift_apply_fst x v
    rw [hv] at this
    refine fderiv_coe_stereoInv_injective x.1 ?_
    rw [map_zero]
    exact this.symm
  obtain ⟨a, b⟩ := v
  obtain rfl : a = 0 := h1
  let L : E3 →L[ℝ] E4 := ((‖x.1‖ ^ 2 + 1) / 2 : ℝ) • fderiv ℝ stereoPoint x.1
  have hline : HasDerivAt (fun t : ℝ => stereoLift (x + t • ((0 : E3), b)))
      (fderiv ℝ stereoLift x ((0 : E3), b)) 0 :=
    (contDiff_stereoLift.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt _
  have hline' : HasDerivAt (fun t : ℝ => stereoLift (x + t • ((0 : E3), b)))
      ((0 : E4), L b) 0 := by
    have e : (fun t : ℝ => stereoLift (x + t • ((0 : E3), b))) =
        fun t => (stereoPoint x.1, L (x.2 + t • b)) := by
      funext t
      simp [stereoLift, L]
    rw [e]
    exact (hasDerivAt_const (0 : ℝ) (stereoPoint x.1)).prodMk
      (by simpa [Function.comp_def] using
        L.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
              (((hasDerivAt_id (0 : ℝ)).smul_const b).const_add x.2))
  have hb : L b = 0 := congrArg Prod.snd ((hline'.unique hline).trans hv)
  have h0 : ((‖x.1‖ ^ 2 + 1) / 2 : ℝ) ≠ 0 := by positivity
  refine Prod.ext rfl (fderiv_coe_stereoInv_injective x.1 ?_)
  exact ((smul_eq_zero.1 hb).resolve_left h0).trans (map_zero _).symm

/-- Every vector orthogonal to the point `stereoInv x` is a tangent image. -/
theorem exists_fderiv_stereoPoint_eq (x : E3) {p : E4} (hp : ⟪stereoPoint x, p⟫ = 0) :
    ∃ a, fderiv ℝ stereoPoint x a = p := by
  let S := (fderiv ℝ stereoPoint x).toLinearMap
  have hne : stereoPoint x ≠ 0 := ne_zero_of_mem_unit_sphere _
  have hle : LinearMap.range S ≤ (ℝ ∙ stereoPoint x)ᗮ := by
    rintro _ ⟨a, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (inner_stereoPoint_fderiv x a)
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have heq : LinearMap.range S = (ℝ ∙ stereoPoint x)ᗮ := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [LinearMap.finrank_range_of_inj (show Function.Injective S from
        fderiv_coe_stereoInv_injective x),
      Submodule.finrank_orthogonal_span_singleton (n := 3) hne, finrank_euclideanSpace_fin])
  have hmem : p ∈ LinearMap.range S :=
    heq ▸ Submodule.mem_orthogonal_singleton_iff_inner_right.2 hp
  exact hmem

/-- **The source's conormal torus.** For a knot of `ℝ³` the conormal torus of its image in the
sphere is the lift of its unit conormals in `S*ℝ³`. -/
theorem unitConormalTorus_toSphere (K : Link (𝓡 3) E3 1) :
    unitConormalTorus K.toSphere =
      stereoLift '' {x | ∃ t : ℝ, x.1 = K 0 t ∧ ‖x.2‖ = 1 ∧ ⟪x.2, deriv (K 0) t⟫ = 0} := by
  have hd : ∀ t, deriv (fun s => (K.toSphere 0 s : E4)) t =
      fderiv ℝ stereoPoint (K 0 t) (deriv (K 0) t) := fun t =>
    ((contDiff_stereoPoint.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((K.contDiff 0).differentiable (by simp) t).hasDerivAt).deriv
  ext y
  constructor
  · rintro ⟨t, h1, h2, h3, h4⟩
    have h1' : y.1 = stereoPoint (K 0 t) := h1
    obtain ⟨a, ha⟩ := exists_fderiv_stereoPoint_eq (K 0 t) (h1' ▸ h3)
    have hc : ((‖K 0 t‖ ^ 2 + 1) / 2 : ℝ) ≠ 0 := by positivity
    have hy : stereoLift (K 0 t, ((‖K 0 t‖ ^ 2 + 1) / 2)⁻¹ • a) = y := by
      refine Prod.ext h1'.symm ?_
      simp only [stereoLift, map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, ha]
    refine ⟨_, ⟨t, rfl, ?_, ?_⟩, hy⟩
    · rw [← norm_stereoLift_snd, hy, h2]
    · rw [hd] at h4
      rw [← hy, inner_stereoLift_snd] at h4
      have h0 : (2 / (‖K 0 t‖ ^ 2 + 1) : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.1 h4).resolve_left h0
  · rintro ⟨x, ⟨t, h1, h2, h3⟩, rfl⟩
    refine ⟨t, by simp [stereoLift, stereoPoint, h1], by rw [norm_stereoLift_snd, h2], ?_, ?_⟩
    · simp only [stereoLift, real_inner_smul_right, inner_stereoPoint_fderiv, mul_zero]
    · rw [hd, ← h1, inner_stereoLift_snd, h3, mul_zero]

/-- **The source's Legendrian embeddings.** A map into `S*ℝ³` is a Legendrian embedding for the
form `ξ dx` exactly when its lift is one in `U*S³`. -/
theorem isLegendrianEmbedding_stereoLift_iff {φ : Circle × Circle → E3 × E3}
    (hφ : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E3 × E3) ∞ φ) :
    IsLegendrianEmbedding (stereoLift ∘ φ) ↔
      (∀ x, ‖(φ x).2‖ = 1) ∧ Function.Injective φ ∧
      (∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E3 × E3) φ x)) ∧
      ∀ x v, ⟪(φ x).2,
        (show E3 × E3 from mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E3 × E3) φ x v).1⟫ = 0 := by
  have hs : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E4 × E4) ∞ (stereoLift ∘ φ) :=
    contDiff_stereoLift.contMDiff.comp hφ
  have hd : ∀ x v, mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E4 × E4) (stereoLift ∘ φ) x v =
      fderiv ℝ stereoLift (φ x) (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E3 × E3) φ x v) := fun x v => by
    rw [mfderiv_comp x (contDiff_stereoLift.contMDiff.mdifferentiableAt (by simp))
      (hφ.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    rfl
  have hpair : ∀ x v, ⟪((stereoLift ∘ φ) x).2, (show E4 × E4 from
      mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E4 × E4) (stereoLift ∘ φ) x v).1⟫ =
        2 / (‖(φ x).1‖ ^ 2 + 1) * ⟪(φ x).2,
          (show E3 × E3 from mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E3 × E3) φ x v).1⟫ := fun x v => by
    rw [hd, ← inner_stereoLift_snd]
    exact congrArg (fun w : E4 => ⟪(stereoLift (φ x)).2, w⟫) (fderiv_stereoLift_apply_fst _ _)
  constructor
  · rintro ⟨-, hu, hi, him, hl⟩
    refine ⟨fun x => by rw [← norm_stereoLift_snd]; exact (hu x).2.1, hi.of_comp,
      fun x v w hvw => him x (by rw [hd, hd, hvw]), fun x v => ?_⟩
    have h0 : (2 / (‖(φ x).1‖ ^ 2 + 1) : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.1 ((hpair x v).symm.trans (hl x v))).resolve_left h0
  · rintro ⟨hu, hi, him, hl⟩
    refine ⟨hs, fun x => ⟨norm_eq_of_mem_sphere (stereoInv _),
      (norm_stereoLift_snd _).trans (hu x), ?_⟩, stereoLift_injective.comp hi,
      fun x v w hvw => him x (injective_fderiv_stereoLift (φ x) ?_), fun x v => ?_⟩
    · simp only [stereoLift, Function.comp_apply, real_inner_smul_right, inner_stereoPoint_fderiv,
        mul_zero]
    · rw [← hd, ← hd]
      exact hvw
    · rw [hpair, hl, mul_zero]

/-- **The source's Legendrian isotopy.** A smooth family of Legendrian embeddings of the torus in
`S*ℝ³` lifts to a Legendrian isotopy. -/
theorem legendrianIsotopic_stereoLift {Φ : ℝ → Circle × Circle → E3 × E3}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, E3 × E3) ∞
      fun p : ℝ × (Circle × Circle) => Φ p.1 p.2)
    (hu : ∀ t x, ‖(Φ t x).2‖ = 1) (hi : ∀ t, Function.Injective (Φ t))
    (him : ∀ t x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E3 × E3) (Φ t) x))
    (hl : ∀ t x v, ⟪(Φ t x).2,
      (show E3 × E3 from mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E3 × E3) (Φ t) x v).1⟫ = 0) :
    LegendrianIsotopic (stereoLift '' Set.range (Φ 0)) (stereoLift '' Set.range (Φ 1)) :=
  ⟨fun t => stereoLift ∘ Φ t, contDiff_stereoLift.contMDiff.comp hΦ,
    fun t => (isLegendrianEmbedding_stereoLift_iff
      (hΦ.comp (contMDiff_const.prodMk contMDiff_id))).2 ⟨hu t, hi t, him t, hl t⟩,
    Set.range_comp _ _, Set.range_comp _ _⟩

/-! ### Isotopic knots have Legendrian isotopic conormal tori -/

section Invariance

variable (f : ℝ → sphere (0 : E4) 1 → sphere (0 : E4) 1)

/-- The radial extension of a family of maps of the sphere. -/
def radialExtend (z : ℝ × E4) : E4 :=
  if h : z.2 = 0 then 0 else
    ‖z.2‖ • (f z.1 ⟨‖z.2‖⁻¹ • z.2, by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩ : E4)

/-- The transported covector before normalisation: `p` composed with the differential at `q` of
the time `t` map of `radialExtend f`. -/
def covectorPullback (t : ℝ) (q p : E4) : E4 :=
  WithLp.toLp 2 fun i => ⟪p, 
    fderiv ℝ (fun w => radialExtend f (t, w)) q (EuclideanSpace.single i 1)⟫

/-- The transported covector is `p` composed with the differential. -/
theorem inner_covectorPullback (t : ℝ) (q p w : E4) :
    ⟪covectorPullback f t q p, w⟫ = ⟪p, fderiv ℝ (fun w => radialExtend f (t, w)) q w⟫ := by
  set A := fderiv ℝ (fun w => radialExtend f (t, w)) q with hA
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w]
  rw [map_sum, inner_sum, EuclideanSpace.inner_eq_star_dotProduct]
  simp [covectorPullback, dotProduct, hA, map_smul, real_inner_smul_right]

/-- On the sphere the radial extension is the map itself. -/
theorem radialExtend_coe (t : ℝ) (q : sphere (0 : E4) 1) :
    radialExtend f (t, (q : E4)) = f t q := by
  have h := norm_eq_of_mem_sphere q
  rw [radialExtend, dif_neg (ne_zero_of_mem_unit_sphere q)]
  simp [h]

/-- The radial extension is homogeneous. -/
theorem radialExtend_smul (t r : ℝ) (q : sphere (0 : E4) 1) (hr : 0 < r) :
    radialExtend f (t, r • (q : E4)) = r • (f t q : E4) := by
  have h := norm_eq_of_mem_sphere q
  rw [radialExtend, dif_neg (smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere q))]
  simp [norm_smul, h, abs_of_pos hr, smul_smul, inv_mul_cancel₀ hr.ne']

/-- The radial extension keeps the norm. -/
theorem norm_radialExtend (z : ℝ × E4) : ‖radialExtend f z‖ = ‖z.2‖ := by
  unfold radialExtend
  split_ifs with h
  · simp [h]
  · simp [norm_smul]

variable {f}

/-- Radial extensions of inverse maps are inverse. -/
theorem radialExtend_radialExtend {g : ℝ → sphere (0 : E4) 1 → sphere (0 : E4) 1}
    (hfg : ∀ t x, g t (f t x) = x) (t : ℝ) (q : E4) :
    radialExtend g (t, radialExtend f (t, q)) = q := by
  by_cases h : q = 0
  · simp [radialExtend, h]
  · rw [show radialExtend f (t, q) = ‖q‖ • (f t ⟨‖q‖⁻¹ • q, by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩ : E4) from dif_neg h,
      radialExtend_smul g t ‖q‖ _ (norm_pos_iff.2 h), hfg]
    simp [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h)]

/-- The radial extension of a smooth family is smooth off the origin. -/
theorem contDiffAt_radialExtend
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun z : ℝ × sphere (0 : E4) 1 => f z.1 z.2)
    {z : ℝ × E4} (hz : z.2 ≠ 0) : ContDiffAt ℝ ∞ (radialExtend f) z := by
  let U : TopologicalSpace.Opens (ℝ × E4) :=
    ⟨{z | z.2 ≠ 0}, isOpen_ne.preimage continuous_snd⟩
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hn : ContDiffOn ℝ ∞ (fun z : ℝ × E4 => ‖z.2‖) (U : Set (ℝ × E4)) := fun z hz =>
    (ContDiffAt.norm ℝ contDiffAt_snd hz).contDiffWithinAt
  have hu : ∀ u : U, ‖(u : ℝ × E4).2‖⁻¹ • (u : ℝ × E4).2 ∈ sphere (0 : E4) 1 := fun u => by
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 u.2)]
  have hv : ContMDiff 𝓘(ℝ, ℝ × E4) 𝓘(ℝ, E4) ∞
      fun u : U => ‖(u : ℝ × E4).2‖⁻¹ • (u : ℝ × E4).2 := fun u => by
    refine (contMDiffAt_subtype_iff (f := fun z : ℝ × E4 => ‖z.2‖⁻¹ • z.2)).2 ?_
    exact (((ContDiffAt.norm ℝ contDiffAt_snd u.2).inv (norm_ne_zero_iff.2 u.2)).smul
      contDiffAt_snd).contMDiffAt
  have hF : ContMDiff 𝓘(ℝ, ℝ × E4) 𝓘(ℝ, E4) ∞ fun u : U =>
      ‖(u : ℝ × E4).2‖ • (f (u : ℝ × E4).1 ⟨_, hu u⟩ : E4) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × E4) (𝓡 3) ∞
        fun u : U => f (u : ℝ × E4).1 ⟨_, hu u⟩ :=
      hf.comp ((contDiff_fst.contMDiff.comp contMDiff_subtype_val).prodMk
        (hv.codRestrict_sphere hu))
    have h2 : ContMDiff 𝓘(ℝ, ℝ × E4) 𝓘(ℝ, ℝ) ∞ fun u : U => ‖(u : ℝ × E4).2‖ := fun u =>
      (contMDiffAt_subtype_iff (f := fun z : ℝ × E4 => ‖z.2‖)).2
        (ContDiffAt.norm ℝ contDiffAt_snd u.2).contMDiffAt
    exact h2.smul ((contMDiff_coe_sphere (E := E4) (n := 3)).comp h1)
  have heq : (fun u : U => radialExtend f (u : ℝ × E4)) =
      fun u : U => ‖(u : ℝ × E4).2‖ • (f (u : ℝ × E4).1 ⟨_, hu u⟩ : E4) :=
    funext fun u => dif_neg u.2
  rw [← heq] at hF
  exact contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_subtype_iff (f := radialExtend f) (x := (⟨z, hz⟩ : U))).1 (hF ⟨z, hz⟩))

/-- Each map of the extended family is smooth off the origin. -/
theorem contDiffAt_radialExtend_slice
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun z : ℝ × sphere (0 : E4) 1 => f z.1 z.2)
    (t : ℝ) {q : E4} (hq : q ≠ 0) : ContDiffAt ℝ ∞ (fun w => radialExtend f (t, w)) q :=
  (contDiffAt_radialExtend hf (z := (t, q)) hq).comp q (contDiffAt_const.prodMk contDiffAt_id)

variable {g : ℝ → sphere (0 : E4) 1 → sphere (0 : E4) 1}
  (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun z : ℝ × sphere (0 : E4) 1 => f z.1 z.2)
  (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun z : ℝ × sphere (0 : E4) 1 => g z.1 z.2)
  (hgf : ∀ t x, g t (f t x) = x)

include hf hg hgf in
/-- The differentials of inverse extensions are inverse. -/
theorem fderiv_radialExtend_radialExtend (t : ℝ) {q : E4} (hq : q ≠ 0) (w : E4) :
    fderiv ℝ (fun w => radialExtend g (t, w)) (radialExtend f (t, q))
      (fderiv ℝ (fun w => radialExtend f (t, w)) q w) = w := by
  have hq' : radialExtend f (t, q) ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [norm_radialExtend]; exact norm_ne_zero_iff.2 hq)
  have h := ((contDiffAt_radialExtend_slice hg t hq').differentiableAt (by simp)).hasFDerivAt.comp q
    ((contDiffAt_radialExtend_slice hf t hq).differentiableAt (by simp)).hasFDerivAt
  have e : ((fun w => radialExtend g (t, w)) ∘ fun w => radialExtend f (t, w)) = id :=
    funext fun w => radialExtend_radialExtend hgf t w
  rw [e] at h
  exact (DFunLike.congr_fun ((hasFDerivAt_id q).unique h) w).symm

variable (f g) in
/-- The cotangent cotangentLift of `f t`, with `g t` the inverse map, on pairs of unit vectors. -/
def cotangentLift (t : ℝ) (x : E4 × E4) : E4 × E4 :=
  (radialExtend f (t, x.1), ‖covectorPullback g t (radialExtend f (t, x.1)) x.2‖⁻¹ •
    covectorPullback g t (radialExtend f (t, x.1)) x.2)

include hf hg hgf in
/-- The transported covector takes on an image vector the value of `p` on the vector. -/
theorem inner_covectorPullback_fderiv (t : ℝ) {q : E4} (hq : q ≠ 0) (p w : E4) :
    ⟪covectorPullback g t (radialExtend f (t, q)) p, 
      fderiv ℝ (fun w => radialExtend f (t, w)) q w⟫ = ⟪p, w⟫ := by
  rw [inner_covectorPullback, fderiv_radialExtend_radialExtend hf hg hgf t hq]

include hf hg hgf in
/-- A nonzero covector stays nonzero. -/
theorem covectorPullback_ne_zero (t : ℝ) {q p : E4} (hq : q ≠ 0) (hp : p ≠ 0) :
    covectorPullback g t (radialExtend f (t, q)) p ≠ 0 := fun h => by
  have := inner_covectorPullback_fderiv hf hg hgf t hq p p
  rw [h, inner_zero_left] at this
  exact hp (inner_self_eq_zero.1 this.symm)

include hf hg hgf in
/-- The cotangent lift keeps pairs of orthonormal vectors. -/
theorem cotangentLift_unit (t : ℝ) {x : E4 × E4} (h1 : ‖x.1‖ = 1) (h2 : ‖x.2‖ = 1)
    (h3 : ⟪x.1, x.2⟫ = 0) :
    ‖(cotangentLift f g t x).1‖ = 1 ∧ ‖(cotangentLift f g t x).2‖ = 1 ∧
      ⟪(cotangentLift f g t x).1, (cotangentLift f g t x).2⟫ = 0 := by
  have hq : x.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; norm_num)
  have hp : x.2 ≠ 0 := norm_ne_zero_iff.1 (by rw [h2]; norm_num)
  refine ⟨(norm_radialExtend f _).trans h1, ?_, ?_⟩
  · simp [cotangentLift, norm_smul, covectorPullback_ne_zero hf hg hgf t hq hp]
  · have hray : fderiv ℝ (fun w => radialExtend f (t, w)) x.1 x.1 = radialExtend f (t, x.1) := by
      have hd := ((contDiffAt_radialExtend_slice hf t hq).differentiableAt (by simp)).hasFDerivAt
      have hd1 := hd.comp_hasDerivAt_of_eq (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const x.1)
        (one_smul ℝ x.1).symm
      have hd2 : HasDerivAt (fun r : ℝ => r • radialExtend f (t, x.1)) (radialExtend f (t, x.1))
          1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const (radialExtend f (t, x.1))
      have hev : ((fun w => radialExtend f (t, w)) ∘ fun r : ℝ => id r • x.1) =ᶠ[nhds 1]
          fun r : ℝ => r • radialExtend f (t, x.1) := by
        filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with r hr
        simp only [Function.comp_apply, id]
        rw [radialExtend_smul f t r ⟨x.1, by simp [h1]⟩ hr,
          radialExtend_coe f t ⟨x.1, by simp [h1]⟩]
      simpa using (hd1.congr_of_eventuallyEq hev.symm).unique hd2
    rw [real_inner_comm]
    simp only [cotangentLift, real_inner_smul_left]
    have hh := inner_covectorPullback_fderiv hf hg hgf t hq x.2 x.1
    rw [hray] at hh
    rw [hh, real_inner_comm, h3, mul_zero]

include hf hg hgf in
/-- The cotangent lifts of inverse maps are inverse. -/
theorem cotangentLift_cotangentLift (t : ℝ) {x : E4 × E4} (h1 : ‖x.1‖ = 1) (h2 : ‖x.2‖ = 1) :
    cotangentLift g f t (cotangentLift f g t x) = x := by
  have hq : x.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; norm_num)
  have hp : x.2 ≠ 0 := norm_ne_zero_iff.1 (by rw [h2]; norm_num)
  have e1 : radialExtend g (t, radialExtend f (t, x.1)) = x.1 := radialExtend_radialExtend hgf t x.1
  set n := ‖covectorPullback g t (radialExtend f (t, x.1)) x.2‖ with hn
  have hn0 : 0 < n := norm_pos_iff.2 (covectorPullback_ne_zero hf hg hgf t hq hp)
  have e2 : covectorPullback f t x.1 (n⁻¹ • covectorPullback g t (radialExtend f (t, x.1)) x.2) =
      n⁻¹ • x.2 := by
    refine ext_inner_right ℝ fun w => ?_
    rw [inner_covectorPullback, real_inner_smul_left, real_inner_smul_left,
      inner_covectorPullback_fderiv hf hg hgf t hq]
  refine Prod.ext e1 ?_
  show ‖covectorPullback f t (radialExtend g (t, radialExtend f (t, x.1))) _‖⁻¹ •
    covectorPullback f t (radialExtend g (t, radialExtend f (t, x.1))) _ = x.2
  rw [e1]
  simp only [cotangentLift, ← hn, e2, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hn0, h2,
    mul_one,
    inv_inv, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]

include hf hg hgf in
/-- The cotangent lift is smooth in the time and the pair. -/
theorem contDiffAt_cotangentLift {z : ℝ × (E4 × E4)} (hq : z.2.1 ≠ 0) (hp : z.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℝ × (E4 × E4) => cotangentLift f g z.1 z.2) z := by
  have hq' : radialExtend f (z.1, z.2.1) ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [norm_radialExtend]; exact norm_ne_zero_iff.2 hq)
  have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × (E4 × E4) => radialExtend f (z.1, z.2.1)) z :=
    (contDiffAt_radialExtend hf (z := (z.1, z.2.1)) hq).comp z
      (contDiffAt_fst.prodMk (contDiffAt_fst.comp z contDiffAt_snd))
  have h2 : ContDiffAt ℝ ∞
      (fun z : ℝ × (E4 × E4) =>
        fderiv ℝ (fun w => radialExtend g (z.1, w)) (radialExtend f (z.1, z.2.1))) z :=
    ContDiffAt.fderiv (f := fun (z : ℝ × (E4 × E4)) w => radialExtend g (z.1, w))
      ((contDiffAt_radialExtend hg (z := (z.1, radialExtend f (z.1, z.2.1))) hq').comp
        (z, radialExtend f (z.1, z.2.1))
        ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd))
      h1 (by simp)
  have h3 : ContDiffAt ℝ ∞
      (fun z : ℝ × (E4 × E4) => covectorPullback g z.1 (radialExtend f (z.1, z.2.1)) z.2.2) z := by
    refine (PiLp.contDiff_toLp (p := 2)).contDiffAt.comp z (contDiffAt_pi.2 fun i => ?_)
    exact (contDiffAt_snd.comp z contDiffAt_snd).inner ℝ (h2.clm_apply contDiffAt_const)
  exact h1.prodMk (((h3.norm ℝ (covectorPullback_ne_zero hf hg hgf z.1 hq hp)).inv
    (norm_ne_zero_iff.2 (covectorPullback_ne_zero hf hg hgf z.1 hq hp))).smul h3)

/-- Over every point of a knot there is a conormal. -/
theorem exists_mem_unitConormalTorus (K : Link (𝓡 3) (sphere (0 : E4) 1) 1) (u : ℝ) :
    ∃ p, ((K 0 u : E4), p) ∈ unitConormalTorus K := by
  set v := deriv (fun r => (K 0 r : E4)) u
  set W : Submodule ℝ E4 := Submodule.span ℝ {(K 0 u : E4), v}
  have h2 : Module.finrank ℝ W ≤ 2 := by
    classical
    have := finrank_span_finset_le_card (R := ℝ) ({(K 0 u : E4), v} : Finset E4)
    rw [Finset.coe_pair] at this
    exact this.trans Finset.card_le_two
  have h4 := W.finrank_add_finrank_orthogonal
  rw [show Module.finrank ℝ E4 = 4 from finrank_euclideanSpace_fin] at h4
  have hne : Wᗮ ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at h4
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hq : ⟪(K 0 u : E4), w⟫ = 0 := hw _ (Submodule.subset_span (Set.mem_insert _ _))
  have hv : ⟪v, w⟫ = 0 := hw _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  exact ⟨‖w‖⁻¹ • w, u, rfl, by simp [norm_smul, norm_ne_zero_iff.2 hw0],
    by simp [real_inner_smul_right, hq],
    by rw [real_inner_smul_left, real_inner_comm, hv, mul_zero]⟩

include hf hg hgf in
/-- The cotangent lift of a diffeomorphism carrying one knot onto another sends conormals to
conormals. -/
theorem cotangentLift_mem {K K' : Link (𝓡 3) (sphere (0 : E4) 1) 1} (t : ℝ)
    (h : f t '' K.carrier = K'.carrier) {x : E4 × E4} (hx : x ∈ unitConormalTorus K) :
    cotangentLift f g t x ∈ unitConormalTorus K' := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨e1, e2, e3⟩ := unitConormalTorus_subset K x hx
  obtain ⟨u1, u2, u3⟩ := cotangentLift_unit hf hg hgf t e1 e2 e3
  obtain ⟨t₀, ht₀, -, -, h4⟩ := hx
  obtain ⟨-, ⟨i, rfl⟩, s, hs⟩ : f t (K 0 t₀) ∈ K'.carrier :=
    h ▸ ⟨K 0 t₀, ⟨_, ⟨0, rfl⟩, t₀, rfl⟩, rfl⟩
  have hq1 : (cotangentLift f g t x).1 = (K' i s : E4) := by
    show radialExtend f (t, x.1) = _
    rw [ht₀, radialExtend_coe, hs]
  obtain rfl : i = 0 := Subsingleton.elim i 0
  refine ⟨s, hq1, u2, u3, ?_⟩
  -- the preimage of the second knot is a curve in the first
  let c : ℝ → E4 := fun r => radialExtend g (t, (K' 0 r : E4))
  have hc : ∀ r, ∃ u, c r = (K 0 u : E4) := fun r => by
    obtain ⟨y, ⟨-, ⟨j, rfl⟩, u, rfl⟩, hy⟩ : (K' 0 r) ∈ f t '' K.carrier :=
      h ▸ ⟨_, ⟨0, rfl⟩, r, rfl⟩
    exact ⟨u, by
      obtain rfl : j = 0 := Subsingleton.elim j 0
      show radialExtend g (t, (K' 0 r : E4)) = _
      rw [radialExtend_coe, ← hy, hgf]⟩
  have hp : ∀ r, ∃ p, (c r, p) ∈ unitConormalTorus K := fun r => by
    obtain ⟨u, hu⟩ := hc r
    rw [hu]
    exact exists_mem_unitConormalTorus K u
  choose p hp using hp
  have hcs : c s = x.1 := by
    show radialExtend g (t, (K' 0 s : E4)) = _
    rw [← hq1]
    exact radialExtend_radialExtend hgf t x.1
  classical
  let γ : ℝ → E4 × E4 := fun r => if r = s then x else (c r, p r)
  have hγc : (fun r => (γ r).1) = c := funext fun r => by
    by_cases hr : r = s
    · simp [γ, hr, hcs]
    · simp [γ, hr]
  have hd : HasDerivAt (fun r => (γ r).1)
      (fderiv ℝ (fun w => radialExtend g (t, w)) (K' 0 s : E4)
        (deriv (fun r => (K' 0 r : E4)) s)) s := by
    rw [hγc]
    exact ((contDiffAt_radialExtend_slice hg t
      (ne_zero_of_mem_unit_sphere (K' 0 s))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      s
      ((K'.contDiff_coe_sphere 0).differentiable (by simp) s).hasDerivAt
  have hmem : ∀ r, γ r ∈ unitConormalTorus K := fun r => by
    by_cases hr : r = s
    · simp only [γ, hr, if_true]
      exact ⟨t₀, ht₀, e2, e3, h4⟩
    · simp only [γ, hr, if_false]
      exact hp r
  have h0 := inner_eq_zero_of_hasDerivAt K hmem hd
  simp only [γ, if_true] at h0
  simp only [cotangentLift, real_inner_smul_left] at hq1 ⊢
  rw [inner_covectorPullback, hq1, h0, mul_zero]

include hf hg hgf in
/-- The cotangent lift of a Legendrian embedding is one. -/
theorem isLegendrianEmbedding_cotangentLift (hfg : ∀ t x, f t (g t x) = x) (t : ℝ)
    {φ : Circle × Circle → E4 × E4} (hφ : IsLegendrianEmbedding φ) :
    IsLegendrianEmbedding (cotangentLift f g t ∘ φ) := by
  obtain ⟨hs, hu, hi, him, hl⟩ := hφ
  have hne : ∀ x, (φ x).1 ≠ 0 ∧ (φ x).2 ≠ 0 := fun x =>
    ⟨norm_ne_zero_iff.1 (by rw [(hu x).1]; norm_num),
      norm_ne_zero_iff.1 (by rw [(hu x).2.1]; norm_num)⟩
  have hL : ∀ x, ContDiffAt ℝ ∞ (cotangentLift f g t) (φ x) := fun x =>
    (contDiffAt_cotangentLift hf hg hgf (z := (t, φ x)) (hne x).1 (hne x).2).comp (φ x)
      (contDiffAt_const.prodMk contDiffAt_id)
  have hu' := fun x => cotangentLift_unit hf hg hgf t (hu x).1 (hu x).2.1 (hu x).2.2
  have hne' : ∀ x, (cotangentLift f g t (φ x)).1 ≠ 0 ∧ (cotangentLift f g t (φ x)).2 ≠ 0 := fun x =>
    ⟨norm_ne_zero_iff.1 (by rw [(hu' x).1]; norm_num),
      norm_ne_zero_iff.1 (by rw [(hu' x).2.1]; norm_num)⟩
  have hM : ∀ x, ContDiffAt ℝ ∞ (cotangentLift g f t) (cotangentLift f g t (φ x)) := fun x =>
    (contDiffAt_cotangentLift hg hf hfg (z := (t, cotangentLift f g t (φ x))) (hne' x).1
      (hne' x).2).comp _
      (contDiffAt_const.prodMk contDiffAt_id)
  have hcomp : cotangentLift g f t ∘ (cotangentLift f g t ∘ φ) = φ :=
    funext fun x => cotangentLift_cotangentLift hf hg hgf t (hu x).1 (hu x).2.1
  have hs' : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, E4 × E4) ∞ (cotangentLift f g t ∘ φ) := fun x =>
    (hL x).contMDiffAt.comp x (hs x)
  have hfst : ∀ z v, z.1 ≠ 0 → z.2 ≠ 0 → (fderiv ℝ (cotangentLift f g t) z v).1 =
      fderiv ℝ (fun w => radialExtend f (t, w)) z.1 v.1 := fun z v h1 h2 => by
    have hd := ((contDiffAt_cotangentLift hf hg hgf (z := (t, z)) h1 h2).comp z
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp) |>.hasFDerivAt
    have hd' := ((contDiffAt_radialExtend_slice hf t h1).differentiableAt
      (by simp)).hasFDerivAt.comp z
      hasFDerivAt_fst
    exact DFunLike.congr_fun ((hasFDerivAt_fst.comp z hd).unique hd') v
  refine ⟨hs', hu', Function.Injective.of_comp (f := cotangentLift g f t) (hcomp.symm ▸ hi),
    fun x v w hvw => him x ?_, fun x v => ?_⟩
  · have hd := mfderiv_comp x ((hM x).differentiableAt (by simp)).mdifferentiableAt
      (hs'.mdifferentiableAt (by simp))
    rw [hcomp] at hd
    rw [hd]
    exact congrArg (mfderiv 𝓘(ℝ, E4 × E4) 𝓘(ℝ, E4 × E4) (cotangentLift g f t)
      ((cotangentLift f g t ∘ φ) x)) hvw
  · rw [mfderiv_comp x ((hL x).differentiableAt (by simp)).mdifferentiableAt
      (hs.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    refine (congrArg (fun w : E4 => ⟪((cotangentLift f g t ∘ φ) x).2, w⟫)
      (hfst _ _ (hne x).1 (hne x).2)).trans ?_
    simp only [cotangentLift, Function.comp_apply, real_inner_smul_left,
      inner_covectorPullback_fderiv hf hg hgf t (hne x).1]
    exact mul_eq_zero_of_right _ (hl x v)

end Invariance

/-- **A smooth isotopy of knots induces a Legendrian isotopy of their conormal tori.** -/
theorem legendrianIsotopic_of_ambientIsotopic {K K' : Link (𝓡 3) (sphere (0 : E4) 1) 1}
    (h : Skein.AmbientIsotopic (𝓡 3) K.carrier K'.carrier) :
    LegendrianIsotopic (unitConormalTorus K) (unitConormalTorus K') := by
  obtain ⟨Φ, hΦt, hΦ0, -, hΦ1⟩ := h
  let f := fun t x => (Φ (t, x)).2
  let g := fun t x => (Φ.symm (t, x)).2
  have key : ∀ t x, Φ (t, x) = (t, f t x) := fun t x => Prod.ext (hΦt (t, x)) rfl
  have key' : ∀ t x, Φ.symm (t, x) = (t, g t x) := fun t x => by
    refine Prod.ext ?_ rfl
    have := hΦt (Φ.symm (t, x))
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun z : ℝ × sphere (0 : E4) 1 => f z.1 z.2 := contMDiff_snd.comp Φ.contMDiff
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun z : ℝ × sphere (0 : E4) 1 => g z.1 z.2 := contMDiff_snd.comp Φ.symm.contMDiff
  have hgf : ∀ t x, g t (f t x) = x := fun t x => by
    show (Φ.symm (t, f t x)).2 = x
    rw [← key, Φ.symm_apply_apply]
  have hfg : ∀ t x, f t (g t x) = x := fun t x => by
    show (Φ (t, g t x)).2 = x
    rw [← key', Φ.apply_symm_apply]
  obtain ⟨φ, hφ, hr⟩ := exists_isLegendrianEmbedding_range_eq K
  have hne : ∀ x, (φ x).1 ≠ 0 ∧ (φ x).2 ≠ 0 := fun x =>
    ⟨norm_ne_zero_iff.1 (by rw [(hφ.2.1 x).1]; norm_num),
      norm_ne_zero_iff.1 (by rw [(hφ.2.1 x).2.1]; norm_num)⟩
  refine ⟨fun t => cotangentLift f g t ∘ φ, fun p => ?_,
    fun t => isLegendrianEmbedding_cotangentLift hf hg hgf hfg t hφ, ?_, ?_⟩
  · exact (contDiffAt_cotangentLift hf hg hgf (z := (p.1, φ p.2)) (hne p.2).1
      (hne p.2).2).contMDiffAt.comp p
      ((contMDiff_fst.prodMk_space (hφ.1.comp contMDiff_snd)) p)
  · rw [← hr]
    refine congrArg Set.range (funext fun x => ?_)
    obtain ⟨h1, h2, h3⟩ := hφ.2.1 x
    have hf0 : ∀ y, f 0 y = y := fun y => congrArg Prod.snd (hΦ0 y)
    have hg0 : ∀ y, g 0 y = y := fun y => by
      have := hgf 0 y
      rwa [hf0] at this
    have hid : ∀ {u : ℝ → sphere (0 : E4) 1 → sphere (0 : E4) 1},
        (∀ y, u 0 y = y) → ∀ w : E4, radialExtend u (0, w) = w := fun hu w => by
      by_cases hw : w = 0
      · simp [radialExtend, hw]
      · simp [radialExtend, hw, hu, smul_smul]
    refine Prod.ext (hid hf0 _) ?_
    have hp : covectorPullback g 0 (φ x).1 (φ x).2 = (φ x).2 := ext_inner_right ℝ fun w => by
      rw [inner_covectorPullback, show (fun w => radialExtend g (0, w)) = id from funext (hid hg0),
        fderiv_id,
        ContinuousLinearMap.id_apply]
    simp [cotangentLift, hid hf0, hp, h2]
  · refine Set.Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, rfl⟩
      exact cotangentLift_mem hf hg hgf 1 hΦ1 (hr ▸ Set.mem_range_self x)
    · have hback : g 1 '' K'.carrier = K.carrier := by
        rw [← hΦ1, Set.image_image]
        exact (Set.image_congr fun z _ => hgf 1 z).trans (Set.image_id' _)
      obtain ⟨e1, e2, -⟩ := unitConormalTorus_subset K' y hy
      obtain ⟨x, hx⟩ : cotangentLift g f 1 y ∈ Set.range φ :=
        hr ▸ cotangentLift_mem hg hf hfg 1 hback hy
      exact ⟨x, show cotangentLift f g 1 (φ x) = y by
        rw [hx, cotangentLift_cotangentLift hg hf hfg 1 e1 e2]⟩

end

end Knot.ConormalTorusSanity
