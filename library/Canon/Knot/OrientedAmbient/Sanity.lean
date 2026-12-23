/-
Tests for ambient isotopy of oriented knots.
-/
import Canon.Knot.OrientedAmbient
import Canon.Knot.Ambient
import Canon.Lemmas.Topology.Isotopy
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.FundamentalGroup.CircleIndex
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Knot.TrefoilGroup

/-!
# Tests for `Knot.OrientedAmbientIsotopic`

The relation is an equivalence relation, it is insensitive to a rotation of the parametrising
circle, it implies ambient isotopy of the images, and it is carried along homeomorphisms of the
ambient space.  In the circle itself, the identity parametrisation and the reversed one are not
related, although their images agree: the relation sees the orientation.

In a vector space a knot is related to its image under a homothety of positive ratio followed by
a translation.  In `ℝ³` the round circle run backwards is related to the circle run forwards, by
a half turn of the space, while in the plane the two are not related; the trefoil of `ℝ³` is not
related to the round circle.
-/

namespace Knot

open scoped unitInterval

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Property. Every parametrised knot is ambient isotopic to itself as an oriented knot. -/
theorem OrientedAmbientIsotopic.refl (γ : Circle → M) : OrientedAmbientIsotopic γ γ :=
  ⟨Homeomorph.refl M, Homeomorph.refl Circle, Homeomorph.IsotopicB.refl _,
    ContinuousMap.Homotopic.refl _, fun _ => rfl⟩

/-- Property. Ambient isotopy of oriented knots is symmetric. -/
theorem OrientedAmbientIsotopic.symm {γ γ' : Circle → M} (h : OrientedAmbientIsotopic γ γ') :
    OrientedAmbientIsotopic γ' γ := by
  obtain ⟨g, θ, hg, hθ, h⟩ := h
  refine ⟨g.symm, θ.symm, ?_, ?_, fun z => ?_⟩
  · have h1 : ((Homeomorph.refl M).trans g.symm).IsotopicB (g.trans g.symm) :=
      hg.trans_homeomorph (Homeomorph.IsotopicB.refl g.symm)
    have e1 : (Homeomorph.refl M).trans g.symm = g.symm := by
      ext x
      rfl
    have e2 : g.trans g.symm = Homeomorph.refl M := by
      ext x
      simp
    rw [e1, e2] at h1
    exact h1.symm
  · have h1 : ((θ.symm : C(Circle, Circle)).comp (θ : C(Circle, Circle))).Homotopic
        ((θ.symm : C(Circle, Circle)).comp (ContinuousMap.id Circle)) :=
      ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl _) hθ
    have e1 : (θ.symm : C(Circle, Circle)).comp (θ : C(Circle, Circle)) =
        ContinuousMap.id Circle := by
      ext z
      simp
    rw [e1, ContinuousMap.comp_id] at h1
    exact h1.symm
  · rw [g.symm_apply_eq, h, θ.apply_symm_apply]

/-- Property. Ambient isotopy of oriented knots is transitive. -/
theorem OrientedAmbientIsotopic.trans {γ γ' γ'' : Circle → M}
    (h : OrientedAmbientIsotopic γ γ') (h' : OrientedAmbientIsotopic γ' γ'') :
    OrientedAmbientIsotopic γ γ'' := by
  obtain ⟨g, θ, hg, hθ, h⟩ := h
  obtain ⟨g', θ', hg', hθ', h'⟩ := h'
  refine ⟨g.trans g', θ.trans θ', ?_, ?_, fun z => ?_⟩
  · exact hg.trans_homeomorph hg'
  · have h1 : ((θ' : C(Circle, Circle)).comp (θ : C(Circle, Circle))).Homotopic
        ((ContinuousMap.id Circle).comp (ContinuousMap.id Circle)) :=
      ContinuousMap.Homotopic.comp hθ' hθ
    exact h1
  · simp [h, h']

/-- Property. A homeomorphism of the ambient space carries ambient isotopic oriented knots to
ambient isotopic oriented knots. -/
theorem OrientedAmbientIsotopic.comp_homeomorph {γ γ' : Circle → M}
    (h : OrientedAmbientIsotopic γ γ') (e : M ≃ₜ N) :
    OrientedAmbientIsotopic (e ∘ γ) (e ∘ γ') := by
  obtain ⟨g, θ, hg, hθ, h⟩ := h
  refine ⟨(e.symm.trans g).trans e, θ, ?_, hθ, fun z => ?_⟩
  · have h1 : ((e.symm.trans (Homeomorph.refl M)).trans e).IsotopicB ((e.symm.trans g).trans e) :=
      ((Homeomorph.IsotopicB.refl e.symm).trans_homeomorph hg).trans_homeomorph
        (Homeomorph.IsotopicB.refl e)
    have e1 : (e.symm.trans (Homeomorph.refl M)).trans e = Homeomorph.refl N := by
      ext x
      simp
    rwa [e1] at h1
  · simp [h]

/-- Example. Turning the parametrising circle by a fixed angle gives the same oriented knot: the
knots `γ` and `z ↦ γ (a * z)` are ambient isotopic as oriented knots. -/
theorem orientedAmbientIsotopic_comp_mulLeft (γ : Circle → M) (a : Circle) :
    OrientedAmbientIsotopic γ fun z => γ (a * z) := by
  refine ⟨Homeomorph.refl M, Homeomorph.mulLeft a⁻¹, Homeomorph.IsotopicB.refl _, ?_, fun z => ?_⟩
  · obtain ⟨s, hs⟩ := Circle.exp_surjective a⁻¹
    refine ⟨⟨⟨fun p => Circle.exp ((1 - (p.1 : ℝ)) * s) * p.2, by fun_prop⟩, ?_, ?_⟩⟩
    · intro z
      simp [hs]
    · intro z
      simp
  · simp

/-- Property. Knots that are ambient isotopic as oriented knots have ambient isotopic images:
the orientation is additional information. -/
theorem OrientedAmbientIsotopic.ambientIsotopic_range {γ γ' : Circle → M}
    (h : OrientedAmbientIsotopic γ γ') : AmbientIsotopic (Set.range γ) (Set.range γ') := by
  obtain ⟨g, θ, hg, -, h⟩ := h
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopic_iff.1 hg
  refine ⟨fun t => (hF t).homeomorph _, ?_, ?_, ?_⟩
  · exact F.continuous
  · ext x
    exact h0 x
  · ext y
    constructor
    · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
      exact ⟨θ z, ((h1 _).trans (h z)).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨γ (θ.symm z), ⟨_, rfl⟩, (h1 _).trans (by rw [h, θ.apply_symm_apply])⟩

/-- Property. For ambient isotopic oriented knots, one parametrisation is injective exactly when
the other is. -/
theorem OrientedAmbientIsotopic.injective_iff {γ γ' : Circle → M}
    (h : OrientedAmbientIsotopic γ γ') : Function.Injective γ ↔ Function.Injective γ' := by
  have key : ∀ {δ δ' : Circle → M}, OrientedAmbientIsotopic δ δ' → Function.Injective δ →
      Function.Injective δ' := by
    rintro δ δ' ⟨g, θ, -, -, h⟩ hδ a b hab
    have h2 : g (δ (θ.symm a)) = g (δ (θ.symm b)) := by
      rw [h, h, θ.apply_symm_apply, θ.apply_symm_apply, hab]
    exact θ.symm.injective (hδ (g.injective h2))
  exact ⟨key h, key h.symm⟩

/-- Non-example. A constant map of the circle is not ambient isotopic, as an oriented knot, to
the identity parametrisation of the circle. -/
theorem not_orientedAmbientIsotopic_const_id (c : Circle) :
    ¬ OrientedAmbientIsotopic (fun _ : Circle => c) (fun z : Circle => z) := by
  intro h
  have h1 : Function.Injective fun _ : Circle => c := h.injective_iff.2 fun a b hab => hab
  have h2 : (1 : Circle) = -1 := h1 (rfl : (fun _ : Circle => c) 1 = (fun _ : Circle => c) (-1))
  have h3 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ h2
  norm_num at h3

/-- Non-example. In the circle itself, the identity parametrisation and the reversed
parametrisation `z ↦ z⁻¹` have the same image and are not ambient isotopic as oriented knots:
a homeomorphism of the circle isotopic to the identity has degree one, and the reversal has
degree minus one. -/
theorem not_orientedAmbientIsotopic_id_inv :
    ¬ OrientedAmbientIsotopic (fun z : Circle => z) (fun z : Circle => z⁻¹) := by
  rintro ⟨g, θ, hg, hθ, h⟩
  have d1 : Circle.degree (g : C(Circle, Circle)) = 1 := by
    rw [← Circle.degree_eq_of_homotopic hg.homotopic]
    exact Circle.degree_id
  have d2 : Circle.degree (θ : C(Circle, Circle)) = 1 := by
    rw [Circle.degree_eq_of_homotopic hθ]
    exact Circle.degree_id
  have e : (g : C(Circle, Circle)) =
      (⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ : C(Circle, Circle)).comp
        (θ : C(Circle, Circle)) := by
    ext z
    simp [h z]
  rw [e, Circle.degree_comp, Circle.degree_zpow, d2] at d1
  norm_num at d1

/-- Example. A knot in a real topological vector space, such as `ℝ³`, and its image under a
homothety of positive ratio followed by a translation are ambient isotopic as oriented knots:
the homotheties of ratio `1 + t (c - 1)` followed by the translations by `t • v` join the
identity to the map `x ↦ c • x + v`. -/
theorem orientedAmbientIsotopic_smul_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] (γ : Circle → E) {c : ℝ}
    (hc : 0 < c) (v : E) : OrientedAmbientIsotopic γ fun z => c • γ z + v := by
  have hpos : ∀ t : I, (1 + (t : ℝ) * (c - 1)) ≠ 0 := by
    intro t
    have h0 := t.2.1
    have h1 := t.2.2
    have : 0 < 1 + (t : ℝ) * (c - 1) := by
      rcases le_total c 1 with hc1 | hc1
      · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hc1)]
      · nlinarith [mul_nonneg h0 (sub_nonneg.2 hc1)]
    exact this.ne'
  refine ⟨(Homeomorph.smulOfNeZero c hc.ne').trans (Homeomorph.addRight v), Homeomorph.refl Circle,
    ?_, ContinuousMap.Homotopic.refl _, fun z => rfl⟩
  refine Homeomorph.isotopic_iff.2
    ⟨⟨fun p => (1 + (p.1 : ℝ) * (c - 1)) • p.2 + (p.1 : ℝ) • v, by fun_prop⟩, ?_, ?_, ?_⟩
  · intro x
    simp
  · intro x
    simp
  · intro t
    exact ((Homeomorph.smulOfNeZero _ (hpos t)).trans
      (Homeomorph.addRight ((t : ℝ) • v))).isHomeomorph

/-- Example. In `ℝ³` the round circle `z ↦ (re z, im z, 0)` run backwards is ambient isotopic, as
an oriented knot, to the same circle run forwards: the half turn about the first coordinate
axis, the end of the rotations about that axis, carries one to the other.  In the circle itself
the two parametrisations are not related (`not_orientedAmbientIsotopic_id_inv`). -/
theorem orientedAmbientIsotopic_circle_reverse :
    OrientedAmbientIsotopic
      (fun z : Circle => (!₂[(z : ℂ).re, (z : ℂ).im, 0] : EuclideanSpace ℝ (Fin 3)))
      (fun z : Circle => !₂[((z⁻¹ : Circle) : ℂ).re, ((z⁻¹ : Circle) : ℂ).im, 0]) := by
  have hiso : (Homeomorph.refl (EuclideanSpace ℝ (Fin 3))).IsotopicB
      (rotX Real.pi).toHomeomorph := by
    have h1 : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) => rotX (q.1 * Real.pi) q.2 :=
      (contDiff_rotX_comp (contDiff_fst.mul contDiff_const) contDiff_snd).continuous
    have h2 : Continuous fun p : I × EuclideanSpace ℝ (Fin 3) => ((p.1 : ℝ), p.2) := by fun_prop
    refine Homeomorph.isotopic_iff.2 ⟨⟨_, h1.comp h2⟩, ?_, ?_, ?_⟩
    · intro x
      simp [rotX_zero]
    · intro x
      simp
    · intro t
      exact (rotX ((t : ℝ) * Real.pi)).toHomeomorph.isHomeomorph
  refine ⟨(rotX Real.pi).toHomeomorph, Homeomorph.refl Circle, hiso,
    ContinuousMap.Homotopic.refl _, fun z => ?_⟩
  change rotX Real.pi _ = _
  rw [rotX_apply]
  ext i
  fin_cases i <;> simp

/-- Non-example. In the plane the round circle run backwards is not ambient isotopic, as an
oriented knot, to the circle run forwards, although a half turn of `ℝ³` relates them there
(`orientedAmbientIsotopic_circle_reverse`): along an isotopy of the plane the direction from the
image of the origin to the image of a point of the circle keeps its degree one, while at the end
it would have degree minus one or zero. -/
theorem not_orientedAmbientIsotopic_plane_circle_reverse :
    ¬ OrientedAmbientIsotopic (fun z : Circle => (z : ℂ))
      (fun z : Circle => ((z⁻¹ : Circle) : ℂ)) := by
  rintro ⟨g, θ, hg, hθ, h⟩
  replace h : ∀ z : Circle, g (z : ℂ) = ((θ z)⁻¹ : Circle) := h
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopic_iff.1 hg
  -- the direction from the image of the origin to the image of a point of the circle
  have hne : ∀ p : I × Circle, F (p.1, (p.2 : ℂ)) - F (p.1, 0) ≠ 0 := by
    intro p e
    exact Circle.coe_ne_zero p.2 ((hF p.1).injective (sub_eq_zero.1 e))
  have hcont : Continuous fun p : I × Circle => F (p.1, (p.2 : ℂ)) - F (p.1, 0) := by fun_prop
  have hne1 : ∀ z : Circle, g (z : ℂ) - g 0 ≠ 0 := by
    intro z e
    exact Circle.coe_ne_zero z (g.injective (sub_eq_zero.1 e))
  have hcont1 : Continuous fun z : Circle => g (z : ℂ) - g 0 := by fun_prop
  have d1 : Circle.degree (Circle.unitVectorMap _ hcont1 hne1) = 1 := by
    rw [← Circle.degree_id]
    refine (Circle.degree_eq_of_homotopic ⟨⟨Circle.unitVectorMap _ hcont hne, fun z => ?_,
      fun z => ?_⟩⟩).symm
    · exact Circle.ext (by simp [Circle.coe_unitVector, h0, Circle.norm_coe])
    · exact Circle.ext (by simp [Circle.coe_unitVector, h1])
  -- the image of the origin is off the circle
  have hc : ‖g 0‖ ≠ 1 := by
    intro hc
    obtain ⟨w, hw⟩ : ∃ w : Circle, (w : ℂ) = g 0 := ⟨⟨g 0, mem_sphere_zero_iff_norm.2 hc⟩, rfl⟩
    have e : g ((θ.symm w⁻¹ : Circle) : ℂ) = g 0 := by
      rw [h, θ.apply_symm_apply, inv_inv, hw]
    exact Circle.coe_ne_zero _ (g.injective e)
  have hψ : ∀ w : Circle, (w : ℂ) - g 0 ≠ 0 := by
    intro w e
    apply hc
    rw [← sub_eq_zero.1 e, Circle.norm_coe]
  have hcontψ : Continuous fun w : Circle => (w : ℂ) - g 0 := by fun_prop
  -- its direction seen from the circle has degree one or zero
  have dψ : Circle.degree (Circle.unitVectorMap _ hcontψ hψ) = 1 ∨
      Circle.degree (Circle.unitVectorMap _ hcontψ hψ) = 0 := by
    rcases lt_or_gt_of_ne hc with hlt | hgt
    · left
      have hne' : ∀ p : I × Circle, (p.2 : ℂ) - (p.1 : ℝ) * g 0 ≠ 0 := by
        intro p e
        have e' : ‖(p.2 : ℂ)‖ = ‖((p.1 : ℝ) : ℂ) * g 0‖ := by rw [sub_eq_zero.1 e]
        rw [Circle.norm_coe, norm_mul, Complex.norm_real, Real.norm_of_nonneg p.1.2.1] at e'
        nlinarith [p.1.2.1, p.1.2.2, norm_nonneg (g 0)]
      have hcont' : Continuous fun p : I × Circle => (p.2 : ℂ) - (p.1 : ℝ) * g 0 := by fun_prop
      rw [← Circle.degree_id]
      refine (Circle.degree_eq_of_homotopic ⟨⟨Circle.unitVectorMap _ hcont' hne', fun z => ?_,
        fun z => ?_⟩⟩).symm
      · exact Circle.ext (by simp [Circle.coe_unitVector, Circle.norm_coe])
      · exact Circle.ext (by simp [Circle.coe_unitVector])
    · right
      have hne' : ∀ p : I × Circle, (p.1 : ℝ) * (p.2 : ℂ) - g 0 ≠ 0 := by
        intro p e
        have e' : ‖((p.1 : ℝ) : ℂ) * (p.2 : ℂ)‖ = ‖g 0‖ := by rw [sub_eq_zero.1 e]
        rw [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg p.1.2.1] at e'
        nlinarith [p.1.2.1, p.1.2.2]
      have hcont' : Continuous fun p : I × Circle => (p.1 : ℝ) * (p.2 : ℂ) - g 0 := by fun_prop
      have hg0 : (0 : ℂ) - g 0 ≠ 0 := by
        intro e
        rw [zero_sub, neg_eq_zero] at e
        rw [e, norm_zero] at hgt
        linarith
      rw [← Circle.degree_const (Circle.unitVector _ hg0)]
      refine (Circle.degree_eq_of_homotopic ⟨⟨Circle.unitVectorMap _ hcont' hne', fun z => ?_,
        fun z => ?_⟩⟩).symm
      · exact Circle.ext (by simp [Circle.coe_unitVector])
      · exact Circle.ext (by simp [Circle.coe_unitVector])
  have dθ : Circle.degree (θ : C(Circle, Circle)) = 1 := by
    rw [Circle.degree_eq_of_homotopic hθ]
    exact Circle.degree_id
  have e : Circle.unitVectorMap _ hcont1 hne1 = (Circle.unitVectorMap _ hcontψ hψ).comp
      ((⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ : C(Circle, Circle)).comp
        (θ : C(Circle, Circle))) := by
    ext z
    simp [Circle.coe_unitVector, h z]
  rw [e, Circle.degree_comp, Circle.degree_comp, Circle.degree_zpow, dθ] at d1
  rcases dψ with dψ | dψ
  · rw [dψ] at d1
    norm_num at d1
  · rw [dψ] at d1
    norm_num at d1

/-- Non-example. In `ℝ³` the trefoil `z ↦ ((2 + re z³) re z², (2 + re z³) im z², im z³)` is not
ambient isotopic, as an oriented knot, to the round circle `z ↦ (re z, im z, 0)`: no
homeomorphism of `ℝ³` carries the image of the first onto the image of the second. -/
theorem not_orientedAmbientIsotopic_trefoil_circle :
    ¬ OrientedAmbientIsotopic
      (fun z : Circle => (!₂[(2 + ((z : ℂ) ^ 3).re) * ((z : ℂ) ^ 2).re,
        (2 + ((z : ℂ) ^ 3).re) * ((z : ℂ) ^ 2).im, ((z : ℂ) ^ 3).im] : EuclideanSpace ℝ (Fin 3)))
      (fun z : Circle => !₂[(z : ℂ).re, (z : ℂ).im, 0]) := by
  intro h
  obtain ⟨F, -, -, hF⟩ := h.ambientIsotopic_range
  have key : ∀ (n : ℕ) (t : ℝ),
      ((Circle.exp t : ℂ)) ^ n = Complex.exp (((n : ℝ) * t : ℝ) * Complex.I) := by
    intro n t
    rw [Circle.coe_exp, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e1 : trefoilCurve = (fun z : Circle => (!₂[(2 + ((z : ℂ) ^ 3).re) * ((z : ℂ) ^ 2).re,
      (2 + ((z : ℂ) ^ 3).re) * ((z : ℂ) ^ 2).im, ((z : ℂ) ^ 3).im] : EuclideanSpace ℝ (Fin 3))) ∘
      Circle.exp := by
    funext t
    simp only [Function.comp_apply, key, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      trefoilCurve]
    norm_num
  have e2 : unknotCurve = (fun z : Circle => (!₂[(z : ℂ).re, (z : ℂ).im, 0] :
      EuclideanSpace ℝ (Fin 3))) ∘ Circle.exp := by
    funext t
    simp [unknotCurve, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  refine not_exists_homeomorph_image_range_trefoilCurve ⟨F 1, ?_⟩
  rw [e1, e2, Circle.exp_surjective.range_comp, Circle.exp_surjective.range_comp]
  exact hF

end Knot
