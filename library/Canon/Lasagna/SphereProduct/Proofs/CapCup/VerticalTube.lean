/-
Tubes along the vertical framing, and the vertical mirrors as links placed in them.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Flipped
import Canon.Lemmas.Diagram.BlackboardLift
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubeScale

/-!
# Vertical tubes

A link of space whose velocity is nowhere vertical has a tube whose discs are spanned, at the link,
by the horizontal normal and the vertical unit vector.  The vertical mirror of a drawn link is the
core of the tube of this kind of its mirror image, and so are the vertical mirrors of the link with
some components reversed.

## Main results

* `StatementNotions.exists_verticalTube`: the tube.
* `StatementNotions.isPlaced_of_isVerticalMirror`: vertical mirrors in it.
-/

open scoped Manifold ContDiff
open Metric Set Function

noncomputable section

namespace StatementNotions

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- **Vertical tubes.**  A link with nowhere vertical velocity has a tube in which the vector `I`
of the discs is the vertical unit vector at the core. -/
theorem exists_verticalTube {n : ℕ} (M : Knot.Link (𝓡 3) E3 n)
    (h : ∀ i t, deriv (M i) t 0 ≠ 0 ∨ deriv (M i) t 1 ≠ 0) :
    ∃ T : Knot.Tube M, ∀ i t, T.parallelField 0 Complex.I i t =
      ⟨M i t, (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : E3)⟩ := by
  let u : Fin n → ℝ → E3 := fun i t => Diagram.leftNormal (deriv (M i) t)
  let e : E3 := EuclideanSpace.single 2 1
  have hu : ∀ i, ContDiff ℝ ∞ (u i) := fun i =>
    Diagram.contDiff_leftNormal (contDiff_infty_iff_deriv.1 (M.contDiff i)).2
  let Φ : Fin n → ℝ × ℂ → E3 := fun i p => M i p.1 + p.2.re • u i p.1 + p.2.im • e
  have hΦ : ∀ i, ContDiff ℝ ∞ (Φ i) := fun i => (((M.contDiff i).comp contDiff_fst).add
    ((Complex.reCLM.contDiff.comp contDiff_snd).smul ((hu i).comp contDiff_fst))).add
    ((Complex.imCLM.contDiff.comp contDiff_snd).smul contDiff_const)
  have hD : ∀ i (t a : ℝ) (w : ℂ),
      fderiv ℝ (Φ i) (t, 0) (a, w) = a • deriv (M i) t + w.re • u i t + w.im • e := by
    intro i t a w
    have hf : HasFDerivAt (Prod.fst : ℝ × ℂ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℂ) (t, 0) :=
      hasFDerivAt_fst
    have h1 : HasFDerivAt (fun p : ℝ × ℂ => M i p.1)
        (((ContinuousLinearMap.fst ℝ ℝ ℂ)).smulRight (deriv (M i) t)) (t, 0) := by
      refine ((((M.contDiff i).differentiable (by simp)) t).hasDerivAt.hasFDerivAt.comp
        ((t, 0) : ℝ × ℂ) hf).congr_fderiv ?_
      ext x <;> simp
    have h2 := ((Complex.reCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hasFDerivAt_snd).smul
      ((((hu i).differentiable (by simp)) t).hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hf))
    have h3 := ((Complex.imCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hasFDerivAt_snd).smul_const e)
    rw [show fderiv ℝ (Φ i) (t, 0) = _ from ((h1.add h2).add h3).fderiv]
    simp
  have hinv : ∀ i t, ∃ f : (ℝ × ℂ) ≃L[ℝ] E3,
      (f : ℝ × ℂ →L[ℝ] E3) = fderiv ℝ (Φ i) (t, 0) := by
    intro i t
    have hinj : Injective (fderiv ℝ (Φ i) (t, 0)) := by
      refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
      rw [← Prod.mk.eta (p := p), hD] at hp
      have h' := fun j => congrArg (fun x : E3 => x j) hp
      have h0 := h' 0
      have h1 := h' 1
      have h2 := h' 2
      simp [u, e] at h0 h1 h2
      have hd : deriv (M i) t 0 ^ 2 + deriv (M i) t 1 ^ 2 ≠ 0 := by
        rcases h i t with h | h <;> positivity
      have ha : p.1 = 0 := mul_right_cancel₀ hd (by
        linear_combination deriv (M i) t 0 * h0 + deriv (M i) t 1 * h1)
      have hb : p.2.re = 0 := mul_right_cancel₀ hd (by
        linear_combination deriv (M i) t 0 * h1 - deriv (M i) t 1 * h0)
      rw [ha, zero_mul, zero_add] at h2
      exact Prod.ext ha (Complex.ext hb h2)
    refine ⟨(LinearMap.linearEquivOfInjective
      (fderiv ℝ (Φ i) (t, 0) : ℝ × ℂ →ₗ[ℝ] E3) hinj ?_).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun p => rfl⟩
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  obtain ⟨R, hR, -, T, hT⟩ := Knot.Tube.exists_eq_comp_univBall M Φ hΦ
    (fun i t z => by simp only [Φ, u, M.periodic i t, Diagram.periodic_deriv_link M i t])
    (fun i t => by simp [Φ]) hinv one_pos
  refine ⟨T.scale R⁻¹ (inv_ne_zero hR.ne'), fun i t => Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)⟩
  · exact (T.scale R⁻¹ (inv_ne_zero hR.ne')).core i t
  have hfun : T i = fun q : ℝ × ℂ => Φ i (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) R q.2) :=
    funext fun q => hT i q
  have hm : ∀ q v : ℝ × ℂ, mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) q v =
      fderiv ℝ (T i) q v := fun q v => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    rfl
  have hin : HasFDerivAt (fun q : ℝ × ℂ => (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) R q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((R • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (t, 0) :=
    hasFDerivAt_fst.prodMk ((Knot.hasFDerivAt_univBall_zero hR).comp (t, 0) hasFDerivAt_snd)
  have hout : HasFDerivAt (Φ i) (fderiv ℝ (Φ i) (t, 0))
      (t, OpenPartialHomeomorph.univBall (0 : ℂ) R (0 : ℂ)) := by
    rw [OpenPartialHomeomorph.univBall_apply_zero]
    exact (((hΦ i).differentiable (by simp)) _).hasFDerivAt
  have key : fderiv ℝ (T i) (t, ((R⁻¹ : ℝ) : ℂ) * 0) (0, ((R⁻¹ : ℝ) : ℂ) * Complex.I) = e := by
    have hc := (HasFDerivAt.comp (g := Φ i) (t, (0 : ℂ)) hout hin).fderiv
    rw [mul_zero, hfun, show fderiv ℝ (fun q : ℝ × ℂ =>
      Φ i (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) R q.2)) (t, 0) = _ from hc]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
      ContinuousLinearMap.id_apply]
    rw [hD]
    simp [e, hR.ne']
  exact (T.mfderiv_scale R⁻¹ (inv_ne_zero hR.ne') i (t, 0) (0, Complex.I)).trans
    ((hm _ _).trans key)

open Lasagna in
/-- **Vertical mirrors lie at the core of vertical tubes.**  The vertical mirror of a link with the
components `a` reversed is the core of the vertical tube of the mirrored link, seen in the sphere,
with these components run backwards. -/
theorem isPlaced_of_isVerticalMirror {n : ℕ} {L L' : Knot.Link (𝓡 3) E3 n}
    {T : Knot.Tube L.mirror} (hT : ∀ i t, T.parallelField 0 Complex.I i t =
      ⟨L.mirror i t, (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : E3)⟩)
    {a : Fin n → Bool} (ha : ∀ i t, L' i t = L i (Knot.Link.flip (a i) t)) {K : SphereLink}
    (hK : IsVerticalMirror K L') :
    Shape.IsPlaced T.toSphere K id (fun _ => 0) fun i => bif a i then -1 else 1 := by
  have hdir : ∀ i (t : ℝ), (bif a i then -1 else 1) * t = Knot.Link.flip (a i) t := fun i t => by
    cases a i <;> simp [Knot.Link.flip]
  have hmir : ∀ i t, L'.mirror i t = L.mirror i (Knot.Link.flip (a i) t) := fun i t =>
    congrArg Knot.mirrorMap (ha i t)
  have hcurve : ∀ i, (fun s : ℝ => T.toSphere i ((bif a i then -1 else 1) * s, 0)) =
      L'.mirror.toSphere i := fun i => funext fun s => by
    rw [hdir]
    exact (congrArg Knot.stereoInv ((T.core i _).trans (hmir i s).symm))
  have hfield : ∀ i t, T.toSphere.parallelField 0 Complex.I i t = tangentMap (𝓡 3) (𝓡 3)
      Knot.stereoInv ⟨L.mirror i t, (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : E3)⟩ :=
    fun i t => by
      rw [← hT]
      exact tangentMap_comp_at _ (Knot.contMDiff_stereoInv.mdifferentiable (by simp) _)
        ((T.contMDiff i).mdifferentiable (by simp) _)
  refine ⟨fun i => by cases a i <;> norm_num, fun i j h _ => h, ?_, ?_⟩
  · rw [hK.1]
    ext v
    have h : ∀ {f g : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}, f = g → ∀ t c : ℝ,
        (⟨f t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f t (1 : ℝ)⟩ :
          TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
            ⟨g t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g t (1 : ℝ)⟩ := by
      rintro f _ rfl t c
      rfl
    exact exists_congr fun i => exists_congr fun t => exists_congr fun c => and_congr_right
      fun _ => Eq.congr_right (h (hcurve i).symm t c)
  · rw [hK.2]
    ext v
    refine exists_congr fun i => ⟨?_, ?_⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Knot.Link.flip (a i) t, by rw [id, hfield, hmir]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Knot.Link.flip (a i) t, by rw [id, hfield, hmir, Knot.Link.flip_flip]⟩

end StatementNotions

end
