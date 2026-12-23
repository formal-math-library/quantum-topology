/-
Complex volume forms that become real on a threefold after a change of phase.
-/
import Canon.Lemmas.BareCurves.GenericPath
import Canon.Lemmas.BareCurves.Linear.SpanningFields
import Mathlib.Analysis.Complex.Convex
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The phase of a complex volume form

If the values of a complex volume form on a threefold have a continuous angle, then the form becomes
real on the threefold after a multiplication by a smooth function.  Three one-forms that are linear
over the complex numbers for an almost complex structure have a complex volume form as their
product.

## Main definition

* `BareCurves.complexDet`: the determinant of three vectors.

## Main results

* `BareCurves.isRealVolumeForm_smul`: products of a complex volume form and a function.
* `BareCurves.exists_isRealVolumeForm_of_form`, `BareCurves.exists_isRealVolumeForm_of_angle`: forms
  that become real, when the values on the threefold are not imaginary or have an angle.
* `BareCurves.exists_isRealVolumeForm_of_im_eq_zero`,
  `BareCurves.exists_isRealVolumeForm_of_re_ne_zero`: the same for three one-forms.
-/

open Function Manifold Set SkeinCount Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- The determinant of three vectors of `ℂ³`. -/
def complexDet : (Fin 3 → ℂ) [⋀^Fin 3]→L[ℂ] ℂ :=
  { Matrix.detRowAlternating with cont := Continuous.matrix_det continuous_id }

theorem complexDet_apply (v : Fin 3 → Fin 3 → ℂ) : complexDet v =
    v 0 0 * v 1 1 * v 2 2 - v 0 0 * v 1 2 * v 2 1 - v 0 1 * v 1 0 * v 2 2 + v 0 1 * v 1 2 * v 2 0 +
      v 0 2 * v 1 0 * v 2 1 - v 0 2 * v 1 1 * v 2 0 :=
  Matrix.det_fin_three v

/-- The values of an alternating form on the triples of a real space of dimension three have the
same phase. -/
private theorem im_conj_mul (f : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℂ)
    (v w : Fin 3 → EuclideanSpace ℝ (Fin 3)) : (conj (f v) * f w).im = 0 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) : f v = b.det v * f b := by
    have h1 := DFunLike.congr_fun
      ((Complex.reLm.compAlternatingMap f.toAlternatingMap).eq_smul_basis_det b) v
    have h2 := DFunLike.congr_fun
      ((Complex.imLm.compAlternatingMap f.toAlternatingMap).eq_smul_basis_det b) v
    refine Complex.ext (h1.trans ?_) (h2.trans ?_)
    · simp [mul_comm]
    · simp [mul_comm]
  rw [h v, h w]
  simp
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {J : EndoField E X}

section Form

variable {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
  (hΩ : ∀ (a : Fin 3 → X → E) x, (∀ k, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
    (fun x => (⟨x, a k x⟩ : TangentBundle 𝓘(ℝ, E) X)) x) →
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x => Ω x fun k => a k x) x)
  (hJ : ∀ x v, Ω x (update v 0 (J x (v 0))) = Complex.I * Ω x v) (h0 : ∀ x, Ω x ≠ 0)

include hΩ hJ h0

/-- The product of a complex volume form and a function, if it is real on the threefold. -/
theorem isRealVolumeForm_smul {g : X → ℂ} (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) (hg0 : ∀ x, g x ≠ 0)
    (hi : ∀ m, ∀ v : Fin 3 → EuclideanSpace ℝ (Fin 3),
      (g (i m) * Ω (i m) fun k => threefoldDeriv (E := E) i m (v k)).im = 0) :
    IsRealVolumeForm J i fun x => g x • Ω x := by
  refine ⟨fun a ha x => ?_, fun x v => ?_, fun x => smul_ne_zero (hg0 x) (h0 x), hi⟩
  · exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.contMDiffAt.comp x
      ((hg x).prodMk_space (hΩ (fun k x => a k x) x fun k => ha k x))
  · exact (congrArg (g x * ·) (hJ x v)).trans (mul_left_comm _ _ _)

/-- **The threefold has Maslov class zero** if a complex volume form does not take imaginary values
on it. -/
theorem exists_isRealVolumeForm_of_form [FiniteDimensional ℝ E] [T2Space X]
    [SigmaCompactSpace X] (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hc : IsClosed (range i))
    (hr : ∀ m, ∃ v : Fin 3 → EuclideanSpace ℝ (Fin 3),
      (Ω (i m) fun k => threefoldDeriv (E := E) i m (v k)).re ≠ 0) :
    ∃ Ω', IsRealVolumeForm J i Ω' := by
  let t (x : X) : Set ℂ := {w | 0 < w.re ∧ ∀ m, i m = x → ∀ v : Fin 3 → EuclideanSpace ℝ (Fin 3),
    (w * Ω x fun k => threefoldDeriv (E := E) i m (v k)).im = 0}
  have ht (x : X) : Convex ℝ (t x) :=
    (convex_halfSpace_re_gt 0).inter fun w hw z hz a b _ _ _ m hm v => by
      have h1 := hw m hm v
      have h2 := hz m hm v
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, Complex.add_im, Complex.smul_im, Complex.smul_im,
        h1, h2, smul_zero, smul_zero, add_zero]
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) 𝓘(ℝ, E) ht fun x => by
    by_cases hx : x ∈ range i
    · obtain ⟨m, rfl⟩ := hx
      obtain ⟨v, hv⟩ := hr m
      choose c hc v₀ U hU hUc hv₀ hUm using fun k => exists_chartField_eq_threefoldDeriv hi m (v k)
      let F (x : X) : ℂ := Ω x fun k => chartField (E := E) (c k) (v₀ k) x
      have hFx : (F (i m)).re ≠ 0 := by simpa only [F, hv₀] using hv
      have hFs (x) (hx : ∀ k, x ∈ U k) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ F x :=
        hΩ _ x fun k => contMDiffAt_chartField (hc k) (v₀ k) contMDiffAt_id (hUc k (hx k))
      let ε : ℝ := (F (i m)).re
      have hU' : ∀ᶠ x in 𝓝 (i m), ∀ k, x ∈ U k := Filter.eventually_all.2 hU
      have hFc : ContinuousAt (fun x => ε * (F x).re) (i m) := continuousAt_const.mul
        (Complex.continuous_re.continuousAt.comp (hFs _ hU'.self_of_nhds).continuousAt)
      refine ⟨{x | (∀ k, x ∈ U k) ∧ 0 < ε * (F x).re},
        hU'.and (hFc.eventually_const_lt (mul_self_pos.2 hFx)), fun x => ε • conj (F x),
        fun x hx => ?_, fun x hx => ⟨?_, fun m' hm' w => ?_⟩⟩
      · exact ((ε • Complex.conjCLE.toContinuousLinearMap).contMDiff.contMDiffAt.comp x
          (hFs x hx.1)).contMDiffWithinAt
      · simpa using hx.2
      · subst hm'
        choose z hz using fun k => hUm k m' (hx.1 k)
        have h1 := im_conj_mul
          ((Ω (i m')).compContinuousLinearMap (threefoldDeriv (E := E) i m')) z w
        rw [smul_mul_assoc, Complex.smul_im, show F (i m') = _ from
          congrArg (Ω (i m')) (funext fun k => hz k)]
        exact (congrArg (ε • ·) h1).trans (smul_zero ε)
    · refine ⟨(range i)ᶜ, hc.isOpen_compl.mem_nhds hx, fun _ => 1, contMDiffOn_const, fun y hy =>
        ⟨by simp, fun m hm => absurd ⟨m, hm⟩ hy⟩⟩
  exact ⟨_, isRealVolumeForm_smul hΩ hJ h0 g.contMDiff (fun x h => by
    have h1 := (hg x).1
    rw [h] at h1
    exact lt_irrefl _ h1) fun m v => (hg (i m)).2 m rfl v⟩

/-- **The threefold has Maslov class zero** if the values of a complex volume form on it have a
continuous angle. -/
theorem exists_isRealVolumeForm_of_angle [FiniteDimensional ℝ E] [T2Space X] [SigmaCompactSpace X]
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hc : IsClosed (range i)) {θ : M → ℝ}
    (hθ : Continuous θ) (hr : ∀ m, ∃ (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) (r : ℝ), r ≠ 0 ∧
      (Ω (i m) fun k => threefoldDeriv (E := E) i m (v k)) = r * Complex.exp (θ m * Complex.I)) :
    ∃ Ω', IsRealVolumeForm J i Ω' := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) 𝓘(ℝ, E)
    (t := fun x => ⋂ (m) (_ : i m = x), Metric.ball (θ m) (Real.pi / 2))
    (fun x => convex_iInter₂ fun m _ => convex_ball _ _) fun x => by
      by_cases hx : x ∈ range i
      · obtain ⟨m, rfl⟩ := hx
        obtain ⟨O, hO, hOi⟩ := hi.isEmbedding.isInducing.isOpen_iff.1
          ((Metric.isOpen_ball (x := θ m) (ε := Real.pi / 2)).preimage hθ)
        refine ⟨θ m, Filter.eventually_of_mem (hO.mem_nhds
          (hOi.ge (Metric.mem_ball_self Real.pi_div_two_pos))) fun y hy => mem_iInter₂.2 ?_⟩
        rintro m' rfl
        exact Metric.mem_ball_comm.1 (hOi.le hy : θ m' ∈ Metric.ball (θ m) (Real.pi / 2))
      · exact ⟨0, Filter.eventually_of_mem (hc.isOpen_compl.mem_nhds hx) fun y hy =>
          mem_iInter₂.2 fun m hm => absurd ⟨m, hm⟩ hy⟩
  have h1 : ContDiff ℝ ∞ fun s : ℝ => Complex.exp (-s * Complex.I) :=
    (Complex.ofRealCLM.contDiff.neg.mul contDiff_const).cexp
  refine exists_isRealVolumeForm_of_form (Ω := fun x => Complex.exp (-g x * Complex.I) • Ω x)
    (fun a x ha => ?_) (fun x v => ?_) (fun x => smul_ne_zero (Complex.exp_ne_zero _) (h0 x)) hi hc
    fun m => ?_
  · exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.contMDiffAt.comp x
      ((h1.contDiffAt.contMDiffAt.comp x (g.contMDiff x)).prodMk_space (hΩ a x ha))
  · exact (congrArg (Complex.exp (-g x * Complex.I) * ·) (hJ x v)).trans (mul_left_comm _ _ _)
  · obtain ⟨v, r, hr0, hv⟩ := hr m
    refine ⟨v, ?_⟩
    have h2 := mem_iInter₂.1 (hg (i m)) m rfl
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h2
    change (Complex.exp _ * Ω (i m) _).re ≠ 0
    rw [hv, mul_left_comm, ← Complex.exp_add, show -(g (i m) : ℂ) * Complex.I + θ m * Complex.I =
      ((θ m - g (i m) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
    exact mul_ne_zero hr0 (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'

end Form

variable {A : X → E →L[ℝ] Fin 3 → ℂ}
  (hA : ∀ (a : X → E) x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
    (fun x => (⟨x, a x⟩ : TangentBundle 𝓘(ℝ, E) X)) x →
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun x => A x (a x)) x)
  (hJ : ∀ x v, A x (J x v) = Complex.I • A x v) (hs : ∀ x, Surjective (A x))

include hA hJ hs

/-- The volume form of three one-forms that are linear over the complex numbers. -/
private theorem complexDet_spec : (∀ (a : Fin 3 → X → E) x, (∀ k, ContMDiffAt 𝓘(ℝ, E)
      𝓘(ℝ, E).tangent ∞ (fun x => (⟨x, a k x⟩ : TangentBundle 𝓘(ℝ, E) X)) x) →
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x => complexDet fun k => A x (a k x)) x) ∧
    (∀ x (v : Fin 3 → E), (complexDet fun k => A x (update v 0 (J x (v 0)) k)) =
      Complex.I * complexDet fun k => A x (v k)) ∧
    ∀ x, ((complexDet.restrictScalars ℝ).compContinuousLinearMap (A x) :
      E [⋀^Fin 3]→L[ℝ] ℂ) ≠ 0 := by
  refine ⟨fun a x ha => (complexDet.restrictScalars
    ℝ).toContinuousMultilinearMap.contDiff.contDiffAt.contMDiffAt.comp x
      (contMDiffAt_pi_space.2 fun k => hA (a k) x (ha k)), fun x v => ?_, fun x h => ?_⟩
  · have h1 : (fun k => A x (update v 0 (J x (v 0)) k)) =
        update (fun k => A x (v k)) 0 (A x (J x (v 0))) := by
      ext k
      fin_cases k <;> rfl
    have h2 : complexDet (update (fun k => A x (v k)) 0 (Complex.I • A x (v 0))) =
        Complex.I * complexDet fun k => A x (v k) := by
      rw [complexDet.map_update_smul, update_eq_self, smul_eq_mul]
    exact (congrArg complexDet h1).trans ((congrArg (fun w =>
      complexDet (update (fun k => A x (v k)) 0 w)) (hJ x (v 0))).trans h2)
  · choose v hv using fun k : Fin 3 => hs x (Pi.single k 1)
    have h1 : complexDet (fun k => A x (v k)) = 0 := DFunLike.congr_fun h v
    simp [hv, complexDet_apply] at h1

/-- **The volume form of three one-forms** that are linear over the complex numbers. -/
theorem exists_isRealVolumeForm_of_im_eq_zero {g : X → ℂ} (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g)
    (hg0 : ∀ x, g x ≠ 0) (hi : ∀ m, ∀ v : Fin 3 → EuclideanSpace ℝ (Fin 3),
      (g (i m) * complexDet fun k => A (i m) (threefoldDeriv i m (v k))).im = 0) :
    ∃ Ω, IsRealVolumeForm J i Ω := by
  obtain ⟨h1, h2, h3⟩ := complexDet_spec hA hJ hs
  exact ⟨_, isRealVolumeForm_smul (Ω := fun x =>
    ((complexDet.restrictScalars ℝ).compContinuousLinearMap (A x) : E [⋀^Fin 3]→L[ℝ] ℂ))
    h1 h2 h3 hg hg0 hi⟩

/-- **The threefold has Maslov class zero** if a volume form does not take imaginary values on it.
-/
theorem exists_isRealVolumeForm_of_re_ne_zero [FiniteDimensional ℝ E] [T2Space X]
    [SigmaCompactSpace X] (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hc : IsClosed (range i))
    (hr : ∀ m, ∃ v : Fin 3 → EuclideanSpace ℝ (Fin 3),
      (complexDet fun k => A (i m) (threefoldDeriv i m (v k))).re ≠ 0) :
    ∃ Ω, IsRealVolumeForm J i Ω := by
  obtain ⟨h1, h2, h3⟩ := complexDet_spec hA hJ hs
  exact exists_isRealVolumeForm_of_form (Ω := fun x =>
    ((complexDet.restrictScalars ℝ).compContinuousLinearMap (A x) : E [⋀^Fin 3]→L[ℝ] ℂ))
    h1 h2 h3 hi hc hr

end BareCurves
