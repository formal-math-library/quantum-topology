/-
Spaces of holonomy perturbations carried along a diffeomorphism of framed manifolds.
-/
import Canon.InstantonFloer.Closed.Proofs.Naturality.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Naturality under diffeomorphisms: perturbations

Along a diffeomorphism which carries the frame `e` to the frame `e'`, cylinder data, perturbation
families and spaces of perturbations on the target give such on the source, with the same
weights, gradients and norms.

* `FarTopology.InstantonClosed.cylinderPull`: cylinder data composed with the inverse.
* `FarTopology.InstantonClosed.Carries.familyPull`, `spacePull`: the families and spaces.
* `FarTopology.InstantonClosed.Carries.elementPull`: the elements.
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)

/-- Cylinder data on `N` composed with the inverse of `f`. -/
def cylinderPull (D : CylinderData N) : CylinderData M where
  l := D.l
  q j τ y := f.symm (D.q j τ y)
  h := D.h
  μ := D.μ
  contMDiff_q j := f.symm.contMDiff.comp (D.contMDiff_q j)
  periodic_q j y τ := congrArg f.symm (D.periodic_q j y τ)
  immersion_q j τ y hy := by
    rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => f.symm (D.q j p.1 p.2)) =
      f.symm ∘ fun p => D.q j p.1 p.2 from rfl,
      mfderiv_comp (τ, y) (f.symm.mdifferentiable (by simp) _)
        ((D.contMDiff_q j).mdifferentiableAt (by simp))]
    exact (f.symm.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (D.immersion_q j τ y hy)
  base_q := by
    obtain ⟨η, hη, h⟩ := D.base_q
    exact ⟨η, hη, fun j j' τ y hτ hy => congrArg f.symm (h j j' τ y hτ hy)⟩
  contDiff_h := D.contDiff_h
  invariant_h := D.invariant_h
  contDiff_μ := D.contDiff_μ
  nonneg_μ := D.nonneg_μ
  support_μ := D.support_μ
  integral_μ := D.integral_μ

variable {f} {e : OrientedFrame o} {e' : OrientedFrame o'}

namespace Carries

/-- Cylinder functions correspond. -/
theorem eval_pull (hf : Carries f e e') (D : CylinderData N) (A : Form N) :
    (cylinderPull f D).eval e (formPull f A) = D.eval e' A := by
  have h : ∀ j y, holonomy e (formPull f A) (fun τ => f.symm (D.q j τ y)) =
      holonomy e' A fun τ => D.q j τ y := fun j y => by
    rw [hf.holonomy_pull]
    simp [Function.comp_def]
  unfold CylinderData.eval
  simp only [cylinderPull, h]

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]

/-- Gradients correspond. -/
theorem isGradient_pull [CompactSpace M] (hf : Carries f e e') (D : CylinderData N) {A ν : Form N}
    (h : IsGradient e' (D.eval e') A ν) :
    IsGradient e ((cylinderPull f D).eval e) (formPull f A) (formPull f ν) := by
  refine ⟨isConnection_formPull f h.1, fun b hb _ => ?_⟩
  obtain ⟨b, rfl⟩ := (formPull_bijective f).2 b
  rw [hf.l2Inner_pull]
  have hc : CompactSpace N := f.toHomeomorph.compactSpace
  refine (h.2 b ((isConnection_formPull_iff f).1 hb) fun a => HasCompactSupport.of_compactSpace _)
    |>.congr_of_eventuallyEq ?_
  exact .of_forall fun s => hf.eval_pull D (A + s • b)

/-- **The perturbation family carried to the source.** -/
def familyPull (hf : Carries f e e') (P' : PerturbationFamily e') : PerturbationFamily e where
  data i := cylinderPull f (P'.data i)
  weight := P'.weight
  grad i A := formPull f (P'.grad i (formPull f.symm A))
  compactSpace := have := P'.compactSpace; f.symm.toHomeomorph.compactSpace
  weight_pos := P'.weight_pos
  isGradient i A hA := by
    have := P'.compactSpace
    have : CompactSpace M := f.symm.toHomeomorph.compactSpace
    have h := hf.isGradient_pull (P'.data i) (P'.isGradient i _ (isConnection_formPull f.symm hA))
    rwa [formPull_symm f A] at h
  smooth i n A b hA hb := by
    obtain ⟨h1, h2⟩ := P'.smooth i n _ (fun k => formPull f.symm (b k))
      (isConnection_formPull f.symm hA) fun k => isConnection_formPull f.symm (hb k)
    have hsum : ∀ s : Fin n → ℝ, formPull f.symm (A + ∑ k, s k • b k) =
        formPull f.symm A + ∑ k, s k • formPull f.symm (b k) := fun s => by
      funext a y; simp [formPull, Finset.sum_apply]
    refine ⟨?_, fun a => ?_⟩
    · convert h1 using 1
      funext s
      rw [← hsum, ← hf.eval_pull, formPull_symm]
    · simp only [hsum]
      exact (h2 a).comp (contMDiff_fst.prodMk (f.contMDiff.comp contMDiff_snd))
  bound_eval j := by
    obtain ⟨K, hK⟩ := P'.bound_eval j
    refine ⟨K, fun i A b hA hb hbb => ?_⟩
    obtain ⟨A, rfl⟩ := (formPull_bijective f).2 A
    obtain ⟨b, rfl⟩ := (formPull_bijective f).2 b
    refine le_of_eq_of_le ?_ (hK i A b ((isConnection_formPull_iff f).1 hA)
      ((isConnection_formPull_iff f).1 hb) ((hf.hasCBound_pull_iff 0 1 b).1 hbb))
    exact congrArg (fun F : ℝ → ℝ => |_root_.iteratedDeriv j F 0|)
      (funext fun s => hf.eval_pull (P'.data i) (A + s • b))
  bound_grad_smooth j m := by
    obtain ⟨K, hK⟩ := P'.bound_grad_smooth j m
    refine ⟨K, fun i A b R hA hb hR hAR hbb => ?_⟩
    obtain ⟨A, rfl⟩ := (formPull_bijective f).2 A
    obtain ⟨b, rfl⟩ := (formPull_bijective f).2 b
    have h := (hf.hasCBound_pull_iff m _ _).2 (hK i A b R ((isConnection_formPull_iff f).1 hA)
      ((isConnection_formPull_iff f).1 hb) hR ((hf.hasCBound_pull_iff m R A).1 hAR)
      ((hf.hasCBound_pull_iff m 1 b).1 hbb))
    convert h using 2
    funext a x
    simp [derivAlong, formPull]
    exact congrArg (fun F : ℝ → ℍ[ℝ] => _root_.iteratedDeriv j F 0) (funext fun s =>
      congrArg (fun B => P'.grad i B a (f x)) (funext fun b' => funext fun y => by simp [formPull]))
  bound_grad_sobolev j m p hp hmp := by
    have := P'.compactSpace
    have : CompactSpace M := f.symm.toHomeomorph.compactSpace
    obtain ⟨K, hK⟩ := P'.bound_grad_sobolev j m p hp hmp
    refine ⟨K, fun i A b hA hb hbb => ?_⟩
    obtain ⟨A, rfl⟩ := (formPull_bijective f).2 A
    obtain ⟨b, rfl⟩ := (formPull_bijective f).2 b
    rw [hf.sobolevNorm_pull] at hbb ⊢
    refine le_of_eq_of_le ?_ (hK i A b ((isConnection_formPull_iff f).1 hA)
      ((isConnection_formPull_iff f).1 hb) hbb)
    rw [← hf.sobolevNorm_pull m p (derivAlong (P'.grad i) j A b)]
    congr 1
    funext a x
    simp [derivAlong, formPull]
    exact congrArg (fun F : ℝ → ℍ[ℝ] => _root_.iteratedDeriv j F 0) (funext fun s =>
      congrArg (fun B => P'.grad i B a (f x)) (funext fun b' => funext fun y => by simp [formPull]))
  lipschitz_grad := by
    have := P'.compactSpace
    have : CompactSpace M := f.symm.toHomeomorph.compactSpace
    obtain ⟨K, hK⟩ := P'.lipschitz_grad
    refine ⟨K, fun i p A A' hp hA hA' => ?_⟩
    obtain ⟨A, rfl⟩ := (formPull_bijective f).2 A
    obtain ⟨A', rfl⟩ := (formPull_bijective f).2 A'
    have h := hK i p A A' hp ((isConnection_formPull_iff f).1 hA)
      ((isConnection_formPull_iff f).1 hA')
    rw [← hf.sobolevNorm_pull 0 p (P'.grad i A - P'.grad i A'),
      ← hf.sobolevNorm_pull 0 p (A - A')] at h
    have hs : ∀ B : Form N, formPull f.symm (formPull f B) = B := fun B => by
      funext a y; simp [formPull]
    rw [hs, hs]
    exact h

/-- **The space of perturbations carried to the source.** -/
def spacePull (hf : Carries f e e') (P' : PerturbationSpace e') : PerturbationSpace e where
  toPerturbationFamily := hf.familyPull P'.toPerturbationFamily
  dense D n Φ hΦ k := by
    obtain ⟨i, hl, hi⟩ := P'.dense (cylinderPull f.symm D) n (fun m y => Φ m (f.symm y))
      (fun m => (hΦ m).comp f.symm.contMDiff) k
    refine ⟨i, hl, fun r hr => ⟨fun j m τ y hy => ?_, (hi r hr).2⟩⟩
    have h := (hi r hr).1 j m τ y hy
    simpa [cylinderPull, Carries.familyPull] using h

/-- An element of a family, on the source. -/
def elementPull (hf : Carries f e e') {P' : PerturbationFamily e'} (π : P'.Element) :
    (hf.familyPull P').Element :=
  ⟨π.1, π.2⟩

/-- The norms agree. -/
theorem norm_elementPull (hf : Carries f e e') {P' : PerturbationFamily e'} (π : P'.Element) :
    (hf.familyPull P').norm (hf.elementPull π) = P'.norm π :=
  rfl

/-- Every element on the source comes from one on the target. -/
theorem elementPull_surjective (hf : Carries f e e') (P' : PerturbationFamily e') :
    Function.Surjective (hf.elementPull (P' := P')) :=
  fun π => ⟨⟨π.1, π.2⟩, rfl⟩

/-- The perturbation gradients correspond. -/
theorem gradient_pull (hf : Carries f e e') {P' : PerturbationFamily e'} (π : P'.Element)
    (A : Form N) :
    (hf.familyPull P').gradient (hf.elementPull π) (formPull f A) =
      formPull f (P'.gradient π A) := by
  funext a x
  have h : formPull f.symm (formPull f A) = A := by funext b y; simp [formPull]
  simp only [PerturbationFamily.gradient, familyPull, elementPull, h]
  rfl

/-- The derivatives of the gradients correspond. -/
theorem gradientDeriv_pull (hf : Carries f e e') {P' : PerturbationFamily e'} (π : P'.Element)
    (A b : Form N) :
    (hf.familyPull P').gradientDeriv (hf.elementPull π) (formPull f A) (formPull f b) =
      formPull f (P'.gradientDeriv π A b) := by
  funext a x
  refine congrArg (fun F : ℝ → ℍ[ℝ] => _root_.deriv F 0) (funext fun s => ?_)
  exact congrFun (congrFun (hf.gradient_pull π (A + s • b)) a) x

end Carries

end FarTopology.InstantonClosed
