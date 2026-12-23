/-
Smooth maps of segments and their extensions to the line.
-/
import Canon.Lemmas.Analysis.Seeley.Segment
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# Smooth maps of segments

A segment `[a, b]` is a manifold with boundary.  A map `f` of segments is smooth with injective
differentials exactly when it is the restriction of a smooth function `F` of the line whose
derivative vanishes nowhere on the segment, and it preserves the standard orientation where this
derivative is positive.

## Main results

* `Checks.ConformalIntervals.exists_extension`: smooth maps of segments extend to the line.
* `Checks.ConformalIntervals.injective_mfderiv_iff`: the differential is injective where the
  derivative of an extension does not vanish.
* `Checks.ConformalIntervals.preservesAt_of_pos`: the orientation is preserved where this derivative
  is positive.
* `Checks.ConformalIntervals.preservesAt_neg_of_neg`: it is reversed where it is negative.
-/

open Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.ConformalIntervals

variable {a b c d : ℝ} [hab : Fact (a < b)] [hcd : Fact (c < d)] {f : Icc a b → Icc c d}
  {F : ℝ → ℝ}

/-- The inclusion of a segment in the line is differentiable. -/
theorem mdifferentiableAt_val (x : Icc a b) :
    MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc a b → ℝ) x :=
  (contMDiff_subtypeVal_Icc (n := 1) x).mdifferentiableAt one_ne_zero

/-- The restriction of a smooth function to a map of segments is smooth. -/
theorem contMDiff_of_extension (hF : ContDiff ℝ ∞ F) (h : ∀ x : Icc a b, F x = f x) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ f := by
  have e : (fun z : Icc c d => (z : ℝ)) ∘ f = F ∘ Subtype.val := funext fun x => (h x).symm
  refine contMDiff_iff_comp_subtypeVal_Icc.2
    ⟨continuous_induced_rng.2 (e ▸ hF.continuous.comp continuous_subtype_val), ?_⟩
  rw [e]
  exact hF.contMDiff.comp contMDiff_subtypeVal_Icc

/-- **Smooth maps of segments extend to the line.** -/
theorem exists_extension (hf : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ f) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ ∀ x : Icc a b, F x = f x := by
  have h := contMDiffOn_comp_projIcc_iff.2 (contMDiff_iff_comp_subtypeVal_Icc.1 hf).2
  obtain ⟨F, hF, hFf⟩ := Skein.KRel.exists_contDiff_extension_Icc hab.out
    (contMDiffOn_iff_contDiffOn.1 h)
  exact ⟨F, hF, fun x => (hFf x x.2).trans (by simp)⟩

/-- The differential of the inclusion of a segment in the line is bijective. -/
theorem bijective_mfderiv_val (x : Icc a b) :
    Function.Bijective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc a b → ℝ) x) := by
  have hp : Function.Bijective
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
    ⟨fun v w h => PiLp.ext fun i => by rw [Subsingleton.elim i 0]; exact h,
      fun t => ⟨EuclideanSpace.single 0 t, by simp⟩⟩
  by_cases hx : (x : ℝ) < b
  · rw [(Manifold.hasMFDerivAt_subtypeVal_Icc_of_lt a b hx).mfderiv]
    exact hp
  · rw [(Manifold.hasMFDerivAt_subtypeVal_Icc_of_le a b (not_lt.1 hx)).mfderiv]
    exact (Equiv.neg ℝ).bijective.comp hp

/-- The chain rule for an extension. -/
theorem mfderiv_val_comp (hF : ContDiff ℝ ∞ F) (h : ∀ x : Icc a b, F x = f x) (x : Icc a b) :
    (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc c d → ℝ) (f x)).comp
        (mfderiv (𝓡∂ 1) (𝓡∂ 1) f x) =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) F x).comp
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc a b → ℝ) x) := by
  rw [← mfderiv_comp x (mdifferentiableAt_val _)
      ((contMDiff_of_extension hF h x).mdifferentiableAt (by simp)),
    ← mfderiv_comp x (hF.contMDiff.mdifferentiableAt (by simp)) (mdifferentiableAt_val x)]
  congr 1
  exact funext fun y => (h y).symm

/-- **The differential of a map of segments is injective where the derivative of an extension does
not vanish.** -/
theorem injective_mfderiv_iff (hF : ContDiff ℝ ∞ F) (h : ∀ x : Icc a b, F x = f x) (x : Icc a b) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) f x) ↔ deriv F x ≠ 0 := by
  have e := congrArg (fun T : TangentSpace (𝓡∂ 1) x →L[ℝ] ℝ => (T : TangentSpace (𝓡∂ 1) x → ℝ))
    (mfderiv_val_comp hF h x)
  rw [← (bijective_mfderiv_val (f x)).injective.of_comp_iff]
  refine (iff_of_eq (congrArg Function.Injective e)).trans
    ((Function.Injective.of_comp_iff' _ (bijective_mfderiv_val x)).trans ?_)
  have key : (fderiv ℝ F x : ℝ → ℝ) = fun s => s * deriv F x :=
    funext fun s => fderiv_eq_smul_deriv s
  rw [mfderiv_eq_fderiv]
  refine (iff_of_eq (congrArg Function.Injective key)).trans
    ⟨fun hi h0 => one_ne_zero (α := ℝ) (hi ?_), mul_left_injective₀⟩
  simp only [h0, mul_zero]

/-- The inclusion of a segment in the line preserves orientation. -/
theorem preserves_val :
    (Manifold.Orientation.icc a b).Preserves Manifold.lineOrientation
      (Subtype.val : Icc a b → ℝ) := by
  intro x
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hL : Manifold.lineOrientation.PreservesAt (Manifold.Orientation.euclidean 1) L (x : ℝ) := by
    refine Manifold.Orientation.preservesAt_of_basis_det_pos (finrank_self ℝ)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) (Basis.singleton (Fin 1) ℝ)
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis rfl (Basis.orientation_reindex _ _).symm ?_
    have h : (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.det
        (fun i => L (Basis.singleton (Fin 1) ℝ i)) = 1 := by
      simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply, L]
    rw [mfderiv_eq_fderiv, L.fderiv]
    exact h ▸ one_pos
  refine .of_comp_left hL ?_ L.mdifferentiableAt (mdifferentiableAt_val x)
  have e : (L ∘ Subtype.val : Icc a b → EuclideanSpace ℝ (Fin 1)) =
      fun s : Icc a b => EuclideanSpace.single (0 : Fin 1) (s : ℝ) := by
    funext s
    ext i
    simp [L]
  exact e ▸ Manifold.Orientation.preserves_icc_euclidean a b x

/-- A map of segments preserves orientation where the derivative of an extension is positive. -/
theorem preservesAt_of_pos (hF : ContDiff ℝ ∞ F) (h : ∀ x : Icc a b, F x = f x) {x : Icc a b}
    (hx : 0 < deriv F x) :
    (Manifold.Orientation.icc a b).PreservesAt (Manifold.Orientation.icc c d) f x := by
  have hFd : DifferentiableAt ℝ F x := hF.differentiable (by simp) x
  have e : F ∘ Subtype.val = (Subtype.val : Icc c d → ℝ) ∘ f := funext h
  refine .of_comp_left (preserves_val (f x)) (e ▸ ?_) (mdifferentiableAt_val _)
    ((contMDiff_of_extension hF h x).mdifferentiableAt (by simp))
  exact .comp (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hFd.hasDerivAt hx _)
    (preserves_val x) hFd.mdifferentiableAt (mdifferentiableAt_val x)

/-- A map of segments reverses orientation where the derivative of an extension is negative. -/
theorem preservesAt_neg_of_neg (hF : ContDiff ℝ ∞ F) (h : ∀ x : Icc a b, F x = f x) {x : Icc a b}
    (hx : deriv F x < 0) :
    (Manifold.Orientation.icc a b).PreservesAt (-Manifold.Orientation.icc c d) f x := by
  have hFd : DifferentiableAt ℝ F x := hF.differentiable (by simp) x
  have e : F ∘ Subtype.val = (Subtype.val : Icc c d → ℝ) ∘ f := funext h
  refine .of_comp_left (Manifold.Orientation.preservesAt_neg_neg_iff.2 (preserves_val (f x)))
    (e ▸ ?_) (mdifferentiableAt_val _)
    ((contMDiff_of_extension hF h x).mdifferentiableAt (by simp))
  exact .comp (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hFd.hasDerivAt hx _)
    (preserves_val x) hFd.mdifferentiableAt (mdifferentiableAt_val x)

end Checks.ConformalIntervals
