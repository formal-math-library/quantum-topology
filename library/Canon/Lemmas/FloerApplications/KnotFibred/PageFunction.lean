/-
Complex functions with a knot as set of zeros and a given surface as page.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Page functions

A page function of a surface `F` bounded by a knot `K` is a smooth complex function with simple
zeros along `K` whose argument is regular elsewhere and which is real and not negative on `F` only.

## Main definition

* `FarFloer.FibredDetection.IsPageFunction`

## Main results

* `FarFloer.FibredDetection.IsPageFunction.conjugate`: the conjugate is a page function.
* `FarFloer.FibredDetection.IsPageFunction.comp_symm`: page functions are moved by diffeomorphisms.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Knot

noncomputable section

namespace FarFloer.FibredDetection

/-- The direction of a complex number turns with its argument. -/
theorem im_conj_mul_fderiv_direction {u : ℂ} (hu : u ≠ 0) (d : ℂ) :
    (conj u * fderiv ℝ (fun z : ℂ => ‖z‖⁻¹ • z) u d).im = ‖u‖⁻¹ * (conj u * d).im := by
  set L : ℂ →L[ℝ] ℝ := Complex.imCLM.comp (conj u • ContinuousLinearMap.id ℝ ℂ) with hL
  have hLa : ∀ z, L z = (conj u * z).im := fun z => by simp [hL]
  have hLu : L u = 0 := by rw [hLa, mul_comm, Complex.mul_conj]; simp
  have hN : DifferentiableAt ℝ (fun z : ℂ => ‖z‖⁻¹ • z) u :=
    ((differentiableAt_id.norm ℝ hu).inv (norm_ne_zero_iff.2 hu)).smul differentiableAt_id
  have hr : DifferentiableAt ℝ (fun z : ℂ => ‖z‖⁻¹) u :=
    (differentiableAt_id.norm ℝ hu).inv (norm_ne_zero_iff.2 hu)
  have h1 : HasFDerivAt (fun z : ℂ => ‖z‖⁻¹ * L z)
      (‖u‖⁻¹ • L + L u • fderiv ℝ (fun z : ℂ => ‖z‖⁻¹) u) u :=
    hr.hasFDerivAt.mul L.hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℂ => ‖z‖⁻¹ * L z)
      (L.comp (fderiv ℝ (fun z : ℂ => ‖z‖⁻¹ • z) u)) u :=
    (L.hasFDerivAt.comp u hN.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by
        simp only [Function.comp_apply, map_smul, smul_eq_mul])
  have h4 := congrArg (fun A : ℂ →L[ℝ] ℝ => A d) (h2.unique h1)
  simpa only [ContinuousLinearMap.comp_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, hLu, zero_mul, add_zero, hLa] using h4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A **page function** of the set `F` and the knot `K`: a smooth complex function that vanishes
exactly on `K`, with onto differential there, whose argument is regular off `K` and which is a
non-negative real number exactly on `F`. -/
structure IsPageFunction (K : Link (𝓡 3) M 1) (F : Set M) (g : M → ℂ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g
  eq_zero_iff : ∀ x, g x = 0 ↔ x ∈ K.carrier
  surjective : ∀ x ∈ K.carrier, Function.Surjective (mvfderiv (𝓡 3) g x)
  regular : ∀ x ∉ K.carrier, ∃ v : TangentSpace (𝓡 3) x, (conj (g x) * mvfderiv (𝓡 3) g x v).im ≠ 0
  mem_iff : ∀ x, x ∈ F ↔ ∃ r : ℝ, 0 ≤ r ∧ g x = r

namespace IsPageFunction

variable {K : Link (𝓡 3) M 1} {F : Set M} {g : M → ℂ}

/-- The conjugate of a page function is one. -/
theorem conjugate (hg : IsPageFunction K F g) : IsPageFunction K F fun x => conj (g x) := by
  have hd : ∀ x (v : TangentSpace (𝓡 3) x),
      mvfderiv (𝓡 3) (fun x => conj (g x)) x v = conj (mvfderiv (𝓡 3) g x v) := fun x v => by
    have h := mfderiv_comp_apply x (Complex.conjCLE : ℂ →L[ℝ] ℂ).mdifferentiableAt
      ((hg.contMDiff x).mdifferentiableAt (by simp)) v
    rw [(Complex.conjCLE : ℂ →L[ℝ] ℂ).mfderiv_eq] at h
    exact h
  refine ⟨Complex.conjCLE.contDiff.contMDiff.comp hg.contMDiff, fun x => ?_, fun x hx z => ?_,
    fun x hx => ?_, fun x => ?_⟩
  · rw [map_eq_zero, hg.eq_zero_iff]
  · obtain ⟨v, hv⟩ := hg.surjective x hx (conj z)
    exact ⟨v, by rw [hd, hv, Complex.conj_conj]⟩
  · obtain ⟨v, hv⟩ := hg.regular x hx
    refine ⟨v, ?_⟩
    rwa [hd, ← map_mul, Complex.conj_im, neg_ne_zero]
  · rw [hg.mem_iff]
    refine exists_congr fun r => and_congr_right fun _ => ?_
    rw [← (starRingEnd ℂ).injective.eq_iff, Complex.conj_ofReal]

/-- A page function is moved by a diffeomorphism. -/
theorem comp_symm (hg : IsPageFunction K F g) {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {n : ℕ∞ω} (Φ : M ≃ₘ^n⟮𝓡 3, 𝓡 3⟯ M') (hn : ∞ ≤ n)
    {K' : Link (𝓡 3) M' 1} (hK : K'.carrier = Φ '' K.carrier) :
    IsPageFunction K' (Φ '' F) (g ∘ Φ.symm) := by
  have hmem : ∀ (A : Set M) y, y ∈ Φ '' A ↔ Φ.symm y ∈ A := fun A y =>
    ⟨by rintro ⟨x, hx, rfl⟩; rwa [Φ.symm_apply_apply], fun h => ⟨_, h, Φ.apply_symm_apply y⟩⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hd : ∀ y (v : TangentSpace (𝓡 3) y), mvfderiv (𝓡 3) (g ∘ Φ.symm) y v =
      mvfderiv (𝓡 3) g (Φ.symm y) (Φ.symm.mfderivToContinuousLinearEquiv hn0 y v) := fun y v =>
    mfderiv_comp_apply y ((hg.contMDiff _).mdifferentiableAt (by simp))
      (Φ.symm.contMDiff.mdifferentiableAt hn0) v
  refine ⟨hg.contMDiff.comp (Φ.symm.contMDiff.of_le hn), fun y => ?_, fun y hy z => ?_,
    fun y hy => ?_, fun y => ?_⟩
  · rw [hK, hmem, ← hg.eq_zero_iff, Function.comp_apply]
  · rw [hK, hmem] at hy
    obtain ⟨v, hv⟩ := hg.surjective _ hy z
    exact ⟨(Φ.symm.mfderivToContinuousLinearEquiv hn0 y).symm v, by
      rw [hd, ContinuousLinearEquiv.apply_symm_apply, hv]⟩
  · rw [hK, hmem] at hy
    obtain ⟨v, hv⟩ := hg.regular _ hy
    exact ⟨(Φ.symm.mfderivToContinuousLinearEquiv hn0 y).symm v, by
      rwa [hd, ContinuousLinearEquiv.apply_symm_apply]⟩
  · rw [hmem, hg.mem_iff, Function.comp_apply]

end IsPageFunction

end FarFloer.FibredDetection
