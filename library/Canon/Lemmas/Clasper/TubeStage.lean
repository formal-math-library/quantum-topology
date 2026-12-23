/-
Tubes around curves with frames in `ℝ × ℂ`, and two general facts about derivatives.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Tubes of curves with frames

A *tube* is a map `ℝ × ℂ → ℝ × ℂ`, `2π`-periodic in the first variable, thought of as a
parametrisation of a solid torus around the closed curve `t ↦ K (t, 0)`.  The simplest tubes are
linear in the disc coordinate: `Clasper.affTube γ n₁ n₂ (t, w) = γ t + Re w • n₁ t + Im w • n₂ t`
for a curve `γ` with a frame `n₁`, `n₂`.

## Main results

* `Clasper.fderiv_apply_eq_of_hasDerivAt`: the derivative of a differentiable map in a direction
  is the derivative along the line in that direction.
* `Clasper.exists_equiv_of_injective`: an injective endomorphism of a finite-dimensional space
  is a continuous linear equivalence.
* `Clasper.contDiff_affTube`, `Clasper.fderiv_affTube_zero`,
  `Clasper.injective_fderiv_affTube_zero`: smoothness of the tube of a curve with a frame, and
  its derivative along the curve, which is injective if the velocity and the frame are linearly
  independent.
-/

open Set Function
open scoped ContDiff

noncomputable section

namespace Clasper

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative of a differentiable map in the direction `v` is the derivative along the line
through the point in the direction `v`. -/
theorem fderiv_apply_eq_of_hasDerivAt {f : V → E} {p v : V} (hf : DifferentiableAt ℝ f p)
    {f' : E} (h : HasDerivAt (fun ε : ℝ => f (p + ε • v)) f' 0) : fderiv ℝ f p v = f' := by
  have h1 : HasDerivAt (fun ε : ℝ => p + ε • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h2 : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℝ) h1).unique h

/-- An injective continuous endomorphism of a finite-dimensional space is a continuous linear
equivalence. -/
theorem exists_equiv_of_injective [FiniteDimensional ℝ V] (L : V →L[ℝ] V)
    (h : Injective L) : ∃ e : V ≃L[ℝ] V, (e : V →L[ℝ] V) = L :=
  ⟨(LinearEquiv.ofInjectiveEndo (L : V →ₗ[ℝ] V) h).toContinuousLinearEquiv, by
    ext x
    rfl⟩

end General

/-- The tube of a curve `γ` with the frame `n₁`, `n₂`: the point `(t, w)` goes to
`γ t + Re w • n₁ t + Im w • n₂ t`. -/
def affTube (γ n₁ n₂ : ℝ → ℝ × ℂ) (x : ℝ × ℂ) : ℝ × ℂ :=
  γ x.1 + x.2.re • n₁ x.1 + x.2.im • n₂ x.1

/-- A jointly smooth family of curves with frames gives a jointly smooth family of tubes. -/
theorem contDiff_affTube {γ n₁ n₂ : ℝ → ℝ → ℝ × ℂ}
    (hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.1 p.2)
    (h₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => n₁ p.1 p.2)
    (h₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => n₂ p.1 p.2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => affTube (γ p.1) (n₁ p.1) (n₂ p.1) p.2 := by
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => (p.1, p.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => p.2.2.re :=
    Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have him : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => p.2.2.im :=
    Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  exact ((hγ.comp hp).add (hre.smul (h₁.comp hp))).add (him.smul (h₂.comp hp))

/-- The derivative of the tube of a curve with a frame at a point of the curve. -/
theorem fderiv_affTube_zero {γ n₁ n₂ : ℝ → ℝ × ℂ} (hγ : ContDiff ℝ ∞ γ) (h₁ : ContDiff ℝ ∞ n₁)
    (h₂ : ContDiff ℝ ∞ n₂) (t s : ℝ) (w : ℂ) :
    fderiv ℝ (affTube γ n₁ n₂) (t, 0) (s, w) = s • deriv γ t + w.re • n₁ t + w.im • n₂ t := by
  have hsm : ContDiff ℝ ∞ (affTube γ n₁ n₂) := by
    have h := contDiff_affTube (γ := fun _ => γ) (n₁ := fun _ => n₁) (n₂ := fun _ => n₂)
      (hγ.comp contDiff_snd) (h₁.comp contDiff_snd) (h₂.comp contDiff_snd)
    exact h.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun p : ℝ × ℂ => ((0 : ℝ), p))
  have hd : DifferentiableAt ℝ (affTube γ n₁ n₂) (t, 0) := hsm.differentiable (by simp) _
  have hsplit : ((s, w) : ℝ × ℂ) = (s, 0) + (0, w) := by simp
  rw [hsplit, map_add]
  have e1 : fderiv ℝ (affTube γ n₁ n₂) (t, 0) (s, 0) = s • deriv γ t := by
    refine fderiv_apply_eq_of_hasDerivAt hd ?_
    have h : ∀ ε : ℝ, affTube γ n₁ n₂ ((t, 0) + ε • ((s, 0) : ℝ × ℂ)) = γ (t + ε * s) := by
      intro ε
      simp [affTube]
    simp_rw [h]
    have hg : HasDerivAt γ (deriv γ t) (t + (0 : ℝ) * s) := by
      simpa using (hγ.differentiable (by simp) t).hasDerivAt
    have hl : HasDerivAt (fun ε : ℝ => t + ε * s) s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s).const_add t
    exact hg.scomp (0 : ℝ) hl
  have e2 : fderiv ℝ (affTube γ n₁ n₂) (t, 0) (0, w) = w.re • n₁ t + w.im • n₂ t := by
    refine fderiv_apply_eq_of_hasDerivAt hd ?_
    have h : ∀ ε : ℝ, affTube γ n₁ n₂ ((t, 0) + ε • ((0, w) : ℝ × ℂ)) =
        γ t + ε • (w.re • n₁ t + w.im • n₂ t) := by
      intro ε
      simp [affTube, smul_smul, add_assoc]
    simp_rw [h]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w.re • n₁ t + w.im • n₂ t)).const_add (γ t)
  rw [e1, e2, add_assoc]

/-- If the velocity of a curve and the two vectors of its frame are linearly independent at a
point, the differential of the tube is injective there. -/
theorem injective_fderiv_affTube_zero {γ n₁ n₂ : ℝ → ℝ × ℂ} (hγ : ContDiff ℝ ∞ γ)
    (h₁ : ContDiff ℝ ∞ n₁) (h₂ : ContDiff ℝ ∞ n₂) (t : ℝ)
    (hind : ∀ x y z : ℝ, x • deriv γ t + y • n₁ t + z • n₂ t = 0 → x = 0 ∧ y = 0 ∧ z = 0) :
    Injective (fderiv ℝ (affTube γ n₁ n₂) (t, 0)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨s, w⟩ h
  rw [fderiv_affTube_zero hγ h₁ h₂] at h
  obtain ⟨hs, hre, him⟩ := hind _ _ _ h
  exact Prod.ext hs (Complex.ext hre him)

end Clasper
