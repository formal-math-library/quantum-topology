/-
Shears of space over shears of the plane.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.Cobordism.GeneralPosition
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Shears of space over shears of the plane

The map `(x, y, z) ↦ (x, y + φ x, z + ψ (x, y + φ x))` is a diffeomorphism of space over a shear
of the plane.  Undoing it keeps a link in general position with respect to the vertical
projection.

## Main definitions

* `FarFloer.HaydenSundberg.planarShear`.

## Main results

* `FarFloer.HaydenSundberg.exists_isProjectionOf_shear_symm`.
-/

open scoped Manifold ContDiff
open Set Diagram

noncomputable section

namespace FarFloer.HaydenSundberg

variable {φ : ℝ → ℝ} {ψ : ℝ × ℝ → ℝ}

/-- The shear of space over the shear `(x, y) ↦ (x, y + φ x)` of the plane that raises the point
over `q` by `ψ q`. -/
def planarShear (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3) where
  toFun x := !₂[x 0, x 1 + φ (x 0), x 2 + ψ (x 0, x 1 + φ (x 0))]
  invFun x := !₂[x 0, x 1 - φ (x 0), x 2 - ψ (x 0, x 1)]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  contMDiff_toFun := contMDiff_iff_contDiff.2 <| contDiff_piLp' 2 fun i => by
    have h : ∀ j : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x j :=
      fun j => contDiff_euclidean.1 contDiff_id j
    fin_cases i
    · exact h 0
    · exact (h 1).add (hφ.comp (h 0))
    · exact (h 2).add (hψ.comp ((h 0).prodMk ((h 1).add (hφ.comp (h 0)))))
  contMDiff_invFun := contMDiff_iff_contDiff.2 <| contDiff_piLp' 2 fun i => by
    have h : ∀ j : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x j :=
      fun j => contDiff_euclidean.1 contDiff_id j
    fin_cases i
    · exact h 0
    · exact (h 1).sub (hφ.comp (h 0))
    · exact (h 2).sub (hψ.comp ((h 0).prodMk (h 1)))

theorem planarShear_symm_apply (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (planarShear hφ hψ).symm x = !₂[x 0, x 1 - φ (x 0), x 2 - ψ (x 0, x 1)] :=
  rfl

/-- The velocity of a curve undone by a shear. -/
theorem deriv_planarShear_symm_comp (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    deriv (fun s => (planarShear hφ hψ).symm (γ s)) t =
      !₂[deriv γ t 0, deriv γ t 1 - deriv φ (γ t 0) * deriv γ t 0,
        deriv γ t 2 - fderiv ℝ ψ (γ t 0, γ t 1) (deriv γ t 0, deriv γ t 1)] := by
  have h : ∀ j : Fin 3, HasDerivAt (fun s => γ s j) (deriv γ t j) t := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have h1 : HasDerivAt (fun s => γ s 1 - φ (γ s 0))
      (deriv γ t 1 - deriv φ (γ t 0) * deriv γ t 0) t :=
    (h 1).sub (((hφ.differentiable (by simp)) _).hasDerivAt.comp t (h 0))
  have h2 : HasDerivAt (fun s => γ s 2 - ψ (γ s 0, γ s 1))
      (deriv γ t 2 - fderiv ℝ ψ (γ t 0, γ t 1) (deriv γ t 0, deriv γ t 1)) t :=
    (h 2).sub (((hψ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
      ((h 0).prodMk (h 1)))
  have hd : DifferentiableAt ℝ (fun s => (planarShear hφ hψ).symm (γ s)) t :=
    ((planarShear hφ hψ).symm.contMDiff.contDiff.differentiable (by simp) _).comp t hγ
  ext i
  have hi := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt)
  fin_cases i
  exacts [hi.unique (h 0), hi.unique h1, hi.unique h2]

/-- **Undoing a shear keeps general position.** -/
theorem exists_isProjectionOf_shear_symm (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) {n : ℕ}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : ∀ i t, L' i t = (planarShear hφ hψ).symm (L i t))
    (h : ∃ D : PlaneDiagram n, D.IsProjectionOf L) :
    ∃ D : PlaneDiagram n, D.IsProjectionOf L' := by
  rw [exists_isProjectionOf_iff L (fun i t => vertProj (L i t)) fun _ _ => rfl] at h
  rw [exists_isProjectionOf_iff L' (fun i t => vertProj (L' i t)) fun _ _ => rfl]
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hd : ∀ i t, DifferentiableAt ℝ (L i) t := fun i t =>
    ((L.contDiff i).differentiable (by simp)) t
  have hd' : ∀ i t, DifferentiableAt ℝ (L' i) t := fun i t =>
    ((L'.contDiff i).differentiable (by simp)) t
  have he : ∀ i j s t, vertProj (L' i s) = vertProj (L' j t) →
      vertProj (L i s) = vertProj (L j t) := fun i j s t e => by
    rw [hL, hL] at e
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e
    simp [planarShear_symm_apply, vertProj] at e0 e1
    ext l
    fin_cases l
    · simpa [vertProj] using e0
    · simp [vertProj]
      rw [e0] at e1
      linarith
  have hv : ∀ i t, deriv (fun s => vertProj (L' i s)) t 0 =
        deriv (fun s => vertProj (L i s)) t 0 ∧
      deriv (fun s => vertProj (L' i s)) t 1 = deriv (fun s => vertProj (L i s)) t 1 -
        deriv φ (vertProj (L i t) 0) * deriv (fun s => vertProj (L i s)) t 0 := fun i t => by
    rw [deriv_vertProj_comp (hd i t), deriv_vertProj_comp (hd' i t),
      show (L' i : ℝ → EuclideanSpace ℝ (Fin 3)) = fun s => (planarShear hφ hψ).symm (L i s) from
        funext (hL i), deriv_planarShear_symm_comp hφ hψ (hd i t)]
    simp [vertProj]
  refine ⟨fun i t e => h₁ i t ?_, fun i j s t e hne => ?_, fun i j k s t u e e' =>
    h₃ i j k s t u (he _ _ _ _ e) (he _ _ _ _ e')⟩
  · obtain ⟨a, b⟩ := hv i t
    rw [e] at a b
    simp at a b
    rw [← a, mul_zero, sub_zero] at b
    ext l
    fin_cases l
    · simpa using a.symm
    · simpa using b.symm
  · have := h₂ i j s t (he _ _ _ _ e) hne
    obtain ⟨a, b⟩ := hv i s
    obtain ⟨a', b'⟩ := hv j t
    rw [← he _ _ _ _ e] at b'
    simp only [planeDet] at this ⊢
    rw [a, b, a', b']
    convert this using 1
    ring

end FarFloer.HaydenSundberg

end
