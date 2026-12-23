/-
Crossed homomorphisms into the dual of the adjoint representation.
-/
import Canon.Torsion.Adjoint
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The trace form on traceless matrices

The trace form is invariant under the adjoint action and non-degenerate, so it turns crossed
homomorphisms into functionals on `sl(2, ℂ)` into crossed homomorphisms into `sl(2, ℂ)`.

## Main results

* `SpineCalculus.exists_dual_principal`: if crossed homomorphisms into `sl(2, ℂ)` that are
  orthogonal at some elements to their fixed vectors are principal, then so are crossed
  homomorphisms into functionals that vanish there.
-/

noncomputable section

open Matrix

namespace SpineCalculus

/-- The trace form `tr (X Y)` in the coordinates `(a, b, c)` of `!![b, a; c, -b]`. -/
def traceForm : (Fin 3 → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ (fun v w => v 0 * w 2 + 2 * v 1 * w 1 + v 2 * w 0)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The trace form in coordinates. -/
theorem traceForm_apply (v w : Fin 3 → ℂ) :
    traceForm v w = v 0 * w 2 + 2 * v 1 * w 1 + v 2 * w 0 :=
  rfl

/-- The trace form is invariant under the adjoint action. -/
theorem traceForm_adjoint (q : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (v w : Fin 3 → ℂ) :
    traceForm ((Hyperbolic.adjointPSL q : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ v)
        ((Hyperbolic.adjointPSL q : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ w) = traceForm v w := by
  induction q using QuotientGroup.induction_on with | _ g =>
  have hg : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rwa [det_fin_two] at this
  show traceForm (Hyperbolic.adjointMatrixHom g *ᵥ v) (Hyperbolic.adjointMatrixHom g *ᵥ w) = _
  simp [traceForm_apply, Hyperbolic.adjointMatrixHom, dotProduct, Fin.sum_univ_three]
  linear_combination (v 0 * w 2 + 2 * v 1 * w 1 + v 2 * w 0) *
    (g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) * hg

/-- Every functional is the pairing with a vector. -/
theorem traceForm_surjective : Function.Surjective traceForm := fun f => by
  refine ⟨![f (Pi.single 2 1), f (Pi.single 1 1) / 2, f (Pi.single 0 1)],
    LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_⟩
  fin_cases i <;> simp [traceForm_apply]
  ring

/-- The trace form is non-degenerate. -/
theorem traceForm_injective : Function.Injective traceForm :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).2
    traceForm_surjective

variable {G : Type*} [Group G] (ρ : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)

/-- The adjoint action of a group through `ρ` on a vector. -/
theorem adjointPSL_mul_mulVec (g h : G) (v : Fin 3 → ℂ) :
    (Hyperbolic.adjointPSL (ρ (g * h)) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ v =
      (Hyperbolic.adjointPSL (ρ g) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
        ((Hyperbolic.adjointPSL (ρ h) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ v) := by
  simp [mulVec_mulVec]

/-- **From vectors to functionals**: if crossed homomorphisms into `sl(2, ℂ)` that are orthogonal
to `P i` at `a i` are principal, crossed homomorphisms into functionals that vanish on `P i` at
`a i` are principal. -/
theorem exists_dual_principal {ι : Type*} (a : ι → G) (P : ι → Fin 3 → ℂ)
    (hP : ∀ i, (Hyperbolic.adjointPSL (ρ (a i)) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ P i = P i)
    (hR : ∀ c : G → Fin 3 → ℂ,
      (∀ g h, c (g * h) =
        c g + (Hyperbolic.adjointPSL (ρ g) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ c h) →
      (∀ i, traceForm (c (a i)) (P i) = 0) →
      ∃ v, ∀ g, c g = (Hyperbolic.adjointPSL (ρ g) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ v - v)
    (C : G → Module.Dual ℂ (Fin 3 → ℂ))
    (hC : ∀ g h u, C (h * g) u =
      C g u + C h ((Hyperbolic.adjointPSL (ρ g) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ u))
    (hCa : ∀ i, C (a i) (P i) = 0) :
    ∃ w : Module.Dual ℂ (Fin 3 → ℂ), ∀ g u,
      C g u = w ((Hyperbolic.adjointPSL (ρ g) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ u) - w u := by
  choose vec hvec using traceForm_surjective
  have hinv (g : G) (v u : Fin 3 → ℂ) :
      traceForm ((Hyperbolic.adjointPSL (ρ g) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ v) u =
        traceForm v ((Hyperbolic.adjointPSL (ρ g⁻¹) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ u) := by
    conv_lhs => rw [← traceForm_adjoint (ρ g⁻¹)]
    rw [← adjointPSL_mul_mulVec, inv_mul_cancel]
    simp
  obtain ⟨v, hv⟩ := hR (fun g => vec (C g⁻¹))
    (fun g h => traceForm_injective <| LinearMap.ext fun u => by
      rw [map_add, LinearMap.add_apply, hinv, hvec, hvec, hvec, _root_.mul_inv_rev, hC])
    fun i => by
      have h0 : C (a i * (a i)⁻¹) (P i) = 0 := by
        have h := hC 1 1 (P i)
        simpa [mul_inv_cancel] using h
      rw [hC] at h0
      have hP' : (Hyperbolic.adjointPSL (ρ (a i)⁻¹) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ P i = P i := by
        conv_lhs => rw [← hP i]
        rw [← adjointPSL_mul_mulVec, inv_mul_cancel]
        simp
      rw [hP', hCa, add_zero] at h0
      rw [hvec, h0]
  refine ⟨traceForm v, fun g u => ?_⟩
  have h := hv g⁻¹
  simp only [inv_inv] at h
  rw [← hvec (C g), h, map_sub, LinearMap.sub_apply, hinv, inv_inv]

end SpineCalculus

end
