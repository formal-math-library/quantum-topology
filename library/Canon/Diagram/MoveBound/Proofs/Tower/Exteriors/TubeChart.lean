/-
Oriented charts about the components of a link.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.Sections
import Canon.Lemmas.LowDimensionalTopology.Tower.RayTube.Angle
import Canon.Lemmas.LowDimensionalTopology.Tower.RayTube.Twisting
import Canon.Lemmas.Knot.TubeCoordinates
import Canon.Lemmas.Knot.TubeExistence
import Mathlib.LinearAlgebra.Determinant

/-!
# Oriented charts about the components of a link

A smooth tube, with its discs turned over if necessary, gives about each component an open solid
torus whose disc coordinate sees a pair of vectors positively exactly when the pair and the
velocity of the component are positive in space.  Its twisted parallels are told apart by their
linking numbers with the component.

## Main results

* `LowDimensionalTopology.Tower.Tube.inner_cross_map`: linear maps scale triple products by the determinant.
* `LowDimensionalTopology.Tower.Tube.exists_orientedCharts`.

This file contains auxiliary lemmas only.
-/

open Set Function Topology Knot
open scoped Manifold ContDiff RealInnerProductSpace Real ComplexConjugate

noncomputable section

namespace LowDimensionalTopology.Tower.Tube

/-- The triple product is the determinant of the coordinates. -/
theorem inner_cross_eq_det (x y z : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, cross y z⟫ = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![x, y, z] := by
  simp [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply, cross,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  ring

/-- **Linear maps scale triple products by the determinant.** -/
theorem inner_cross_map (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (x y z : EuclideanSpace ℝ (Fin 3)) :
    ⟪A x, cross (A y) (A z)⟫ = LinearMap.det A * ⟪x, cross y z⟫ := by
  rw [inner_cross_eq_det, inner_cross_eq_det, ← Module.Basis.det_comp]
  congr 1
  funext j
  fin_cases j <;> rfl

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Along a component the disc coordinate sees all pairs with one constant sign. -/
theorem exists_sign_discCoordE (T : Knot.Tube L) (i : Fin n) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ θ a b, 0 < ⟪deriv (L i) θ, cross a b⟫ →
      0 < σ * planeCross (fderiv ℝ (T.discCoordE i) (L i θ) a)
        (fderiv ℝ (T.discCoordE i) (L i θ) b) := by
  let A : ℝ → ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun θ => fderiv ℝ (T i) (θ, 0)
  let D : ℝ → ℝ := fun θ =>
    ⟪A θ (1, 0), cross (A θ (0, 1)) (A θ (0, Complex.I))⟫
  have hinj : ∀ θ, Injective (A θ) := fun θ => by
    have h := T.mfderiv_injective i (θ, 0)
    rwa [Knot.Tube.mfderiv_eq_fderiv_of_euclidean] at h
  have hD0 : ∀ θ, D θ ≠ 0 := fun θ h => Knot.det3_fderiv_ne_zero (hinj θ) (by
    refine Eq.trans ?_ h
    simp [D, A, GaussLinking.det3, Knot.coords3_apply, cross,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    ring)
  have hAc : Continuous A := ((T.contDiff_apply i).continuous_fderiv (by simp)).comp
    (continuous_id.prodMk continuous_const)
  have hDc : Continuous D := by
    have h : Continuous fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ×
        EuclideanSpace ℝ (Fin 3) => ⟪p.1, cross p.2.1 p.2.2⟫ := by
      simp only [cross, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, Fin.sum_univ_three, Matrix.cons_val]
      fun_prop
    exact h.comp (f := fun θ => (A θ (1, 0), A θ (0, 1), A θ (0, Complex.I))) (by fun_prop)
  -- the two sides
  have key : ∀ θ a b, ⟪deriv (L i) θ, cross a b⟫ = D θ *
      planeCross (fderiv ℝ (T.discCoordE i) (L i θ) a) (fderiv ℝ (T.discCoordE i) (L i θ) b) := by
    intro θ a b
    have hrk : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      simp [Complex.finrank_real_complex]
    obtain ⟨p, rfl⟩ := ((A θ).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank hrk).1
      (hinj θ) a
    obtain ⟨q, rfl⟩ := ((A θ).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank hrk).1
      (hinj θ) b
    have hd : deriv (L i) θ = A θ (1, 0) := by
      have h := ((T.contDiff_apply i).differentiable (by simp) (θ, 0)).hasFDerivAt
      have h' := h.comp_hasDerivAt θ ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : ℂ)))
      rw [show L i = fun s => T i (s, 0) from funext fun s => (T.core i s).symm]
      exact h'.deriv
    rw [hd, ← T.core i θ]
    show ⟪A θ (1, 0), cross (A θ p) (A θ q)⟫ = D θ * planeCross
      (fderiv ℝ (T.discCoordE i) (T i (θ, 0)) (fderiv ℝ (T i) (θ, 0) p))
      (fderiv ℝ (T.discCoordE i) (T i (θ, 0)) (fderiv ℝ (T i) (θ, 0) q))
    rw [T.fderiv_discCoordE_apply, T.fderiv_discCoordE_apply]
    have hsplit : ∀ x : ℝ × ℂ, A θ x =
        x.1 • A θ (1, 0) + x.2.re • A θ (0, 1) + x.2.im • A θ (0, Complex.I) := fun x => by
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
      congr 1
      ext <;> simp
    rw [hsplit p, hsplit q]
    simp [D, planeCross, cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three]
    ring
  rcases (hD0 0).lt_or_gt with h | h
  · refine ⟨-1, Or.inr rfl, fun θ a b hab => ?_⟩
    have hneg : D θ < 0 := lt_of_le_of_ne (not_lt.1 fun hp => by
      obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge hDc ⟨0, h.le⟩ ⟨θ, hp.le⟩
      exact hD0 c hc) (hD0 θ)
    rw [key] at hab
    nlinarith
  · refine ⟨1, Or.inl rfl, fun θ a b hab => ?_⟩
    have hp : 0 < D θ := lt_of_le_of_ne (not_lt.1 fun hn => by
      obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge hDc ⟨θ, hn.le⟩ ⟨0, h.le⟩
      exact hD0 c hc) (hD0 θ).symm
    rw [key] at hab
    nlinarith

/-- **Oriented charts about the components of a link.** -/
theorem exists_orientedCharts (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (j : Fin n → Circle × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : Fin n → EuclideanSpace ℝ (Fin 3) → ℂ),
      (∀ i, IsOpenEmbedding (j i)) ∧ Pairwise (onFun Disjoint fun i => range (j i)) ∧
      (∀ i, ContDiffOn ℝ 1 (ψ i) (range (j i))) ∧ (∀ i p, ψ i (j i p) = p.2) ∧
      (∀ i θ, j i (Circle.exp θ, 0) = L i θ) ∧
      (∀ i θ a b, 0 < ⟪deriv (L i) θ, cross a b⟫ →
        0 < planeCross (fderiv ℝ (ψ i) (L i θ) a) (fderiv ℝ (ψ i) (L i θ) b)) ∧
      ∀ i (hK : ContDiff ℝ 1 (L i)) (hp : Periodic (L i) (2 * π)) (ρ : ℝ), 0 < ρ →
        ∀ (k k' : ℤ) (l l' : C(Circle, ↥(range (L i))ᶜ)),
          (∀ z, (l z : EuclideanSpace ℝ (Fin 3)) = j i (z, ρ • ((z ^ k : Circle) : ℂ))) →
          (∀ z, (l' z : EuclideanSpace ℝ (Fin 3)) = j i (z, ρ • ((z ^ k' : Circle) : ℂ))) →
          Knot.loopLinking hK hp l = Knot.loopLinking hK hp l' → k = k' := by
  obtain ⟨T⟩ := Knot.Tube.nonempty L
  choose σ hσ hsign using exists_sign_discCoordE T
  classical
  let C : Fin n → ℂ ≃L[ℝ] ℂ := fun i =>
    if σ i = 1 then ContinuousLinearEquiv.refl ℝ ℂ else Complex.conjCLE
  have hCC : ∀ i y, C i (C i y) = y := fun i y => by
    by_cases h : σ i = 1 <;> simp [C, h]
  have hC : ∀ i a b, planeCross (C i a) (C i b) = σ i * planeCross a b := fun i a b => by
    by_cases h : σ i = 1
    · simp [C, h]
    · rw [(hσ i).resolve_left h]
      simp only [C, if_neg h, planeCross, Complex.conjCLE_apply]
      simp
      ring
  let ζ : Fin n → Circle × ℂ ≃ₜ Circle × ℂ := fun i =>
    (Homeomorph.refl Circle).prodCongr (C i).toHomeomorph
  let j : Fin n → Circle × ℂ → EuclideanSpace ℝ (Fin 3) := fun i p =>
    T i (Complex.arg (p.1 : ℂ), C i p.2)
  have hj : ∀ i θ y, j i (Circle.exp θ, y) = T i (θ, C i y) := fun i θ y => T.apply_arg_exp i θ _
  have hrange : ∀ i, range (j i) ⊆ range (T i) := fun i => by
    rintro _ ⟨p, rfl⟩; exact mem_range_self _
  have hψd : ∀ i θ, fderiv ℝ (fun x => C i (T.discCoordE i x)) (L i θ) =
      (C i : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (T.discCoordE i) (L i θ)) := fun i θ =>
    (C i).comp_fderiv
  refine ⟨j, fun i x => C i (T.discCoordE i x), fun i => ?_, fun i l hil => disjoint_left.2 ?_,
    fun i => ?_, fun i p => ?_, fun i θ => ?_, fun i θ a b h => ?_, ?_⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (fun p q h => ?_) fun U hU => ?_
    · have h := (T.continuous_apply_int_mul_arg i 1).comp (ζ i).continuous
      simpa [Function.comp_def, ζ, j] using h
    · obtain ⟨-, h2, m, hm⟩ := T.injective h
      refine Prod.ext ?_ ((C i).injective h2)
      rw [← Circle.exp_arg p.1, ← Circle.exp_arg q.1]
      exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
    · have e : j i '' U = T i '' ((fun p : ℝ × ℂ => (Circle.exp p.1, C i p.2)) ⁻¹' U) := by
        ext x
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨(Complex.arg (p.1 : ℂ), C i p.2), by simpa [hCC] using hp, rfl⟩
        · rintro ⟨⟨θ, y⟩, hp, rfl⟩
          exact ⟨(Circle.exp θ, C i y), hp, by rw [hj, hCC]⟩
      rw [e]
      exact T.isOpenMap i _ (hU.preimage (by fun_prop))
  · rintro x ⟨p, rfl⟩ ⟨q, hq⟩
    exact hil (T.injective hq).1.symm
  · exact ((C i).contDiff.of_le le_top).comp_contDiffOn
      (((T.contDiffOn_discCoordE i).of_le (by norm_cast)).mono (hrange i))
  · show C i (T.discCoordE i (T i _)) = p.2
    rw [T.discCoordE_apply, hCC]
  · rw [hj, map_zero, T.core]
  · rw [hψd]
    show 0 < planeCross (C i _) (C i _)
    rw [hC]
    exact hsign i θ a b h
  · intro i hK hp ρ hρ k k' l l' hl hl' h
    have hz : ∀ (θ : ℝ) (m : ℤ), C i (ρ • ((Circle.exp θ ^ m : Circle) : ℂ)) =
        ρ • (Circle.exp (((if σ i = 1 then m else -m : ℤ) : ℝ) * θ) : ℂ) := fun θ m => by
      rw [map_smul, ← Circle.exp_intCast_mul]
      by_cases hs : σ i = 1
      · simp [C, hs]
      · simp only [C, if_neg hs, Complex.conjCLE_apply, ← Circle.coe_inv_eq_conj,
          ← Circle.exp_neg, Int.cast_neg, neg_mul]
    have := eq_of_loopLinking_twist_eq T i hK hp hρ
      (k := if σ i = 1 then k else -k) (k' := if σ i = 1 then k' else -k')
      (fun θ => by rw [hl, hj, hz]) (fun θ => by rw [hl', hj, hz]) h
    split_ifs at this with hs
    · exact this
    · exact neg_injective this

end LowDimensionalTopology.Tower.Tube
