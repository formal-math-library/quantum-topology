/-
The norm of the cylinder and the dimension of the space of the two-sphere.
-/
import Canon.Bordism.UnitaryTQFT3
import Canon.Lemmas.Bordism.BentCylinderLoop
import Canon.Lemmas.Bordism.BentCylinderReverse
import Canon.Lemmas.Bordism.UnitaryTQFT3.RegionNorm
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Surface.TorusOrientation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The dimension of the space of a surface from the product with the circle

In a unitary theory the vector of the cylinder over a surface `Σ` is the identity of `H Σ`, so
its squared norm is the dimension of `H Σ`.  Two such cylinders glue to `Σ × S¹`.

## Main results

* `BordismB.UnitaryTQFT3.norm_sq_vec_cylinder`: the squared norm of the cylinder.
* `BordismB.UnitaryTQFT3.norm_closedValue_eq_finrank_of_loop`: the number of a loop of slices.
* `BordismB.UnitaryTQFT3.finrank_sphere_eq_one`: the space of the sphere is a line when the number
  of `S² × S¹` is one.
-/

open scoped Manifold ContDiff TensorProduct
open Set Function Manifold

noncomputable section

namespace BordismB

open ClosedOrientedManifold

namespace UnitaryTQFT3

variable (Z : UnitaryTQFT3)

/-- Conjugation is anti-unitary for the inner products. -/
theorem inner_conj_conj (L : ClosedOrientedManifold 2) (x y : Z.H L) :
    inner ℂ (Z.conj L x) (Z.conj L y) = inner ℂ y x := by
  have h₁ : Z.conj L x - Complex.I • Z.conj L y = Z.conj L (x + Complex.I • y) := by
    rw [map_add, LinearIsometryEquiv.map_smulₛₗ, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have h₂ : Z.conj L x + Complex.I • Z.conj L y = Z.conj L (x - Complex.I • y) := by
    rw [map_sub, LinearIsometryEquiv.map_smulₛₗ, Complex.conj_I, neg_smul, sub_neg_eq_add]
  rw [← inner_conj_symm y x, inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
  simp only [RCLike.I_to_complex, h₁, h₂, ← map_add, ← map_sub, LinearIsometryEquiv.norm_map]
  simp only [map_div₀, map_add, map_sub, map_mul, map_pow, Complex.conj_I, RCLike.conj_ofReal,
    map_ofNat]
  ring

/-- The squared norm of the vector of the cylinder over a surface is the dimension of its
space. -/
theorem norm_sq_vec_cylinder (L : ClosedOrientedManifold 2) :
    ‖Z.vec (Hom.mk (cylinder L).bendIn)‖ ^ 2 = Module.finrank ℂ (Z.H L) := by
  obtain ⟨c, hc, hcyl⟩ := Z.vec_cylinder L
  set n := Module.finrank ℂ (Z.H L)
  set v := Z.vec (Hom.mk (cylinder L).bendIn)
  set e : OrthonormalBasis (Fin n) ℂ (Z.H L) := stdOrthonormalBasis ℂ (Z.H L)
  set f : Fin n × Fin n → Z.H (L.sum L.reverse) :=
    fun p => Z.tensor L L.reverse (e p.1 ⊗ₜ[ℂ] Z.conj L (e p.2))
  have hf : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro p q
    rw [Z.inner_tensor, Z.inner_conj_conj, orthonormal_iff_ite.1 e.orthonormal,
      orthonormal_iff_ite.1 e.orthonormal]
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
      simp [h1, h2, Prod.ext_iff, Ne.symm]
  have hcard : Fintype.card (Fin n × Fin n) = Module.finrank ℂ (Z.H (L.sum L.reverse)) := by
    refine Eq.trans ?_ (Z.closedGluing.finrank_H_sum L L.reverse).symm
    rw [Z.closedGluing.finrank_H_reverse]
    exact (by simp : Fintype.card (Fin n × Fin n) = n * n)
  set B := OrthonormalBasis.mk hf
    (hf.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge with hB
  have hBf : ∀ p, B p = f p := fun p => by rw [hB, OrthonormalBasis.coe_mk]
  have hval : ∀ p : Fin n × Fin n, inner ℂ (B p) v = c * if p.1 = p.2 then 1 else 0 := by
    intro p
    rw [hBf]
    have := congrFun hcyl (e p.1, e p.2)
    simp only [Pi.smul_apply, smul_eq_mul, orthonormal_iff_ite.1 e.orthonormal] at this
    exact this
  rw [← B.sum_sq_norm_inner_right v]
  simp only [hval, norm_mul, hc, one_mul]
  rw [Fintype.sum_prod_type]
  simp [apply_ite, ite_pow]

/-- The number of a closed 3-manifold which is a loop of slices over a surface has as absolute
value the dimension of the space of the surface. -/
theorem norm_closedValue_eq_finrank_of_loop (L : ClosedOrientedManifold 2)
    {M : ClosedOrientedManifold 3} {E : ℝ × L.carrier → M.carrier}
    (hloc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ E)
    (hor : (lineOrientation.prod L.orientation).Preserves M.orientation E)
    (hiff : ∀ (s s' : ℝ) (x x' : L.carrier),
      E (s, x) = E (s', x') ↔ x = x' ∧ ∃ k : ℤ, s - s' = 2 * k)
    (hsurj : Surjective E) :
    ‖Z.closedValue M‖ = Module.finrank ℂ (Z.H L) := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  have hg := isGluing_bentCylinder_loop (M := L) (X := M.toBordism)
    (E := fun p => Manifold.OverHalfSpace.diffeomorph 3 M.carrier ∞ (E p))
    (fun p => ClosedOrientedManifold.isLocalDiffeomorphAt_into_toBordism (hloc p))
    (fun p => ClosedOrientedManifold.preservesAt_into_toBordism (hor p)
      ((hloc p).mdifferentiableAt (by simp)))
    (fun s s' x x' => (EquivLike.injective _).eq_iff.trans (hiff s s' x x'))
    ((EquivLike.surjective _).comp hsurj) hβ
  have h := EqUpToPhase.norm_eq
    (Z.vec_glue (Hom.mk (cylinder L).bendIn) (Hom.mk (cylinder L).bendIn))
  rw [Hom.reverse_mk_bendIn_cylinder, Hom.mk_comp_mk_eq_of_isGluing hg,
    inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at h
  exact h.trans (Z.norm_sq_vec_cylinder L)

/-- If the number of `S² × S¹` is one, the space of the sphere is one-dimensional. -/
theorem finrank_sphere_eq_one
    (hS2S1 : ∃ (P : ClosedOrientedManifold 3)
      (ψ : P.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle),
      P.orientation.Preserves
        ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) ψ ∧
      Z.closedValue P = 1) :
    Module.finrank ℂ (Z.H
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
        orientation := Manifold.sphereOrientation 2 }) = 1 := by
  obtain ⟨P, ψ, hψ, hP⟩ := hS2S1
  let L : ClosedOrientedManifold 2 :=
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
      orientation := Manifold.sphereOrientation 2 }
  let u : ℝ × L.carrier → L.carrier × Circle := fun p => (p.2, Circle.exp (Real.pi * p.1))
  have hu : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod (𝓡 1)) ∞ u := fun p =>
    ((Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ L.carrier ∞).isLocalDiffeomorph p).comp _ _
      (((Diffeomorph.refl (𝓡 2) L.carrier ∞).isLocalDiffeomorph p.2).prodMap
        (isLocalDiffeomorph_circleExp_mul Real.pi_ne_zero p.1))
  have huo : (lineOrientation.prod L.orientation).Preserves
      (L.orientation.prod Surface.circleOrientation) u := by
    intro p
    have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => Circle.exp (Real.pi * s)) p.1 :=
      ((isLocalDiffeomorph_circleExp_mul (n := ∞) Real.pi_ne_zero) p.1).mdifferentiableAt (by simp)
    have hpi : lineOrientation.PreservesAt Surface.circleOrientation
        (fun s : ℝ => Circle.exp (Real.pi * s)) p.1 :=
      (Surface.preserves_circleExp _).comp
        (preservesAt_lineOrientation_of_deriv_pos (by simp [Real.pi_pos]))
        (contMDiff_circleExp.mdifferentiableAt (n := 1) one_ne_zero)
        (((differentiable_id.const_mul Real.pi) p.1).mdifferentiableAt)
    exact (Orientation.PreservesAt.prodMap (Orientation.preservesAt_id _ _) hpi
      mdifferentiableAt_id hexp).comp (g := Prod.map id _) (f := Prod.swap)
      (Orientation.preserves_prod_swap_of_even _ _ (by simp) p)
      (mdifferentiableAt_id.prodMap hexp) (mdifferentiableAt_snd.prodMk mdifferentiableAt_fst)
  have h := norm_closedValue_eq_finrank_of_loop Z L (M := P) (E := fun p => ψ.symm (u p))
    (fun p => (hu p).comp _ _ (ψ.symm.isLocalDiffeomorph _))
    (fun p => (hψ.diffeomorph_symm _).comp (huo p) (ψ.symm.mdifferentiable (by simp) _)
      ((hu p).mdifferentiableAt (by simp))) ?_ ?_
  · rw [hP, norm_one] at h
    exact_mod_cast h.symm
  · intro s s' x x'
    rw [EmbeddingLike.apply_eq_iff_eq]
    refine Prod.mk_inj.trans ?_
    rw [Circle.exp_eq_exp]
    refine and_congr Iff.rfl (exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩)
    · refine mul_left_cancel₀ Real.pi_ne_zero ?_
      linear_combination h
    · linear_combination Real.pi * h
  · intro y
    obtain ⟨⟨x, w⟩, rfl⟩ := ψ.symm.surjective y
    refine ⟨((w : ℂ).arg / Real.pi, x), ?_⟩
    show ψ.symm (x, Circle.exp (Real.pi * ((w : ℂ).arg / Real.pi))) = _
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]
    rfl

end UnitaryTQFT3

end BordismB
