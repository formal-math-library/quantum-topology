import Canon.AlgebraicGeometry.Group.Algebraic.AdjointPoints.Representation
import Canon.AlgebraicGeometry.Group.Algebraic.AdjointPoints.RationalForm
import Canon.Models.LieAlgebraGL2

/-!
# Checks on the adjoint representation of an algebraic group

`GL₂` is the example with a non-trivial `Ad`; central points and commutative groups act
trivially; for a group defined over a subfield the rational points keep the rational structure
of the Lie algebra.
-/

noncomputable section

namespace AlgebraicGroup.AdjointRepExample

open CategoryTheory MonoidalCategory TensorProduct LieAlgebraGL2
open scoped DiagonalTorusGL
open AlgebraicGeometry.AffineGroupScheme AlgebraicGeometry.AffineGroupScheme.LieBracket

section General

variable {K : Type} [Field K] {G : CommAlgCat.{0} K ⥤ GrpCat.{0}}
  [(G ⋙ forget GrpCat).IsCorepresentable] (hG : IsAlgebraicGroup G)

/-- On `K`-points, `Ad g` is the differential of the inner automorphism `g₀ ↦ g g₀ g⁻¹`. -/
theorem app_eq_differential_innerAut (g : G.obj (.of K K)) (x : lieAlgebra G) :
    Units.val (α := Module.End K (K ⊗[K] LieVec G))
        (((adjointRep hG).app (CommAlgCat.of K K)).hom g) ((1 : K) ⊗ₜ[K] toVec x) =
      (1 : K) ⊗ₜ[K] toVec (differential (innerAut G g) x) :=
  adjointRep_app_one_tmul hG g x

/-- `Ad (g₁ g₂) = Ad g₁ ∘ Ad g₂` and `Ad g⁻¹` undoes `Ad g`, on `R`-points. -/
theorem app_mul_inv (R : CommAlgCat.{0} K) (g₁ g₂ : G.obj R) :
    ((adjointRep hG).app R).hom (g₁ * g₂) =
        ((adjointRep hG).app R).hom g₁ * ((adjointRep hG).app R).hom g₂ ∧
      ((adjointRep hG).app R).hom g₁⁻¹ * ((adjointRep hG).app R).hom g₁ = 1 := by
  refine ⟨map_mul _ _ _, ?_⟩
  rw [← map_mul, inv_mul_cancel, map_one]

/-- On `K`-points `Ad g` carries the bracket of two tangent vectors to the bracket of their
images: it is an automorphism of the Lie algebra. -/
theorem app_bracket (g : G.obj (.of K K)) (x y : lieAlgebra G) :
    Units.val (α := Module.End K (K ⊗[K] LieVec G))
        (((adjointRep hG).app (CommAlgCat.of K K)).hom g)
        ((1 : K) ⊗ₜ[K] toVec (bracket G x y)) =
      (1 : K) ⊗ₜ[K] toVec (bracket G (differential (innerAut G g) x)
        (differential (innerAut G g) y)) := by
  rw [app_eq_differential_innerAut]
  exact congrArg (fun v => (1 : K) ⊗ₜ[K] toVec v)
    (adjoint_bracket G (isCommutatorBracket_bracket G) g x y)

/-- A point that commutes with every point over every algebra acts trivially. -/
theorem app_eq_one_of_central (R : CommAlgCat.{0} K) (g : G.obj R)
    (hg : ∀ (S : CommAlgCat.{0} K) (φ : R ⟶ S) (y : G.obj S),
      (G.map φ).hom g * y = y * (G.map φ).hom g) :
    ((adjointRep hG).app R).hom g = 1 := by
  refine Units.ext (LinearMap.ext fun y => ?_)
  obtain ⟨v, rfl⟩ := (lieVecAtEquiv R hG).surjective y
  refine (adjointRep_app_apply hG R g v).trans (congrArg (lieVecAtEquiv R hG) ?_)
  change Additive.ofMul (adjointAt G R g (Additive.toMul v)) = v
  refine congrArg Additive.ofMul (Subtype.ext ?_)
  rw [adjointAt_val, hg, mul_inv_cancel_right]
  rfl

/-- `Ad` is trivial for a commutative group. -/
theorem app_eq_one_of_comm (hc : ∀ (S : CommAlgCat.{0} K) (a b : G.obj S), a * b = b * a)
    (R : CommAlgCat.{0} K) (g : G.obj R) : ((adjointRep hG).app R).hom g = 1 :=
  app_eq_one_of_central hG R g fun S _ _ => hc S _ _

/-- `Ad` is defined over `k`: for a `k`-structure `S` on `G`, whose Lie algebra `g(k)` gives
`K ⊗[k] g(k) ≅ g`, a `k`-rational point `g₀` carries `1 ⊗ x₀` to `1 ⊗ Ad₀(g₀) x₀`, with `Ad₀`
the adjoint map of the `k`-form. -/
theorem app_rationalPoint {k : Type} [Field k] [Algebra k K] (S : RationalGroupStructure k G)
    (g₀ : S.form.obj (.of k k)) (x₀ : lieAlgebra S.form) :
    Units.val (α := Module.End K (K ⊗[K] LieVec G))
        (((adjointRep hG).app (CommAlgCat.of K K)).hom
          ((S.form.map (CommAlgCat.ofHom (Algebra.ofId k
            (CommAlgCat.carrier ((CommAlgCat.restrictScalarsToBase k).obj (CommAlgCat.of K K)))))
              ≫ S.hom.app (.of K K)).hom g₀))
        ((1 : K) ⊗ₜ[K] lieBaseChangeEquiv S hG ((1 : K) ⊗ₜ[k] toVec x₀)) =
      (1 : K) ⊗ₜ[K] lieBaseChangeEquiv S hG
        ((1 : K) ⊗ₜ[k] toVec (AlgebraicGeometry.AffineGroupScheme.adjoint S.form g₀ x₀)) :=
  (adjointRep_app_one_tmul hG _ _).trans
    (congrArg (fun v => (1 : K) ⊗ₜ[K] toVec v)
      (adjoint_lieBaseChangeEquiv_one_tmul S hG g₀ x₀))

end General

/-- `GL₂` is an algebraic group: its ring of functions is a quotient of a polynomial ring. -/
theorem isAlgebraicGroup_GL2 (K : Type) [Field K] : IsAlgebraicGroup (GL2 K) := by
  have : Algebra.FiniteType K (DiagonalTorusGL.glRing K 2) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K _) (Ideal.Quotient.mkₐ_surjective K _)
  have e := (DiagonalTorusGL.glCorep K 2).isoCoreprX
  refine Algebra.FiniteType.of_surjective e.hom.hom fun y => ⟨e.inv.hom y, ?_⟩
  change (e.inv ≫ e.hom).hom y = y
  rw [e.inv_hom_id]
  rfl

/-- In `GL₂`, `Ad u` at `u = 1 + E₀₁` sends the tangent vector `Z` to `u Z u⁻¹`. -/
theorem app_GL2_value (K : Type) [Field K] (Z : Module.End K (Fin 2 → K)) :
    Units.val (α := Module.End K (K ⊗[K] LieVec (GL2 K)))
        (((adjointRep (isAlgebraicGroup_GL2 K)).app (CommAlgCat.of K K)).hom (unipotent K))
        ((1 : K) ⊗ₜ[K] toVec (glMk Z)) =
      (1 : K) ⊗ₜ[K] toVec (glMk ((1 + e01 K) * Z * (1 - e01 K))) := by
  rw [app_eq_differential_innerAut]
  refine congrArg (fun v => (1 : K) ⊗ₜ[K] toVec v)
    (Subtype.ext (mul_inv_eq_iff_eq_mul.mpr (Units.ext ?_)))
  change Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] (Fin 2 → K)))
        (((GL2 K).map (CommAlgCat.ofHom (Algebra.ofId K (DualNumber K)))).hom (unipotent K)) *
      (1 + (DualNumber.eps : DualNumber K) • Z.baseChange (DualNumber K)) =
    (1 + (DualNumber.eps : DualNumber K) •
        ((1 + e01 K) * Z * (1 - e01 K)).baseChange (DualNumber K)) *
      Units.val (α := Module.End (DualNumber K) (DualNumber K ⊗[K] (Fin 2 → K)))
        (((GL2 K).map (CommAlgCat.ofHom (Algebra.ofId K (DualNumber K)))).hom (unipotent K))
  have h : (1 + e01 K) * Z * (1 - e01 K) * e01 K + (1 + e01 K) * Z * (1 - e01 K) =
      Z + e01 K * Z := by
    simp only [add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, e01_mul_self,
      mul_zero]
    abel
  generalize (1 + e01 K) * Z * (1 - e01 K) = W at h ⊢
  have h' := congrArg (fun X : Module.End K (Fin 2 → K) =>
    (DualNumber.eps : DualNumber K) • X.baseChange (DualNumber K)) h
  simp only [LinearMap.baseChange_add, smul_add] at h'
  rw [unipotent_dualNumber_val]
  simp only [add_mul, mul_add, mul_one, one_mul, smul_mul_smul_baseChange]
  refine LinearMap.ext fun x => ?_
  have hx := LinearMap.congr_fun h' x
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_add] at hx ⊢
  linear_combination (norm := abel) -hx

/-- `Ad u` is not the identity of the Lie algebra of `GL₂`. -/
theorem app_GL2_ne_one :
    ((adjointRep (isAlgebraicGroup_GL2 ℚ)).app (CommAlgCat.of ℚ ℚ)).hom (unipotent ℚ) ≠ 1 := by
  intro h
  have h1 := app_eq_differential_innerAut (isAlgebraicGroup_GL2 ℚ) (unipotent ℚ) (glMk (e10 ℚ))
  rw [h] at h1
  have h2 := congrArg (TensorProduct.lid ℚ (LieVec (GL2 ℚ))) h1
  change TensorProduct.lid ℚ (LieVec (GL2 ℚ)) ((1 : ℚ) ⊗ₜ[ℚ] toVec (glMk (e10 ℚ))) = _ at h2
  simp only [TensorProduct.lid_tmul, one_smul] at h2
  exact adjoint_unipotent_glMk_e10 ℚ (congrArg ofVec h2).symm

end AlgebraicGroup.AdjointRepExample
