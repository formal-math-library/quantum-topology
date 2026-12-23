/-
Homomorphisms to the dual abelian variety and the transpose, up to isogeny.
-/
import Canon.AlgebraicGeometry.AbelianVariety.Endomorphism
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.AmpleKernel
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.Isogeny
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.Transpose

/-!
# Homomorphisms to the dual abelian variety up to isogeny

Let `(B, P)` be the dual of an abelian variety `A` over an algebraically closed field of
characteristic zero. The homomorphisms `φ_L : A → B` of the line bundles `L` on `A` form a subgroup
of `Hom(A, B)`; for `L` ample `φ_L` is invertible up to isogeny. The transpose extends to an
anti-homomorphism from `End(A) ⊗ ℚ` to `End(B) ⊗ ℚ`.

## Main results

* `ComplementaryLemmas.NeronSeveri.polarizationHom`: the homomorphism `L ↦ φ_L`.
* `ComplementaryLemmas.NeronSeveri.isIso_polarizationHom`: `φ_L` is an isogeny for `L` ample.
* `ComplementaryLemmas.NeronSeveri.transposeAlgHom`: the transpose on `End(A) ⊗ ℚ`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry Scheme LineClass Autoduality
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.NeronSeveri

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

section HomGroup

variable {A B : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj B]
  [IsAbelianVariety B] [IsCommMonObj A] [IsCommMonObj B] {P : RigidifiedLineBundle η[A] B}
  (hP : IsDualAbelianVariety A B P) (hT : P.IsTensorLaw)

/-- The homomorphism `L ↦ φ_L` from the classes of line bundles on `A` to `Hom(A, B)`. -/
def polarizationHom : Additive A.left.LineClass →+ HomGroup A B :=
  AddMonoidHom.mk' (fun Λ => .mk (polarizationMap hP hT Λ.toMul)) fun Λ Λ' =>
    HomGroup.ext (polarizationMap_mul hP hT Λ.toMul Λ'.toMul)

/-- The transpose as a homomorphism from `End(A)` to `End(B)`. -/
def transposeHom : HomGroup A A →+ HomGroup B B :=
  AddMonoidHom.mk' (fun u => .mk (transpose hP hT hT u.hom)) fun u v =>
    have : IsMonHom (u.hom * v.hom) := inferInstanceAs (IsMonHom (u + v).hom)
    HomGroup.ext (transpose_mul hP hT hP hT u.hom v.hom)

end HomGroup

variable {A B : IsogenyCategory k ℚ} [IsAbelianVariety A.toOver] [IsAbelianVariety B.toOver]
  {P : RigidifiedLineBundle η[A.toOver] B.toOver}
  (hP : IsDualAbelianVariety A.toOver B.toOver P) (hT : P.IsTensorLaw)

omit [IsAlgClosed k] [CharZero k] in
/-- Multiplication by `n`, divided by `n`, is the identity. -/
theorem inv_tmul_mk_pow {C : IsogenyCategory k ℚ} {n : ℕ} (hn : 0 < n) (f : C.toOver ⟶ C.toOver)
    [IsMonHom f] (hf : f = 𝟙 C.toOver ^ n) : (n : ℚ)⁻¹ ⊗ₜ[ℤ] HomGroup.mk f = 𝟙 C := by
  have h : HomGroup.mk f = n • HomGroup.mk (𝟙 C.toOver) := HomGroup.ext hf
  rw [h, TensorProduct.tmul_smul, TensorProduct.smul_tmul', nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne')]
  rfl

/-- **The homomorphism of an ample line bundle is invertible up to isogeny.** -/
theorem isIso_polarizationHom {L : A.toOver.left.Modules} (hL : L.IsInvertible)
    (hL' : StatementNotions.IsAmple L) :
    IsIso (X := A) (Y := B) ((1 : ℚ) ⊗ₜ[ℤ] polarizationHom hP hT (.ofMul (.mk L hL))) := by
  obtain ⟨n, ψ, hn, hψ, h1, h2⟩ := exists_comp_eq_pow hP hT _ (finite_kernel hP hT hL hL')
  refine ⟨(n : ℚ)⁻¹ ⊗ₜ[ℤ] HomGroup.mk ψ, ?_, ?_⟩
  · refine (IsogenyCategory.compR_tmul _ _ _ _).trans ?_
    rw [_root_.mul_one]
    exact inv_tmul_mk_pow hn _ h1
  · refine (IsogenyCategory.compR_tmul _ _ _ _).trans ?_
    rw [_root_.one_mul]
    exact inv_tmul_mk_pow hn _ h2

/-- The transpose reverses composites in the isogeny category. -/
theorem baseChange_transposeHom_compR (x y : ℚ ⊗[ℤ] HomGroup A.toOver A.toOver) :
    (transposeHom hP hT).toIntLinearMap.baseChange ℚ (IsogenyCategory.compR x y) =
      IsogenyCategory.compR (A := B) (B := B) (C := B)
        ((transposeHom hP hT).toIntLinearMap.baseChange ℚ y)
        ((transposeHom hP hT).toIntLinearMap.baseChange ℚ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul r u =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | tmul s v =>
      rw [IsogenyCategory.compR_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul, IsogenyCategory.compR_tmul, mul_comm r]
      exact congrArg _ (HomGroup.ext (transpose_comp hP hT hP hT hT v.hom u.hom))

/-- The transpose `u ↦ u^∨` on `End(A) ⊗ ℚ`, an anti-homomorphism. -/
def transposeAlgHom : End A →ₐ[ℚ] (End B)ᵐᵒᵖ :=
  AlgHom.ofLinearMap ((MulOpposite.opLinearEquiv ℚ).toLinearMap ∘ₗ
    ((transposeHom hP hT).toIntLinearMap.baseChange ℚ))
    (congrArg (fun t => MulOpposite.op ((1 : ℚ) ⊗ₜ[ℤ] t)) (HomGroup.ext (transpose_id hP hT)))
    fun x y => congrArg MulOpposite.op (baseChange_transposeHom_compR hP hT x y)

end ComplementaryLemmas.NeronSeveri

end
