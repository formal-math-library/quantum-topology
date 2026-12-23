import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Closure
import Canon.GradedModule.RightTensor
import Canon.GradedModule.GradedBimodule

/-!
# The tensor product over an arc ring

The tensor product over the arc ring is the tensor product over the ring of labellings.  It is
graded by the sums of the degrees.
-/

open CategoryTheory MulOpposite RightGradedModuleCat
open Published.Links.ArcAlgebra (arcEquiv arcEquiv_mul arcEquiv_one arcEquiv_mem_grading_iff)
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

open Khovanov

variable {k m n : ℕ}

section Balanced

variable {M N X : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup X]
  (ρ : M →ₗ[ℤ] ArcRing m →ₗ[ℤ] M) (l : ArcRing m →ₗ[ℤ] N →ₗ[ℤ] N)

/-- The elementary tensors, as a bilinear map. -/
def balancedMk : M →ₗ[ℤ] N →ₗ[ℤ] BalancedTensor ρ l :=
  (TensorProduct.mk ℤ M N).compr₂ (balancedRel ρ l).mkQ

/-- An element of the ring moves across an elementary tensor. -/
theorem balancedMk_act (v : M) (x : ArcRing m) (w : N) :
    balancedMk ρ l (ρ v x) w = balancedMk ρ l v (l x w) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨v, x, w, rfl⟩)

variable {ρ l}

/-- The map out of the tensor product with given values on elementary tensors. -/
def balancedLift (f : M →ₗ[ℤ] N →ₗ[ℤ] X) (hf : ∀ v x w, f (ρ v x) w = f v (l x w)) :
    BalancedTensor ρ l →ₗ[ℤ] X :=
  (balancedRel ρ l).liftQ (TensorProduct.lift f) (Submodule.span_le.2 (by
    rintro _ ⟨v, x, w, rfl⟩
    show TensorProduct.lift f (ρ v x ⊗ₜ[ℤ] w - v ⊗ₜ[ℤ] l x w) = 0
    rw [map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul, hf, sub_self]))

/-- Its values on elementary tensors. -/
@[simp]
theorem balancedLift_mk (f : M →ₗ[ℤ] N →ₗ[ℤ] X) (hf : ∀ v x w, f (ρ v x) w = f v (l x w)) (v : M)
    (w : N) : balancedLift f hf (balancedMk ρ l v w) = f v w :=
  rfl

/-- Linear maps that agree on elementary tensors are equal. -/
theorem balancedTensor_ext {f g : BalancedTensor ρ l →ₗ[ℤ] X}
    (h : ∀ v w, f (balancedMk ρ l v w) = g (balancedMk ρ l v w)) : f = g :=
  Submodule.linearMap_qext _ (TensorProduct.ext' h)

/-- Values of linear maps that agree on elementary tensors. -/
theorem balancedTensor_congr {f g : BalancedTensor ρ l →ₗ[ℤ] X}
    (h : ∀ v w, f (balancedMk ρ l v w) = g (balancedMk ρ l v w)) (x : BalancedTensor ρ l) :
    f x = g x :=
  DFunLike.congr_fun (balancedTensor_ext h) x

variable {M' N' : Type} [AddCommGroup M'] [AddCommGroup N']
  [Module (KhovanovArc.ArcAlgebra m)ᵐᵒᵖ M'] [Module (KhovanovArc.ArcAlgebra m) N']

variable (ρ l) in
/-- The tensor product over the arc ring is that over the ring of labellings. -/
def balancedEquiv (eM : M ≃ₗ[ℤ] M') (eN : N ≃ₗ[ℤ] N')
    (hM : ∀ v x, eM (ρ v (arcEquiv m x)) = op x • eM v)
    (hN : ∀ x w, eN (l (arcEquiv m x) w) = x • eN w) :
    BalancedTensor ρ l ≃ₗ[ℤ] BalancedTensorProduct (KhovanovArc.ArcAlgebra m) M' N' :=
  Submodule.Quotient.equiv _ _ (TensorProduct.congr eM eN) (by
    refine (Submodule.map_span _ _).trans (congrArg _ (Set.ext fun t => ⟨?_, ?_⟩))
    · rintro ⟨_, ⟨v, x, w, rfl⟩, rfl⟩
      obtain ⟨x, rfl⟩ := (arcEquiv m).surjective x
      refine ⟨(eM v, x, eN w), ?_⟩
      show _ = TensorProduct.congr eM eN (ρ v (arcEquiv m x) ⊗ₜ[ℤ] w - v ⊗ₜ[ℤ] l (arcEquiv m x) w)
      rw [map_sub, TensorProduct.congr_tmul, TensorProduct.congr_tmul, hM, hN]
    · rintro ⟨⟨v, x, w⟩, rfl⟩
      refine ⟨_, ⟨eM.symm v, arcEquiv m x, eN.symm w, rfl⟩, ?_⟩
      show TensorProduct.congr eM eN (ρ (eM.symm v) (arcEquiv m x) ⊗ₜ[ℤ] eN.symm w -
        eM.symm v ⊗ₜ[ℤ] l (arcEquiv m x) (eN.symm w)) = _
      rw [map_sub, TensorProduct.congr_tmul, TensorProduct.congr_tmul, hM, hN,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])

/-- It respects elementary tensors. -/
theorem balancedEquiv_mk (eM : M ≃ₗ[ℤ] M') (eN : N ≃ₗ[ℤ] N')
    (hM : ∀ v x, eM (ρ v (arcEquiv m x)) = op x • eM v)
    (hN : ∀ x w, eN (l (arcEquiv m x) w) = x • eN w) (v : M) (w : N) :
    balancedEquiv ρ l eM eN hM hN (balancedMk ρ l v w) = GradedBimodule.tmulHom (eM v) (eN w) :=
  rfl

end Balanced

/-- The left action of the ring of labellings. -/
abbrev leftLabelModule (M : ArcBimodule m n) : Module (KhovanovArc.ArcAlgebra m) M.carrier where
  smul x v := M.actLeft (arcEquiv m x) v
  one_smul v := by
    show M.actLeft (arcEquiv m 1) v = v
    rw [arcEquiv_one, M.actLeft_one]
  mul_smul x y v := by
    show M.actLeft (arcEquiv m (x * y)) v = M.actLeft (arcEquiv m x) (M.actLeft (arcEquiv m y) v)
    rw [arcEquiv_mul, M.actLeft_mul]
  smul_zero x := map_zero (M.actLeft (arcEquiv m x))
  smul_add x := map_add (M.actLeft (arcEquiv m x))
  add_smul x y v := by
    show M.actLeft (arcEquiv m (x + y)) v = M.actLeft (arcEquiv m x) v + M.actLeft (arcEquiv m y) v
    rw [map_add, map_add, LinearMap.add_apply]
  zero_smul v := by
    show M.actLeft (arcEquiv m 0) v = 0
    rw [map_zero, map_zero, LinearMap.zero_apply]

/-- The right action of the ring of labellings. -/
abbrev rightLabelModule (M : ArcBimodule m n) :
    Module (KhovanovArc.ArcAlgebra n)ᵐᵒᵖ M.carrier where
  smul y v := M.actRight v (arcEquiv n y.unop)
  one_smul v := by
    show M.actRight v (arcEquiv n 1) = v
    rw [arcEquiv_one, M.actRight_one]
  mul_smul x y v := by
    show M.actRight v (arcEquiv n (y.unop * x.unop)) =
      M.actRight (M.actRight v (arcEquiv n y.unop)) (arcEquiv n x.unop)
    rw [arcEquiv_mul, M.actRight_mul]
  smul_zero y := by
    show M.actRight 0 (arcEquiv n y.unop) = 0
    rw [map_zero, LinearMap.zero_apply]
  smul_add y v w := by
    show M.actRight (v + w) (arcEquiv n y.unop) = _
    rw [map_add, LinearMap.add_apply]
    rfl
  add_smul x y v := by
    show M.actRight v (arcEquiv n (x.unop + y.unop)) = _
    rw [map_add, map_add]
    rfl
  zero_smul v := by
    show M.actRight v (arcEquiv n 0) = 0
    rw [map_zero, map_zero]

/-- A bimodule over the arc rings as one over the rings of labellings. -/
def toGraded (M : ArcBimodule m n) : GradedBimodule (KhovanovArc.ArcAlgebra.grading m)
    (KhovanovArc.ArcAlgebra.grading n) ℤ where
  carrier := M.carrier
  isLeftModule := leftLabelModule M
  isRightModule := rightLabelModule M
  smulComm :=
    letI := leftLabelModule M
    letI := rightLabelModule M
    ⟨fun _ _ v => M.act_comm _ v _⟩
  central r v := by
    show M.actLeft (arcEquiv m (algebraMap ℤ _ r)) v = M.actRight v (arcEquiv n (algebraMap ℤ _ r))
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_zsmul (arcEquiv m),
      map_zsmul (arcEquiv n), arcEquiv_one, arcEquiv_one, map_zsmul, map_zsmul,
      LinearMap.smul_apply, M.actLeft_one, M.actRight_one]
  deg z := (M.grading z).toAddSubgroup
  isInternal := M.isInternal
  smul_mem {i z x v} hx hv := M.actLeft_mem i z _ v ((arcEquiv_mem_grading_iff x i).2 hx) hv
  op_smul_mem {i z y v} hy hv :=
    M.actRight_mem z i v _ hv ((arcEquiv_mem_grading_iff y i).2 hy)
  algebraMap_smul_mem r {z v} hv := by
    show M.actLeft (arcEquiv m (algebraMap ℤ _ r)) v ∈ M.grading z
    rw [Algebra.algebraMap_eq_smul_one, map_zsmul, arcEquiv_one, map_zsmul, LinearMap.smul_apply,
      M.actLeft_one]
    exact Submodule.smul_mem _ _ hv

end ComplementaryLemmas.GeometricBimodule
