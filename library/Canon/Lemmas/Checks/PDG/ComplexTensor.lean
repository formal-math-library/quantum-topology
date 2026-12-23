/-
The tensor product of a p-complex and a p-DG module.
-/
import Canon.Algebra.PDG.Tensor
import Canon.Lemmas.Checks.PDG.HopfAlgebra
import Canon.Lemmas.PDG.Morita.GroundAlg

/-!
# The tensor product of a p-complex and a p-DG module

For a p-complex `V`, a p-DG module over the ground ring, and a p-DG module `M` over `A`, the space
`V ⊗ M` is a p-DG module over `A` that acts on the second factor, with
`∂ (v ⊗ m) = ∂ v ⊗ m + v ⊗ ∂ m`.  The p-complex `H` is free of rank one over `H = k[∂]/(∂ᵖ)`.
-/

noncomputable section

open TensorProduct PDG

namespace Checks.PComplexHopf

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}

/-- The action of `A` on the second factor of `V ⊗ M`. -/
def tensorAction (V : Type u) [AddCommGroup V] [Module k V] (M : Mod A) :
    A.carrier →ₐ[k] Module.End k (V ⊗[k] M.carrier) :=
  (Module.End.lTensorAlgHom k M.carrier V).comp (Algebra.lsmul k k M.carrier)

omit [Fact p.Prime] [CharP k p] in
/-- The action on pure tensors. -/
theorem tensorAction_tmul {V : Type u} [AddCommGroup V] [Module k V] (M : Mod A) (a : A.carrier)
    (v : V) (m : M.carrier) : tensorAction V M a (v ⊗ₜ m) = v ⊗ₜ[k] (a • m) :=
  rfl

/-- The p-DG module `V ⊗ M` of a p-complex `V` and a p-DG module `M`: the algebra acts on `M` alone,
degrees add up and `∂ (v ⊗ m) = ∂ v ⊗ m + v ⊗ ∂ m`. -/
def tensor (V : Mod (Ground.alg k p δ)) (M : Mod A) : Mod A :=
  letI : Module A.carrier (V.carrier ⊗[k] M.carrier) :=
    Module.compHom _ (tensorAction V.carrier M).toRingHom
  haveI : IsScalarTower k A.carrier (V.carrier ⊗[k] M.carrier) := ⟨fun r a t => by
    show tensorAction V.carrier M (r • a) t = r • tensorAction V.carrier M a t
    rw [map_smul]; rfl⟩
  { carrier := V.carrier ⊗[k] M.carrier
    grading := Submodule.tensorGrading V.grading M.grading
    d := TensorProduct.map V.d LinearMap.id + TensorProduct.map LinearMap.id M.d
    isInternal := PComplex.isInternal_tensorGrading V.grading V.isInternal M.isInternal
    smul_mem := fun i j a t ha ht => by
      show tensorAction V.carrier M a t ∈ _
      refine Submodule.tensorGrading_induction
        (p := fun t => tensorAction V.carrier M a t ∈
          Submodule.tensorGrading V.grading M.grading (i + j))
        (by rw [map_zero]; exact zero_mem _) (fun b c hbc v hv m hm => ?_)
        (fun s t hs ht => by rw [map_add]; exact add_mem hs ht)
        (fun c t ht => by rw [map_smul]; exact Submodule.smul_mem _ c ht) ht
      rw [tensorAction_tmul, ← hbc, add_left_comm]
      exact Submodule.tmul_mem_tensorGrading hv (M.smul_mem ha hm)
    map_mem := fun _ _ ht => PComplex.tensorDifferential_mem V.grading V.map_mem M.map_mem ht
    leibniz := fun a t => by
      show TensorProduct.map V.d LinearMap.id (tensorAction V.carrier M a t) +
          TensorProduct.map LinearMap.id M.d (tensorAction V.carrier M a t) =
        tensorAction V.carrier M (A.d a) t + tensorAction V.carrier M a
          (TensorProduct.map V.d LinearMap.id t + TensorProduct.map LinearMap.id M.d t)
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht =>
        simp only [map_add] at hs ht ⊢
        rw [add_add_add_comm, hs, ht]
        abel
      | tmul v m =>
        simp only [map_add, tensorAction_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
          M.leibniz, TensorProduct.tmul_add]
        abel
    pow_eq_zero := PComplex.tensorDerivation_pow Fact.out (CharP.cast_eq_zero k p)
      V.pow_eq_zero M.pow_eq_zero }

variable (k p δ)

omit [CharP k p] in
/-- The p-complex `H`: the algebra `k[∂]/(∂ᵖ)` with `∂` of degree `δ`, acting on itself. -/
def free : Mod (Ground.alg k p δ) where
  carrier := H k p
  isModule := inferInstanceAs (Module k (H k p))
  isScalarTower := inferInstanceAs (IsScalarTower k k (H k p))
  grading := piece k p δ
  d := LinearMap.mulLeft k (del k p)
  isInternal := isInternal_piece δ
  smul_mem i j (a : k) (x : H k p) ha hx := by
    change a ∈ (if i = 0 then (⊤ : Submodule k k) else ⊥) at ha
    change a • x ∈ piece k p δ (i + j)
    rcases eq_or_ne i 0 with rfl | hi
    · rw [zero_add]
      exact Submodule.smul_mem _ a hx
    · rw [if_neg hi, Submodule.mem_bot] at ha
      rw [ha, zero_smul]
      exact zero_mem _
  map_mem i (x : H k p) hx := by
    have := mul_mem_piece (del_pow_mem (k := k) (p := p) δ 1) hx
    rw [pow_one, Nat.cast_one, one_mul, add_comm] at this
    exact this
  leibniz (a : k) (x : H k p) := by
    change del k p * (a • x) = (0 : k) • x + a • (del k p * x)
    rw [zero_smul, zero_add, mul_smul_comm]
  pow_eq_zero := LinearMap.ext fun (x : H k p) => by
    rw [LinearMap.pow_mulLeft, del_pow_self]
    exact zero_mul x

end Checks.PComplexHopf
