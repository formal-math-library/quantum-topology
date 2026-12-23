/-
Tests for tensor products of p-DG algebras and modules.
-/
import Canon.Algebra.PDG.Tensor
import Canon.Lemmas.PDG.Fixture
import Canon.Lemmas.PDG.Derived.Regular

/-!
# Tests for tensor products of p-DG algebras and modules

The differential is `∂ ⊗ 1 + 1 ⊗ ∂` and degrees add; over `𝔽₂[ε] ⊗ 𝔽₂[ε]` and over
`𝔽₃[x] ⊗ 𝔽₃[x]` the values are computed.
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace PDG

namespace TensorSanity

open Fixture

universe u

section Laws

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

/-- Value. The product is factor by factor. -/
theorem tensor_mul (a a' : A.carrier) (b b' : B.carrier) :
    (show (Alg.tensor A B).carrier from a ⊗ₜ[k] b) *
        (show (Alg.tensor A B).carrier from a' ⊗ₜ[k] b') =
      (a * a') ⊗ₜ[k] (b * b') :=
  Algebra.TensorProduct.tmul_mul_tmul a a' b b'

/-- Law. `∂ (a ⊗ b) = ∂ a ⊗ b + a ⊗ ∂ b`. -/
theorem tensor_d_tmul (a : A.carrier) (b : B.carrier) :
    (Alg.tensor A B).d (a ⊗ₜ[k] b) = A.d a ⊗ₜ[k] b + a ⊗ₜ[k] B.d b :=
  rfl

/-- Law. Degrees add in a tensor product of algebras. -/
theorem tensor_mem {i j : ℤ} {a : A.carrier} {b : B.carrier} (ha : a ∈ A.grading i)
    (hb : b ∈ B.grading j) : a ⊗ₜ[k] b ∈ (Alg.tensor A B).grading (i + j) :=
  Submodule.tmul_mem_tensorGrading ha hb

/-- Value. `A ⊗ B` acts factor by factor. -/
theorem box_smul (M : Mod A) (N : Mod B) (a : A.carrier) (b : B.carrier) (m : M.carrier)
    (n : N.carrier) :
    (show (Alg.tensor A B).carrier from a ⊗ₜ[k] b) • (show (M.box N).carrier from m ⊗ₜ[k] n) =
      (a • m) ⊗ₜ[k] (b • n) :=
  rfl

/-- Law. `∂ (m ⊗ n) = ∂ m ⊗ n + m ⊗ ∂ n`. -/
theorem box_d_tmul (M : Mod A) (N : Mod B) (m : M.carrier) (n : N.carrier) :
    (M.box N).d (m ⊗ₜ[k] n) = M.d m ⊗ₜ[k] n + m ⊗ₜ[k] N.d n :=
  rfl

/-- Law. Degrees add in an external tensor product of modules. -/
theorem box_mem (M : Mod A) (N : Mod B) {i j : ℤ} {m : M.carrier} {n : N.carrier}
    (hm : m ∈ M.grading i) (hn : n ∈ N.grading j) :
    m ⊗ₜ[k] n ∈ (M.box N).grading (i + j) :=
  Submodule.tmul_mem_tensorGrading hm hn

/-- Law. The box of two regular modules is the regular module of the tensor product: `A ⊗ B` acts
by multiplication and the differentials and degrees agree. -/
theorem regular_box (x t : A.carrier ⊗[k] B.carrier) :
    (show (Alg.tensor A B).carrier from x) • (show ((Mod.regular A).box (Mod.regular B)).carrier from t) =
        (show ((Mod.regular A).box (Mod.regular B)).carrier from x * t) ∧
      ((Mod.regular A).box (Mod.regular B)).d t = (Alg.tensor A B).d t ∧
        ((Mod.regular A).box (Mod.regular B)).grading = (Alg.tensor A B).grading := by
  refine ⟨?_, rfl, rfl⟩
  let φ : A.carrier ⊗[k] B.carrier →ₐ[k] Module.End k (A.carrier ⊗[k] B.carrier) :=
    Mod.boxAction (Mod.regular A) (Mod.regular B)
  have h₀ : ∀ a b a' b', φ (a ⊗ₜ[k] b) (a' ⊗ₜ[k] b') = (a * a') ⊗ₜ[k] (b * b') :=
    fun _ _ _ _ => rfl
  show φ x t = x * t
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add, LinearMap.add_apply, hu, hv, add_mul]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add, hu, hv, mul_add]
    | tmul a' b' => rw [h₀, Algebra.TensorProduct.tmul_mul_tmul]

end Laws

/-- Value. In the box of two copies of the dual numbers with differential `ε`, `∂ (1 ⊗ 1)` is
`ε ⊗ 1 + 1 ⊗ ε`, which is not zero. -/
theorem box_d_twist :
    (twistMod.box twistMod).d ((1 : D) ⊗ₜ[K] (1 : D)) =
        (DualNumber.eps : D) ⊗ₜ[K] (1 : D) + (1 : D) ⊗ₜ[K] (DualNumber.eps : D) ∧
      (twistMod.box twistMod).d ((1 : D) ⊗ₜ[K] (1 : D)) ≠
        (show (twistMod.box twistMod).carrier from (0 : D ⊗[K] D)) := by
  have e : (twistMod.box twistMod).d ((1 : D) ⊗ₜ[K] (1 : D)) =
      (DualNumber.eps : D) ⊗ₜ[K] (1 : D) + (1 : D) ⊗ₜ[K] (DualNumber.eps : D) := by
    refine (box_d_tmul twistMod twistMod (1 : D) (1 : D)).trans ?_
    simp
    rfl
  refine ⟨e, fun h => ?_⟩
  let c : D ⊗[K] D →ₗ[K] K := (TensorProduct.lid K K).toLinearMap ∘ₗ
    TensorProduct.map (TrivSqZeroExt.sndHom K K) (TrivSqZeroExt.fstHom K K K).toLinearMap
  have h0 := congrArg c (e.symm.trans h)
  simp [c] at h0

/-- The element `ε ⊗ ε`. -/
def epsEps : (Alg.tensor dualAlg dualAlg).carrier :=
  (DualNumber.eps : D) ⊗ₜ[K] (DualNumber.eps : D)

/-- Non-example. `ε ⊗ ε` has degree `2`, not `1`. -/
theorem eps_tmul_eps_degree :
    epsEps ∈ (Alg.tensor dualAlg dualAlg).grading 2 ∧
      epsEps ∉ (Alg.tensor dualAlg dualAlg).grading 1 := by
  have he : (DualNumber.eps : D) ∈ dualGrading 1 := mem_dualGrading.2 (by simp)
  refine ⟨?_, fun h => ?_⟩
  · rw [show (2 : ℤ) = 1 + 1 by norm_num]
    exact Submodule.tmul_mem_tensorGrading he he
  let c : D ⊗[K] D →ₗ[K] K := (TensorProduct.lid K K).toLinearMap ∘ₗ
    TensorProduct.map (TrivSqZeroExt.sndHom K K) (TrivSqZeroExt.sndHom K K)
  have hc : c ((DualNumber.eps : D) ⊗ₜ[K] (DualNumber.eps : D)) = 0 := by
    refine Submodule.tensorGrading_induction (p := fun t => c t = 0) (map_zero c)
      (fun a b hab v hv w hw => ?_) (fun s t hs ht => by simp [map_add, hs, ht])
      (fun r t ht => by simp [map_smul, ht]) h
    by_contra hne
    have hv' : (v : D) ∈ dualGrading a := hv
    have hw' : (w : D) ∈ dualGrading b := hw
    simp [c] at hne
    have h1 := (mem_dualGrading.1 hv').2 hne.1
    have h2 := (mem_dualGrading.1 hw').2 hne.2
    omega
  simp [c] at hc

/-- The polynomials over `𝔽₃` in a variable of degree `2`, with `∂ x = x²`. -/
abbrev cubeAlg [Fact (Nat.Prime 3)] : Alg (ZMod 3) 3 2 where
  carrier := MvPolynomial (Fin 1) (ZMod 3)
  grading := polyGrading (ZMod 3)
  d := polyDif (ZMod 3)
  isPDGAlgebra := isPDGAlgebra_polyDif (ZMod 3) 3

/-- Value. On `𝔽₃[x] ⊗ 𝔽₃[x]` the differential of `x ⊗ 1` is `x² ⊗ 1`. -/
theorem tensor_d_cube [Fact (Nat.Prime 3)] :
    (Alg.tensor cubeAlg cubeAlg).d
        ((monomial (Finsupp.single 0 1) 1 : MvPolynomial (Fin 1) (ZMod 3)) ⊗ₜ[ZMod 3]
          (1 : MvPolynomial (Fin 1) (ZMod 3))) =
      (monomial (Finsupp.single 0 2) 1 : MvPolynomial (Fin 1) (ZMod 3)) ⊗ₜ[ZMod 3]
          (1 : MvPolynomial (Fin 1) (ZMod 3)) := by
  refine (tensor_d_tmul (A := cubeAlg) (B := cubeAlg) _ _).trans ?_
  rw [show cubeAlg.d (monomial (Finsupp.single 0 1) 1) = monomial (Finsupp.single 0 2) 1 by
      simpa using polyDif_monomial (ZMod 3) 1 1,
    show cubeAlg.d (1 : MvPolynomial (Fin 1) (ZMod 3)) = 0 from
      Derivation.map_one_eq_zero _, TensorProduct.tmul_zero, add_zero]

/-- Value. In the product of `𝔽₂` with itself `1 ⊗ 1` has degree `0`. -/
theorem box_mem_point :
    (1 : K) ⊗ₜ[K] (1 : K) ∈ (pointMod.box pointMod).grading 0 :=
  box_mem pointMod pointMod (i := 0) (j := 0) Submodule.mem_top Submodule.mem_top

end TensorSanity

end PDG

end
