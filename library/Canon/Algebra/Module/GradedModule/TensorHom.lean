import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Int.Order.Units
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorProduct.Map

open scoped TensorProduct DirectSum

namespace GradedModule

section Index

variable (R : Type*) [CommRing R] {ι : Type*} [AddCommMonoid ι]
variable (A B : ι → Type*) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]

/-- The degree-`n` part `(A ⊗ B)_n = ⨁_{i+j=n} A_i ⊗_R B_j` of the tensor product of graded
`R`-modules.
Original citation: May, Ponto, More Concise Algebraic Topology, §20.1.
See more: May, Hopf algebra notes, Ch. 1, §1; Grinberg–Reiner, Hopf Algebras in Combinatorics,
arXiv:1409.8356.
See more: May, A Concise Course in Algebraic Topology, Ch. 12 §3; Grinberg–Reiner, Hopf Algebras in
Combinatorics, arXiv:1409.8356.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 3.1.
See more: May, A Concise Course in Algebraic Topology, Ch. 12 §3; Grinberg–Reiner, Hopf Algebras in
Combinatorics, arXiv:1409.8356.
Catalogue: ht-def-tensor-product-of-graded-modules. -/
abbrev Tensor (n : ι) : Type _ :=
  ⨁ p : {ij : ι × ι // ij.1 + ij.2 = n}, A p.1.1 ⊗[R] B p.1.2

/-- The degree-`n` part of the dual `A* = Hom(A, R)` of a graded module (`R` in degree `0`):
`(A*)_n = Hom_R(A_{-n}, R)`, May–Ponto's `A^{-n}` (the grading is reversed).
Original citation: May, Ponto, More Concise Algebraic Topology, §20.1.
See more: May, Hopf algebra notes, Ch. 1, §1.
Catalogue: ht-def-graded-dual-module. -/
abbrev Dual (n : ι) : Type _ :=
  ∀ p : {i : ι // i + n = 0}, Module.Dual R (A p.1)

variable [DecidableEq ι]

/-- Auxiliary: the map `a ⊗ b ↦ (-1)^{deg a · deg b} b ⊗ a` on degree-`n` parts, for a degree
`deg : ι →+ ℤ`. The usual `γ` is the instance `deg = AddMonoidHom.id ℤ` on `ℤ`-graded modules
(`koszulCommInt`); other degrees are ours, except the total degree of bigraded modules
(`BigradedModule.koszulCommTotal`).
Original citation: May, Ponto, More Concise Algebraic Topology, §20.1.
See more: May, Hopf algebra notes, Ch. 1, §1.
Catalogue: ht-con-koszul-sign-rule. -/
def koszulCommAux (deg : ι →+ ℤ) (n : ι) : Tensor R A B n →ₗ[R] Tensor R B A n :=
  DirectSum.toModule R _ _ fun p => ((deg p.1.1 * deg p.1.2).negOnePow •
    DirectSum.lof R _ (fun q : {ij : ι × ι // ij.1 + ij.2 = n} => B q.1.1 ⊗[R] A q.1.2)
      ⟨(p.1.2, p.1.1), (add_comm _ _).trans p.2⟩) ∘ₗ (TensorProduct.comm R _ _).toLinearMap

/-- Auxiliary: the linear equivalence `a ⊗ b ↦ (-1)^{deg a · deg b} b ⊗ a` on degree-`n` parts, for
a degree `deg : ι →+ ℤ` supplied by the caller. The usual `γ` is `koszulCommInt`
(`deg = AddMonoidHom.id ℤ`), the bigraded one `BigradedModule.koszulCommTotal` (the total degree);
other degrees, e.g. `deg = 0` (the unsigned swap), are not standard.
Original citation: May, Ponto, More Concise Algebraic Topology, §20.1.
See more: May, Hopf algebra notes, Ch. 1, §1 (auxiliary; the standard notion is `koszulCommInt`).
Catalogue: ht-con-koszul-sign-rule. -/
def koszulComm (deg : ι →+ ℤ) (n : ι) : Tensor R A B n ≃ₗ[R] Tensor R B A n :=
  LinearEquiv.ofLinearMap (koszulCommAux R A B deg n) (koszulCommAux R B A deg n)
    (by
      ext p b a : 4
      simp only [koszulCommAux, LinearMap.coe_comp, Function.comp_apply, DirectSum.toModule_lof,
        LinearMap.coe_smul, LinearEquiv.coe_coe, Pi.smul_apply, map_zsmul_unit, mul_comm,
        TensorProduct.comm_comm, smul_smul, Int.units_mul_self, one_smul, LinearMap.id_comp])
    (by
      ext p a b : 4
      simp only [koszulCommAux, LinearMap.coe_comp, Function.comp_apply, DirectSum.toModule_lof,
        LinearMap.coe_smul, LinearEquiv.coe_coe, Pi.smul_apply, map_zsmul_unit, mul_comm,
        TensorProduct.comm_comm, smul_smul, Int.units_mul_self, one_smul, LinearMap.id_comp])

end Index

section Int

variable (R : Type*) [CommRing R] (A B C D : ℤ → Type*) [∀ i, AddCommGroup (A i)]
  [∀ i, Module R (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)] [∀ i, AddCommGroup (C i)]
  [∀ i, Module R (C i)] [∀ i, AddCommGroup (D i)] [∀ i, Module R (D i)]

/-- The Koszul sign rule: the symmetry `γ : A ⊗ B ≅ B ⊗ A` of `ℤ`-graded modules,
`γ(a ⊗ b) = (-1)^{deg a · deg b} b ⊗ a`, where `deg a = i` for `a ∈ A_i`: `koszulComm` at
`deg = AddMonoidHom.id ℤ`.
Original citation: May, Ponto, More Concise Algebraic Topology, §20.1.
See more: May, Hopf algebra notes, Ch. 1, §1; Grinberg–Reiner, Hopf Algebras in Combinatorics,
arXiv:1409.8356.
Catalogue: ht-con-koszul-sign-rule. -/
def koszulCommInt (n : ℤ) : Tensor R A B n ≃ₗ[R] Tensor R B A n :=
  koszulComm R A B (AddMonoidHom.id ℤ) n

/-- The natural map `ρ : A → A**` to the double dual, `ρ(a)(f) = (-1)^{deg a · deg f} f(a)`.
Original citation: May, Ponto, More Concise Algebraic Topology, §20.1.
See more: May, Hopf algebra notes, Ch. 1, §1; Grinberg–Reiner, Hopf Algebras in Combinatorics,
arXiv:1409.8356.
Catalogue: ht-con-canonical-map-to-the-double-dual. -/
def toDoubleDual (n : ℤ) : A n →ₗ[R] Dual R (Dual R A) n :=
  LinearMap.pi fun q => (n * q.1).negOnePow •
    ((LinearMap.proj (R := R) (φ := fun p : {i : ℤ // i + q.1 = 0} => Module.Dual R (A p.1))
      ⟨n, by have := q.2; omega⟩).dualMap ∘ₗ Module.Dual.eval R (A n))

/-- The specialisation `α : A* ⊗ B* → (A ⊗ B)*` (`C = D = R`, then `R ⊗ R = R`),
`α(f ⊗ g)(a ⊗ b) = (-1)^{deg g · deg a} f(a) g(b)`; zero on `A_i ⊗ B_j` unless `f` lives on `A_i`.
Original citation: May, Ponto, More Concise Algebraic Topology, §20.1.
See more: May, Hopf algebra notes, Ch. 1, §1.
Catalogue: ht-con-natural-map-hom-a-c-hom-b-d-hom-a-b-c-d-specializing-to-a-b. -/
def dualTensorMap (n : ℤ) : Tensor R (Dual R A) (Dual R B) n →ₗ[R] Dual R (Tensor R A B) n :=
  DirectSum.toModule R _ _ fun q => TensorProduct.lift <| LinearMap.mk₂ R
    (fun f g p => DirectSum.toModule R _ _ fun r =>
      if h : r.1.1 + q.1.1 = 0 then (((q.1.2 * r.1.1).negOnePow : ℤ) : R) •
        (LinearMap.mul' R R ∘ₗ TensorProduct.map (f ⟨r.1.1, h⟩)
          (g ⟨r.1.2, by have := p.2; have := q.2; have := r.2; omega⟩))
      else 0)
    (by
      intros; ext p r x : 3; by_cases h : r.1.1 + q.1.1 = 0 <;>
      simp only [Int.coe_negOnePow, Pi.add_apply, TensorProduct.map_add_left, LinearMap.coe_comp,
        Function.comp_apply, DirectSum.toModule_lof, h, ↓reduceDIte, LinearMap.smul_apply,
        LinearMap.zero_apply, LinearMap.add_apply, map_add, smul_eq_mul, mul_add, add_zero])
    (by
      intros; ext p r x : 3; by_cases h : r.1.1 + q.1.1 = 0 <;>
      simp only [Int.coe_negOnePow, Pi.smul_apply, TensorProduct.map_smul_left,
        LinearMap.coe_comp, Function.comp_apply, DirectSum.toModule_lof, h, ↓reduceDIte,
        LinearMap.smul_apply, LinearMap.zero_apply, LinearMap.coe_smul, map_smul, smul_eq_mul,
        mul_left_comm, mul_zero])
    (by
      intros; ext p r x : 3; by_cases h : r.1.1 + q.1.1 = 0 <;>
      simp only [Int.coe_negOnePow, Pi.add_apply, TensorProduct.map_add_right, LinearMap.coe_comp,
        Function.comp_apply, DirectSum.toModule_lof, h, ↓reduceDIte, LinearMap.smul_apply,
        LinearMap.zero_apply, LinearMap.add_apply, map_add, smul_eq_mul, mul_add, add_zero])
    (by
      intros; ext p r x : 3; by_cases h : r.1.1 + q.1.1 = 0 <;>
      simp only [Int.coe_negOnePow, Pi.smul_apply, TensorProduct.map_smul_right,
        LinearMap.coe_comp, Function.comp_apply, DirectSum.toModule_lof, h, ↓reduceDIte,
        LinearMap.smul_apply, LinearMap.zero_apply, LinearMap.coe_smul, map_smul, smul_eq_mul,
        mul_left_comm, mul_zero])

end Int

end GradedModule

namespace BigradedModule

/-- The total degree `p + q` of a bidegree `(p, q)`: signs for bigraded modules, e.g. the Koszul
sign `GradedModule.koszulComm R A B totalDegree`, refer to it. A bigraded `R`-module is a family
`A : ℤ × ℤ → Type*`; its tensor product and dual are `GradedModule.Tensor` and `GradedModule.Dual`.
Original citation: May, Ponto, More Concise Algebraic Topology, §20.1.
See more: May, Hopf algebra notes, Ch. 1, §1; Grinberg–Reiner, Hopf Algebras in Combinatorics,
arXiv:1409.8356.
Catalogue: ht-def-bigraded-module. -/
def totalDegree : ℤ × ℤ →+ ℤ :=
  (AddMonoidHom.id ℤ).coprod (AddMonoidHom.id ℤ)

/-- The Koszul symmetry `γ : A ⊗ B ≅ B ⊗ A` of bigraded `R`-modules, signs by the total degree:
`γ(a ⊗ b) = (-1)^{(p + q)(p' + q')} b ⊗ a` for `a ∈ A_{p,q}`, `b ∈ B_{p',q'}`
(`GradedModule.koszulComm` at `deg = totalDegree`).
Original citation: May, Ponto, More Concise Algebraic Topology, §20.1.
See more: May, Hopf algebra notes, Ch. 1, §1; Grinberg–Reiner, Hopf Algebras in Combinatorics,
arXiv:1409.8356.
Catalogue: ht-def-bigraded-module. -/
def koszulCommTotal (R : Type*) [CommRing R] (A B : ℤ × ℤ → Type*) [∀ i, AddCommGroup (A i)]
    [∀ i, Module R (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)] (n : ℤ × ℤ) :
    GradedModule.Tensor R A B n ≃ₗ[R] GradedModule.Tensor R B A n :=
  GradedModule.koszulComm R A B totalDegree n

end BigradedModule

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe w w' u

variable {R : Type u} [CommRing R]

/-- The functor `- ⊗ Z` of `R`-modules (the flipped `curriedTensor`) preserves colimits: it is
isomorphic, through the symmetry of `ModuleCat R`, to the left adjoint `Z ⊗ -`. This supplies
`GradedObject.HasGoodTensor₁₂Tensor`, so the unit and associativity isomorphisms of graded modules
(ht-def-tensor-product-of-graded-modules), the hexagons for `GradedObject.Monoidal.koszulBraiding`
and the closed structure (ht-con-tensor-hom-adjunction) are statable on `GradedModuleCat R`.
Original citation: May, Ponto, More Concise Algebraic Topology, §20.1.
See more: May, Hopf algebra notes, Ch. 1, §1; Grinberg–Reiner, Hopf Algebras in Combinatorics,
arXiv:1409.8356.
Catalogue: ht-con-koszul-sign-rule. -/
instance preservesColimitsOfSize_curriedTensor_flip_obj (Z : ModuleCat.{u} R) :
    PreservesColimitsOfSize.{w, w'} ((curriedTensor (ModuleCat.{u} R)).flip.obj Z) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Z)

end ModuleCat
