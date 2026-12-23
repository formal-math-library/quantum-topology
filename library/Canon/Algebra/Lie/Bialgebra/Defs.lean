import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Algebra.Lie.Cochain
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.TensorProduct


noncomputable section

universe u v

open TensorProduct

/-- A Lie bialgebra structure on a Lie algebra `L` over a commutative ring `R`: a linear cobracket
`δ : L → L ⊗ L` whose values lie in the span of the antisymmetric tensors `a ⊗ b - b ⊗ a`, which
satisfies the co-Jacobi identity, and which is a 1-cocycle of `L` with values in `L ⊗ L` under the
adjoint action `x · (a ⊗ b) = ⁅x, a⁆ ⊗ b + a ⊗ ⁅x, b⁆`, that is `δ ⁅x, y⁆ = x · δ y - y · δ x`
(stated as the vanishing of the Chevalley–Eilenberg differential of `δ`).

See more: egno-tensor-categories p.134
Convention: the ground ring is any commutative ring; antisymmetry is membership in the span of the tensors `a ⊗ b - b ⊗ a`, which over a field of characteristic not 2 says that the flip negates `δ x` and in characteristic 2 asks for more; co-Jacobi is written in Leibniz form `(1 ⊗ δ) δ = (δ ⊗ 1) δ + (τ ⊗ 1)(1 ⊗ δ) δ`, with `τ` the flip and the factors reassociated -/
structure LieBialgebra (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L] where
  cobracket : L →ₗ[R] L ⊗[R] L
  cobracket_mem_span : ∀ x, cobracket x ∈ Submodule.span R {t | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a}
  coJacobi : cobracket.lTensor L ∘ₗ cobracket =
    (TensorProduct.assoc R L L L).toLinearMap ∘ₗ cobracket.rTensor L ∘ₗ cobracket +
      (TensorProduct.assoc R L L L).toLinearMap ∘ₗ
        (TensorProduct.comm R L L).toLinearMap.rTensor L ∘ₗ
          (TensorProduct.assoc R L L L).symm.toLinearMap ∘ₗ cobracket.lTensor L ∘ₗ cobracket
  cocycle : LieModule.Cohomology.d₁₂ R L (L ⊗[R] L) cobracket = 0

structure ManinTriple (R : Type u) (P : Type v) [CommRing R] [LieRing P] [LieAlgebra R P] where
  form : LinearMap.BilinForm R P
  isSymm : form.IsSymm
  nondegenerate : form.Nondegenerate
  lieInvariant : form.lieInvariant P
  p₁ : LieSubalgebra R P
  p₂ : LieSubalgebra R P
  isotropic₁ : ∀ x ∈ p₁, ∀ y ∈ p₁, form x y = 0
  isotropic₂ : ∀ x ∈ p₂, ∀ y ∈ p₂, form x y = 0
  isCompl : IsCompl p₁.toSubmodule p₂.toSubmodule

abbrev PoissonGroup (R : Type u) [CommRing R] (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ) :
    Type u :=
  PoissonHopfAlgebra R (HopfAlgebra.FunctionAlgebra R G)

namespace HopfAlgebra

variable (R : Type u) [CommRing R] (G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ)

section

attribute [local instance 100] LieRing.ofAssociativeRing

def tangentLieSubalgebra : LieSubalgebra R (WithConv (FunctionAlgebra R G →ₗ[R] R)) where
  carrier := {D | ∀ a b, D (a * b) = Coalgebra.counit a * D b + D a * Coalgebra.counit b}
  zero_mem' a b := by
    simp only [WithConv.ofConv_zero, LinearMap.zero_apply, mul_zero, zero_mul, add_zero]
  add_mem' {D D'} hD hD' a b := by
    simp only [Set.mem_ofPred_eq, WithConv.ofConv_add, LinearMap.add_apply] at *
    rw [hD, hD']; ring
  smul_mem' c D hD a b := by
    simp only [Set.mem_ofPred_eq, WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul] at *
    rw [hD]; ring
  lie_mem' {D D'} hD hD' a b := by
    have key : ∀ {E E' : WithConv (FunctionAlgebra R G →ₗ[R] R)},
        (∀ a b, E (a * b) = Coalgebra.counit a * E b + E a * Coalgebra.counit b) →
        (∀ a b, E' (a * b) = Coalgebra.counit a * E' b + E' a * Coalgebra.counit b) →
        (E * E') (a * b) = Coalgebra.counit a * (E * E') b + (E * E') a * Coalgebra.counit b +
          E a * E' b + E' a * E b := by
      intro E E' hE hE'
      let 𝓐 := Coalgebra.Repr.arbitrary R a
      let 𝓑 := Coalgebra.Repr.arbitrary R b
      have hl : ∀ {c : FunctionAlgebra R G}
          (𝓒 : Coalgebra.Repr R c (FunctionAlgebra R G × FunctionAlgebra R G))
          (F : FunctionAlgebra R G →ₗ[R] R),
          ∑ i ∈ 𝓒.index, Coalgebra.counit (R := R) (𝓒.left i) * F (𝓒.right i) = F c := by
        intro c 𝓒 F
        simpa only [map_sum, map_smul, smul_eq_mul] using congrArg F (Coalgebra.sum_counit_smul 𝓒)
      have hr : ∀ {c : FunctionAlgebra R G}
          (𝓒 : Coalgebra.Repr R c (FunctionAlgebra R G × FunctionAlgebra R G))
          (F : FunctionAlgebra R G →ₗ[R] R),
          ∑ i ∈ 𝓒.index, F (𝓒.left i) * Coalgebra.counit (R := R) (𝓒.right i) = F c := by
        intro c 𝓒 F
        simpa only [map_sum, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.id_apply,
          LinearMap.mul_apply', mul_one]
          using congrArg (TensorProduct.lift ((LinearMap.mul R R).compl₁₂ F LinearMap.id))
            (Coalgebra.sum_tmul_counit_eq 𝓒)
      have hb : ∀ F F' : WithConv (FunctionAlgebra R G →ₗ[R] R),
          (F * F') b = ∑ j ∈ 𝓑.index, F (𝓑.left j) * F' (𝓑.right j) := fun F F' =>
        𝓑.convMul_apply F F'
      have ha : ∀ F F' : WithConv (FunctionAlgebra R G →ₗ[R] R),
          (F * F') a = ∑ i ∈ 𝓐.index, F (𝓐.left i) * F' (𝓐.right i) := fun F F' =>
        𝓐.convMul_apply F F'
      have hab : (E * E') (a * b) = ∑ i ∈ 𝓐.index, ∑ j ∈ 𝓑.index,
          E (𝓐.left i * 𝓑.left j) * E' (𝓐.right i * 𝓑.right j) := by
        rw [LinearMap.convMul_apply, Bialgebra.comul_mul, ← 𝓐.eq, ← 𝓑.eq, Finset.sum_mul_sum]
        simp only [Algebra.TensorProduct.tmul_mul_tmul, map_sum, TensorProduct.map_tmul,
          LinearMap.mul'_apply]
      rw [hab, ha, hb, ← hl 𝓐 Coalgebra.counit, ← hl 𝓐 E'.ofConv, ← hr 𝓐 E.ofConv,
        ← hl 𝓑 Coalgebra.counit, ← hl 𝓑 E'.ofConv, ← hr 𝓑 E.ofConv]
      simp only [Finset.sum_mul_sum, ← Finset.sum_add_distrib, hE, hE']
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    simp only [Set.mem_ofPred_eq, Ring.lie_def, WithConv.ofConv_sub, LinearMap.sub_apply] at *
    rw [key hD hD', key hD' hD]
    ring

def TangentLieAlgebra : Type u := tangentLieSubalgebra R G

instance : AddCommGroup (TangentLieAlgebra R G) :=
  inferInstanceAs (AddCommGroup (tangentLieSubalgebra R G))

instance : Module R (TangentLieAlgebra R G) :=
  inferInstanceAs (Module R (tangentLieSubalgebra R G))

instance : LieRing (TangentLieAlgebra R G) :=
  inferInstanceAs (LieRing (tangentLieSubalgebra R G))

instance : LieAlgebra R (TangentLieAlgebra R G) :=
  inferInstanceAs (LieAlgebra R (tangentLieSubalgebra R G))

def TangentLieAlgebra.toDual : TangentLieAlgebra R G →ₗ[R] Module.Dual R (FunctionAlgebra R G) :=
  (WithConv.linearEquiv R _).toLinearMap ∘ₗ (tangentLieSubalgebra R G).toSubmodule.subtype

end

end HopfAlgebra


























namespace LieAlgebra

variable (R : Type u) {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

def classicalYangBaxter (r : L ⊗[R] L) : L ⊗[R] (L ⊗[R] L) :=
  let μ : L ⊗[R] L →ₗ[R] L := (LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L)
  let t := (TensorProduct.tensorTensorTensorComm R L L L L).toLinearMap
  (μ.rTensor (L ⊗[R] L) ∘ₗ t +
    (μ.rTensor L).lTensor L ∘ₗ (TensorProduct.assoc R L L L).symm.toLinearMap.lTensor L ∘ₗ
      (TensorProduct.assoc R L L (L ⊗[R] L)).toLinearMap +
    (TensorProduct.assoc R L L L).toLinearMap ∘ₗ μ.lTensor (L ⊗[R] L) ∘ₗ t) (r ⊗ₜ r)

def IsClassicalYangBaxter (r : L ⊗[R] L) : Prop :=
  classicalYangBaxter R r = 0

def coboundaryCobracket (r : L ⊗[R] L) : L →ₗ[R] L ⊗[R] L where
  toFun x := ⁅x, r⁆
  map_add' x y := add_lie x y r
  map_smul' t x := smul_lie t x r



@[simp]
theorem coboundaryCobracket_apply (r : L ⊗[R] L) (x : L) :
    coboundaryCobracket R r x = ⁅x, r⁆ :=
  rfl

end LieAlgebra

namespace LieBialgebra

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

def IsCoboundary (B : LieBialgebra R L) (r : L ⊗[R] L) : Prop :=
  r ∈ Submodule.span R {t | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a} ∧
    B.cobracket = LieAlgebra.coboundaryCobracket R r

def IsTriangular (B : LieBialgebra R L) (r : L ⊗[R] L) : Prop :=
  B.IsCoboundary r ∧ LieAlgebra.IsClassicalYangBaxter R r

def IsQuasitriangular (B : LieBialgebra R L) (r : L ⊗[R] L) : Prop :=
  B.cobracket = LieAlgebra.coboundaryCobracket R r ∧ LieAlgebra.IsClassicalYangBaxter R r

/-- `B` is a nondegenerate two-dimensional Lie bialgebra: `L` is free of rank two and the bracket
followed by the cobracket, `L ⊗ L → L → L ⊗ L`, is not zero. The rank is part of the predicate, so
no Lie bialgebra of another rank satisfies it. It is not the nondegeneracy of a triangular
structure `r`: on the algebra with `⁅x, y⁆ = x` the tensor `r = x ⊗ y - y ⊗ x` is nondegenerate,
and the cobracket that it gives vanishes on brackets. -/
def IsNondegenerateTwoDimensional (B : LieBialgebra R L) : Prop :=
  (Module.Free R L ∧ Module.Finite R L ∧ Module.finrank R L = 2) ∧
    B.cobracket ∘ₗ (LieModule.toModuleHom R L L : L ⊗[R] L →ₗ[R] L) ≠ 0

end LieBialgebra
