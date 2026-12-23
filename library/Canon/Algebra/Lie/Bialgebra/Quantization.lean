import Canon.RingTheory.HopfAlgebra.ProalgebraicCompletion

/-!
# Quantizations of the universal enveloping algebra of a Lie algebra, in coefficients

A linear map `V[[h]] → W[[h]]` of modules of formal power series that commutes with `h` is given
by the sequence of its coefficients, linear maps `V → W`. In this file a structure on `U(g)[[h]]`
is such a sequence for each structure map, and its laws are identities of sequences.

## Main definitions

* `FormalLinearMap.seriesComp`, `FormalLinearMap.seriesTensor`, `FormalLinearMap.seriesConst`:
  composition and tensor product of sequences of linear maps, and the sequence of a single
  linear map.
* `QUEAlgebra`: a quantized universal enveloping algebra.
* `QUEAlgebra.cobracket`: the cobracket of a quantized universal enveloping algebra.
* `QUEAlgebra.IsQuantization`: the quantized universal enveloping algebra quantizes a cobracket.
* `QuasiHopfQUEAlgebra`: a quasi-Hopf quantized universal enveloping algebra.
-/

noncomputable section

open scoped TensorProduct

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace FormalLinearMap

variable {k : Type u} [CommRing k] {V W X V' W' : Type*} [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [AddCommMonoid X] [Module k X] [AddCommMonoid V'] [Module k V']
  [AddCommMonoid W'] [Module k W']

/-- The composite of two sequences of linear maps: its `n`-th term is the sum of the composites
`f i ∘ g j` over `i + j = n`. -/
def seriesComp (f : ℕ → W →ₗ[k] X) (g : ℕ → V →ₗ[k] W) : ℕ → V →ₗ[k] X :=
  fun n => ∑ p ∈ Finset.antidiagonal n, f p.1 ∘ₗ g p.2

/-- The tensor product of two sequences of linear maps: its `n`-th term is the sum of the tensor
products `f i ⊗ g j` over `i + j = n`. -/
def seriesTensor (f : ℕ → V →ₗ[k] W) (g : ℕ → V' →ₗ[k] W') : ℕ → V ⊗[k] V' →ₗ[k] W ⊗[k] W' :=
  fun n => ∑ p ∈ Finset.antidiagonal n, TensorProduct.map (f p.1) (g p.2)

/-- The sequence of linear maps whose term of index `0` is `f` and whose other terms are zero. -/
def seriesConst (f : V →ₗ[k] W) : ℕ → V →ₗ[k] W := Pi.single 0 f

end FormalLinearMap

open FormalLinearMap (seriesComp seriesTensor seriesConst)
open TensorProduct (assoc lid rid)

local infixr:80 " ⊚ " => seriesComp
local infixr:85 " ⊠ " => seriesTensor
local notation "⌈" f "⌉" => seriesConst (LinearEquiv.toLinearMap f)
local notation "𝟙ₛ" => seriesConst LinearMap.id

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

local notation "U" => UniversalEnvelopingAlgebra k g

/-- A quantized universal enveloping algebra, given by coefficients: a multiplication, unit,
comultiplication, counit and antipode on `U(g)[[h]]` that satisfy the laws of a Hopf algebra and
whose terms of index `0`, other than that of the antipode, are the structure maps of `U(g)`. -/
structure QUEAlgebra where
  /-- The coefficients of the multiplication. -/
  mul : ℕ → U ⊗[k] U →ₗ[k] U
  /-- The coefficients of the unit. -/
  unit : ℕ → k →ₗ[k] U
  /-- The coefficients of the comultiplication. -/
  comul : ℕ → U →ₗ[k] U ⊗[k] U
  /-- The coefficients of the counit. -/
  counit : ℕ → U →ₗ[k] k
  mul_zero : mul 0 = LinearMap.mul' k U
  unit_zero : unit 0 = Algebra.linearMap k U
  comul_zero : comul 0 =
    (UniversalEnvelopingAlgebra.lift k (UniversalEnvelopingAlgebra.primitiveLieHom k g)).toLinearMap
  counit_zero : counit 0 = (UniversalEnvelopingAlgebra.lift k (0 : g →ₗ⁅k⁆ k)).toLinearMap
  mul_assoc : mul ⊚ (mul ⊠ 𝟙ₛ) = mul ⊚ (𝟙ₛ ⊠ mul) ⊚ ⌈assoc k U U U⌉
  unit_mul : mul ⊚ (unit ⊠ 𝟙ₛ) = ⌈lid k U⌉
  mul_unit : mul ⊚ (𝟙ₛ ⊠ unit) = ⌈rid k U⌉
  comul_mul : comul ⊚ mul = (mul ⊠ mul) ⊚ ⌈TensorProduct.tensorTensorTensorComm k U U U U⌉ ⊚
    (comul ⊠ comul)
  comul_unit : comul ⊚ unit = (unit ⊠ unit) ⊚ ⌈(lid k k).symm⌉
  counit_mul : counit ⊚ mul = ⌈lid k k⌉ ⊚ (counit ⊠ counit)
  counit_unit : counit ⊚ unit = 𝟙ₛ
  counit_comul : (counit ⊠ 𝟙ₛ) ⊚ comul = ⌈(lid k U).symm⌉
  comul_counit : (𝟙ₛ ⊠ counit) ⊚ comul = ⌈(rid k U).symm⌉
  /-- The coefficients of the antipode. -/
  antipode : ℕ → U →ₗ[k] U
  coassoc : ⌈assoc k U U U⌉ ⊚ (comul ⊠ 𝟙ₛ) ⊚ comul = (𝟙ₛ ⊠ comul) ⊚ comul
  antipode_left : mul ⊚ (antipode ⊠ 𝟙ₛ) ⊚ comul = unit ⊚ counit
  antipode_right : mul ⊚ (𝟙ₛ ⊠ antipode) ⊚ comul = unit ⊚ counit

variable {k g}

/-- The cobracket of the quantized universal enveloping algebra `A`: the linear map that sends
`x` in `g` to the term of index `1` of `Δ(x) - Δᵒᵖ(x)`, an element of `U(g) ⊗ U(g)`.

See more: egno-tensor-categories p.134
Convention: the value is taken in `U(g) ⊗ U(g)`, where the source regards `∧²g` as the antisymmetric tensors of `g ⊗ g`; the comultiplication is expanded in `h`, so the term of index `1` of `Δ(x) - Δᵒᵖ(x)` is `(Δ(x) - Δᵒᵖ(x)) / h` modulo `h`; the ground ring is any commutative ring. -/
def QUEAlgebra.cobracket (A : QUEAlgebra k g) : g →ₗ[k] U ⊗[k] U :=
  (A.comul 1 - (TensorProduct.comm k U U).toLinearMap ∘ₗ A.comul 1) ∘ₗ
    (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ U).toLinearMap

/-- The quantized universal enveloping algebra `A` is a quantization of `(g, δ)`: for `x` in
`g`, the term of index `1` of `Δ(x) - Δᵒᵖ(x)` is the image of `δ x` in `U(g) ⊗ U(g)`.

See more: egno-tensor-categories p.134
Convention: `δ` is any linear map `g → g ⊗ g` over any commutative ring, the source's case being the cobracket of a Lie bialgebra over the complex numbers; the comultiplication is expanded in `h`, so its term of index `1` is `(Δ - Δ₀) / h` modulo `h`. -/
def QUEAlgebra.IsQuantization (A : QUEAlgebra k g) (δ : g →ₗ[k] g ⊗[k] g) : Prop :=
  A.cobracket = TensorProduct.map (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ U).toLinearMap
    (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ U).toLinearMap ∘ₗ δ

variable (k g)

/-- A quasi-Hopf quantized universal enveloping algebra, given by coefficients: a multiplication,
unit, comultiplication and counit on `U(g)[[h]]` whose terms of index `0` are the structure maps
of `U(g)`, with an invertible element `Φ` of the threefold tensor power, of constant term
`1 ⊗ 1 ⊗ 1`, such that the comultiplication is coassociative up to conjugation by `Φ`, `Φ`
satisfies the pentagon identity and the counit identity, and an antipode `(S, α, β)` with `S`
bijective exists.

See more: egno-tensor-categories p.134
See more: egno-tensor-categories p.130
Convention: the ground ring is any commutative ring, the source's being a field; `Φ` is `assoc`, with `(id ⊗ Δ)(Δ(a)) Φ = Φ (Δ ⊗ id)(Δ(a))`. -/
structure QuasiHopfQUEAlgebra where
  /-- The coefficients of the multiplication. -/
  mul : ℕ → U ⊗[k] U →ₗ[k] U
  /-- The coefficients of the unit. -/
  unit : ℕ → k →ₗ[k] U
  /-- The coefficients of the comultiplication. -/
  comul : ℕ → U →ₗ[k] U ⊗[k] U
  /-- The coefficients of the counit. -/
  counit : ℕ → U →ₗ[k] k
  mul_zero : mul 0 = LinearMap.mul' k U
  unit_zero : unit 0 = Algebra.linearMap k U
  comul_zero : comul 0 =
    (UniversalEnvelopingAlgebra.lift k (UniversalEnvelopingAlgebra.primitiveLieHom k g)).toLinearMap
  counit_zero : counit 0 = (UniversalEnvelopingAlgebra.lift k (0 : g →ₗ⁅k⁆ k)).toLinearMap
  mul_assoc : mul ⊚ (mul ⊠ 𝟙ₛ) = mul ⊚ (𝟙ₛ ⊠ mul) ⊚ ⌈assoc k U U U⌉
  unit_mul : mul ⊚ (unit ⊠ 𝟙ₛ) = ⌈lid k U⌉
  mul_unit : mul ⊚ (𝟙ₛ ⊠ unit) = ⌈rid k U⌉
  comul_mul : comul ⊚ mul = (mul ⊠ mul) ⊚ ⌈TensorProduct.tensorTensorTensorComm k U U U U⌉ ⊚
    (comul ⊠ comul)
  comul_unit : comul ⊚ unit = (unit ⊠ unit) ⊚ ⌈(lid k k).symm⌉
  counit_mul : counit ⊚ mul = ⌈lid k k⌉ ⊚ (counit ⊠ counit)
  counit_unit : counit ⊚ unit = 𝟙ₛ
  counit_comul : (counit ⊠ 𝟙ₛ) ⊚ comul = ⌈(lid k U).symm⌉
  comul_counit : (𝟙ₛ ⊠ counit) ⊚ comul = ⌈(rid k U).symm⌉
  /-- The coefficients of the element `Φ`. -/
  assoc : ℕ → k →ₗ[k] U ⊗[k] (U ⊗[k] U)
  /-- The coefficients of the inverse of `Φ`. -/
  assocInv : ℕ → k →ₗ[k] U ⊗[k] (U ⊗[k] U)
  assoc_zero : assoc 0 = Algebra.linearMap k (U ⊗[k] (U ⊗[k] U))
  assoc_inv :
    let m₃ := (mul ⊠ ((mul ⊠ mul) ⊚ ⌈TensorProduct.tensorTensorTensorComm k U U U U⌉)) ⊚
      ⌈TensorProduct.tensorTensorTensorComm k U (U ⊗[k] U) U (U ⊗[k] U)⌉
    let one₃ := (unit ⊠ unit ⊠ unit) ⊚ ⌈(lid k k).symm ≪≫ₗ (lid k (k ⊗[k] k)).symm⌉
    m₃ ⊚ (assoc ⊠ assocInv) ⊚ ⌈(lid k k).symm⌉ = one₃ ∧
      m₃ ⊚ (assocInv ⊠ assoc) ⊚ ⌈(lid k k).symm⌉ = one₃
  comul_comul :
    let m₃ := (mul ⊠ ((mul ⊠ mul) ⊚ ⌈TensorProduct.tensorTensorTensorComm k U U U U⌉)) ⊚
      ⌈TensorProduct.tensorTensorTensorComm k U (U ⊗[k] U) U (U ⊗[k] U)⌉
    m₃ ⊚ (((𝟙ₛ ⊠ comul) ⊚ comul) ⊠ assoc) ⊚ ⌈(rid k U).symm⌉ =
      m₃ ⊚ (assoc ⊠ (⌈TensorProduct.assoc k U U U⌉ ⊚ (comul ⊠ 𝟙ₛ) ⊚ comul)) ⊚ ⌈(lid k U).symm⌉
  pentagon :
    let m₃ := (mul ⊠ ((mul ⊠ mul) ⊚ ⌈TensorProduct.tensorTensorTensorComm k U U U U⌉)) ⊚
      ⌈TensorProduct.tensorTensorTensorComm k U (U ⊗[k] U) U (U ⊗[k] U)⌉
    let m₄ := (mul ⊠ m₃) ⊚ ⌈TensorProduct.tensorTensorTensorComm k U (U ⊗[k] (U ⊗[k] U)) U
      (U ⊗[k] (U ⊗[k] U))⌉
    let pr : (ℕ → k →ₗ[k] U ⊗[k] (U ⊗[k] (U ⊗[k] U))) →
        (ℕ → k →ₗ[k] U ⊗[k] (U ⊗[k] (U ⊗[k] U))) → ℕ → k →ₗ[k] U ⊗[k] (U ⊗[k] (U ⊗[k] U)) :=
      fun x y => m₄ ⊚ (x ⊠ y) ⊚ ⌈(lid k k).symm⌉
    pr ((𝟙ₛ ⊠ 𝟙ₛ ⊠ comul) ⊚ assoc)
        (⌈TensorProduct.assoc k U U (U ⊗[k] U)⌉ ⊚ (comul ⊠ 𝟙ₛ) ⊚ assoc) =
      pr (pr ((unit ⊠ assoc) ⊚ ⌈(lid k k).symm⌉)
        (⌈TensorProduct.congr (.refl k U) (TensorProduct.assoc k U U U)⌉ ⊚
          (𝟙ₛ ⊠ comul ⊠ 𝟙ₛ) ⊚ assoc))
        (⌈TensorProduct.assoc k U (U ⊗[k] U) U ≪≫ₗ
            TensorProduct.congr (.refl k U) (TensorProduct.assoc k U U U)⌉ ⊚
          (assoc ⊠ unit) ⊚ ⌈(lid k k).symm⌉)
  assoc_counit : ⌈TensorProduct.congr (.refl k U) (lid k U)⌉ ⊚ (𝟙ₛ ⊠ counit ⊠ 𝟙ₛ) ⊚ assoc =
    (unit ⊠ unit) ⊚ ⌈(lid k k).symm⌉
  exists_antipode : ∃ (S : ℕ → U →ₗ[k] U) (α β : ℕ → k →ₗ[k] U),
    let r : (ℕ → k →ₗ[k] U) → ℕ → U →ₗ[k] U := fun x => mul ⊚ (𝟙ₛ ⊠ x) ⊚ ⌈(rid k U).symm⌉
    S ⊚ mul = mul ⊚ (S ⊠ S) ⊚ ⌈TensorProduct.comm k U U⌉ ∧ S ⊚ unit = unit ∧
    mul ⊚ ((r α ⊚ S) ⊠ 𝟙ₛ) ⊚ comul = α ⊚ counit ∧ mul ⊚ (r β ⊠ S) ⊚ comul = β ⊚ counit ∧
    mul ⊚ (r β ⊠ (mul ⊚ ((r α ⊚ S) ⊠ 𝟙ₛ))) ⊚ assoc = unit ∧
    mul ⊚ ((r α ⊚ S) ⊠ (mul ⊚ (r β ⊠ S))) ⊚ assocInv = unit ∧ Function.Bijective (S 0)

end
