import Canon.AlgebraicTopology.KTheory.Equivariant

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

noncomputable section

namespace GammaSpace

open FinBasedSet

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  (U : {ρ : UnitaryRepresentation K // ρ.IsCompleteUniverse})

/-- Orthogonal direct sum as an `E∞`-structure on `ku^{BG}(1₊)`. An `E∞` operad `O` acts by
`θ(c; V₁, …, Vₙ) = ι₁(c)V₁ ⊕ ⋯ ⊕ ιₙ(c)Vₙ`, where the `ιᵢ(c) : U → U` are `G`-equivariant linear
isometries, varying continuously with `c`, whose ranges are orthogonal to one another.
See more: Gepner–Meier, On equivariant topological modular forms, p. 20, unnumbered (prose, recalled).
Catalogue: ht-con-equivariant-k-theory. -/
structure EquivariantDirectSumEInfinity (O : Operad.{0}) where
  /-- The operad `O` is `E∞`. -/
  isEInfinity : O.IsEInfinity
  /-- The `O`-action `θ` on the space `ku^{BG}(1₊)`. -/
  alg :
    O.UnbasedAlgebra <| (equivariantKTheory U).obj.obj (plus 1)
  /-- The isometric embedding `ιᵢ(c) : U → U` that places the `i`-th summand in `θ(c; –)`. -/
  incl : ∀ {r : ℕ}, O.ops r → Fin r → U.1.carrier →ₗᵢ[ℂ] U.1.carrier
  /-- Each `ιᵢ(c)` commutes with the action of `G`. -/
  incl_act : ∀ {r : ℕ} (e : O.ops r) (s : Fin r) (y : K) (u : U.1.carrier),
    incl e s (U.1.act y u) = U.1.act y (incl e s u)
  /-- For distinct indices the ranges of `ιᵢ(c)` and `ιⱼ(c)` are orthogonal. -/
  isOrtho_incl : ∀ {r : ℕ} (e : O.ops r) {s t : Fin r}, s ≠ t →
    LinearMap.range (incl e s).toLinearMap ⟂ LinearMap.range (incl e t).toLinearMap
  /-- For every fixed vector `v`, the value `ιᵢ(c)v` is continuous in `c`. -/
  continuous_incl : ∀ {r : ℕ} (s : Fin r) (u : U.1.carrier),
    Continuous fun e : O.ops r => incl e s u
  /-- The action is the direct sum of the embedded subspaces:
  `θ(c; V₁, …, Vₙ) = ι₁(c)V₁ ⊕ ⋯ ⊕ ιₙ(c)Vₙ`. -/
  space_act : ∀ {r : ℕ} (e : O.ops r) (E : Fin r → (equivariantKTheory U).obj.obj (plus 1)),
    (alg.act e E).1.space (some 0) = ⨆ s, ((E s).1.space (some 0)).map (incl e s).toLinearMap

/-- Tensor product as the multiplication of an `E∞`-ring structure on `ku^{BG}(1₊)`, on top of the
direct sum structure. The multiplicative operad acts by `ξ(g; V₁, …, Vₙ) = m(g)(V₁ ⊗ ⋯ ⊗ Vₙ)`, where
the `m(g) : U^{⊗n} → U` are injective `G`-equivariant linear maps varying continuously with `g`, and
`ξ` distributes over `⊕`. Injectivity stands in for being isometric, since Mathlib does not equip
`⨂` with an inner product.
See more: Gepner–Meier, On equivariant topological modular forms, p. 20, unnumbered (prose, recalled).
Catalogue: ht-con-equivariant-k-theory. -/
structure EquivariantTensorEInfinityRing (Q : Operad.EInfinityPair.{0}) extends
    EquivariantDirectSumEInfinity U Q.add where
  /-- The multiplicative operad's action `ξ` on the space `ku^{BG}(1₊)`. -/
  mulAlg :
    Q.mul.UnbasedAlgebra <| (equivariantKTheory U).obj.obj (plus 1)
  /-- The linear map `m(g) : U^{⊗n} → U` that realises the operation `g`. -/
  tensorMap : ∀ {r : ℕ}, Q.mul.ops r → (⨂[ℂ] _ : Fin r, U.1.carrier) →ₗ[ℂ] U.1.carrier
  /-- Every `m(g)` is an injection. -/
  injective_tensorMap : ∀ {r : ℕ} (d : Q.mul.ops r), Function.Injective (tensorMap d)
  /-- Each `m(g)` commutes with `G`, which acts on `U^{⊗n}` diagonally. -/
  tensorMap_act : ∀ {r : ℕ} (d : Q.mul.ops r) (y : K) (z : ⨂[ℂ] _ : Fin r, U.1.carrier),
    tensorMap d (PiTensorProduct.map (fun _ => (U.1.act y).toLinearEquiv.toLinearMap) z) =
      U.1.act y (tensorMap d z)
  /-- For every fixed tensor `t`, the value `m(g)t` is continuous in `g`. -/
  continuous_tensorMap : ∀ {r : ℕ} (z : ⨂[ℂ] _ : Fin r, U.1.carrier),
    Continuous fun d : Q.mul.ops r => tensorMap d z
  /-- The action is the image of the tensor product of the subspaces:
  `ξ(g; V₁, …, Vₙ) = m(g)(V₁ ⊗ ⋯ ⊗ Vₙ)`. -/
  space_mulAct : ∀ {r : ℕ} (d : Q.mul.ops r)
    (E : Fin r → (equivariantKTheory U).obj.obj (plus 1)),
    (mulAlg.act d E).1.space (some 0) = LinearMap.range
      ((tensorMap d).comp (PiTensorProduct.map fun s => ((E s).1.space (some 0)).subtype))
  /-- Distributivity of `ξ` over `θ`, governed by the map `λ` of the operad pair. -/
  act_distrib : ∀ {k l : ℕ} (s : Fin k) (d : Q.mul.ops k) (e : Q.add.ops l)
    (E : Fin k → (equivariantKTheory U).obj.obj (plus 1))
    (F : Fin l → (equivariantKTheory U).obj.obj (plus 1)),
    mulAlg.act d (Function.update E s (alg.act e F)) =
      alg.act (Q.distrib s d e) fun t => mulAlg.act d (Function.update E s (F t))

variable {U}

/-- The `E∞` ring space with underlying space `ku^{BG}(1₊)`, added by `⊕` and multiplied by `⊗`.
See more: Gepner–Meier, On equivariant topological modular forms, p. 20, unnumbered (prose, recalled).
Catalogue: ht-con-equivariant-k-theory. -/
def EquivariantTensorEInfinityRing.toEInfinityRingSpace {Q : Operad.EInfinityPair.{0}}
    (S : EquivariantTensorEInfinityRing U Q) : EInfinityRingSpace Q :=
  ⟨(equivariantKTheory U).obj.obj (plus 1), S.alg, S.mulAlg, S.act_distrib⟩

end GammaSpace
