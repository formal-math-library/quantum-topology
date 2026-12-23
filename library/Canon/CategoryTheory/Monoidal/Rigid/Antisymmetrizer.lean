import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.RepresentationTheory.Basic

noncomputable section

open TensorProduct

namespace PiTensorProduct

/-- The action of the symmetric group `S(J)` on the tensor power `V^{⊗J} = ⨂[k] _ : J, V` by
permuting the factors, `σ · (⊗ⱼ vⱼ) = ⊗ⱼ v_{σ⁻¹ j}` (the factor in slot `j` moves to slot `σ j`),
a left action.
See more: V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands
  globale*, p. 102, prose.
Catalogue: nt-def-antisymmetrizer-alternating-idempotent. -/
def permRepresentation (k : Type*) [CommRing k] (J : Type*) (V : Type*) [AddCommGroup V]
    [Module k V] : Representation k (Equiv.Perm J) (⨂[k] _ : J, V) where
  toFun σ := (reindex k (fun _ : J => V) σ).toLinearMap
  map_one' := by
    ext x
    simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe, reindex_tprod,
      Module.End.one_apply]
    rfl
  map_mul' σ τ := by
    ext x
    simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_coe, reindex_tprod,
      Module.End.mul_apply]
    rfl

end PiTensorProduct

namespace Equiv.Perm

/-- The antisymmetrizer `A_J = (1/♯J!) Σ_{σ ∈ S(J)} s(σ) σ` in the group algebra `k[S(J)]` of the
symmetric group of a finite set `J`, over a field `k` of characteristic `0` (the source's standing
assumption, which makes `♯J!` invertible). For `♯J ≤ 1` it is `1`, also when `J` is empty.
See more: V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands
  globale*, p. 102, prose.
Catalogue: nt-def-antisymmetrizer-alternating-idempotent. -/
def antisymmetrizer (k : Type*) [Field k] [CharZero k] (J : Type*) [Fintype J] [DecidableEq J] :
    MonoidAlgebra k (Perm J) :=
  ((Fintype.card J).factorial : k)⁻¹ • ∑ σ : Perm J, MonoidAlgebra.single σ ((sign σ : ℤ) : k)

end Equiv.Perm

namespace PiTensorProduct

/-- The action of the antisymmetrizer `A_J` on the tensor power `V^{⊗J}`, through the permutation
representation: `⊗ⱼ vⱼ ↦ (1/♯J!) Σ_σ s(σ) ⊗ⱼ v_{σ⁻¹ j}`.
See more: V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands
  globale*, p. 102, prose.
Catalogue: nt-def-antisymmetrizer-alternating-idempotent. -/
def antisymmetrize (k : Type*) [Field k] [CharZero k] (J : Type*) [Fintype J] [DecidableEq J]
    (V : Type*) [AddCommGroup V] [Module k V] : Module.End k (⨂[k] _ : J, V) :=
  Representation.asAlgebraHom (permRepresentation k J V) (Equiv.Perm.antisymmetrizer k J)

/-- The identification `V^{⊗({0} ∪ J)} = V ⊗ V^{⊗J}` of the source: the slot `none : Option J`
plays the index `0`, and is moved to the front.
See more: V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands
  globale*, p. 102, prose.
Catalogue: nt-con-the-operator-c-j-t-u-built-from-coevaluation-u-powers-of-t-a. -/
def optionEquivTensor (k : Type*) [CommRing k] (V : Type*) [AddCommGroup V] [Module k V]
    (J : Type*) : (⨂[k] _ : Option J, V) ≃ₗ[k] V ⊗[k] (⨂[k] _ : J, V) :=
  (reindex k (fun _ : Option J => V) (Equiv.optionEquivSumPUnit.{0} J)).trans <|
    (tmulEquiv k V).symm.trans <|
      (TensorProduct.congr (LinearEquiv.refl k _) (subsingletonEquiv PUnit.unit)).trans
        (TensorProduct.comm k _ V)

end PiTensorProduct

namespace Module.End

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- The operator `C_J(T, U) ∈ End(V)` for `T ∈ End(V)` and `U ∈ End(V^{⊗({0} ∪ J)})`, `J` a finite
set, `V` a finite-dimensional `k`-vector space: the composite
`V → V ⊗ (W ⊗ W*) → (V ⊗ W) ⊗ W* → (V ⊗ W) ⊗ W* → V ⊗ (W ⊗ W*) → V`, `W = V^{⊗J}`, of
`Id_V ⊗ δ_W`, the associator, `((Id_V ⊗ T^{⊗J}) ∘ U) ⊗ Id_{W*}` (with `U` read on `V ⊗ W` through
`optionEquivTensor`), the associator, and `Id_V ⊗ ev_W`. The source uses the dual
`(V*)^{⊗J}` of `W` with duality data `(δ_V)^{⊗J}`, `(ev_V)^{⊗J}`; duals of `W` are unique up to a
unique isomorphism compatible with the duality data, so the composite is the same. It is the
trace over the `J` factors only (the factor `V` kept) of `(Id_V ⊗ T^{⊗J}) ∘ U`. `J` may be empty.
See more: V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands
  globale*, p. 102, prose.
Catalogue: nt-con-the-operator-c-j-t-u-built-from-coevaluation-u-powers-of-t-a. -/
def contractTensorPower (J : Type*) [Finite J] (T : Module.End k V)
    (U : Module.End k (⨂[k] _ : Option J, V)) : Module.End k V :=
  (TensorProduct.rid k V).toLinearMap ∘ₗ
    LinearMap.lTensor V (contractRight k (⨂[k] _ : J, V)) ∘ₗ
    (TensorProduct.assoc k V (⨂[k] _ : J, V) (Module.Dual k (⨂[k] _ : J, V))).toLinearMap ∘ₗ
    LinearMap.rTensor (Module.Dual k (⨂[k] _ : J, V))
      (LinearMap.lTensor V (PiTensorProduct.map fun _ : J => T) ∘ₗ
        (PiTensorProduct.optionEquivTensor k V J).conj U) ∘ₗ
    (TensorProduct.assoc k V (⨂[k] _ : J, V) (Module.Dual k (⨂[k] _ : J, V))).symm.toLinearMap ∘ₗ
    LinearMap.lTensor V (coevaluation k (⨂[k] _ : J, V)) ∘ₗ
    (TensorProduct.rid k V).symm.toLinearMap

end Module.End
