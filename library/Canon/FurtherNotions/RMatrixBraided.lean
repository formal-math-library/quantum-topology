/-
The braided category of representations of the h-adic quantum group.
-/
import Canon.Lemmas.FurtherTheory.FockRosly.UniversalBraiding
import Canon.Lemmas.FurtherTheory.HadicRep.Braiding

/-!
# The braided category of representations of the h-adic quantum group

The weight representations of finite rank of the h-adic quantum group of a Cartan datum are a
braided category by the universal R-matrix. The values of the braiding determine it, and it exists
for every datum. It extends in one way to the locally finite representations, which are spanned by
images of those of finite rank.

## Main definitions

* `FurtherNotions.IsInducedBraiding b op op' σ`: the braiding `σ` of two locally finite representations
  is induced by the braided structure `b` on the representations of finite rank.
* `FurtherNotions.rMatrixBraided Λ B α`: the braided structure of the universal R-matrix.

## Main results

* `FurtherNotions.isRMatrixBraiding_braiding`: its braidings are those of the universal R-matrix.
* `FurtherNotions.existsUnique_isInducedBraiding`: the braidings of locally finite representations.
-/

open PowerSeries CategoryTheory TensorProduct QuantumGroup QuantumGroup.HadicWeightRep FurtherTheory
  FurtherTheory.FockRosly

noncomputable section

namespace FurtherNotions

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

section Induced

variable {M N : Type} [AddCommGroup M] [Module ℂ⟦X⟧ M] [AddCommGroup N] [Module ℂ⟦X⟧ N]
  {op : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ M} {op' : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ N}

variable (op op') in
/-- The braiding `σ` of two representations, on which the generators of the quantum group act by
`op` and `op'`, is that of `b` on the images of the representations of finite rank. -/
def IsInducedBraiding (b : BraidedCategory (HadicWeightRep Λ B α))
    (σ : M ⊗[ℂ⟦X⟧] N ≃ₗ[ℂ⟦X⟧] N ⊗[ℂ⟦X⟧] M) : Prop :=
  ∀ (U V : HadicWeightRep Λ B α) (u : U.M →ₗ[ℂ⟦X⟧] M) (v : V.M →ₗ[ℂ⟦X⟧] N),
    IsEquivariant op U u → IsEquivariant op' V v → ∀ z : U.M ⊗[ℂ⟦X⟧] V.M,
      σ (TensorProduct.map u v z) = TensorProduct.map v u ((b.braiding U V).hom.hom z)

/-- Two locally finite representations have exactly one induced braiding. -/
theorem existsUnique_isInducedBraiding (b : BraidedCategory (HadicWeightRep Λ B α))
    (h : IsHadicRep Λ B α op) (h' : IsHadicRep Λ B α op') :
    ∃! σ : M ⊗[ℂ⟦X⟧] N ≃ₗ[ℂ⟦X⟧] N ⊗[ℂ⟦X⟧] M, IsInducedBraiding op op' b σ := by
  let P : HadicRep Λ B α := ⟨M, op, h⟩
  let Q : HadicRep Λ B α := ⟨N, op', h'⟩
  refine ⟨LinearEquiv.ofLinearMap (HadicRep.swap P Q) (HadicRep.unswap P Q)
    (HadicRep.swap_unswap P Q) (HadicRep.unswap_swap P Q), fun U V u v hu hv z =>
      HadicRep.swap_map (M := P) (N := Q) hu hv z, fun σ hσ => LinearEquiv.toLinearMap_injective ?_⟩
  exact h.hom_ext₂ h' fun U V u v hu hv x y => (hσ U V u v hu hv (x ⊗ₜ y)).trans
    (HadicRep.swap_map (M := P) (N := Q) hu hv (x ⊗ₜ y)).symm

end Induced

/-- The braiding `b` of the representations of finite rank is that of the universal R-matrix, and
any two locally finite representations have exactly one braiding that it induces. -/
def IsRMatrixBraided (b : BraidedCategory (HadicWeightRep Λ B α)) : Prop :=
  (∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (b.braiding M N).hom) ∧
    ∀ {M N : Type} [AddCommGroup M] [Module ℂ⟦X⟧ M] [AddCommGroup N] [Module ℂ⟦X⟧ N]
      (op : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ M) (op' : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ N),
      IsHadicRep Λ B α op → IsHadicRep Λ B α op' →
        ∃! σ : M ⊗[ℂ⟦X⟧] N ≃ₗ[ℂ⟦X⟧] N ⊗[ℂ⟦X⟧] M, IsInducedBraiding op op' b σ

variable (Λ B α)

/-- Exactly one braided structure is that of the universal R-matrix. -/
theorem existsUnique_isRMatrixBraided :
    ∃! b : BraidedCategory (HadicWeightRep Λ B α), IsRMatrixBraided b := by
  obtain ⟨b, hb, hu⟩ := existsUnique_braidedCategory Λ B α
  exact ⟨b, ⟨hb, fun _ _ => existsUnique_isInducedBraiding b⟩, fun c hc => hu c hc.1⟩

/-- The **braided tensor category `Rep_ħ G`**: the braiding is `v ⊗ w ↦ flip (R (v ⊗ w))` for the
universal R-matrix `R = q ^ t (1 + ∑ c E ⋯ E ⊗ F ⋯ F)` of `U_ħ(𝔤)`, a series in the Serre generators
with the same coefficients `c` for all representations, and no other braided structure has such an
R-matrix: `FurtherNotions.eq_rMatrixBraided_iff_flip`. For semisimple `𝔤`, by
`FurtherNotions.braiding_eq_comm_rMatrix`, this `R` is Drinfeld's universal R-matrix in
`U_ħ(𝔤) ⊗̂ U_ħ(𝔤)`. The representations here are those of finite rank of the h-adic quantum group;
the braiding extends in one way to a braided structure on all locally finite ones
(`FurtherNotions.existsUnique_hadicRep_braidedCategory`).

See more: bzbj-integrating-quantum-groups p.41 ; bzbj-integrating-quantum-groups p.50 ; bzbj-integrating-quantum-groups p.42
Convention: `H` is `U_ħ(𝔤)`, as for `Rep_ħ G` on p. 50; `R`, with the leading factor `q ^ (λ, μ)`, acts before the flip; the objects are the representations of finite rank over `ℂ⟦ħ⟧` with weights in `Λ`, and `q = exp ħ` for the form `B`; those of the source are unions of them, with the induced braiding. -/
@[reducible]
def rMatrixBraided : BraidedCategory (HadicWeightRep Λ B α) :=
  (existsUnique_isRMatrixBraided Λ B α).exists.choose

/-- The braidings are those of the universal R-matrix. -/
theorem isRMatrixBraiding_braiding (M N : HadicWeightRep Λ B α) :
    IsRMatrixBraiding ((rMatrixBraided Λ B α).braiding M N).hom :=
  (existsUnique_isRMatrixBraided Λ B α).exists.choose_spec.1 M N

end FurtherNotions
