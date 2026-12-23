import Canon.Bridge.Proofs.KZ.FormalClause

/-!
# The deformation of a module is unique

Two deformations to the h-adic quantum group of a module of finite dimension of a simple Lie
algebra are isomorphic.

## Main results

* `Bridge.KZ.nonempty_iso_of_isDeformation`: the isomorphism.
-/

noncomputable section

open LieAlgebra QuantumGroup PowerSeries CategoryTheory

namespace Bridge.KZ

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g] [IsSimple ℂ g] {H : LieSubalgebra ℂ g} {b : LieAlgebra.Basis ι H}
  {C : CartanDatum ι} {B : LinearMap.BilinForm ℂ g} (hB : IsDefiningForm b C B)
  {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
  [FiniteDimensional ℂ V] [IsCartanForm ((1 / 2 : ℂ) • H.dualForm B) b.baseSupp]

open SimpleLie

include hB

/-- **Two deformations of a module are isomorphic.** With `Bridge.KZ.exists_isDeformation` every
module has exactly one deformation to the h-adic quantum group, up to isomorphism. -/
theorem nonempty_iso_of_isDeformation
    {M M' : HadicWeightRep ⊤ ((1 / 2 : ℂ) • H.dualForm B) b.baseSupp}
    {π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V} {π' : M'.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V}
    (hπ : M.IsDeformation b V π) (hπ' : M'.IsDeformation b V π') : Nonempty (M ≅ M') := by
  let e := (Fintype.equivFin ι).symm
  have hD := isFiniteType_datum e hB.1
  obtain ⟨V', _, _, _, _, _, ψ, hψ, -⟩ := exists_isModuleMatch e hB.1 V
  have hm := isRootMatch e hB
  have := hm.fact_root_mem
  have hΛ := mem_range_weightMap e hB.1 hψ M π hπ
  have hΛ' := mem_range_weightMap e hB.1 hψ M' π' hπ'
  obtain ⟨f⟩ := (hm.isQuantumDeformation hψ hD (HadicWeight.withWeights M hΛ) π hπ).nonempty_iso
    (hm.isQuantumDeformation hψ hD (HadicWeight.withWeights M' hΛ') π' hπ')
  let i := hm.fullyFaithful.preimageIso f
  have h₁ : i.inv.hom ∘ₗ i.hom.hom = LinearMap.id := congrArg HadicWeightRep.Hom.hom i.hom_inv_id
  have h₂ : i.hom.hom ∘ₗ i.inv.hom = LinearMap.id := congrArg HadicWeightRep.Hom.hom i.inv_hom_id
  exact ⟨⟨⟨i.hom.hom, i.hom.comm_H, i.hom.comm_E, i.hom.comm_F⟩,
    ⟨i.inv.hom, i.inv.comm_H, i.inv.comm_E, i.inv.comm_F⟩, HadicWeightRep.Hom.ext h₁,
    HadicWeightRep.Hom.ext h₂⟩⟩

end Bridge.KZ
