import Canon.AlgebraicGeometry.Adic.ProEtale.DeRham

universe u

open TensorProduct

noncomputable section

namespace PeriodSheaf

open ComplementaryLemmas

variable (p : ℕ) {W A Ainf O Ω : Type u} [CommRing W] [CommRing A] [Algebra W A] [CommRing Ainf]
  [Algebra W Ainf] [CommRing O] [Algebra W O] [IsAdicComplete (Ideal.span {(p : O)}) O]
  [AddCommGroup Ω] [Module A Ω] [Module W Ω] [IsScalarTower W A Ω]

/-- The auxiliary `B_dR⁺`-local system `M₀` of a filtered `O_X`-module with integrable connection
`(E, ∇, Fil^•)`, on an affinoid perfectoid `U`: the horizontal sections
`M₀ = (OB_dR⁺ ⊗_{O_X} E)^{∇ = 0}` of `𝕄₀ = OB_dR⁺ ⊗_{O_X} E` with the connection
`∇_{𝕄₀} = ∇_{OB_dR⁺} ⊗ 1 + 1 ⊗ ∇` (`connectionTensor`); the filtration is not used, so `M₀` need
not match any filtration. By Theorem 7.2 it is a `B_dR⁺`-local system with
`𝕄₀ ≅ M₀ ⊗_{B_dR⁺} OB_dR⁺`. For `E = 0` it is `0`.
See more: scholze-padic-hodge-rigid, p. 43, prose (within the proof of Theorem 7.6).
Catalogue: nt-con-the-auxiliary-b-dr-local-system-m0-associated-to-e-with-the. -/
def auxLocalSystem (ι : A →ₐ[W] O) (θ : Ainf →ₐ[W] O) {d : Derivation W A Ω} {E : Type u}
    [AddCommGroup E] [Module (Localization.Away (p : A)) E]
    (F : Module.FilteredConnection (derivationInvertP p d) E) :
    AddSubgroup (OBdRPlus p ι θ ⊗[Localization.Away (p : A)] E) :=
  deRhamLattice p ι θ d F.toFun F.leibniz

end PeriodSheaf
