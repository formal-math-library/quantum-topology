import Canon.AlgebraicGeometry.EtaleCohomology.Cycle

universe u

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme.RatEllAdicSheaf

variable {X : Scheme.{u}} {ℓ : ℕ} [Fact ℓ.Prime]

/-- Compactly supported `ℓ`-adic cohomology `Hʳ_c(X, ℱ)` of a `ℚ_ℓ`-sheaf `ℱ = (Fₙ) ⊗ ℚ_ℓ` on a
`k`-scheme `X` (structure map `j ≫ g`): `ℚ_ℓ ⊗_{ℤ_ℓ} lim_n Hʳ(X̄_ét, j_! Fₙ)` for a completion
`j : X ↪ X̄` over `k`, a `ℚ_ℓ`-vector space through the left factor. Its `n`th term is
`Hom.etaleCohomologyCompactSupport j g rfl r` at `Fₙ`; for the constant sheaf `ℚ_ℓ` it is the
`Scheme.compactSupportCohomology`, and `Hʳ(X, ℱ)` is `RatEllAdicSheaf.cohomology`.
See more: deligne-weil-1, (1.10).
Catalogue: nt-def-l-adic-cohomology-with-coefficients-in-a-q-l-sheaf. -/
def compactSupportCohomology (F : X.RatEllAdicSheaf ℓ) {k : Type u} [Field k] {Y : Scheme.{u}}
    (j : X ⟶ Y) (g : Y ⟶ Spec (.of k)) [IsOpenImmersion j] [IsCompletion j g]
    [∀ P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, j.etaleCompose.op.HasLeftKanExtension P] (r : ℕ) :
    ModuleCat.{u} ℚ_[ℓ] :=
  ModuleCat.of ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] F.toEllAdicSheaf.compactSupportCohomology j g r)

end AlgebraicGeometry.Scheme.RatEllAdicSheaf
