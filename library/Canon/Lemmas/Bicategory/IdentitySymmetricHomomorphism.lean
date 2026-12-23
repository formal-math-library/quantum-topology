/-
The identity symmetric monoidal homomorphism of a symmetric monoidal bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic
import Canon.Lemmas.Bicategory.IdentityHomomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphismBHA2
import Canon.Lemmas.Bicategory.IdentityHomomorphismHTA2

/-!
# The identity symmetric monoidal homomorphism

Over an arbitrary symmetric monoidal bicategory `M`, with no strictness or commutativity
assumed, the identity data of `M` (identity 1-cells for `χ` and `ι`, unit constraints for `ω`,
`γ`, `δ`, `u`) satisfy (HTA1), (HTA2), (BHA1), (BHA2): `SymMonBicat.idHom M` is a symmetric
monoidal homomorphism `M → M`.
-/

universe w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

namespace SymMonBicat

/-- The identity symmetric monoidal homomorphism of a symmetric monoidal bicategory `M`: the
identity of the underlying bicategory, with identity 1-cells for `χ` and `ι` and unit
constraints for the cells `ω`, `γ`, `δ`, `u`. -/
def idHom (M : SymMonBicat.{w₁, v₁, u₁}) : SymmetricMonoidalHomomorphism M M where
  toPseudofunctor := Pseudofunctor.id M
  χ := SymBicatId.chi M.monoidal.toTensorAssociator
  ι := Bicategory.Equivalence.id M.monoidal.tensorUnit.unit
  ω := SymBicatId.omega
  ω_naturality := SymBicatId.law_omega_naturality
  γ := SymBicatId.gamma
  γ_naturality := SymBicatId.law_gamma_naturality
  δ := SymBicatId.delta
  δ_naturality := SymBicatId.law_delta_naturality
  u A B := idNat (M.sylleptic.braiding.bApp A B)
  u_naturality := SymBicatId.law_u_naturality (Sm := M.symmetric)
  sha1 := SymBicatId.law_sha1 M.symmetric
  hta1 := SymBicatId.monoidalId_hta1 M.monoidal
  hta2 := SymBicatId.monoidalId_hta2 M.monoidal
  bha1 := SymBicatId.braidedId_bha1 (Sm := M.symmetric)
  bha2 := SymBicatId.braidedId_bha2 M.symmetric

/-- The homomorphism under `idHom M` is the identity of the bicategory `M`. -/
theorem idHom_toPseudofunctor (M : SymMonBicat.{w₁, v₁, u₁}) :
    (idHom M).toPseudofunctor = Pseudofunctor.id M :=
  rfl

/-- The component of the tensor transformation `χ` of `idHom M` at `(a, b)` is the identity
1-cell of `a ⊗ b`. -/
theorem idHom_χ_app (M : SymMonBicat.{w₁, v₁, u₁}) (a b : M) :
    (idHom M).χ.hom.app (a, b) = 𝟙 (M.monoidal.tensorObj a b) :=
  rfl

/-- The unit 1-cell `ι` of `idHom M` is the identity 1-cell of the unit object. -/
theorem idHom_ι (M : SymMonBicat.{w₁, v₁, u₁}) :
    (idHom M).ι.hom = 𝟙 M.monoidal.tensorUnit.unit :=
  rfl

end SymMonBicat

end CategoryTheory.Bicategory
