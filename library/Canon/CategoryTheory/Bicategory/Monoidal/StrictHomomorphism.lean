/-
Strict symmetric monoidal homomorphisms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic

/-!
# Strict symmetric monoidal homomorphisms

* `SymmetricMonoidalHomomorphism.IsStrict H`: a symmetric monoidal homomorphism that preserves
  the structure on the nose.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

/-- A symmetric monoidal homomorphism `H = (H, χ, ι, ω, γ, δ, u)` is *strict* if `H` is a strict
homomorphism of bicategories, `χ` and `ι` are identities, and `ω`, `γ`, `δ`, `u` are the
canonical coherence cells, each written as a square whose two vertical sides are identified with
equalities of objects. So a strict homomorphism carries the tensor product, the unit, the
associator, the unitors and the braiding of `M` to those of `M′` on the nose.

See more: schommer-pries-thesis-2d-extended-tqft p.118
See more: schommer-pries-thesis-2d-extended-tqft p.119
See more: schommer-pries-thesis-2d-extended-tqft p.118
Convention: `u` being an identity is read as the coherence cell between the two composites with identity components of `χ`; the chosen adjoint inverses of `χ` and `ι` are not constrained. -/
structure IsStrict (H : SymmetricMonoidalHomomorphism M M') : Prop where
  /-- The unit constraints of `H` are identities. -/
  mapId_eq (a : M) : ∃ h, H.mapId a = eqToIso h
  /-- The composition constraints of `H` are identities. -/
  mapComp_eq {a b c : M} (f : a ⟶ b) (g : b ⟶ c) : ∃ h, H.mapComp f g = eqToIso h
  /-- `H` preserves the tensor product of objects. -/
  tensor_obj (A B : M) :
    M'.monoidal.tensorObj (H.obj A) (H.obj B) = H.obj (M.monoidal.tensorObj A B)
  /-- `χ_{A,B}` is an identity 1-cell. -/
  χ_app (A B : M) : H.χ.hom.app (A, B) = eqToHom (tensor_obj A B)
  /-- The naturality cell of `χ` is the coherence cell, so `H(f ⊗ g)` is `Hf ⊗ Hg`. -/
  χ_naturality {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    IsTransportSquare (tensor_obj A B) (tensor_obj A' B') (eqToIso (χ_app A B))
      (eqToIso (χ_app A' B')) (tensorComparisonNat H.χ.hom f g)
  /-- `H` preserves the unit object. -/
  unit_obj : M'.monoidal.tensorUnit.unit = H.obj M.monoidal.tensorUnit.unit
  /-- `ι` is an identity 1-cell. -/
  ι_hom : H.ι.hom = eqToHom unit_obj
  /-- `u_{A,B}` is the coherence cell, so `H` carries the braiding to the braiding. -/
  u_eq (A B : M) : IsTransportSquare (tensor_obj A B) (tensor_obj B A) (eqToIso (χ_app A B))
    (eqToIso (χ_app B A)) (H.u A B)
  /-- `ω_{A,B,C}` is the coherence cell, so `H` carries the associator to the associator. -/
  ω_eq (A B C : M) : IsTransportSquare
    ((congrArg (M'.monoidal.tensorObj · (H.obj C)) (tensor_obj A B)).trans
      (tensor_obj (M.monoidal.tensorObj A B) C))
    ((congrArg (M'.monoidal.tensorObj (H.obj A) ·) (tensor_obj B C)).trans
      (tensor_obj A (M.monoidal.tensorObj B C)))
    (whiskerRightIso (M'.monoidal.tensorHomIso (eqToIso (χ_app A B)) (Iso.refl _) ≪≫
        M'.monoidal.tensorEqToHomLeft (tensor_obj A B) _) _ ≪≫
      whiskerLeftIso _ (eqToIso (χ_app _ C)) ≪≫ (eqToHomTransIso _ _).symm)
    (whiskerRightIso (M'.monoidal.tensorHomIso (Iso.refl _) (eqToIso (χ_app B C)) ≪≫
        M'.monoidal.tensorEqToHomRight _ (tensor_obj B C)) _ ≪≫
      whiskerLeftIso _ (eqToIso (χ_app A _)) ≪≫ (eqToHomTransIso _ _).symm)
    ((H.ω A B C).symm ≪≫ (α_ _ _ _).symm)
  /-- `γ_A` is the coherence cell, so `H` carries the left unitor to the left unitor. -/
  γ_eq (A : M) : IsTransportSquare
    ((congrArg (M'.monoidal.tensorObj · (H.obj A)) unit_obj).trans
      (tensor_obj M.monoidal.tensorUnit.unit A)) rfl
    (whiskerRightIso (M'.monoidal.tensorHomIso (eqToIso ι_hom) (Iso.refl _) ≪≫
        M'.monoidal.tensorEqToHomLeft unit_obj _) _ ≪≫
      whiskerLeftIso _ (eqToIso (χ_app M.monoidal.tensorUnit.unit A)) ≪≫
      (eqToHomTransIso _ _).symm)
    (eqToIso (eqToHom_refl _ _).symm)
    (ρ_ _ ≪≫ H.γ A ≪≫ (α_ _ _ _).symm)
  /-- `δ_A` is the coherence cell, so `H` carries the right unitor to the right unitor. -/
  δ_eq (A : M) : IsTransportSquare
    ((congrArg (M'.monoidal.tensorObj (H.obj A) ·) unit_obj).trans
      (tensor_obj A M.monoidal.tensorUnit.unit)) rfl
    (whiskerRightIso (M'.monoidal.tensorHomIso (Iso.refl _) (eqToIso ι_hom) ≪≫
        M'.monoidal.tensorEqToHomRight _ unit_obj) _ ≪≫
      whiskerLeftIso _ (eqToIso (χ_app A M.monoidal.tensorUnit.unit)) ≪≫
      (eqToHomTransIso _ _).symm)
    (eqToIso (eqToHom_refl _ _).symm)
    (ρ_ _ ≪≫ (H.δ A).symm ≪≫ (α_ _ _ _).symm)

end CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism
