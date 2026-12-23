/-
Symmetric monoidal transformations with equivalences as components have inverses in the
bicategory of symmetric monoidal homomorphisms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomBicategory
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport

/-!
# Inverses in `SymBicat(M, M′)`

A symmetric monoidal transformation whose components are equivalences has an inverse symmetric
monoidal transformation up to invertible symmetric monoidal modifications.

* `SymmetricMonoidalTransformation.exists_inverse`: the inverse and the two modifications.
* `SymmetricMonoidalTransformation.isEquivalence_iff_isPseudonaturalEquivalence`: the
  equivalences of `SymBicat(M, M′)` are exactly the transformations with equivalences as
  components.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

namespace SymmetricMonoidalTransformation

variable {H₁ H₂ : SymmetricMonoidalHomomorphism M M'}

/-- A symmetric monoidal transformation with equivalences as components has a right inverse up
to an invertible symmetric monoidal modification, again with equivalences as components. -/
theorem exists_rightInverse (θ : SymmetricMonoidalTransformation H₁ H₂)
    (hθ : ∀ a, Bicategory.IsEquivalence (θ.app a)) :
    ∃ ψ : SymmetricMonoidalTransformation H₂ H₁, Nonempty (𝟙 H₁ ≅ θ ≫ ψ) ∧
      ∀ a, Bicategory.IsEquivalence (ψ.app a) := by
  obtain ⟨ψ, e, ht, hu, hψ⟩ :=
    SymBicatGeneral.exists_rightInverse θ.toMonoidalTransformationData hθ
  have h := SymBicatGeneral.isMonoidalTransformation_of_comp θ.toMonoidalTransformationData hθ ψ
    ⟨θ.mbta1, θ.mbta2, θ.mbta3⟩
    (e.isMonoidalTransformation ht hu (SymBicatGeneral.isMonoidalTransformation_idMTD _))
  have hb := SymBicatGeneral.bta1_of_comp (Sm := M.symmetric) (Sm' := M'.symmetric)
    (H₁ := H₁.toSyllepticMonoidalHomomorphismData) (H₂ := H₂.toSyllepticMonoidalHomomorphismData)
    (H₃ := H₁.toSyllepticMonoidalHomomorphismData) θ.toBraidedMonoidalTransformationData hθ ψ
    (e.bta1 ht (SymBicatGeneral.law_id_bta1 (Sm := M.symmetric) (Sm' := M'.symmetric)
      H₁.toSyllepticMonoidalHomomorphismData))
  let ψ' : SymmetricMonoidalTransformation H₂ H₁ :=
    { toStrongTrans := ψ.toStrongTrans
      tensorMod := ψ.tensorMod
      tensorMod_naturality := ψ.tensorMod_naturality
      unitMod := ψ.unitMod
      mbta1 := h.mbta1
      mbta2 := h.mbta2
      mbta3 := h.mbta3
      bta1 := hb }
  exact ⟨ψ',
    ⟨@Iso.mk _ (SymMonBicat.homCategory H₁ H₁) (SymmetricMonoidalTransformation.id H₁) (θ.vcomp ψ')
      ⟨e.hom.as, ht, hu⟩
      ⟨e.inv.as, SymBicatGeneral.law_inv_tensor_comm e ht,
        SymBicatGeneral.law_inv_unit_comm e hu⟩
      (SymMonBicat.modification_ext fun a => congrArg (fun m => m.as.app a) e.hom_inv_id)
      (SymMonBicat.modification_ext fun a => congrArg (fun m => m.as.app a) e.inv_hom_id)⟩, hψ⟩

/-- A symmetric monoidal transformation with equivalences as components has an inverse up to
invertible symmetric monoidal modifications. -/
theorem exists_inverse (θ : SymmetricMonoidalTransformation H₁ H₂)
    (hθ : ∀ a, Bicategory.IsEquivalence (θ.app a)) :
    ∃ ψ : SymmetricMonoidalTransformation H₂ H₁,
      Nonempty (𝟙 H₁ ≅ θ ≫ ψ) ∧ Nonempty (ψ ≫ θ ≅ 𝟙 H₂) := by
  obtain ⟨ψ, ⟨η⟩, hψ⟩ := exists_rightInverse θ hθ
  obtain ⟨φ, ⟨η'⟩, -⟩ := exists_rightInverse ψ hψ
  let θ₀ : H₁ ⟶ H₂ := θ
  let ψ₀ : H₂ ⟶ H₁ := ψ
  let φ₀ : H₁ ⟶ H₂ := φ
  let i : θ₀ ≅ φ₀ := (ρ_ θ₀).symm ≪≫ whiskerLeftIso θ₀ η' ≪≫ (α_ θ₀ ψ₀ φ₀).symm ≪≫
    whiskerRightIso (η : 𝟙 H₁ ≅ θ₀ ≫ ψ₀).symm φ₀ ≪≫ λ_ φ₀
  exact ⟨ψ, ⟨η⟩, ⟨whiskerLeftIso ψ₀ i ≪≫ (η' : 𝟙 H₂ ≅ ψ₀ ≫ φ₀).symm⟩⟩

/-- A symmetric monoidal transformation is an equivalence 1-cell of `SymBicat(M, M′)` exactly
when its underlying transformation is a pseudonatural equivalence. -/
theorem isEquivalence_iff_isPseudonaturalEquivalence (θ : SymmetricMonoidalTransformation H₁ H₂) :
    Bicategory.IsEquivalence (show H₁ ⟶ H₂ from θ) ↔
      θ.toStrongTrans.IsPseudonaturalEquivalence := by
  constructor
  · rintro ⟨ψ, ⟨η⟩, ⟨ε⟩⟩ a
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := θ.app a) (g := ψ.app a)
      { hom := η.hom.app a
        inv := η.inv.app a
        hom_inv_id := congrArg (fun m => m.app a) η.hom_inv_id
        inv_hom_id := congrArg (fun m => m.app a) η.inv_hom_id }
      { hom := ε.hom.app a
        inv := ε.inv.app a
        hom_inv_id := congrArg (fun m => m.app a) ε.hom_inv_id
        inv_hom_id := congrArg (fun m => m.app a) ε.inv_hom_id }, rfl⟩
  · exact fun h => exists_inverse θ fun a => (h a).elim fun e he =>
      he ▸ ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩

end SymmetricMonoidalTransformation

end CategoryTheory.Bicategory
