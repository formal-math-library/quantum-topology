/-
Symmetric monoidal transformations with equivalences as components are the equivalences of the
bicategory of symmetric monoidal homomorphisms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricWhiskering
import Canon.Lemmas.Bicategory.SymBicatInverse

/-!
# Equivalences in `SymBicat(M, M′)`

Consequences of the criterion of `Canon.Lemmas.Bicategory.SymBicatInverse`: the equivalences
of `SymBicat(M, M′)` are the transformations with equivalences as components.

* `SymmetricMonoidalTransformation.isEquivalence_id`,
  `SymmetricMonoidalTransformation.IsEquivalence.vcomp`: identities and composites.
* `SymmetricMonoidalHomomorphism.isEquivalentTo_iff_equivalent`,
  `SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo`: equivalence of homomorphisms is
  equivalence of objects of `SymBicat(M, M′)`, and is an equivalence relation.
* `SymmetricMonoidalHomomorphism.IsEquivalentTo.comp_congr`,
  `SymmetricMonoidalHomomorphism.isEquivalence_iff_exists_equivalent`,
  `SymmetricMonoidalHomomorphism.IsEquivalence.of_isEquivalentTo`: composition respects
  equivalence, and equivalences of symmetric monoidal bicategories are invariant under it.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

namespace SymmetricMonoidalTransformation

variable {H₁ H₂ H₃ : SymmetricMonoidalHomomorphism M M'}

/-- The identity symmetric monoidal transformation is an equivalence. -/
theorem isEquivalence_id (H : SymmetricMonoidalHomomorphism M M') :
    (SymmetricMonoidalTransformation.id H).IsEquivalence :=
  Bicategory.IsEquivalence.id H

/-- A composite of symmetric monoidal pseudonatural equivalences is one. -/
theorem IsEquivalence.vcomp {θ : SymmetricMonoidalTransformation H₁ H₂}
    {θ' : SymmetricMonoidalTransformation H₂ H₃} (h : θ.IsEquivalence) (h' : θ'.IsEquivalence) :
    (θ.vcomp θ').IsEquivalence :=
  Bicategory.IsEquivalence.comp h h'

end SymmetricMonoidalTransformation

namespace SymmetricMonoidalHomomorphism

open SymmetricMonoidalTransformation

/-- Two symmetric monoidal homomorphisms are equivalent exactly when they are equivalent objects
of `SymBicat(M, M′)`. -/
theorem isEquivalentTo_iff_equivalent (H₁ H₂ : SymmetricMonoidalHomomorphism M M') :
    H₁.IsEquivalentTo H₂ ↔
      Bicategory.Equivalent (SymmetricMonoidalHomomorphism M M') H₁ H₂ :=
  Iff.rfl

/-- Equivalence of symmetric monoidal homomorphisms is an equivalence relation. -/
theorem equivalence_isEquivalentTo :
    _root_.Equivalence (IsEquivalentTo : SymmetricMonoidalHomomorphism M M' → _ → Prop) where
  refl H := ⟨_, SymmetricMonoidalTransformation.isEquivalence_id H⟩
  symm := by
    rintro H₁ H₂ ⟨θ, h⟩
    obtain ⟨ψ, ⟨η⟩, ⟨ε⟩⟩ := h
    exact ⟨ψ, θ, ⟨ε.symm⟩, ⟨η.symm⟩⟩
  trans := by
    rintro H₁ H₂ H₃ ⟨θ, h⟩ ⟨θ', h'⟩
    exact ⟨θ.vcomp θ', h.vcomp h'⟩

/-- Composition of symmetric monoidal homomorphisms respects equivalence in both arguments. -/
theorem IsEquivalentTo.comp_congr {M'' : SymMonBicat.{w₃, v₃, u₃}}
    {H H' : SymmetricMonoidalHomomorphism M M'} {K K' : SymmetricMonoidalHomomorphism M' M''}
    (h : H.IsEquivalentTo H') (k : K.IsEquivalentTo K') :
    (H.comp K).IsEquivalentTo (H'.comp K') := by
  obtain ⟨θ, ψ, ⟨η⟩, ⟨ε⟩⟩ := (isEquivalentTo_iff_equivalent H H').1 h
  obtain ⟨θ', ψ', ⟨η'⟩, ⟨ε'⟩⟩ := (isEquivalentTo_iff_equivalent K K').1 k
  exact (isEquivalentTo_iff_equivalent _ _).2 ⟨_, SymBicatGeneral.isEquivalence_pseudofunctor_map
    (SymMonBicat.composition M M' M'') (a := (H, K)) (b := (H', K')) (f := (θ, θ'))
    ⟨(ψ, ψ'), ⟨Iso.prod η η'⟩, ⟨Iso.prod ε ε'⟩⟩⟩

/-- An equivalence of symmetric monoidal bicategories is a homomorphism with an inverse up to
equivalence in the bicategories `SymBicat(M, M)` and `SymBicat(M′, M′)`. -/
theorem isEquivalence_iff_exists_equivalent (H : SymmetricMonoidalHomomorphism M M') :
    H.IsEquivalence ↔ ∃ F : SymmetricMonoidalHomomorphism M' M,
      Bicategory.Equivalent (SymmetricMonoidalHomomorphism M M) (H.comp F)
          (SymMonBicat.idHom M) ∧
        Bicategory.Equivalent (SymmetricMonoidalHomomorphism M' M') (F.comp H)
          (SymMonBicat.idHom M') := by
  simp only [← isEquivalentTo_iff_equivalent]
  rfl

/-- A homomorphism equivalent to an equivalence of symmetric monoidal bicategories is one. -/
theorem IsEquivalence.of_isEquivalentTo {H H' : SymmetricMonoidalHomomorphism M M'}
    (h : H.IsEquivalence) (e : H.IsEquivalentTo H') : H'.IsEquivalence := by
  obtain ⟨F, h₁, h₂⟩ := h
  have e' := equivalence_isEquivalentTo.symm e
  exact ⟨F, equivalence_isEquivalentTo.trans
      (e'.comp_congr (equivalence_isEquivalentTo.refl F)) h₁,
    equivalence_isEquivalentTo.trans
      ((equivalence_isEquivalentTo.refl F).comp_congr e') h₂⟩

end SymmetricMonoidalHomomorphism

end CategoryTheory.Bicategory
