import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# Laws of modifications of a symmetric monoidal bicategory given by equal components

The modification laws of a pentagonator, of 2-unitors, of hexagonators and of a syllepsis hold for
any components equal to those of one over equal structure maps.

## Main results

* `CobordismLow.Pentagonator.naturality_of_heq` and the like.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CobordismLow

variable {M : Type u} [Bicategory.{w, v} M] {S S' : TensorAssociator M}

open TensorAssociator in
/-- The law of a pentagonator holds for equal components over an equal associator. -/
theorem Pentagonator.naturality_of_heq (π : Pentagonator S') (hS : S' = S)
    {app : ∀ A B C D : M, S.tensorHom (S.assocApp A B C) (𝟙 D) ≫
      S.assocApp A (S.tensorObj B C) D ≫ S.tensorHom (𝟙 A) (S.assocApp B C D) ≅
        S.assocApp (S.tensorObj A B) C D ≫ S.assocApp A B (S.tensorObj C D)}
    (h : π.app ≍ app) {A B C D A' B' C' D' : M} (f : A ⟶ A') (g : B ⟶ B') (k : C ⟶ C')
    (l : D ⟶ D') :
    S.tensorHom (S.tensorHom (S.tensorHom f g) k) l ◁ (app A' B' C' D').hom ≫
        (S.pentagonTargetNat f g k l).hom =
      (S.pentagonSourceNat f g k l).hom ≫
        (app A B C D).hom ▷ S.tensorHom f (S.tensorHom g (S.tensorHom k l)) := by
  subst hS
  cases h
  exact π.naturality f g k l

/-- Pentagonators with equal components over equal associators are equal. -/
theorem Pentagonator.heq_of_app (π : Pentagonator S') (π' : Pentagonator S) (hS : S' = S)
    (h : π.app ≍ π'.app) : π ≍ π' := by
  subst hS
  obtain ⟨a, _⟩ := π
  obtain ⟨b, _⟩ := π'
  cases h
  rfl

/-- The associahedron passes to an equal pentagonator. -/
theorem Pentagonator.associahedron_of_heq {π : Pentagonator S'} {π' : Pentagonator S}
    (hS : S' = S) (h : π ≍ π') (H : π.Associahedron) : π'.Associahedron := by
  subst hS
  cases h
  exact H

section Units

variable {U' : TensorUnit S'} {U : TensorUnit S}

open TensorAssociator TensorUnit in
/-- The law of a left 2-unitor holds for equal components over an equal unit. -/
theorem TwoUnitors.left_naturality_of_heq (ν : TwoUnitors U') (hS : S' = S) (hU : U' ≍ U)
    {app : ∀ A B : M, S.assocApp U.unit A B ≫ U.lApp (S.tensorObj A B) ≅
      S.tensorHom (U.lApp A) (𝟙 B)}
    (h : ν.leftApp ≍ app) {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S.tensorHom (S.tensorHom (𝟙 U.unit) f) g ◁ (app A' B').hom ≫
        (S.tensorNat (U.lNat f) (idNat g)).hom =
      (pasteNat (S.assocNat (𝟙 U.unit) f g) (U.lNat (S.tensorHom f g))).hom ≫
        (app A B).hom ▷ S.tensorHom f g := by
  subst hS
  cases hU
  cases h
  exact ν.left_naturality f g

open TensorAssociator TensorUnit in
/-- The law of a middle 2-unitor holds for equal components over an equal unit. -/
theorem TwoUnitors.middle_naturality_of_heq (ν : TwoUnitors U') (hS : S' = S) (hU : U' ≍ U)
    {app : ∀ A B : M, S.assocApp A U.unit B ≫ S.tensorHom (𝟙 A) (U.lApp B) ≅
      S.tensorHom (U.rApp A) (𝟙 B)}
    (h : ν.middleApp ≍ app) {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S.tensorHom (S.tensorHom f (𝟙 U.unit)) g ◁ (app A' B').hom ≫
        (S.tensorNat (U.rNat f) (idNat g)).hom =
      (pasteNat (S.assocNat f (𝟙 U.unit) g) (S.tensorNat (idNat f) (U.lNat g))).hom ≫
        (app A B).hom ▷ S.tensorHom f g := by
  subst hS
  cases hU
  cases h
  exact ν.middle_naturality f g

open TensorAssociator TensorUnit in
/-- The law of a right 2-unitor holds for equal components over an equal unit. -/
theorem TwoUnitors.right_naturality_of_heq (ν : TwoUnitors U') (hS : S' = S) (hU : U' ≍ U)
    {app : ∀ A B : M, S.assocApp A B U.unit ≫ S.tensorHom (𝟙 A) (U.rApp B) ≅
      U.rApp (S.tensorObj A B)}
    (h : ν.rightApp ≍ app) {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S.tensorHom (S.tensorHom f g) (𝟙 U.unit) ◁ (app A' B').hom ≫
        (U.rNat (S.tensorHom f g)).hom =
      (pasteNat (S.assocNat f g (𝟙 U.unit)) (S.tensorNat (idNat f) (U.rNat g))).hom ≫
        (app A B).hom ▷ S.tensorHom f g := by
  subst hS
  cases hU
  cases h
  exact ν.right_naturality f g

/-- 2-unitors with equal components over equal units are equal. -/
theorem TwoUnitors.heq_of_app (ν : TwoUnitors U') (ν' : TwoUnitors U) (hS : S' = S) (hU : U' ≍ U)
    (hl : ν.leftApp ≍ ν'.leftApp) (hm : ν.middleApp ≍ ν'.middleApp)
    (hr : ν.rightApp ≍ ν'.rightApp) : ν ≍ ν' := by
  subst hS
  cases hU
  obtain ⟨a, _, b, _, c, _⟩ := ν
  obtain ⟨a', _, b', _, c', _⟩ := ν'
  obtain rfl : a = a' := funext₂ fun A B => congrArg Iso.symm (congrFun₂ (eq_of_heq hl) A B)
  obtain rfl : b = b' := funext₂ fun A B => congrArg Iso.symm (congrFun₂ (eq_of_heq hm) A B)
  obtain rfl : c = c' := funext₂ fun A B => congrArg Iso.symm (congrFun₂ (eq_of_heq hr) A B)
  rfl

/-- The unit axioms pass to equal pentagonators and 2-unitors. -/
theorem TwoUnitors.unitPrisms_of_heq {π : Pentagonator S'} {π' : Pentagonator S}
    {ν : TwoUnitors U'} {ν' : TwoUnitors U} (hS : S' = S) (hU : U' ≍ U) (hπ : π ≍ π')
    (hν : ν ≍ ν') (H₂ : ν.UnitPrism₂ π) (H₃ : ν.UnitPrism₃ π) :
    ν'.UnitPrism₂ π' ∧ ν'.UnitPrism₃ π' := by
  subst hS
  cases hU
  cases hπ
  cases hν
  exact ⟨H₂, H₃⟩

end Units

section Braidings

variable {β' : Braiding S'} {β : Braiding S}

open TensorAssociator in
/-- The law of a first hexagonator holds for equal components over an equal braiding. -/
theorem Hexagonators.hexR_naturality_of_heq (H : Hexagonators β') (hS : S' = S) (hβ : β' ≍ β)
    {app : ∀ A B C : M, S.assocApp A B C ≫ β.bApp A (S.tensorObj B C) ≫ S.assocApp B C A ≅
      S.tensorHom (β.bApp A B) (𝟙 C) ≫ S.assocApp B A C ≫ S.tensorHom (𝟙 B) (β.bApp A C)}
    (h : H.hexR ≍ app) {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (k : C ⟶ C') :
    S.tensorHom (S.tensorHom f g) k ◁ (app A' B' C').hom ≫
        (pasteNat (S.tensorNat (β.bNat f g) (idNat k))
          (pasteNat (S.assocNat g f k) (S.tensorNat (idNat g) (β.bNat f k)))).hom =
      (pasteNat (S.assocNat f g k)
          (pasteNat (β.bNat f (S.tensorHom g k)) (S.assocNat g k f))).hom ≫
        (app A B C).hom ▷ S.tensorHom g (S.tensorHom k f) := by
  subst hS
  cases hβ
  cases h
  exact H.hexR_naturality f g k

open TensorAssociator in
/-- The law of a second hexagonator holds for equal components over an equal braiding. -/
theorem Hexagonators.hexS_naturality_of_heq (H : Hexagonators β') (hS : S' = S) (hβ : β' ≍ β)
    {app : ∀ A B C : M,
      S.assocInvApp A B C ≫ β.bApp (S.tensorObj A B) C ≫ S.assocInvApp C A B ≅
        S.tensorHom (𝟙 A) (β.bApp B C) ≫ S.assocInvApp A C B ≫ S.tensorHom (β.bApp A C) (𝟙 B)}
    (h : H.hexS ≍ app) {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (k : C ⟶ C') :
    S.tensorHom f (S.tensorHom g k) ◁ (app A' B' C').hom ≫
        (pasteNat (S.tensorNat (idNat f) (β.bNat g k))
          (pasteNat (S.assocInvNat f k g) (S.tensorNat (β.bNat f k) (idNat g)))).hom =
      (pasteNat (S.assocInvNat f g k)
          (pasteNat (β.bNat (S.tensorHom f g) k) (S.assocInvNat k f g))).hom ≫
        (app A B C).hom ▷ S.tensorHom (S.tensorHom k f) g := by
  subst hS
  cases hβ
  cases h
  exact H.hexS_naturality f g k

open TensorAssociator in
/-- The law of a syllepsis holds for equal components over an equal braiding. -/
theorem Syllepsis.naturality_of_heq (σ : Syllepsis β') (hS : S' = S) (hβ : β' ≍ β)
    {app : ∀ A B : M, β.bApp A B ≅ β.bInvApp B A} (h : σ.app ≍ app) {A B A' B' : M}
    (f : A ⟶ A') (g : B ⟶ B') :
    S.tensorHom f g ◁ (app A' B').hom ≫ (β.bInvNat g f).hom =
      (β.bNat f g).hom ≫ (app A B).hom ▷ S.tensorHom g f := by
  subst hS
  cases hβ
  cases h
  exact σ.naturality f g

/-- Hexagonators with equal components over equal braidings are equal. -/
theorem Hexagonators.heq_of_app (H : Hexagonators β') (H' : Hexagonators β) (hS : S' = S)
    (hβ : β' ≍ β) (hR : H.hexR ≍ H'.hexR) (hS' : H.hexS ≍ H'.hexS) : H ≍ H' := by
  subst hS
  cases hβ
  obtain ⟨a, _, b, _⟩ := H
  obtain ⟨a', _, b', _⟩ := H'
  cases hR
  cases hS'
  rfl

/-- Syllepses with equal components over equal braidings are equal. -/
theorem Syllepsis.heq_of_app (σ : Syllepsis β') (σ' : Syllepsis β) (hS : S' = S) (hβ : β' ≍ β)
    (h : σ.app ≍ σ'.app) : σ ≍ σ' := by
  subst hS
  cases hβ
  obtain ⟨a, _⟩ := σ
  obtain ⟨a', _⟩ := σ'
  cases h
  rfl

/-- The axioms of a symmetric structure pass to equal data. -/
theorem Hexagonators.axioms_of_heq {π : Pentagonator S'} {π' : Pentagonator S}
    {H : Hexagonators β'} {H' : Hexagonators β} {σ : Syllepsis β'} {σ' : Syllepsis β}
    (hS : S' = S) (hβ : β' ≍ β) (hπ : π ≍ π') (hH : H ≍ H') (hσ : σ ≍ σ')
    (h₁ : H.ShuffleOneThree π) (h₂ : H.ShuffleThreeOne π) (h₃ : H.ShuffleTwoTwo π)
    (h₄ : H.BreenPolytope) (h₅ : σ.CompatR H) (h₆ : σ.CompatS H) (h₇ : σ.Symmetric) :
    H'.ShuffleOneThree π' ∧ H'.ShuffleThreeOne π' ∧ H'.ShuffleTwoTwo π' ∧ H'.BreenPolytope ∧
      σ'.CompatR H' ∧ σ'.CompatS H' ∧ σ'.Symmetric := by
  subst hS
  cases hβ
  cases hπ
  cases hH
  cases hσ
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

end Braidings

end CobordismLow
