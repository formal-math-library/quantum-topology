import Canon.Lemmas.Bimod.Underlying

/-!
# Bimodules twisted by an endomorphism of the algebra

Let `σ` be an endomorphism of an algebra `A` of a monoidal category. For an `A`-`A`-bimodule
`N`, the twisted bimodule `BimodCatB.twisted σ N` has the same underlying object and the same
right action, and the left action `a · n = σ(a) n`.

* `BimodCatB.twisted`: the twisted bimodule;
* `BimodCatB.twistedIdIso`, `BimodCatB.twisted_twisted`, `BimodCatB.twistedCongr`: twisting by the
  identity, twisting twice, twisting by equal endomorphisms.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace BimodCatB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Mon C}

/-- The bimodule `N` with its left action twisted by an endomorphism `σ` of the algebra:
`a · n = σ(a) n`. -/
def twisted (σ : A.X ⟶ A.X) [IsMonHom σ] (N : BimodCatB A) : BimodCatB A :=
  ({ X := N.X
     actLeft := σ ▷ N.X ≫ N.actLeft
     actRight := N.actRight
     one_actLeft := by
       rw [← comp_whiskerRight_assoc, IsMonHom.one_hom, BimodCatB.one_actLeft]
     left_assoc := by
       rw [← comp_whiskerRight_assoc, IsMonHom.mul_hom, comp_whiskerRight_assoc,
         BimodCatB.left_assoc, MonoidalCategory.tensorHom_def, comp_whiskerRight_assoc,
         associator_naturality_middle_assoc, associator_naturality_left_assoc,
         ← whiskerLeft_comp_assoc, whisker_exchange_assoc]
     actRight_one := BimodCatB.actRight_one N
     right_assoc := BimodCatB.right_assoc N
     middle_assoc := by
       rw [comp_whiskerRight_assoc, BimodCatB.middle_assoc, associator_naturality_left_assoc,
         ← whisker_exchange_assoc] } : Bimod A A)

/-- Twisting by the identity does nothing. -/
def twistedIdIso (N : BimodCatB A) : twisted (𝟙 A.X) N ≅ N where
  hom := ({ hom := 𝟙 N.X
            left_act_hom := by
              change (𝟙 A.X ▷ N.X ≫ N.actLeft) ≫ 𝟙 N.X = A.X ◁ 𝟙 N.X ≫ N.actLeft
              simp
            right_act_hom := by
              change N.actRight ≫ 𝟙 N.X = 𝟙 N.X ▷ A.X ≫ N.actRight
              simp } : Bimod.Hom (twisted (𝟙 A.X) N) N)
  inv := ({ hom := 𝟙 N.X
            left_act_hom := by
              change N.actLeft ≫ 𝟙 N.X = A.X ◁ 𝟙 N.X ≫ 𝟙 A.X ▷ N.X ≫ N.actLeft
              simp
            right_act_hom := by
              change N.actRight ≫ 𝟙 N.X = 𝟙 N.X ▷ A.X ≫ N.actRight
              simp } : Bimod.Hom N (twisted (𝟙 A.X) N))
  hom_inv_id := Bimod.hom_ext _ _ (Category.id_comp _)
  inv_hom_id := Bimod.hom_ext _ _ (Category.id_comp _)

/-- Twisting twice is twisting by the composite. -/
theorem twisted_twisted (σ σ' : A.X ⟶ A.X) [IsMonHom σ] [IsMonHom σ'] (N : BimodCatB A) :
    twisted σ (twisted σ' N) = twisted (σ ≫ σ') N := by
  change (_ : Bimod A A) = _
  simp only [twisted, comp_whiskerRight, Category.assoc]

/-- Equal endomorphisms give the same twisted bimodule. -/
def twistedCongr {σ σ' : A.X ⟶ A.X} [IsMonHom σ] [IsMonHom σ'] (h : σ = σ') (N : BimodCatB A) :
    twisted σ N ≅ twisted σ' N := by
  subst h
  exact Iso.refl _

end BimodCatB
