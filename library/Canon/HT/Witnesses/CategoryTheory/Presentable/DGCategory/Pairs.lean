import Canon.CategoryTheory.Presentable.DGCategory.Pairs
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

universe v u

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction Functor
  Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxLeftLinear Functor.OplaxRightLinear

namespace HT.Witnesses.CategoryTheory.Presentable.DGCategory.Pairs

attribute [local simp] MonoidalLeftAction.curriedAction MonoidalRightAction.curriedAction
  NatIso.ofComponents

section Regular

variable (O : Type u) [Category.{v} O] [MonoidalCategory O]

/-- The regular `(O, O)`-bimodule: middle associator the associator of `O`. -/
instance regularBimoduleAction : BimoduleAction O O O where
  middleAssoc a m b := α_ a m b
  middleAssoc_naturality_left := by intros; simp
  middleAssoc_naturality_mid := by intros; simp
  middleAssoc_naturality_right := by intros; simp
  pentagon_left := by intros; simp
  pentagon_right := by intros; simp
  triangle_left := by intros; simp
  triangle_right := by intros; simp

/-- The identity functor of the regular bimodule is left linear. -/
instance idLeftLinear : (𝟭 O).LeftLinear O where
  μₗ a m := 𝟙 (a ⊗ m)
  δₗ a m := 𝟙 (a ⊗ m)
  μₗ_naturality_left := by intros; simp
  μₗ_naturality_right := by intros; simp
  μₗ_associativity := by intros; simp
  μₗ_unitality := by intros; simp
  δₗ_naturality_left := by intros; simp
  δₗ_naturality_right := by intros; simp
  δₗ_associativity := by intros; simp
  δₗ_unitality_inv := by intros; simp
  μₗ_comp_δₗ := by intros; simp
  δₗ_comp_μₗ := by intros; simp

/-- The identity functor of the regular bimodule is right linear. -/
instance idRightLinear : (𝟭 O).RightLinear O where
  μᵣ m a := 𝟙 (m ⊗ a)
  δᵣ m a := 𝟙 (m ⊗ a)
  μᵣ_naturality_left := by intros; simp
  μᵣ_naturality_right := by intros; simp
  μᵣ_associativity := by intros; simp
  μᵣ_unitality := by intros; simp
  δᵣ_naturality_left := by intros; simp
  δᵣ_naturality_right := by intros; simp
  δᵣ_associativity := by intros; simp
  δᵣ_unitality_inv := by intros; simp
  μᵣ_comp_δᵣ := by intros; simp
  δᵣ_comp_μᵣ := by intros; simp

@[simp] lemma id_μₗ (a m : O) : μₗ (𝟭 O) a m = 𝟙 (a ⊗ m) := rfl
@[simp] lemma id_δₗ (a m : O) : δₗ (𝟭 O) a m = 𝟙 (a ⊗ m) := rfl
@[simp] lemma id_μᵣ (m a : O) : μᵣ (𝟭 O) m a = 𝟙 (m ⊗ a) := rfl
@[simp] lemma id_δᵣ (m a : O) : δᵣ (𝟭 O) m a = 𝟙 (m ⊗ a) := rfl
@[simp] lemma regular_middleAssoc (a m b : O) :
    BimoduleAction.middleAssoc (A := O) (B := O) (M := O) a m b = α_ a m b := rfl

/-- The regular bimodule `O` as a 1-morphism `O → O` of `DGCat^{Mon,ext}`. -/
abbrev regular : BimoduleHom.{v, v, u, u} O O where
  M := O

/-- The identity 2-cell of the regular bimodule. -/
def regularId : (regular O).TwoCell (regular O) where
  functor := 𝟭 O
  leftLinear := idLeftLinear O
  rightLinear := idRightLinear O
  μ_middleAssoc a m b := by
    change 𝟙 (a ⊗ m) ▷ b ≫ 𝟙 _ ≫ (α_ a m b).hom =
      (α_ a m b).hom ≫ a ◁ 𝟙 (m ⊗ b) ≫ 𝟙 _
    simp

/-- `- ⊗ X : O ⥤ O` is left `O`-linear: `a ⊗ (c ⊗ X) ≅ (a ⊗ c) ⊗ X`. -/
def tensorRightLinear (X : O) : (tensorRight X).LinearAlong (𝟭 O) (𝟭 O) where
  iso := NatIso.ofComponents (fun a => NatIso.ofComponents (fun c => (α_ a c X).symm)
      (by intros; simp)) (by intros; ext; simp)
  assoc := by intros; simp
  unit := by intros; simp

end Regular

section Vect

/-- `Vect = ModuleCat ℚ`, the unit object in GR's 1-categorical shadow. -/
abbrev Vect : Type 1 := ModuleCat.{0} ℚ

/-- Example: the regular `(Vect, Vect)`-bimodule `Vect`, the identity 1-morphism of `Vect` in
`DGCat^{Mon,ext}`. -/
noncomputable def vectRegular : BimoduleHom.{0, 0, 1, 1} Vect Vect := regular Vect

/-- Example: the identity 2-cell of the regular `(Vect, Vect)`-bimodule. -/
noncomputable def vectRegularId : vectRegular.TwoCell vectRegular := regularId Vect

end Vect

end HT.Witnesses.CategoryTheory.Presentable.DGCategory.Pairs
