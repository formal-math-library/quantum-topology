/-
Bimodule objects as bimodule structures.
-/
import Canon.Lemmas.Bimod.TensorPi
import Canon.TensorCat.FRS.MoritaEquivalence

/-!
# Bimodule objects and bimodule structures

* `DefectTQFT.BimodStructure.of M`: a bimodule object as a bimodule structure on its object.
* `DefectTQFT.BimodStructure.isTensorOver`: the quotient onto the tensor product of bimodule
  objects exhibits it as a tensor product over the middle algebra.
* `DefectTQFT.BimodStructure.isTensorOver_self`: so does the quotient followed by an isomorphism
  to a regular bimodule.
-/

universe v u

namespace DefectTQFT.BimodStructure

open CategoryTheory Limits MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B D : Mon C}

/-- A bimodule object as a bimodule structure. -/
abbrev of (M : Bimod A B) : BimoduleStructure A.X B.X M.X where
  actLeft := M.actLeft
  actRight := M.actRight
  one_actLeft := M.one_actLeft
  mul_actLeft := M.left_assoc
  actRight_one := M.actRight_one
  actRight_mul := M.right_assoc
  actLeft_actRight := M.middle_assoc

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The quotient onto `M ⊗_B N` exhibits it as the tensor product over `B`. -/
theorem isTensorOver (M : Bimod A B) (N : Bimod B D) :
    (of M).IsTensorOver (of N) (of (M.tensorBimod N)) (Bimod.tensorπ M N) where
  condition := (Bimod.tensorπ_condition M N).trans (Category.assoc _ _ _).symm
  isCoequalizer := ⟨coequalizerIsCoequalizer _ _⟩
  left_compat := Bimod.whiskerLeft_tensorπ_actLeft M N
  right_compat := Bimod.tensorπ_whiskerRight_actRight M N

/-- A bimodule isomorphic to `M ⊗_B N` is exhibited as the tensor product by the composite. -/
theorem isTensorOver_self (M : Bimod A B) (N : Bimod B A)
    (e : M.tensorBimod N ≅ Bimod.regular A) :
    (of M).IsTensorOver (of N) (BimoduleStructure.self A.X) (Bimod.tensorπ M N ≫ e.hom.hom) := by
  let e' : (M.tensorBimod N).X ≅ A.X :=
    { hom := e.hom.hom
      inv := e.inv.hom
      hom_inv_id := congrArg Bimod.Hom.hom e.hom_inv_id
      inv_hom_id := congrArg Bimod.Hom.hom e.inv_hom_id }
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ e'.hom) (isTensorOver M N).condition).trans (Category.assoc _ _ _))
  · exact ⟨IsColimit.ofIsoColimit (coequalizerIsCoequalizer _ _) (Cofork.ext e' rfl)⟩
  · change A.X ◁ (Bimod.tensorπ M N ≫ e.hom.hom) ≫ (Bimod.regular A).actLeft = _
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← e.hom.left_act_hom,
      Bimod.whiskerLeft_tensorπ_actLeft_assoc]
    rfl
  · change (Bimod.tensorπ M N ≫ e.hom.hom) ▷ A.X ≫ (Bimod.regular A).actRight = _
    rw [comp_whiskerRight, Category.assoc, ← e.hom.right_act_hom,
      Bimod.tensorπ_whiskerRight_actRight_assoc]
    rfl

end DefectTQFT.BimodStructure
