/-
The pivotal isomorphisms of bimodules over a pair and the product.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.DualTensor
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.PivotalActions

/-!
# The pivotal isomorphisms and the product over a pair

The pivotal isomorphisms of the underlying objects are natural for maps of bimodules and
compatible with the product over both algebras.

* `DefectTQFT.BimodulesOverPair.pivotalBimodIso_naturality`,
  `DefectTQFT.BimodulesOverPair.pivotalBimodIso_tensor`: the two laws.
-/

universe v u

namespace DefectTQFT.BimodulesOverPair

open CategoryTheory MonoidalCategory MonObj ComonObj PivotalCategoryB TensorCat

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] [RightRigidCategory E] [PivotalCategoryB E] {A B : E} [FrobeniusObj A]
  [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A)
  (hB : Δ[B] ≫ μ[B] = 𝟙 B) (sA : IsDeltaSeparableSymmetric A) (sB : IsDeltaSeparableSymmetric B)

/-- The pivotal isomorphisms are natural for maps of bimodules. -/
theorem pivotalBimodIso_naturality {P Q : BimodulesOverPair hA hB} (f : P ⟶ Q) :
    (bimod hA hB).map f ≫ (pivotalBimodIso sA sB ((bimod hA hB).obj Q)).hom =
      (pivotalBimodIso sA sB ((bimod hA hB).obj P)).hom ≫ (bimod hA hB).map (fᘁᘁ) := by
  let g : pairDual (pairDual ((bimod hA hB).obj P)) ⟶ pairDual (pairDual ((bimod hA hB).obj Q)) :=
    (bimod hA hB).map (fᘁᘁ)
  have hg : g.hom = rightAdjointMate (rightAdjointMate ((bimod hA hB).map f).hom) := by
    have h₁ := congrArg Bimod.Hom.hom (rightAdjointMate_underlying hA hB (fᘁ))
    have h₂ := congrArg Bimod.Hom.hom (rightAdjointMate_underlying hA hB f)
    exact h₁.trans (congrArg (fun t => rightAdjointMate (X := (((bimod hA hB).obj Q).Xᘁ : E))
      (Y := (((bimod hA hB).obj P).Xᘁ : E)) t) h₂)
  change _ = _ ≫ g
  apply Bimod.hom_ext
  rw [Bimod.comp_hom', Bimod.comp_hom', hg]
  exact pivotalIso_naturality _

/-- The pivotal isomorphism of a product is the product of the pivotal isomorphisms. -/
theorem pivotalBimodIso_tensor (P Q : BimodulesOverPair hA hB) :
    (pivotalBimodIso sA sB ((bimod hA hB).obj (P ⊗ Q))).hom ≫
        (bimod hA hB).map (doubleDualTensorHom P Q) =
      tensorMap hA hB (pivotalBimodIso sA sB ((bimod hA hB).obj P)).hom
        (pivotalBimodIso sA sB ((bimod hA hB).obj Q)).hom := by
  let X : Bimod (Mon.mk A) (Mon.mk B) := (bimod hA hB).obj P
  let Y : Bimod (Mon.mk A) (Mon.mk B) := (bimod hA hB).obj Q
  let ρ : tensor hA hB (pairDual Y) (pairDual X) ⟶ pairDual (tensor hA hB X Y) :=
    (bimod hA hB).map (rightDualTensorIso P Q).inv
  let g : pairDual (pairDual (tensor hA hB X Y)) ⟶
      pairDual (tensor hA hB (pairDual Y) (pairDual X)) :=
    (bimod hA hB).map (rightAdjointMate (rightDualTensorIso P Q).inv)
  let d : pairDual (tensor hA hB (pairDual Y) (pairDual X)) ⟶
      tensor hA hB (pairDual (pairDual X)) (pairDual (pairDual Y)) :=
    (bimod hA hB).map (rightDualTensorIso (Qᘁ : BimodulesOverPair hA hB) (Pᘁ)).hom
  have hg : g.hom = rightAdjointMate (X := (tensor hA hB (pairDual Y) (pairDual X)).X)
      (Y := ((tensor hA hB X Y).Xᘁ : E)) ρ.hom :=
    congrArg Bimod.Hom.hom (rightAdjointMate_underlying hA hB (rightDualTensorIso P Q).inv)
  have hd : d = dualTensorHom (pairDual Y) (pairDual X) hA hB :=
    rightDualTensorIso_underlying hA hB _ _
  have hρ : proj hA hB (pairDual Y) (pairDual X) ≫ ρ.hom =
      (rightDualTensorIso X.X Y.X).inv ≫
        rightAdjointMate (X := (tensor hA hB X Y).X) (incl hA hB X Y) := by
    have h : (dualTensorHom X Y hA hB).hom ≫ ρ.hom = 𝟙 _ := by
      rw [← rightDualTensorIso_underlying hA hB P Q]
      exact congrArg Bimod.Hom.hom (rightDualTensorIso P Q).hom_inv_id
    rw [← cancel_epi (rightDualTensorIso X.X Y.X).hom, Iso.hom_inv_id_assoc,
      ← reassoc_of% (incl_rightAdjointMate X Y hA hB), h, Category.comp_id]
  change (pivotalBimodIso sA sB (tensor hA hB X Y)).hom ≫ g ≫ d =
    tensorMap hA hB (pivotalBimodIso sA sB X).hom (pivotalBimodIso sA sB Y).hom
  rw [hd]
  apply Bimod.hom_ext
  rw [← cancel_epi (proj hA hB X Y), proj_tensorMap, Bimod.comp_hom', Bimod.comp_hom', hg]
  change proj hA hB X Y ≫ (pivotalIso (tensor hA hB X Y).X).hom ≫ _ ≫
    rightAdjointMate (X := (Y.Xᘁ : E) ⊗ (X.Xᘁ : E)) (proj hA hB (pairDual Y) (pairDual X)) ≫
      (rightDualTensorIso (Y.Xᘁ : E) (X.Xᘁ : E)).hom ≫ _ =
    ((pivotalIso X.X).hom ⊗ₘ (pivotalIso Y.X).hom) ≫ _
  rw [reassoc_of% (pivotalIso_naturality (X := X.X ⊗ Y.X) (proj hA hB X Y)), ← pivotalIso_tensor]
  simp only [doubleDualTensorHom, Category.assoc]
  congr 1
  have h := rightDualTensorIso_inv_pairProjector X Y
  rw [← comp_rightAdjointMate_assoc, ← comp_rightAdjointMate_assoc,
    ← Category.assoc (proj hA hB _ _),
    hρ, Category.assoc, ← comp_rightAdjointMate, proj_incl, h, comp_rightAdjointMate,
    Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  have h' := rightDualTensorIso_inv_pairProjector (pairDual Y) (pairDual X)
  rw [← cancel_epi (rightDualTensorIso (Y.Xᘁ : E) (X.Xᘁ : E)).inv, reassoc_of% h',
    Iso.inv_hom_id_assoc, pairProjector_proj]

end DefectTQFT.BimodulesOverPair
