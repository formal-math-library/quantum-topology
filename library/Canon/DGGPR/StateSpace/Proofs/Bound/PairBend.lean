import Canon.DGGPR.Proofs.StateSpace.Pairing
import Canon.DGGPR.StateSpace.Proofs.Bound.CoendFactor

/-!
# A pair of dual ends bent into the coend

Let `G` be an object whose dual is a generator.  The morphisms `𝟙 ⟶ G ⊗ (Gᘁ ⊗ R)` that do not see
whether an endomorphism of `G` acts on the first factor or, transposed, on the second embed
linearly, and naturally in `R`, into the morphisms `𝟙 ⟶ F ⊗ R`.

## Main definitions

* `FieldTheoryResults.DGGPR.pairBendMap`: a morphism bent to the products of a dual with its object.
* `FieldTheoryResults.DGGPR.pairInvariants`: the morphisms that do not see the endomorphisms.

## Main results

* `FieldTheoryResults.DGGPR.exists_pairEmbedding`: the embedding.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace FieldTheoryResults.DGGPR

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Bend

variable [RightRigidCategory C]

/-- An endomorphism after the first factor is its transpose before the bent morphism. -/
theorem tensorLeftHomEquiv_symm_comp_whiskerRight {X Y Z : C} (x : X ⟶ Y ⊗ Z) (a : Y ⟶ Y) :
    (tensorLeftHomEquiv X Y (Yᘁ : C) Z).symm (x ≫ a ▷ Z) =
      (aᘁ) ▷ X ≫ (tensorLeftHomEquiv X Y (Yᘁ : C) Z).symm x := by
  show (Yᘁ : C) ◁ (x ≫ a ▷ Z) ≫ (α_ _ _ _).inv ≫ ε_ Y (Yᘁ : C) ▷ Z ≫ (λ_ _).hom =
    (aᘁ) ▷ X ≫ (Yᘁ : C) ◁ x ≫ (α_ _ _ _).inv ≫ ε_ Y (Yᘁ : C) ▷ Z ≫ (λ_ _).hom
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, ← rightAdjointMate_comp_evaluation, comp_whiskerRight_assoc,
    ← whisker_exchange_assoc, associator_inv_naturality_left_assoc]

/-- A morphism after the second factor follows the bent morphism. -/
theorem tensorLeftHomEquiv_symm_comp_whiskerLeft {X Y Z Z' : C} (x : X ⟶ Y ⊗ Z) (g : Z ⟶ Z') :
    (tensorLeftHomEquiv X Y (Yᘁ : C) Z').symm (x ≫ Y ◁ g) =
      (tensorLeftHomEquiv X Y (Yᘁ : C) Z).symm x ≫ g := by
  rw [Equiv.symm_apply_eq, tensorLeftHomEquiv_naturality, Equiv.apply_symm_apply]

/-- A morphism into the product of a pair of dual ends with `R` bent to the products of the dual
with its object. -/
def pairBendMap (G R : C) (x : 𝟙_ C ⟶ G ⊗ ((Gᘁ : C) ⊗ R)) :
    ((Gᘁ)ᘁ : C) ⊗ (Gᘁ : C) ⟶ R :=
  (tensorLeftHomEquiv (Gᘁ : C) (Gᘁ : C) ((Gᘁ)ᘁ : C) R).symm
    ((ρ_ (Gᘁ : C)).inv ≫
      (tensorLeftHomEquiv (𝟙_ C) G (Gᘁ : C) ((Gᘁ : C) ⊗ R)).symm x)

theorem pairBendMap_injective (G R : C) : Function.Injective (pairBendMap G R) := fun _ _ h =>
  (tensorLeftHomEquiv (𝟙_ C) G (Gᘁ : C) ((Gᘁ : C) ⊗ R)).symm.injective
    ((cancel_epi (ρ_ (Gᘁ : C)).inv).1
      ((tensorLeftHomEquiv (Gᘁ : C) (Gᘁ : C) ((Gᘁ)ᘁ : C) R).symm.injective h))

theorem pairBendMap_comp_first {G R : C} (x : 𝟙_ C ⟶ G ⊗ ((Gᘁ : C) ⊗ R)) (a : G ⟶ G) :
    pairBendMap G R (x ≫ a ▷ ((Gᘁ : C) ⊗ R)) =
      ((Gᘁ)ᘁ : C) ◁ (aᘁ) ≫ pairBendMap G R x := by
  unfold pairBendMap
  rw [tensorLeftHomEquiv_symm_comp_whiskerRight, ← rightUnitor_inv_naturality_assoc,
    tensorLeftHomEquiv_symm_naturality]

theorem pairBendMap_comp_second {G R : C} (x : 𝟙_ C ⟶ G ⊗ ((Gᘁ : C) ⊗ R))
    (b : (Gᘁ : C) ⟶ (Gᘁ : C)) :
    pairBendMap G R (x ≫ G ◁ (b ▷ R)) = (bᘁ) ▷ (Gᘁ : C) ≫ pairBendMap G R x := by
  unfold pairBendMap
  rw [tensorLeftHomEquiv_symm_comp_whiskerLeft, ← Category.assoc,
    tensorLeftHomEquiv_symm_comp_whiskerRight]

theorem pairBendMap_naturality {G R R' : C} (x : 𝟙_ C ⟶ G ⊗ ((Gᘁ : C) ⊗ R)) (g : R ⟶ R') :
    pairBendMap G R' (x ≫ G ◁ ((Gᘁ : C) ◁ g)) = pairBendMap G R x ≫ g := by
  unfold pairBendMap
  rw [tensorLeftHomEquiv_symm_comp_whiskerLeft, ← Category.assoc,
    tensorLeftHomEquiv_symm_comp_whiskerLeft]

end Bend

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C]

/-- The morphisms that do not see whether an endomorphism of `G` acts on the first factor or,
transposed, on the second. -/
def pairInvariants (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C] (G R : C) :
    Submodule k (𝟙_ C ⟶ G ⊗ ((Gᘁ : C) ⊗ R)) where
  carrier := {x | ∀ a : G ⟶ G, x ≫ a ▷ ((Gᘁ : C) ⊗ R) = x ≫ G ◁ ((aᘁ) ▷ R)}
  zero_mem' a := by simp
  add_mem' hx hy a := by rw [Preadditive.add_comp, Preadditive.add_comp, hx a, hy a]
  smul_mem' c x hx a := by rw [Linear.smul_comp, Linear.smul_comp, hx a]

/-- **The embedding.** -/
theorem exists_pairEmbedding (hC : TensorCat.IsFiniteTensorCategory k C) {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i)
    {w : F ⊗ F ⟶ 𝟙_ C} (hw : TensorCat.IsNondegeneratePairing w) {G : C}
    (hG : IsGenerator (Gᘁ : C)) :
    ∃ ν : ∀ R : C, pairInvariants k G R →ₗ[k] (𝟙_ C ⟶ F ⊗ R),
      (∀ R, Function.Injective (ν R)) ∧
      ∀ (R R' : C) (g : R ⟶ R') (x : pairInvariants k G R) (x' : pairInvariants k G R'),
        x'.1 = x.1 ≫ G ◁ ((Gᘁ : C) ◁ g) → ν R' x' = ν R x ≫ F ◁ g := by
  let j := TensorCat.toRightCoendLeg i
  have hj : TensorCat.IsRightDualCoend F j := TensorCat.isRightDualCoend_toRightCoendLeg hF
  have hex : ∀ R (x : pairInvariants k G R),
      ∃! h : F ⟶ R, j (Gᘁ : C) ≫ h = pairBendMap G R x.1 := fun R x =>
    existsUnique_leg_comp_eq hC hj hG _ fun b => by
      obtain ⟨a, rfl⟩ := rightAdjointMate_surjective b
      rw [← pairBendMap_comp_second, ← x.2 a, pairBendMap_comp_first]
  choose h hh' hu' using hex
  have hh : ∀ R x, j (Gᘁ : C) ≫ h R x = pairBendMap G R x.1 := hh'
  have hu : ∀ R x (f : F ⟶ R), j (Gᘁ : C) ≫ f = pairBendMap G R x.1 → f = h R x := hu'
  obtain ⟨c, hc⟩ := _root_.DGGPR.StateSpace.exists_snake hw
  have hadd : ∀ R (x y : pairInvariants k G R), h R (x + y) = h R x + h R y := fun R x y =>
    ((hu R (x + y) _ (by
      rw [Preadditive.comp_add, hh, hh]
      simp [pairBendMap, tensorLeftHomEquiv])).symm)
  have hsmul : ∀ R (a : k) (x : pairInvariants k G R), h R (a • x) = a • h R x := fun R a x =>
    ((hu R (a • x) _ (by
      rw [Linear.comp_smul, hh]
      simp [pairBendMap, tensorLeftHomEquiv])).symm)
  refine ⟨fun R =>
    { toFun := fun x => c ≫ F ◁ h R x
      map_add' := fun x y => by rw [hadd, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add]
      map_smul' := fun a x => by
        rw [hsmul, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, RingHom.id_apply] },
    fun R x y e => ?_, fun R R' g x x' e => ?_⟩
  · have key : ∀ f : F ⟶ R, f = (ρ_ F).inv ≫ F ◁ (c ≫ F ◁ f) ≫ (α_ F F R).inv ≫
        w ▷ R ≫ (λ_ R).hom := fun f => by
      conv_lhs => rw [← Category.id_comp f, ← hc]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
    refine Subtype.ext (pairBendMap_injective G R ?_)
    rw [← hh R x, ← hh R y, key (h R x), key (h R y)]
    exact congrArg (fun z => j (Gᘁ : C) ≫ (ρ_ F).inv ≫ F ◁ z ≫ (α_ F F R).inv ≫ w ▷ R ≫
      (λ_ R).hom) e
  · show c ≫ F ◁ h R' x' = (c ≫ F ◁ h R x) ≫ F ◁ g
    rw [← hu R' x' (h R x ≫ g) (by rw [reassoc_of% (hh R x), e, pairBendMap_naturality]),
      MonoidalCategory.whiskerLeft_comp, Category.assoc]

end FieldTheoryResults.DGGPR
