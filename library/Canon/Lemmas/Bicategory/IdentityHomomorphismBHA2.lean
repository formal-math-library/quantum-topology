/-
The identity braided monoidal homomorphism data of a symmetric monoidal bicategory satisfy
McCrudden's axiom (BHA2).
-/
import Canon.Lemmas.Bicategory.IdentityHomomorphismBHA

/-!
# The identity homomorphism satisfies (BHA2)

For a symmetric monoidal bicategory `M`, the identity braided monoidal homomorphism data
`SymBicatId.braidedId Sm` satisfy McCrudden's axiom (BHA2): `SymBicatId.braidedId_bha2`.

The two pastings of (BHA2) for the identity data consist of one real cell, the inverse of the
hexagonator `hexS`, and of *unit cells* in the sense of
`Canon.Lemmas.Bicategory.UnitReduction`: the cells `u`, the naturality squares of the braiding
and of the tensor comparison at identities, tensors of such squares, and the mates `ω*` of the
cells `ω`.

* `core_omegaStar_reduces`: over plain cells of a bicategory, the mate of a unit cell under an
  adjoint equivalence is a unit cell; after the reduction of the unit cells it is a zigzag of
  the adjunction, which is a unitor cell by the triangle identity.
* `omegaStar_reduces`: the mate `ω*` of the cell `ω` of the identity data is a unit cell.
* `core_id_bha2`: (BHA2) over plain cells, every cell but the hexagonator being a unit cell;
  after the reduction both pastings are the hexagonator cell up to associators and unitors.
-/

universe w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- A reduction may be replaced by an equal one. -/
theorem Reduces.of_eq {C : Type*} [Bicategory C] {a b : C} {f g : a ⟶ b} [Red f] [Red g]
    {φ : f ⟶ g} {φ₀ ψ₀ : Red.tgt f ⟶ Red.tgt g} (h : Reduces φ φ₀) (e : φ₀ = ψ₀) :
    Reduces φ ψ₀ :=
  e ▸ h

end CategoryTheory.Bicategory

namespace SymBicatId

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {S : TensorAssociator M} {π : Pentagonator S}
  {hπ : π.Associahedron} {U : TensorUnit S} {ν : TwoUnitors U}

/-- The mate of a unit cell `ω` under an adjoint equivalence is a unit cell: over plain cells,
`k` and `u` are the inverses of the unit and counit of the adjunction `q ⊣ r`, and after the
reduction of the unit cells the mate is the left zigzag of the adjunction. -/
theorem core_omegaStar_reduces {C : Type*} [Bicategory C] {Q₀ Q₄ : C} {t₀ : Q₀ ⟶ Q₀}
    {t₄ : Q₄ ⟶ Q₄} [Triv t₀] [Triv t₄] {q : Q₀ ⟶ Q₄} {r : Q₄ ⟶ Q₀} (k : q ≫ r ≅ 𝟙 Q₀)
    (u : 𝟙 Q₄ ≅ r ≫ q) (htri : leftZigzag k.inv u.inv = (λ_ q).hom ≫ (ρ_ q).inv)
    (ω : t₄ ≫ 𝟙 Q₄ ≫ r ≅ r ≫ t₀ ≫ 𝟙 Q₀)
    (hω : Reduces ω.hom ((λ_ (𝟙 Q₄ ≫ r)).hom ≫ (λ_ r).hom ≫ (ρ_ r).inv ≫ r ◁ (ρ_ (𝟙 Q₀)).inv))
    (m : r ≫ q ≅ 𝟙 Q₄) (hm : m.hom = u.inv) :
    Reduces (((λ_ _).symm ≪≫ whiskerRightIso k.symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
      whiskerLeftIso _ (whiskerRightIso (ω.symm) _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ m)) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)) : t₀ ≫ 𝟙 Q₀ ≫ q ≅ q ≫ t₄ ≫ 𝟙 Q₄)).hom
      (whiskerLeftIso (𝟙 Q₀) (λ_ q) ≪≫ λ_ q ≪≫ (ρ_ q).symm ≪≫
        whiskerLeftIso q (ρ_ (𝟙 Q₄)).symm).hom := by
  have hω' := Reduces.iso_inv ω
    (λ_ (𝟙 Q₄ ≫ r) ≪≫ λ_ r ≪≫ (ρ_ r).symm ≪≫ whiskerLeftIso r (ρ_ (𝟙 Q₀)).symm) hω
  have hk := Reduces.atom k.inv rfl rfl (by
    simp only [Red.iso_comp, Red.iso_refl, Red.tgt_refl, Iso.trans_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.comp_id,
      Category.id_comp, eqToHom_refl])
  have hu := Reduces.atom u.inv rfl rfl (by
    simp only [Red.iso_comp, Red.iso_refl, Red.tgt_refl, Iso.trans_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.comp_id,
      Category.id_comp, eqToHom_refl])
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, hm]
  apply Reduces.of_eq
  · apply_rules (maxDepth := 100) [Reduces.comp, Reduces.whiskerLeft,
      Reduces.whiskerRight, Reduces.associator_hom, Reduces.associator_inv,
      Reduces.leftUnitor_hom, Reduces.leftUnitor_inv, Reduces.rightUnitor_hom,
      Reduces.rightUnitor_inv]
  · simp only [Red.tgt_comp, Red.tgt_refl, Red.tgt_ofTriv, eqToHom_refl, Category.id_comp,
      Category.comp_id, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv]
    calc _ = 𝟙 (𝟙 Q₀ ≫ 𝟙 Q₀ ≫ q) ⊗≫ leftZigzag k.inv u.inv ⊗≫ 𝟙 (q ≫ 𝟙 Q₄ ≫ 𝟙 Q₄) := by
          unfold leftZigzag; bicategory
      _ = _ := by rw [htri]; bicategory

/-- The mate `ω*` of the cell `ω` of the identity homomorphism data is a unit cell. -/
theorem omegaStar_reduces (A B C : M) :
    Reduces (f := S.tensorHom (𝟙 A) (𝟙 (S.tensorObj B C)) ≫ 𝟙 _ ≫ S.assocInvApp A B C)
      (g := S.assocInvApp A B C ≫ S.tensorHom (𝟙 (S.tensorObj A B)) (𝟙 C) ≫ 𝟙 _)
      ((monoidalId U).ωStar A B C).hom
      (whiskerLeftIso (𝟙 _) (λ_ (S.assocInvApp A B C)) ≪≫ λ_ (S.assocInvApp A B C) ≪≫
        (ρ_ (S.assocInvApp A B C)).symm ≪≫
        whiskerLeftIso (S.assocInvApp A B C) (ρ_ (𝟙 _)).symm).hom := by
  refine core_omegaStar_reduces (S.assocCounitIso A B C) (S.assocUnitIso A B C)
    (S.assocInvAdjunction A B C).left_triangle (omega A B C) (omega_reduces A B C) _ ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- (BHA2) for identity homomorphism data, over plain cells. -/
theorem core_id_bha2 {C : Type*} [Bicategory C] {Q₀ Q₁ Q₂ Q₃ Q₄ Q₅ : C}
    {t₀ : Q₀ ⟶ Q₀} {t₁ : Q₁ ⟶ Q₁} {t₂ : Q₂ ⟶ Q₂} {t₃ : Q₃ ⟶ Q₃} {t₄ : Q₄ ⟶ Q₄} {t₅ : Q₅ ⟶ Q₅}
    {p₁ : Q₀ ⟶ Q₁} {p₂ : Q₁ ⟶ Q₂} {p₃ : Q₂ ⟶ Q₃} {q₁ : Q₀ ⟶ Q₄} {q₂ : Q₄ ⟶ Q₅} {q₃ : Q₅ ⟶ Q₃}
    [Triv t₀] [Triv t₁] [Triv t₂] [Triv t₃] [Triv t₄] [Triv t₅]
    (hS : q₁ ≫ q₂ ≫ q₃ ≅ p₁ ≫ p₂ ≫ p₃)
    (Z : p₁ ≫ p₂ ≫ p₃ ≅ q₁ ≫ q₂ ≫ q₃) (hZ : Z.hom = hS.inv)
    (W₁ : t₀ ≫ 𝟙 Q₀ ≫ q₁ ≅ q₁ ≫ t₄ ≫ 𝟙 Q₄)
    (hW₁ : Reduces W₁.hom (whiskerLeftIso (𝟙 Q₀) (λ_ q₁) ≪≫ λ_ q₁ ≪≫ (ρ_ q₁).symm ≪≫
        whiskerLeftIso q₁ (ρ_ (𝟙 Q₄)).symm).hom)
    (u₁ : q₂ ≫ 𝟙 Q₅ ≅ 𝟙 Q₄ ≫ q₂) (hu₁ : Reduces u₁.hom (ρ_ q₂ ≪≫ (λ_ q₂).symm).hom)
    (N₁ : t₄ ≫ q₂ ≅ q₂ ≫ t₅) (hN₁ : Reduces N₁.hom (λ_ q₂ ≪≫ (ρ_ q₂).symm).hom)
    (W₂ : t₅ ≫ 𝟙 Q₅ ≫ q₃ ≅ q₃ ≫ t₃ ≫ 𝟙 Q₃)
    (hW₂ : Reduces W₂.hom (whiskerLeftIso (𝟙 Q₅) (λ_ q₃) ≪≫ λ_ q₃ ≪≫ (ρ_ q₃).symm ≪≫
        whiskerLeftIso q₃ (ρ_ (𝟙 Q₃)).symm).hom)
    (Y₁ : p₁ ≫ 𝟙 Q₁ ≅ 𝟙 Q₀ ≫ p₁) (hY₁ : Reduces Y₁.hom (ρ_ p₁ ≪≫ (λ_ p₁).symm).hom)
    (T₁ : t₀ ≫ p₁ ≅ p₁ ≫ t₁) (hT₁ : Reduces T₁.hom (λ_ p₁ ≪≫ (ρ_ p₁).symm).hom)
    (W₃ : t₁ ≫ 𝟙 Q₁ ≫ p₂ ≅ p₂ ≫ t₂ ≫ 𝟙 Q₂)
    (hW₃ : Reduces W₃.hom (whiskerLeftIso (𝟙 Q₁) (λ_ p₂) ≪≫ λ_ p₂ ≪≫ (ρ_ p₂).symm ≪≫
        whiskerLeftIso p₂ (ρ_ (𝟙 Q₂)).symm).hom)
    (Y₂ : p₃ ≫ 𝟙 Q₃ ≅ 𝟙 Q₂ ≫ p₃) (hY₂ : Reduces Y₂.hom (ρ_ p₃ ≪≫ (λ_ p₃).symm).hom)
    (T₂ : t₂ ≫ p₃ ≅ p₃ ≫ t₃) (hT₂ : Reduces T₂.hom (λ_ p₃ ≪≫ (ρ_ p₃).symm).hom) :
    ((whiskerLeftIso _ (whiskerLeftIso _ Z) ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso W₁ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (u₁.symm) _)) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
      whiskerLeftIso _ (whiskerRightIso N₁ _) ≪≫
      whiskerLeftIso _ (α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ W₂) :
        t₀ ≫ 𝟙 Q₀ ≫ p₁ ≫ p₂ ≫ p₃ ≅ q₁ ≫ q₂ ≫ q₃ ≫ t₃ ≫ 𝟙 Q₃)).hom =
    ((whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
      whiskerLeftIso _ (whiskerRightIso (Y₁.symm) _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso T₁ _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ whiskerLeftIso _ (whiskerRightIso W₃ _) ≪≫
      whiskerLeftIso _ (α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (Y₂.symm))) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso T₂ _)) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (hS.symm) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (α_ _ _ _) :
        t₀ ≫ 𝟙 Q₀ ≫ p₁ ≫ p₂ ≫ p₃ ≅ q₁ ≫ q₂ ≫ q₃ ≫ t₃ ≫ 𝟙 Q₃)).hom := by
  have hu₁' := Reduces.iso_inv _ _ hu₁
  have hY₁' := Reduces.iso_inv _ _ hY₁
  have hY₂' := Reduces.iso_inv _ _ hY₂
  have hS' := Reduces.atom hS.inv rfl rfl (by
    simp only [Red.iso_comp, Red.iso_refl, Red.tgt_refl, Iso.trans_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.comp_id,
      Category.id_comp, eqToHom_refl])
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, hZ]
  apply Reduces.eq_of
  · apply_rules (maxDepth := 100) [Reduces.comp, Reduces.whiskerLeft,
      Reduces.whiskerRight, Reduces.associator_hom, Reduces.associator_inv,
      Reduces.leftUnitor_hom, Reduces.leftUnitor_inv, Reduces.rightUnitor_hom,
      Reduces.rightUnitor_inv]
  · apply_rules (maxDepth := 100) [Reduces.comp, Reduces.whiskerLeft,
      Reduces.whiskerRight, Reduces.associator_hom, Reduces.associator_inv,
      Reduces.leftUnitor_hom, Reduces.leftUnitor_inv, Reduces.rightUnitor_hom,
      Reduces.rightUnitor_inv]
  · simp only [Red.tgt_comp, Red.tgt_refl, Red.tgt_ofTriv, eqToHom_refl, Category.id_comp,
      Category.comp_id, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
      whiskerLeftIso_hom]
    bicategory


/-- The identity braided monoidal homomorphism data of a symmetric monoidal bicategory satisfy
McCrudden's axiom (BHA2). -/
theorem braidedId_bha2 (Sm : SymmetricMonoidalBicategory S π hπ U ν) : (braidedId Sm).BHA2 := by
  intro A B C
  refine core_id_bha2
    (t₀ := S.tensorHom (𝟙 A) (𝟙 (S.tensorObj B C)))
    (t₁ := S.tensorHom (𝟙 A) (𝟙 (S.tensorObj C B)))
    (t₂ := S.tensorHom (𝟙 (S.tensorObj A C)) (𝟙 B))
    (t₃ := S.tensorHom (𝟙 (S.tensorObj C A)) (𝟙 B))
    (t₄ := S.tensorHom (𝟙 (S.tensorObj A B)) (𝟙 C))
    (t₅ := S.tensorHom (𝟙 C) (𝟙 (S.tensorObj A B)))
    (Sm.hexagonators.hexS A B C) _ ?_ _ (omegaStar_reduces A B C) _ (idNat_reduces _)
    _ (bNat_id_reduces Sm.braiding (S.tensorObj A B) C) _ (omegaStar_reduces C A B)
    _ (whiskerRight_trans_idNat_reduces _ (S.tensor.map₂_id _))
    _ (tensorNat_reduces S (q₁ := 𝟙 A) (q₂ := 𝟙 (S.tensorObj B C)) _ _ (refl_id_reduces A)
      (idNat_symm_reduces _))
    _ (omegaStar_reduces A C B)
    _ (whiskerRight_trans_idNat_reduces _ (S.tensor.map₂_id _))
    _ (tensorNat_reduces S (q₁ := 𝟙 (S.tensorObj A C)) (q₂ := 𝟙 B) _ _ (idNat_symm_reduces _)
      (refl_id_reduces B))
  show (_ ◁ 𝟙 _ ≫ 𝟙 _) ≫ (Sm.hexagonators.hexS A B C).inv ≫ (𝟙 _ ≫ _ ◁ 𝟙 _) = _
  simp

end SymBicatId
