/-
The identity braided monoidal homomorphism data of a symmetric monoidal bicategory satisfy
McCrudden's axiom (BHA1).
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricIdentity
import Canon.Lemmas.Bicategory.TensorUnitCells

/-!
# The identity homomorphism satisfies (BHA1)

For a symmetric monoidal bicategory `M`, the identity braided monoidal homomorphism data
`SymBicatId.braidedId` satisfy the first braiding axiom (BHA1) of McCrudden:
`SymBicatId.braidedId_bha1`.

Both pastings of the axiom consist of the hexagonator `R` and of *unit cells*: the cells `ω` and
`u` of the identity data, the naturality squares of the tensor comparison, tensors of unit
squares and the naturality square of the braiding at identities. The unit cells are removed by
the reduction of `Canon.Lemmas.Bicategory.UnitReduction`; what is left on both sides is the
inverse of `R`, up to coherence (`SymBicatId.core_id_bha1`, over plain cells of a bicategory).

## Main results

* `CategoryTheory.Bicategory.idNat_reduces`, `idNat_symm_reduces`, `refl_id_reduces`,
  `whiskerRight_trans_idNat_reduces`, `unitCell_reduces`: unit cells of a bicategory in the
  sense of the reduction.
* `CategoryTheory.Bicategory.bNat_id_reduces`: the naturality square of a braiding at
  identities is a unit square.
* `SymBicatId.omega_reduces`: the cell `ω` of the identity homomorphism is a unit cell.
* `SymBicatId.braidedId_bha1`: (BHA1) for the identity data.
-/

universe w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Plain

variable {C : Type*} [Bicategory C]

/-- The unit square `ρ ≫ λ⁻¹ : x ≫ 𝟙 ≅ 𝟙 ≫ x` of a 1-cell is a unit square. -/
theorem idNat_reduces {a b : C} (x : a ⟶ b) :
    Reduces (idNat x).hom ((ρ_ x).hom ≫ (λ_ x).inv) := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.iso_refl, Red.tgt_refl, Triv.iso_id, Iso.trans_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id,
    Category.comp_id, Category.id_comp, Iso.symm_hom, idNat]

/-- The inverse unit square `λ ≫ ρ⁻¹ : 𝟙 ≫ x ≅ x ≫ 𝟙` of a 1-cell is a unit square. -/
theorem idNat_symm_reduces {a b : C} (x : a ⟶ b) :
    Reduces (idNat x).symm.hom ((λ_ x).hom ≫ (ρ_ x).inv) := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.iso_refl, Red.tgt_refl, Triv.iso_id, Iso.trans_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id,
    Category.comp_id, Category.id_comp, Iso.symm_hom, idNat, Iso.trans_inv, Iso.symm_inv]

/-- The identity of `𝟙 ≫ 𝟙` is a unit square of the identity. -/
theorem refl_id_reduces (a : C) :
    Reduces (f := 𝟙 a ≫ 𝟙 a) (g := 𝟙 a ≫ 𝟙 a) (Iso.refl (𝟙 a ≫ 𝟙 a)).hom
      (λ_ (𝟙 a) ≪≫ (ρ_ (𝟙 a)).symm).hom := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.tgt_refl, Triv.iso_id, Iso.trans_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id,
    Category.comp_id, Category.id_comp, Iso.symm_hom, unitors_equal, Iso.hom_inv_id]

/-- A unit square `x ≫ 𝟙 ≅ 𝟙 ≫ x` precomposed with a trivial automorphism of `x` is a unit
square. -/
theorem whiskerRight_trans_idNat_reduces {a b : C} {x : a ⟶ b} (ε : x ≅ x) (hε : ε.hom = 𝟙 x) :
    Reduces (whiskerRightIso ε (𝟙 b) ≪≫ ρ_ x ≪≫ (λ_ x).symm).hom ((ρ_ x).hom ≫ (λ_ x).inv) := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.iso_refl, Red.tgt_refl, Triv.iso_id, Iso.trans_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id,
    Category.comp_id, Category.id_comp, Iso.symm_hom, hε]

/-- The cell `ω` of an identity homomorphism, built from trivialisations and unitors, is a unit
cell. -/
theorem unitCell_reduces {p q : C} (x : p ⟶ q) {t : p ⟶ p} {t' : q ⟶ q} [Triv t] [Triv t'] :
    Reduces (whiskerRightIso (Triv.iso (t := t)) (𝟙 p ≫ x) ≪≫ λ_ _ ≪≫ λ_ x ≪≫ (ρ_ x).symm ≪≫
        whiskerLeftIso x ((Triv.iso (t := t')).symm ≪≫ (ρ_ t').symm)).hom
      ((λ_ _).hom ≫ (λ_ x).hom ≫ (ρ_ x).inv ≫ x ◁ (ρ_ _).inv) := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.iso_refl, Red.tgt_refl, Red.tgt_ofTriv,
    Triv.iso_id, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp, Iso.symm_hom,
    Category.assoc]
  have key : ((Triv.iso (t := t')).inv ≫ (ρ_ t').inv) ≫ (Triv.iso (t := t')).hom ▷ 𝟙 q =
      (ρ_ (𝟙 q)).inv := by
    rw [Category.assoc, ← rightUnitor_inv_naturality, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp, key]
  rfl

end Plain

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] (S : TensorAssociator M)

/-- The trivialisation of `𝟙 ⊗ 𝟙` is the unit constraint of the tensor after the swap. -/
theorem Triv.iso_tensorSwap (X Y : M) :
    (Triv.iso (t := S.tensorHom (𝟙 Y) (𝟙 X))).hom =
      (((Bicategory.Prod.swap M M).toPseudofunctor.comp S.tensor).mapId (X, Y)).hom := by
  have h₀ : (S.tensor.map₂Iso ((Bicategory.Prod.swap M M).toPseudofunctor.mapId (X, Y))).hom =
      𝟙 _ := S.tensor.map₂_id _
  refine Eq.trans ?_ (congrArg (· ≫ (S.tensor.mapId (Y, X)).hom) h₀.symm)
  exact (congrArg Iso.hom (Triv.iso_tensorHom_id S Y X)).trans (Category.id_comp _).symm

variable {S}

/-- The naturality square of a braiding at identities is a unit square. -/
theorem bNat_id_reduces (β : Braiding S) (X Y : M) :
    Reduces (β.bNat (𝟙 X) (𝟙 Y)).hom ((λ_ (β.bApp X Y)).hom ≫ (ρ_ (β.bApp X Y)).inv) := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.iso_refl, Red.tgt_refl, Red.tgt_ofTriv,
    Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp]
  exact core_naturality_id β.hom (X, Y) _ _ (congrArg Iso.hom (Triv.iso_tensorHom_id S X Y))
    (Triv.iso_tensorSwap S X Y)

end CategoryTheory.Bicategory

namespace SymBicatId

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {S : TensorAssociator M} {π : Pentagonator S}
  {hπ : π.Associahedron} {U : TensorUnit S} {ν : TwoUnitors U}
  {Sm : SymmetricMonoidalBicategory S π hπ U ν}

/-- The cell `ω` of the identity homomorphism is a unit cell. -/
theorem omega_reduces (A B C : M) :
    Reduces (omega (S := S) A B C).hom
      ((λ_ _).hom ≫ (λ_ (S.assocApp A B C)).hom ≫ (ρ_ (S.assocApp A B C)).inv ≫
        S.assocApp A B C ◁ (ρ_ _).inv) := by
  have h := unitCell_reduces (S.assocApp A B C) (t := S.tensorHom (𝟙 (S.tensorObj A B)) (𝟙 C))
    (t' := S.tensorHom (𝟙 A) (𝟙 (S.tensorObj B C)))
  rw [Triv.iso_tensorHom_id, Triv.iso_tensorHom_id] at h
  exact h

/-- (BHA1) for identity data, over plain cells. -/
theorem core_id_bha1 {C : Type*} [Bicategory C] {P₀ P₁ P₂ P₃ P₄ P₅ : C}
    {t₁ : P₀ ⟶ P₀} {b₁ : P₀ ⟶ P₁} {a₃ : P₁ ⟶ P₂} {b₂ : P₂ ⟶ P₃} {a₁ : P₀ ⟶ P₄} {β : P₄ ⟶ P₅}
    {a₂ : P₅ ⟶ P₃} {t₂ : P₃ ⟶ P₃} {t₃ : P₄ ⟶ P₄} {t₄ : P₅ ⟶ P₅} {t₅ : P₁ ⟶ P₁} {t₆ : P₂ ⟶ P₂}
    [Triv t₁] [Triv t₂] [Triv t₃] [Triv t₄] [Triv t₅] [Triv t₆]
    (R : a₁ ≫ β ≫ a₂ ≅ b₁ ≫ a₃ ≫ b₂) (E : b₁ ≫ a₃ ≫ b₂ ≅ a₁ ≫ β ≫ a₂) (hE : E.hom = R.inv)
    (ω₁ : t₁ ≫ 𝟙 P₀ ≫ a₁ ≅ a₁ ≫ t₃ ≫ 𝟙 P₄)
    (hω₁ : Reduces ω₁.hom ((λ_ _).hom ≫ (λ_ a₁).hom ≫ (ρ_ a₁).inv ≫ a₁ ◁ (ρ_ _).inv))
    (u₁ : β ≫ 𝟙 P₅ ≅ 𝟙 P₄ ≫ β) (hu₁ : Reduces u₁.hom ((ρ_ β).hom ≫ (λ_ β).inv))
    (n₁ : t₃ ≫ β ≅ β ≫ t₄) (hn₁ : Reduces n₁.hom ((λ_ β).hom ≫ (ρ_ β).inv))
    (ω₂ : t₄ ≫ 𝟙 P₅ ≫ a₂ ≅ a₂ ≫ t₂ ≫ 𝟙 P₃)
    (hω₂ : Reduces ω₂.hom ((λ_ _).hom ≫ (λ_ a₂).hom ≫ (ρ_ a₂).inv ≫ a₂ ◁ (ρ_ _).inv))
    (X₁ : b₁ ≫ 𝟙 P₁ ≅ 𝟙 P₀ ≫ b₁) (hX₁ : Reduces X₁.hom ((ρ_ b₁).hom ≫ (λ_ b₁).inv))
    (Y₁ : t₁ ≫ b₁ ≅ b₁ ≫ t₅) (hY₁ : Reduces Y₁.hom ((λ_ b₁).hom ≫ (ρ_ b₁).inv))
    (ω₃ : t₅ ≫ 𝟙 P₁ ≫ a₃ ≅ a₃ ≫ t₆ ≫ 𝟙 P₂)
    (hω₃ : Reduces ω₃.hom ((λ_ _).hom ≫ (λ_ a₃).hom ≫ (ρ_ a₃).inv ≫ a₃ ◁ (ρ_ _).inv))
    (X₂ : b₂ ≫ 𝟙 P₃ ≅ 𝟙 P₂ ≫ b₂) (hX₂ : Reduces X₂.hom ((ρ_ b₂).hom ≫ (λ_ b₂).inv))
    (Y₂ : t₆ ≫ b₂ ≅ b₂ ≫ t₂) (hY₂ : Reduces Y₂.hom ((λ_ b₂).hom ≫ (ρ_ b₂).inv)) :
    ((whiskerLeftIso _ (whiskerLeftIso _ E) ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso ω₁ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (u₁.symm) _)) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
      whiskerLeftIso _ (whiskerRightIso n₁ _) ≪≫
      whiskerLeftIso _ (α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ ω₂) :
        t₁ ≫ 𝟙 P₀ ≫ b₁ ≫ a₃ ≫ b₂ ≅ a₁ ≫ β ≫ a₂ ≫ t₂ ≫ 𝟙 P₃)).hom =
    ((whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
      whiskerLeftIso _ (whiskerRightIso (X₁.symm) _) ≪≫
      whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso Y₁ _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ whiskerLeftIso _ (whiskerRightIso ω₃ _) ≪≫
      whiskerLeftIso _ (α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (X₂.symm))) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso Y₂ _)) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (R.symm) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (α_ _ _ _) :
        t₁ ≫ 𝟙 P₀ ≫ b₁ ≫ a₃ ≫ b₂ ≅ a₁ ≫ β ≫ a₂ ≫ t₂ ≫ 𝟙 P₃)).hom := by
  have hu₁' := Reduces.iso_inv u₁ (ρ_ β ≪≫ (λ_ β).symm) hu₁
  have hX₁' := Reduces.iso_inv X₁ (ρ_ b₁ ≪≫ (λ_ b₁).symm) hX₁
  have hX₂' := Reduces.iso_inv X₂ (ρ_ b₂ ≪≫ (λ_ b₂).symm) hX₂
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv,
    Iso.symm_inv] at hu₁' hX₁' hX₂' ⊢
  have hE' := Reduces.atom E.hom rfl rfl (by
    simp only [Red.iso_comp, Red.iso_refl, Red.tgt_refl, Iso.trans_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.comp_id,
      Category.id_comp, eqToHom_refl])
  have hR := Reduces.atom R.inv rfl rfl (by
    simp only [Red.iso_comp, Red.iso_refl, Red.tgt_refl, Iso.trans_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.comp_id,
      Category.id_comp, eqToHom_refl])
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
      Category.comp_id, hE]
    bicategory

/-- The identity braided monoidal homomorphism data satisfy (BHA1). -/
theorem braidedId_bha1 : (braidedId Sm).BHA1 := by
  intro A B C
  refine core_id_bha1
    (t₁ := S.tensorHom (𝟙 (S.tensorObj A B)) (𝟙 C))
    (t₂ := S.tensorHom (𝟙 B) (𝟙 (S.tensorObj C A)))
    (t₃ := S.tensorHom (𝟙 A) (𝟙 (S.tensorObj B C)))
    (t₄ := S.tensorHom (𝟙 (S.tensorObj B C)) (𝟙 A))
    (t₅ := S.tensorHom (𝟙 (S.tensorObj B A)) (𝟙 C))
    (t₆ := S.tensorHom (𝟙 B) (𝟙 (S.tensorObj A C)))
    (Sm.hexagonators.hexR A B C) _ ?_ (omega A B C) (omega_reduces A B C) (idNat _)
    (idNat_reduces _) (Sm.braiding.bNat (𝟙 A) (𝟙 (S.tensorObj B C)))
    (bNat_id_reduces Sm.braiding A (S.tensorObj B C)) (omega B C A) (omega_reduces B C A)
    _ ?_ _ ?_ (omega B A C) (omega_reduces B A C) _ ?_ _ ?_
  · change (_ ◁ 𝟙 _ ≫ 𝟙 _) ≫ (Sm.hexagonators.hexR A B C).inv ≫ 𝟙 _ ≫ _ ◁ 𝟙 _ = _
    simp only [whiskerLeft_id, Category.id_comp, Category.comp_id]
  · exact whiskerRight_trans_idNat_reduces _ (S.tensor.map₂_id _)
  · exact tensorNat_reduces S (idNat (Sm.braiding.bApp A B)).symm (Iso.refl (𝟙 C ≫ 𝟙 C))
      (idNat_symm_reduces _) (refl_id_reduces C)
  · exact whiskerRight_trans_idNat_reduces _ (S.tensor.map₂_id _)
  · exact tensorNat_reduces S (Iso.refl (𝟙 B ≫ 𝟙 B)) (idNat (Sm.braiding.bApp A C)).symm
      (refl_id_reduces B) (idNat_symm_reduces _)

end SymBicatId
