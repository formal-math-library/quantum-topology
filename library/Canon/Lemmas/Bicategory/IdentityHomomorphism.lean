/-
The identity homomorphism of a monoidal bicategory satisfies the axioms of a monoidal
homomorphism, over arbitrary monoidal bicategories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricIdentity
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.Lemmas.Bicategory.TensorUnitCells

/-!
# The identity homomorphism is a monoidal homomorphism

For an arbitrary monoidal bicategory `MB` on `M`, the identity monoidal homomorphism data
`SymBicatId.monoidalId MB.tensorUnit` satisfy the axiom (HTA1): `SymBicatId.monoidalId_hta1`.

All 1-cells of the two pastings of (HTA1) other than associators are tensor products of
identities, and all 2-cells other than the pentagonator are unit cells: naturality squares of
the associator and of the tensor comparison at identities, and tensor products of the cells
`ω` of the identity homomorphism, which are built from unit constraints. With the reduction of
`Canon.Lemmas.Bicategory.UnitReduction` both pastings reduce to the pentagonator between
structural isomorphisms (`core_id_hta1`, over plain cells), and agree by coherence.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace SymBicatId

section Tensor

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] (S : TensorAssociator M)

/-- The tensor of two unit squares with two trivialised 1-cells on either side is such a unit
square. -/
theorem tensorIso33_reduces {a a' b b' : M} {q₁ q₁' : a ⟶ a} {x : a ⟶ a'} {r₁ r₁' : a' ⟶ a'}
    {q₂ q₂' : b ⟶ b} {y : b ⟶ b'} {r₂ r₂' : b' ⟶ b'} [Triv q₁] [Triv q₁'] [Triv r₁] [Triv r₁']
    [Triv q₂] [Triv q₂'] [Triv r₂] [Triv r₂'] (e₁ : q₁ ≫ q₁' ≫ x ≅ x ≫ r₁ ≫ r₁')
    (e₂ : q₂ ≫ q₂' ≫ y ≅ y ≫ r₂ ≫ r₂')
    (h₁ : Reduces e₁.hom (whiskerLeftIso (𝟙 a) (λ_ x) ≪≫ λ_ x ≪≫ (ρ_ x).symm ≪≫
      whiskerLeftIso x (ρ_ (𝟙 a')).symm).hom)
    (h₂ : Reduces e₂.hom (whiskerLeftIso (𝟙 b) (λ_ y) ≪≫ λ_ y ≪≫ (ρ_ y).symm ≪≫
      whiskerLeftIso y (ρ_ (𝟙 b')).symm).hom) :
    Reduces (S.tensorIso33 e₁ e₂).hom
      (whiskerLeftIso (𝟙 _) (λ_ (S.tensorHom x y)) ≪≫ λ_ (S.tensorHom x y) ≪≫
        (ρ_ (S.tensorHom x y)).symm ≪≫ whiskerLeftIso (S.tensorHom x y) (ρ_ (𝟙 _)).symm).hom := by
  unfold Reduces at *
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.iso_refl, Red.tgt_refl, Red.tgt_ofTriv,
    Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp, Iso.symm_hom,
    Category.assoc] at h₁ h₂ ⊢
  exact core_map₂_unitSquare₃₃ S.tensor (x ×ₘ y) (Iso.prod Triv.iso Triv.iso)
    (Iso.prod Triv.iso Triv.iso) (Iso.prod Triv.iso Triv.iso) (Iso.prod Triv.iso Triv.iso)
    (e₁.hom ×ₘ e₂.hom) (Prod.ext h₁ h₂)

/-- The cell `ω` of the identity homomorphism is a unit square with two trivialised 1-cells on
either side. -/
theorem omega_reduces₃₃ (A B C : M) :
    Reduces (omega (S := S) A B C).hom
      (whiskerLeftIso (𝟙 _) (λ_ (S.assocApp A B C)) ≪≫ λ_ (S.assocApp A B C) ≪≫
        (ρ_ (S.assocApp A B C)).symm ≪≫ whiskerLeftIso (S.assocApp A B C) (ρ_ (𝟙 _)).symm).hom := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.iso_refl, Red.tgt_refl, Red.tgt_ofTriv,
    Triv.iso_id, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp, Iso.symm_hom,
    Category.assoc, omega]
  rw [Triv.iso_tensorHom_id, Triv.iso_tensorHom_id]
  have h : ((S.tensorIdIso A (S.tensorObj B C)).inv ≫
      (ρ_ (S.tensorHom (𝟙 A) (𝟙 (S.tensorObj B C)))).inv) ≫
      (S.tensorIdIso A (S.tensorObj B C)).hom ▷ 𝟙 (S.tensorObj A (S.tensorObj B C)) =
      (ρ_ (𝟙 (S.tensorObj A (S.tensorObj B C)))).inv := by
    rw [Category.assoc, ← rightUnitor_inv_naturality, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp, h]
  bicategory

end Tensor

/-- (HTA1) for the identity homomorphism, over plain cells: all 1-cells but `a₁`, `a₂`, `a₃`,
`b₁`, `b₂` are trivialised, `p` is an arbitrary 2-cell (the pentagonator), and all other
2-cells are unit cells. -/
theorem core_id_hta1 {C : Type*} [Bicategory C] {P₀ P₁ P₂ P₃ P₄ : C}
    {t₁ t₂ c₀ : P₀ ⟶ P₀} {a₁ : P₀ ⟶ P₁} {t₃ t₄ c₁ : P₁ ⟶ P₁} {a₂ : P₁ ⟶ P₂}
    {s₃ s₄ c₂ : P₂ ⟶ P₂} {a₃ : P₂ ⟶ P₃} {s₁ s₂ c₃ : P₃ ⟶ P₃} {b₁ : P₀ ⟶ P₄}
    {r₁ r₂ r₃ r₄ r₅ r₆ c₄ : P₄ ⟶ P₄} {b₂ : P₄ ⟶ P₃}
    [Triv t₁] [Triv t₂] [Triv c₀] [Triv t₃] [Triv t₄] [Triv c₁] [Triv s₃] [Triv s₄] [Triv c₂]
    [Triv s₁] [Triv s₂] [Triv c₃] [Triv r₁] [Triv r₂] [Triv r₃] [Triv r₄] [Triv r₅] [Triv r₆]
    [Triv c₄]
    (n₁ : a₁ ≫ c₁ ≅ c₀ ≫ a₁) (hn₁ : Reduces n₁.inv ((λ_ a₁).hom ≫ (ρ_ a₁).inv))
    (e₁ : a₁ ≅ a₁) (he₁ : e₁.hom = 𝟙 a₁)
    (W₁ : t₁ ≫ t₂ ≫ a₁ ≅ a₁ ≫ t₃ ≫ t₄)
    (hW₁ : Reduces W₁.hom (whiskerLeftIso (𝟙 P₀) (λ_ a₁) ≪≫ λ_ a₁ ≪≫ (ρ_ a₁).symm ≪≫
      whiskerLeftIso a₁ (ρ_ (𝟙 P₁)).symm).hom)
    (W₂ : t₄ ≫ c₁ ≫ a₂ ≅ a₂ ≫ s₃ ≫ c₂)
    (hW₂ : Reduces W₂.hom (whiskerLeftIso (𝟙 P₁) (λ_ a₂) ≪≫ λ_ a₂ ≪≫ (ρ_ a₂).symm ≪≫
      whiskerLeftIso a₂ (ρ_ (𝟙 P₂)).symm).hom)
    (W₃ : t₃ ≫ a₂ ≅ a₂ ≫ s₄) (hW₃ : Reduces W₃.hom (λ_ a₂ ≪≫ (ρ_ a₂).symm).hom)
    (n₂ : a₃ ≫ c₃ ≅ c₂ ≫ a₃) (hn₂ : Reduces n₂.inv ((λ_ a₃).hom ≫ (ρ_ a₃).inv))
    (e₂ : a₃ ≅ a₃) (he₂ : e₂.hom = 𝟙 a₃)
    (W₄ : s₄ ≫ s₃ ≫ a₃ ≅ a₃ ≫ s₁ ≫ s₂)
    (hW₄ : Reduces W₄.hom (whiskerLeftIso (𝟙 P₂) (λ_ a₃) ≪≫ λ_ a₃ ≪≫ (ρ_ a₃).symm ≪≫
      whiskerLeftIso a₃ (ρ_ (𝟙 P₃)).symm).hom)
    (p : a₁ ≫ a₂ ≫ a₃ ≅ b₁ ≫ b₂) (q : a₁ ≫ a₂ ≫ a₃ ⟶ b₁ ≫ b₂) (hq : q = p.hom)
    (V₁ : t₂ ≫ c₀ ≫ b₁ ≅ b₁ ≫ r₁ ≫ c₄)
    (hV₁ : Reduces V₁.hom (whiskerLeftIso (𝟙 P₀) (λ_ b₁) ≪≫ λ_ b₁ ≪≫ (ρ_ b₁).symm ≪≫
      whiskerLeftIso b₁ (ρ_ (𝟙 P₄)).symm).hom)
    (V₂ : t₁ ≫ b₁ ≅ b₁ ≫ r₂) (hV₂ : Reduces V₂.hom (λ_ b₁ ≪≫ (ρ_ b₁).symm).hom)
    (f₂ : r₂ ≅ r₃) (hf₂ : Reduces f₂.hom (𝟙 (𝟙 P₄)))
    (V₃ : r₃ ≫ r₁ ≅ r₄ ≫ r₅) (hV₃ : Reduces V₃.hom (𝟙 (𝟙 P₄ ≫ 𝟙 P₄)))
    (V₄ : r₅ ≫ c₄ ≫ b₂ ≅ b₂ ≫ s₂ ≫ c₃)
    (hV₄ : Reduces V₄.hom (whiskerLeftIso (𝟙 P₄) (λ_ b₂) ≪≫ λ_ b₂ ≪≫ (ρ_ b₂).symm ≪≫
      whiskerLeftIso b₂ (ρ_ (𝟙 P₃)).symm).hom)
    (f₅ : r₄ ≅ r₆) (hf₅ : Reduces f₅.hom (𝟙 (𝟙 P₄)))
    (V₅ : r₆ ≫ b₂ ≅ b₂ ≫ s₁) (hV₅ : Reduces V₅.hom (λ_ b₂ ≪≫ (ρ_ b₂).symm).hom) :
    (𝟙 _ ⊗≫
      (t₁ ≫ t₂) ◁ (n₁.inv ≫ e₁.hom ▷ c₁) ▷ (a₂ ≫ a₃) ⊗≫
      W₁.hom ▷ (c₁ ≫ a₂ ≫ a₃) ⊗≫
      (a₁ ≫ t₃) ◁ W₂.hom ▷ a₃ ⊗≫
      a₁ ◁ W₃.hom ▷ (s₃ ≫ c₂ ≫ a₃) ⊗≫
      (a₁ ≫ a₂ ≫ s₄ ≫ s₃) ◁ (n₂.inv ≫ e₂.hom ▷ c₃) ⊗≫
      (a₁ ≫ a₂) ◁ W₄.hom ▷ c₃ ⊗≫
      p.hom ▷ (s₁ ≫ s₂ ≫ c₃) ⊗≫ 𝟙 _ :
        t₁ ≫ t₂ ≫ c₀ ≫ a₁ ≫ a₂ ≫ a₃ ⟶ b₁ ≫ b₂ ≫ s₁ ≫ s₂ ≫ c₃) =
    𝟙 _ ⊗≫
      (t₁ ≫ t₂ ≫ c₀) ◁ q ⊗≫
      t₁ ◁ V₁.hom ▷ b₂ ⊗≫
      (V₂.hom ≫ b₁ ◁ f₂.hom) ▷ (r₁ ≫ c₄ ≫ b₂) ⊗≫
      b₁ ◁ V₃.hom ▷ (c₄ ≫ b₂) ⊗≫
      (b₁ ≫ r₄) ◁ V₄.hom ⊗≫
      b₁ ◁ (f₅.hom ▷ b₂ ≫ V₅.hom) ▷ (s₂ ≫ c₃) ⊗≫ 𝟙 _ := by
  subst hq
  have hp := Reduces.atom p.hom rfl rfl (by
    simp only [Red.iso_comp, Red.iso_refl, Red.tgt_refl, Iso.trans_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.comp_id,
      Category.id_comp, eqToHom_refl])
  simp only [he₁, he₂, id_whiskerRight, Category.comp_id]
  simp only [bicategoricalComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  apply Reduces.eq_of
  · apply_rules (maxDepth := 200) [Reduces.comp, Reduces.whiskerLeft, Reduces.whiskerRight,
      Reduces.associator_hom, Reduces.associator_inv, Reduces.leftUnitor_hom,
      Reduces.leftUnitor_inv, Reduces.rightUnitor_hom, Reduces.rightUnitor_inv, Reduces.id]
  · apply_rules (maxDepth := 200) [Reduces.comp, Reduces.whiskerLeft, Reduces.whiskerRight,
      Reduces.associator_hom, Reduces.associator_inv, Reduces.leftUnitor_hom,
      Reduces.leftUnitor_inv, Reduces.rightUnitor_hom, Reduces.rightUnitor_inv, Reduces.id]
  · simp only [Red.tgt_comp, Red.tgt_refl, Red.tgt_ofTriv, eqToHom_refl, Category.id_comp,
      Category.comp_id, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
    bicategory

/-- The identity of `𝟙 ≫ 𝟙 ≫ 𝟙` is a unit square with two identities on either side. -/
theorem refl₃_reduces {C : Type*} [Bicategory C] (a : C) :
    Reduces (f := 𝟙 a ≫ 𝟙 a ≫ 𝟙 a) (g := 𝟙 a ≫ 𝟙 a ≫ 𝟙 a) (Iso.refl (𝟙 a ≫ 𝟙 a ≫ 𝟙 a)).hom
      (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a)) ≪≫ λ_ (𝟙 a) ≪≫ (ρ_ (𝟙 a)).symm ≪≫
        whiskerLeftIso (𝟙 a) (ρ_ (𝟙 a)).symm).hom := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.tgt_ofTriv, Triv.iso_id, Iso.trans_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id,
    Category.comp_id, Category.id_comp, Iso.symm_hom, unitors_equal, Iso.hom_inv_id_assoc,
    ← whiskerLeft_comp, Iso.hom_inv_id]

/-- The unit square `ρ ≫ λ⁻¹` of an identity reduces to the identity. -/
theorem idNat_hom_triv_reduces {C : Type*} [Bicategory C] (a : C) :
    Reduces (f := 𝟙 a ≫ 𝟙 a) (g := 𝟙 a ≫ 𝟙 a) (idNat (𝟙 a)).hom (𝟙 (𝟙 a ≫ 𝟙 a)) := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.tgt_ofTriv, Red.tgt_comp, Triv.iso_id,
    Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight,
    whiskerLeft_id, Category.comp_id, Iso.symm_hom, unitors_inv_equal, Iso.hom_inv_id, idNat]

/-- The unit square `λ ≫ ρ⁻¹` of an identity reduces to the identity. -/
theorem idNat_inv_triv_reduces {C : Type*} [Bicategory C] (a : C) :
    Reduces (f := 𝟙 a ≫ 𝟙 a) (g := 𝟙 a ≫ 𝟙 a) (idNat (𝟙 a)).symm.hom (𝟙 (𝟙 a ≫ 𝟙 a)) := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.tgt_ofTriv, Red.tgt_comp, Triv.iso_id,
    Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight,
    whiskerLeft_id, Category.comp_id, Iso.symm_hom, unitors_equal, Iso.hom_inv_id, idNat,
    Iso.trans_inv, Iso.symm_inv]

variable {M : Type u₁} [Bicategory.{w₁, v₁} M]

/-- The identity homomorphism carries a 2-cell to itself, through its composition
constraints. -/
theorem monoidalId_map₂_conj {S : TensorAssociator M} (U : TensorUnit S) {X Y Z W V : M}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ W} {k : X ⟶ V} {l : V ⟶ W} (η : f ≫ g ≫ h ⟶ k ≫ l) :
    ((monoidalId U).mapComp₃ f g h).inv ≫ (monoidalId U).map₂ η ≫
      ((monoidalId U).mapComp k l).hom = η := by
  show (Iso.refl (f ≫ g ≫ h) ≪≫ whiskerLeftIso f (Iso.refl (g ≫ h))).inv ≫ η ≫ 𝟙 (k ≫ l) = η
  simp

/-- The identity monoidal homomorphism data of a monoidal bicategory satisfy (HTA1). -/
theorem monoidalId_hta1 (MB : MonoidalBicategory M) :
    (monoidalId MB.tensorUnit).HTA1 MB MB := by
  intro A B C D
  exact core_id_hta1
    (t₁ := MB.tensorHom (MB.tensorHom (𝟙 (MB.tensorObj A B)) (𝟙 C)) (𝟙 D))
    (t₂ := MB.tensorHom (𝟙 (MB.tensorObj (MB.tensorObj A B) C)) (𝟙 D))
    (c₀ := 𝟙 (MB.tensorObj (MB.tensorObj (MB.tensorObj A B) C) D))
    (a₁ := MB.tensorHom (MB.assocApp A B C) (𝟙 D))
    (t₃ := MB.tensorHom (MB.tensorHom (𝟙 A) (𝟙 (MB.tensorObj B C))) (𝟙 D))
    (t₄ := MB.tensorHom (𝟙 (MB.tensorObj A (MB.tensorObj B C))) (𝟙 D))
    (c₁ := 𝟙 (MB.tensorObj (MB.tensorObj A (MB.tensorObj B C)) D))
    (a₂ := MB.assocApp A (MB.tensorObj B C) D)
    (s₃ := MB.tensorHom (𝟙 A) (𝟙 (MB.tensorObj (MB.tensorObj B C) D)))
    (s₄ := MB.tensorHom (𝟙 A) (MB.tensorHom (𝟙 (MB.tensorObj B C)) (𝟙 D)))
    (c₂ := 𝟙 (MB.tensorObj A (MB.tensorObj (MB.tensorObj B C) D)))
    (a₃ := MB.tensorHom (𝟙 A) (MB.assocApp B C D))
    (s₁ := MB.tensorHom (𝟙 A) (MB.tensorHom (𝟙 B) (𝟙 (MB.tensorObj C D))))
    (s₂ := MB.tensorHom (𝟙 A) (𝟙 (MB.tensorObj B (MB.tensorObj C D))))
    (c₃ := 𝟙 (MB.tensorObj A (MB.tensorObj B (MB.tensorObj C D))))
    (b₁ := MB.assocApp (MB.tensorObj A B) C D)
    (r₁ := MB.tensorHom (𝟙 (MB.tensorObj A B)) (𝟙 (MB.tensorObj C D)))
    (r₂ := MB.tensorHom (𝟙 (MB.tensorObj A B)) (MB.tensorHom (𝟙 C) (𝟙 D)))
    (r₃ := MB.tensorHom (𝟙 (MB.tensorObj A B)) (𝟙 (MB.tensorObj C D)))
    (r₄ := MB.tensorHom (𝟙 (MB.tensorObj A B)) (𝟙 (MB.tensorObj C D)))
    (r₅ := MB.tensorHom (𝟙 (MB.tensorObj A B)) (𝟙 (MB.tensorObj C D)))
    (r₆ := MB.tensorHom (MB.tensorHom (𝟙 A) (𝟙 B)) (𝟙 (MB.tensorObj C D)))
    (c₄ := 𝟙 (MB.tensorObj (MB.tensorObj A B) (MB.tensorObj C D)))
    (b₂ := MB.assocApp A B (MB.tensorObj C D))
    ((monoidalId MB.tensorUnit).χNat (MB.assocApp A B C) (𝟙 D)) (Reduces.unitSquare_inv _)
    (MB.tensorHomIso (Iso.refl _) ((monoidalId MB.tensorUnit).mapId D)) (MB.tensor.map₂_id _)
    (MB.tensorIso33 ((monoidalId MB.tensorUnit).ωFig A B C).symm (Iso.refl _))
    (tensorIso33_reduces MB.toTensorAssociator _ _ (omega_reduces₃₃ MB.toTensorAssociator A B C)
      (refl₃_reduces D))
    ((monoidalId MB.tensorUnit).ω A (MB.tensorObj B C) D)
    (omega_reduces₃₃ MB.toTensorAssociator A (MB.tensorObj B C) D)
    (MB.assocNat (𝟙 A) (𝟙 (MB.tensorObj B C)) (𝟙 D))
    (assocNat_id_reduces MB.toTensorAssociator A (MB.tensorObj B C) D)
    ((monoidalId MB.tensorUnit).χNat (𝟙 A) (MB.assocApp B C D)) (Reduces.unitSquare_inv _)
    (MB.tensorHomIso ((monoidalId MB.tensorUnit).mapId A) (Iso.refl _)) (MB.tensor.map₂_id _)
    (MB.tensorIso33 (Iso.refl _) ((monoidalId MB.tensorUnit).ωFig B C D).symm)
    (tensorIso33_reduces MB.toTensorAssociator _ _ (refl₃_reduces A)
      (omega_reduces₃₃ MB.toTensorAssociator B C D))
    (MB.pentagonator.app A B C D) _ (monoidalId_map₂_conj MB.tensorUnit _)
    ((monoidalId MB.tensorUnit).ω (MB.tensorObj A B) C D)
    (omega_reduces₃₃ MB.toTensorAssociator (MB.tensorObj A B) C D)
    (MB.assocNat (𝟙 (MB.tensorObj A B)) (𝟙 C) (𝟙 D))
    (assocNat_id_reduces MB.toTensorAssociator (MB.tensorObj A B) C D)
    (MB.tensorHomIso (Iso.refl _) (MB.tensorIdIso C D))
    (tensorHomIso_triv_reduces MB.toTensorAssociator _ _ (Reduces.id _)
      (tensorIdIso_hom_reduces MB.toTensorAssociator C D))
    (MB.tensorNat (idNat (𝟙 (MB.tensorObj A B))) (idNat (𝟙 (MB.tensorObj C D))).symm)
    (tensorNat_triv_reduces MB.toTensorAssociator _ _ (idNat_hom_triv_reduces _)
      (idNat_inv_triv_reduces _))
    ((monoidalId MB.tensorUnit).ω A B (MB.tensorObj C D))
    (omega_reduces₃₃ MB.toTensorAssociator A B (MB.tensorObj C D))
    (MB.tensorHomIso (MB.tensorIdIso A B).symm (Iso.refl _))
    (tensorHomIso_triv_reduces MB.toTensorAssociator _ _
      (tensorIdIso_inv_reduces MB.toTensorAssociator A B) (Reduces.id _))
    (MB.assocNat (𝟙 A) (𝟙 B) (𝟙 (MB.tensorObj C D)))
    (assocNat_id_reduces MB.toTensorAssociator A B (MB.tensorObj C D))

end SymBicatId

