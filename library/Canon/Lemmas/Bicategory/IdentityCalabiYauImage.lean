/-
The identity homomorphism of a symmetric monoidal bicategory and the comparison of Serre
automorphisms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauImage
import Canon.Lemmas.Bicategory.IdentitySymmetricHomomorphism

/-!
# The comparison of Serre automorphisms under the identity homomorphism

For a symmetric monoidal bicategory `M`, with no strictness assumed, the comparison of Serre
automorphisms under the identity homomorphism of `M`
(`TensorComparison.serreSquarePasting`), formed for 1-cells `ev`, `evR` and
their unit squares `ev ≫ 𝟙 ≅ 𝟙 ≫ ev`, `evR ≫ 𝟙 ≅ 𝟙 ≫ evR`, is the identity 2-cell
(`SymBicatId.braidedId_serreSquarePasting_hom`).

The comparison is a pasting of seven squares (`serreSquarePasting_eq`).  For the identity
homomorphism the vertical sides of the squares are identity 1-cells and tensor products of
identity 1-cells, and each square is a *unit square*: the cells `δ` and `ω` of the identity
data, the mates of `δ` and `ω` under the adjoint equivalences of the right unitor and of the
associator (unit squares by a triangle identity), and naturality squares of the tensor
comparison with tensor products of unit squares.  The unit cells are removed by the reduction
of `Canon.Lemmas.Bicategory.UnitReduction`; what is left is an identity 2-cell, up to
coherence (`SymBicatId.core_serre_paste`, over plain cells of a bicategory).

## Main results

* `BraidedMonoidalHomomorphismData.serreSquarePasting_eq`: the comparison of Serre
  automorphisms as the pasting of seven named squares.
* `SymBicatId.core_serreSqNat_reduces`, `SymBicatId.core_serreSqMate_reduces`: squares pasted
  from unit squares, and the mate of a unit square under an adjoint equivalence, are unit
  squares.
* `SymBicatId.braidedId_serreSquarePasting_hom`: the comparison under the identity
  homomorphism is the identity 2-cell.
* `SymMonBicat.idHom_mapAdjunction`: the identity homomorphism carries an adjunction to
  itself.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.BraidedMonoidalHomomorphismData

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  {C : MonoidalBicategory B} {C' : MonoidalBicategory B'}
  {Br : BraidedMonoidalBicategory C.toTensorAssociator C.pentagonator C.associahedron
    C.tensorUnit C.twoUnitors}
  {Br' : BraidedMonoidalBicategory C'.toTensorAssociator C'.pentagonator C'.associahedron
    C'.tensorUnit C'.twoUnitors}
  (H : BraidedMonoidalHomomorphismData Br Br')

/-- The first square of the comparison of Serre automorphisms: the constraint `δ` for the
inverse right unitor. -/
def serreSq₁ (X : B) :
    𝟙 (H.obj X) ≫ H.map (C.tensorUnit.rInvApp X) ≅
      C'.tensorUnit.rInvApp (H.obj X) ≫
        C'.tensorHom (𝟙 (H.obj X)) H.ι.hom ≫ H.χApp X C.tensorUnit.unit :=
  λ_ _ ≪≫ H.δFig X

/-- The square of the comparison of Serre automorphisms at `1 ⊗ f` for a 1-cell `f` with a
comparison 2-cell `ε`, between the comparison 1-cells `(1 ⊗′ p) ≫ χ` and `(1 ⊗′ q) ≫ χ`. -/
def serreSqLeft (X : B) {Y Z : B} {Y' Z' : B'} (f : Y ⟶ Z) (f' : Y' ⟶ Z') (p : Y' ⟶ H.obj Y)
    (q : Z' ⟶ H.obj Z) (ε : f' ≫ q ≅ p ≫ H.map f) :
    (C'.tensorHom (𝟙 (H.obj X)) p ≫ H.χApp X Y) ≫ H.map (C.tensorHom (𝟙 X) f) ≅
      C'.tensorHom (𝟙 (H.obj X)) f' ≫ C'.tensorHom (𝟙 (H.obj X)) q ≫ H.χApp X Z :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (C'.tensorHom (𝟙 (H.obj X)) p) (TensorComparison.χNatLeft H.χ.hom X f).symm ≪⊗≫
    whiskerRightIso ((C'.tensorCompLeft (H.obj X) p (H.map f)).symm ≪≫
        C'.tensorHomIso (Iso.refl (𝟙 (H.obj X))) ε.symm ≪≫
        C'.tensorCompLeft (H.obj X) f' q)
      (H.χApp X Z) ≪⊗≫ Iso.refl _

/-- The third square: the mate of the constraint `ω` for the inverse associator. -/
def serreSq₃ (X Y : B) :
    (C'.tensorHom (𝟙 (H.obj X)) (H.χApp X Y) ≫ H.χApp X (C.tensorObj X Y)) ≫
        H.map (C.assocInvApp X X Y) ≅
      C'.assocInvApp (H.obj X) (H.obj X) (H.obj Y) ≫
        C'.tensorHom (H.χApp X X) (𝟙 (H.obj Y)) ≫ H.χApp (C.tensorObj X X) Y :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso (C'.assocCounitIso (H.obj X) (H.obj X) (H.obj Y)).symm
      ((C'.tensorHom (𝟙 (H.obj X)) (H.χApp X Y) ≫ H.χApp X (C.tensorObj X Y)) ≫
        H.map (C.assocInvApp X X Y)) ≪⊗≫
    whiskerLeftIso (C'.assocInvApp (H.obj X) (H.obj X) (H.obj Y))
      (whiskerRightIso (H.ωFig X X Y) (H.map (C.assocInvApp X X Y))) ≪⊗≫
    whiskerLeftIso (C'.assocInvApp (H.obj X) (H.obj X) (H.obj Y) ≫
        C'.tensorHom (H.χApp X X) (𝟙 (H.obj Y)) ≫ H.χApp (C.tensorObj X X) Y)
      ((H.mapComp (C.assocApp X X Y) (C.assocInvApp X X Y)).symm ≪≫
        H.map₂Iso (C.assocUnitIso X X Y).symm ≪≫ H.mapId _) ≪⊗≫ Iso.refl _

/-- The fourth square: the pseudonaturality of `χ` at the braiding tensored with an identity,
with the braiding constraint `u`. -/
def serreSq₄ (X Y : B) :
    (C'.tensorHom (H.χApp X X) (𝟙 (H.obj Y)) ≫ H.χApp (C.tensorObj X X) Y) ≫
        H.map (C.tensorHom (Br.braiding.bApp X X) (𝟙 Y)) ≅
      C'.tensorHom (Br'.braiding.bApp (H.obj X) (H.obj X)) (𝟙 (H.obj Y)) ≫
        C'.tensorHom (H.χApp X X) (𝟙 (H.obj Y)) ≫ H.χApp (C.tensorObj X X) Y :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (C'.tensorHom (H.χApp X X) (𝟙 (H.obj Y)))
      (TensorComparison.χNatRight H.χ.hom (Br.braiding.bApp X X) Y).symm ≪⊗≫
    whiskerRightIso ((C'.tensorCompRight (H.χApp X X) (H.map (Br.braiding.bApp X X))
          (H.obj Y)).symm ≪≫
        C'.tensorHomIso (show Br'.braiding.bApp (H.obj X) (H.obj X) ≫ H.χApp X X ≅
          H.χApp X X ≫ H.map (Br.braiding.bApp X X) from H.u X X).symm
          (Iso.refl (𝟙 (H.obj Y))) ≪≫
        C'.tensorCompRight (Br'.braiding.bApp (H.obj X) (H.obj X)) (H.χApp X X) (H.obj Y))
      (H.χApp (C.tensorObj X X) Y) ≪⊗≫ Iso.refl _

/-- The fifth square: the constraint `ω` for the associator. -/
def serreSq₅ (X Y : B) :
    (C'.tensorHom (H.χApp X X) (𝟙 (H.obj Y)) ≫ H.χApp (C.tensorObj X X) Y) ≫
        H.map (C.assocApp X X Y) ≅
      C'.assocApp (H.obj X) (H.obj X) (H.obj Y) ≫
        C'.tensorHom (𝟙 (H.obj X)) (H.χApp X Y) ≫ H.χApp X (C.tensorObj X Y) :=
  α_ _ _ _ ≪≫ (H.ωFig X X Y).symm

/-- The seventh square: the constraint `δ` for the right unitor. -/
def serreSq₇ (X : B) :
    (C'.tensorHom (𝟙 (H.obj X)) H.ι.hom ≫ H.χApp X C.tensorUnit.unit) ≫
        H.map (C.tensorUnit.rApp X) ≅ C'.tensorUnit.rApp (H.obj X) ≫ 𝟙 (H.obj X) :=
  α_ _ _ _ ≪≫ H.δ X ≪≫ (ρ_ _).symm

/-- The comparison of Serre automorphisms is the pasting of its seven squares. -/
theorem serreSquarePasting_eq {X Y : B} (ev : C.tensorObj X Y ⟶ C.tensorUnit.unit)
    (evR : C.tensorUnit.unit ⟶ C.tensorObj X Y)
    (ev' : C'.tensorObj (H.obj X) (H.obj Y) ⟶ C'.tensorUnit.unit)
    (evR' : C'.tensorUnit.unit ⟶ C'.tensorObj (H.obj X) (H.obj Y))
    (εev : ev' ≫ H.ι.hom ≅ H.χApp X Y ≫ H.map ev)
    (εR : evR' ≫ H.χApp X Y ≅ H.ι.hom ≫ H.map evR) :
    TensorComparison.serreSquarePasting H.χ.hom H.ι.hom H.ω H.δ H.u ev evR ev' evR' εev εR =
      H.mapComp _ _ ≪≫ whiskerLeftIso _ (H.mapComp _ _ ≪≫ whiskerLeftIso _ (H.mapComp _ _ ≪≫
        whiskerLeftIso _ (H.mapComp _ _ ≪≫ whiskerLeftIso _ (H.mapComp _ _ ≪≫
          whiskerLeftIso _ (H.mapComp _ _))))) ≪≫ (λ_ _).symm ≪≫
        pasteNat (H.serreSq₁ X) (pasteNat (H.serreSqLeft X evR evR' H.ι.hom (H.χApp X Y) εR)
          (pasteNat (H.serreSq₃ X Y) (pasteNat (H.serreSq₄ X Y) (pasteNat (H.serreSq₅ X Y)
            (pasteNat (H.serreSqLeft X ev ev' (H.χApp X Y) H.ι.hom εev) (H.serreSq₇ X)))))) ≪≫
        ρ_ _ :=
  rfl

end CategoryTheory.Bicategory.BraidedMonoidalHomomorphismData

namespace SymBicatId

section Plain

variable {C : Type u} [Bicategory.{w, v} C]

/-- The pasting of seven unit squares along a composite of seven 1-cells, between the inverse
left unitor and the right unitor, is the identity 2-cell. -/
theorem core_serre_paste {P₀ P₁ P₂ P₃ : C} {f₁ : P₀ ⟶ P₁} {f₂ : P₁ ⟶ P₂} {f₃ : P₂ ⟶ P₃}
    {f₄ : P₃ ⟶ P₃} {f₅ : P₃ ⟶ P₂} {f₆ : P₂ ⟶ P₁} {f₇ : P₁ ⟶ P₀} {t₁ c₁ : P₁ ⟶ P₁}
    {t₂ c₂ : P₂ ⟶ P₂} {t₃ c₃ : P₃ ⟶ P₃} [Triv t₁] [Triv c₁] [Triv t₂] [Triv c₂] [Triv t₃]
    [Triv c₃]
    (s₁ : 𝟙 P₀ ≫ f₁ ≅ f₁ ≫ t₁ ≫ c₁)
    (h₁ : Reduces s₁.hom ((λ_ f₁).hom ≫ (ρ_ f₁).inv ≫ f₁ ◁ (λ_ (𝟙 P₁)).inv))
    (s₂ : (t₁ ≫ c₁) ≫ f₂ ≅ f₂ ≫ t₂ ≫ c₂)
    (h₂ : Reduces s₂.hom ((α_ _ _ _).hom ≫ (λ_ _).hom ≫ (λ_ f₂).hom ≫ (ρ_ f₂).inv ≫
      f₂ ◁ (ρ_ (𝟙 P₂)).inv))
    (s₃ : (t₂ ≫ c₂) ≫ f₃ ≅ f₃ ≫ t₃ ≫ c₃)
    (h₃ : Reduces s₃.hom ((α_ _ _ _).hom ≫ (λ_ _).hom ≫ (λ_ f₃).hom ≫ (ρ_ f₃).inv ≫
      f₃ ◁ (ρ_ (𝟙 P₃)).inv))
    (s₄ : (t₃ ≫ c₃) ≫ f₄ ≅ f₄ ≫ t₃ ≫ c₃)
    (h₄ : Reduces s₄.hom ((α_ _ _ _).hom ≫ (λ_ _).hom ≫ (λ_ f₄).hom ≫ (ρ_ f₄).inv ≫
      f₄ ◁ (ρ_ (𝟙 P₃)).inv))
    (s₅ : (t₃ ≫ c₃) ≫ f₅ ≅ f₅ ≫ t₂ ≫ c₂)
    (h₅ : Reduces s₅.hom ((α_ _ _ _).hom ≫ (λ_ _).hom ≫ (λ_ f₅).hom ≫ (ρ_ f₅).inv ≫
      f₅ ◁ (ρ_ (𝟙 P₂)).inv))
    (s₆ : (t₂ ≫ c₂) ≫ f₆ ≅ f₆ ≫ t₁ ≫ c₁)
    (h₆ : Reduces s₆.hom ((α_ _ _ _).hom ≫ (λ_ _).hom ≫ (λ_ f₆).hom ≫ (ρ_ f₆).inv ≫
      f₆ ◁ (ρ_ (𝟙 P₁)).inv))
    (s₇ : (t₁ ≫ c₁) ≫ f₇ ≅ f₇ ≫ 𝟙 P₀)
    (h₇ : Reduces s₇.hom ((α_ _ _ _).hom ≫ ((λ_ _).hom ≫ (λ_ f₇).hom) ≫ (ρ_ f₇).inv)) :
    (Iso.refl (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇) ≪≫
      whiskerLeftIso f₁ (Iso.refl (f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇) ≪≫
        whiskerLeftIso f₂ (Iso.refl (f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇) ≪≫
          whiskerLeftIso f₃ (Iso.refl (f₄ ≫ f₅ ≫ f₆ ≫ f₇) ≪≫
            whiskerLeftIso f₄ (Iso.refl (f₅ ≫ f₆ ≫ f₇) ≪≫
              whiskerLeftIso f₅ (Iso.refl (f₆ ≫ f₇)))))) ≪≫ (λ_ _).symm ≪≫
      pasteNat s₁ (pasteNat s₂ (pasteNat s₃ (pasteNat s₄ (pasteNat s₅ (pasteNat s₆ s₇))))) ≪≫
      ρ_ _).hom = 𝟙 (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇) := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.refl_hom, whiskerLeft_id, Category.id_comp]
  apply Reduces.eq_of
  · apply_rules (maxDepth := 200) [Reduces.comp, Reduces.whiskerLeft, Reduces.whiskerRight,
      Reduces.associator_hom, Reduces.associator_inv, Reduces.leftUnitor_hom,
      Reduces.leftUnitor_inv, Reduces.rightUnitor_hom, Reduces.rightUnitor_inv]
  · exact Reduces.id _
  · simp only [Red.tgt_comp, Red.tgt_refl, Red.tgt_ofTriv]
    bicategory

/-- A square pasted from a unit square of a trivialised 1-cell `c` and a unit square of a
trivialised 1-cell `t` is a double unit square. -/
theorem core_serreSqNat_reduces {P Q : C} {F : P ⟶ Q} {t c : P ⟶ P} {t' c' : Q ⟶ Q} [Triv t]
    [Triv c] [Triv t'] [Triv c'] (n : F ≫ c' ≅ c ≫ F)
    (hn : Reduces n.inv ((λ_ F).hom ≫ (ρ_ F).inv)) (m : t ≫ F ≅ F ≫ t')
    (hm : Reduces m.hom ((λ_ F).hom ≫ (ρ_ F).inv)) :
    Reduces (Iso.refl _ ≪⊗≫ whiskerLeftIso t n.symm ≪⊗≫ whiskerRightIso m c' ≪⊗≫ Iso.refl _ :
        (t ≫ c) ≫ F ≅ F ≫ t' ≫ c').hom
      ((α_ _ _ _).hom ≫ (λ_ _).hom ≫ (λ_ F).hom ≫ (ρ_ F).inv ≫ F ◁ (ρ_ (𝟙 Q)).inv) := by
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom]
  apply Reduces.of_eq
  · apply_rules (maxDepth := 100) [Reduces.comp, Reduces.whiskerLeft, Reduces.whiskerRight,
      Reduces.associator_hom, Reduces.associator_inv, Reduces.leftUnitor_hom,
      Reduces.leftUnitor_inv, Reduces.rightUnitor_hom, Reduces.rightUnitor_inv, Reduces.id]
  · simp only [Red.tgt_comp, Red.tgt_refl, Red.tgt_ofTriv]
    bicategory

/-- The mate of a double unit square under an adjoint equivalence `q ⊣ r`, with the inverses `k`
and `u` of its unit and counit, is a double unit square. -/
theorem core_serreSqMate_reduces {P Q : C} {q : P ⟶ Q} {r : Q ⟶ P} {t c : P ⟶ P}
    {t' c' : Q ⟶ Q} [Triv t] [Triv c] [Triv t'] [Triv c'] (k : q ≫ r ≅ 𝟙 P) (u : 𝟙 Q ≅ r ≫ q)
    (htri : leftZigzag k.inv u.inv = (λ_ q).hom ≫ (ρ_ q).inv)
    (ω : r ≫ t ≫ c ≅ t' ≫ c' ≫ r)
    (hω : Reduces ω.hom (r ◁ (ρ_ (𝟙 P)).hom ≫ (ρ_ r).hom ≫ (λ_ r).inv ≫ (λ_ (𝟙 Q ≫ r)).inv))
    (m : r ≫ q ≅ 𝟙 Q) (hm : m.hom = u.inv) :
    Reduces (Iso.refl _ ≪⊗≫ whiskerRightIso k.symm ((t ≫ c) ≫ q) ≪⊗≫
        whiskerLeftIso q (whiskerRightIso ω q) ≪⊗≫ whiskerLeftIso (q ≫ t' ≫ c') m ≪⊗≫
        Iso.refl _ : (t ≫ c) ≫ q ≅ q ≫ t' ≫ c').hom
      ((α_ _ _ _).hom ≫ (λ_ _).hom ≫ (λ_ q).hom ≫ (ρ_ q).inv ≫ q ◁ (ρ_ (𝟙 Q)).inv) := by
  have hk := Reduces.atom k.inv rfl rfl (by
    simp only [Red.iso_comp, Red.iso_refl, Red.tgt_refl, Iso.trans_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.comp_id,
      Category.id_comp, eqToHom_refl])
  have hu := Reduces.atom u.inv rfl rfl (by
    simp only [Red.iso_comp, Red.iso_refl, Red.tgt_refl, Iso.trans_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.comp_id,
      Category.id_comp, eqToHom_refl])
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, hm]
  apply Reduces.of_eq
  · apply_rules (maxDepth := 100) [Reduces.comp, Reduces.whiskerLeft, Reduces.whiskerRight,
      Reduces.associator_hom, Reduces.associator_inv, Reduces.leftUnitor_hom,
      Reduces.leftUnitor_inv, Reduces.rightUnitor_hom, Reduces.rightUnitor_inv, Reduces.id]
  · simp only [Red.tgt_comp, Red.tgt_refl, Red.tgt_ofTriv, eqToHom_refl, Category.id_comp,
      Category.comp_id]
    calc _ = 𝟙 ((𝟙 P ≫ 𝟙 P) ≫ q) ⊗≫ leftZigzag k.inv u.inv ⊗≫ 𝟙 (q ≫ 𝟙 Q ≫ 𝟙 Q) := by
          unfold leftZigzag; bicategory
      _ = _ := by rw [htri]; bicategory

end Plain

section Tensor

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] (S : TensorAssociator M)

/-- The tensor `1 ⊗ (λ ≫ ρ⁻¹)` of the unit square of a 1-cell `f`, read through the
composition constraints of `1 ⊗ -`, is the unit square of `1 ⊗ f`. -/
theorem tensorCompLeft_idNat_reduces (X : M) {Y Z : M} (f : Y ⟶ Z) :
    Reduces ((S.tensorCompLeft X (𝟙 Y) f).symm ≪≫
        S.tensorHomIso (Iso.refl (𝟙 X)) (idNat f).symm ≪≫ S.tensorCompLeft X f (𝟙 Z)).hom
      ((λ_ (S.tensorHom (𝟙 X) f)).hom ≫ (ρ_ (S.tensorHom (𝟙 X) f)).inv) := by
  have h := tensorNat_reduces S (Iso.refl (𝟙 X ≫ 𝟙 X)) (idNat f).symm (refl_id_reduces X)
    (idNat_symm_reduces f)
  have e : ((S.tensorCompLeft X (𝟙 Y) f).symm ≪≫
      S.tensorHomIso (Iso.refl (𝟙 X)) (idNat f).symm ≪≫ S.tensorCompLeft X f (𝟙 Z)).hom =
      (S.tensorNat (Iso.refl (𝟙 X ≫ 𝟙 X)) (idNat f).symm).hom := by
    simp only [TensorAssociator.tensorCompLeft, TensorAssociator.tensorNat,
      TensorAssociator.tensorHomIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
      Functor.mapIso_hom, Functor.mapIso_inv, PrelaxFunctor.mapFunctor_map, Category.assoc]
    have key : ((λ_ (𝟙 X)).symm.prod (Iso.refl (𝟙 Y ≫ f))).inv ≫
        ((Iso.refl (𝟙 X)).prod (idNat f).symm).hom ≫
        ((λ_ (𝟙 X)).symm.prod (Iso.refl (f ≫ 𝟙 Z))).hom =
        ((Iso.refl (𝟙 X ≫ 𝟙 X)).prod (idNat f).symm).hom :=
      Prod.ext (by simp) (by simp)
    rw [Iso.symm_inv, ← key, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
    simp only [Category.assoc]
  rw [e]
  exact h

/-- The tensor `(λ ≫ ρ⁻¹) ⊗ 1` of the unit square of a 1-cell `b`, read through the
composition constraints of `- ⊗ 1`, is the unit square of `b ⊗ 1`. -/
theorem tensorCompRight_idNat_reduces {X X' : M} (b : X ⟶ X') (Y : M) :
    Reduces ((S.tensorCompRight (𝟙 X) b Y).symm ≪≫
        S.tensorHomIso (idNat b).symm (Iso.refl (𝟙 Y)) ≪≫ S.tensorCompRight b (𝟙 X') Y).hom
      ((λ_ (S.tensorHom b (𝟙 Y))).hom ≫ (ρ_ (S.tensorHom b (𝟙 Y))).inv) := by
  have h := tensorNat_reduces S (idNat b).symm (Iso.refl (𝟙 Y ≫ 𝟙 Y)) (idNat_symm_reduces b)
    (refl_id_reduces Y)
  have e : ((S.tensorCompRight (𝟙 X) b Y).symm ≪≫
      S.tensorHomIso (idNat b).symm (Iso.refl (𝟙 Y)) ≪≫ S.tensorCompRight b (𝟙 X') Y).hom =
      (S.tensorNat (idNat b).symm (Iso.refl (𝟙 Y ≫ 𝟙 Y))).hom := by
    simp only [TensorAssociator.tensorCompRight, TensorAssociator.tensorNat,
      TensorAssociator.tensorHomIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
      Functor.mapIso_hom, Functor.mapIso_inv, PrelaxFunctor.mapFunctor_map, Category.assoc]
    have key : ((Iso.refl (𝟙 X ≫ b)).prod (λ_ (𝟙 Y)).symm).inv ≫
        ((idNat b).symm.prod (Iso.refl (𝟙 Y))).hom ≫
        ((Iso.refl (b ≫ 𝟙 X')).prod (λ_ (𝟙 Y)).symm).hom =
        ((idNat b).symm.prod (Iso.refl (𝟙 Y ≫ 𝟙 Y))).hom :=
      Prod.ext (by simp) (by simp)
    rw [Iso.symm_inv, ← key, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
    simp only [Category.assoc]
  rw [e]
  exact h

end Tensor

section Identity

variable {M : Type u₁} [Bicategory.{w₁, v₁} M]

/-- The cell `δ` of Figure 2.5 for the identity reduces to a right double unit cell. -/
theorem deltaFig_reduces {S : TensorAssociator M} {U : TensorUnit S} (A : M) :
    Reduces (f := U.rInvApp A)
      (g := U.rInvApp A ≫ S.tensorHom (𝟙 A) (𝟙 U.unit) ≫ 𝟙 (S.tensorObj A U.unit))
      ((monoidalId U).δFig A).hom
      ((ρ_ (U.rInvApp A)).inv ≫ U.rInvApp A ◁ (λ_ (𝟙 _)).inv) := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.iso_refl, Red.tgt_refl, Red.tgt_ofTriv,
    Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    id_whiskerRight, Category.id_comp]
  refine (congrArg (· ≫ _) (deltaFig_hom A)).trans ?_
  exact core_rightUnit₃_cancel (U.rInvApp A) _ _

/-- The cell `δ` of the identity data reduces to a left double unit cell. -/
theorem delta_reduces {S : TensorAssociator M} {U : TensorUnit S} (A : M) :
    Reduces (delta (U := U) A).hom ((λ_ (𝟙 _ ≫ U.rApp A)).hom ≫ (λ_ (U.rApp A)).hom) := by
  unfold Reduces
  simp only [Red.iso_comp, Red.iso_ofTriv, Red.iso_refl, Red.tgt_refl, Red.tgt_ofTriv,
    Triv.iso_id, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    id_whiskerRight, whiskerLeft_id, Category.comp_id, delta, Triv.iso_tensorHom_id]

variable {MB : MonoidalBicategory M}

/-- The inverse naturality square of the tensor comparison of the identity at `1 ⊗ f` is a unit
square. -/
theorem chiNatLeft_inv_reduces (X : M) {Y Z : M} (f : Y ⟶ Z) :
    Reduces (f := 𝟙 (MB.tensorObj X Y) ≫ MB.tensorHom (𝟙 X) f)
      (g := MB.tensorHom (𝟙 X) f ≫ 𝟙 (MB.tensorObj X Z))
      (TensorComparison.χNatLeft (monoidalId MB.tensorUnit).χ.hom X f).inv
      ((λ_ (MB.tensorHom (𝟙 X) f)).hom ≫ (ρ_ (MB.tensorHom (𝟙 X) f)).inv) := by
  have e : (TensorComparison.χNatLeft (monoidalId MB.tensorUnit).χ.hom X f).inv =
      (idNat (MB.tensorHom (𝟙 X) f)).symm.hom := by
    have h₁ : (TensorComparison.χNatLeft (monoidalId MB.tensorUnit).χ.hom X f).inv =
        ((λ_ (MB.tensorHom (𝟙 X) f)).hom ≫ (ρ_ (MB.tensorHom (𝟙 X) f)).inv) ≫
          MB.tensor.map₂ (𝟙 (𝟙 X ×ₘ f)) ▷ 𝟙 (MB.tensorObj X Z) := rfl
    rw [h₁, MB.tensor.map₂_id, id_whiskerRight, Category.comp_id]
    rfl
  rw [e]
  exact idNat_symm_reduces _

/-- The inverse naturality square of the tensor comparison of the identity at `b ⊗ 1` is a unit
square. -/
theorem chiNatRight_inv_reduces {X X' : M} (b : X ⟶ X') (Y : M) :
    Reduces (f := 𝟙 (MB.tensorObj X Y) ≫ MB.tensorHom b (𝟙 Y))
      (g := MB.tensorHom b (𝟙 Y) ≫ 𝟙 (MB.tensorObj X' Y))
      (TensorComparison.χNatRight (monoidalId MB.tensorUnit).χ.hom b Y).inv
      ((λ_ (MB.tensorHom b (𝟙 Y))).hom ≫ (ρ_ (MB.tensorHom b (𝟙 Y))).inv) := by
  have e : (TensorComparison.χNatRight (monoidalId MB.tensorUnit).χ.hom b Y).inv =
      (idNat (MB.tensorHom b (𝟙 Y))).symm.hom := by
    have h₁ : (TensorComparison.χNatRight (monoidalId MB.tensorUnit).χ.hom b Y).inv =
        ((λ_ (MB.tensorHom b (𝟙 Y))).hom ≫ (ρ_ (MB.tensorHom b (𝟙 Y))).inv) ≫
          MB.tensor.map₂ (𝟙 (b ×ₘ 𝟙 Y)) ▷ 𝟙 (MB.tensorObj X' Y) := rfl
    rw [h₁, MB.tensor.map₂_id, id_whiskerRight, Category.comp_id]
    rfl
  rw [e]
  exact idNat_symm_reduces _

variable (Sm : SymmetricMonoidalBicategory MB.toTensorAssociator MB.pentagonator
  MB.associahedron MB.tensorUnit MB.twoUnitors)

/-- The first square of the comparison of Serre automorphisms for the identity. -/
theorem serreSq₁_reduces (X : M) :
    Reduces (f := 𝟙 X ≫ MB.tensorUnit.rInvApp X)
      (g := MB.tensorUnit.rInvApp X ≫ MB.tensorHom (𝟙 X) (𝟙 MB.tensorUnit.unit) ≫
        𝟙 (MB.tensorObj X MB.tensorUnit.unit))
      ((braidedId Sm).serreSq₁ X).hom
      ((λ_ (MB.tensorUnit.rInvApp X)).hom ≫ (ρ_ (MB.tensorUnit.rInvApp X)).inv ≫
        MB.tensorUnit.rInvApp X ◁ (λ_ (𝟙 _)).inv) :=
  Reduces.comp (f := 𝟙 X ≫ MB.tensorUnit.rInvApp X) (g := MB.tensorUnit.rInvApp X)
    (h := MB.tensorUnit.rInvApp X ≫ MB.tensorHom (𝟙 X) (𝟙 MB.tensorUnit.unit) ≫
      𝟙 (MB.tensorObj X MB.tensorUnit.unit))
    (Reduces.leftUnitor_hom (MB.tensorUnit.rInvApp X)) (deltaFig_reduces X)

/-- The second and the sixth square of the comparison of Serre automorphisms for the
identity. -/
theorem serreSqLeft_reduces (X : M) {Y Z : M} (f : Y ⟶ Z) :
    Reduces (f := (MB.tensorHom (𝟙 X) (𝟙 Y) ≫ 𝟙 (MB.tensorObj X Y)) ≫ MB.tensorHom (𝟙 X) f)
      (g := MB.tensorHom (𝟙 X) f ≫ MB.tensorHom (𝟙 X) (𝟙 Z) ≫ 𝟙 (MB.tensorObj X Z))
      ((braidedId Sm).serreSqLeft X f f (𝟙 Y) (𝟙 Z) (idNat f)).hom
      ((α_ _ _ _).hom ≫ (λ_ _).hom ≫ (λ_ (MB.tensorHom (𝟙 X) f)).hom ≫
        (ρ_ (MB.tensorHom (𝟙 X) f)).inv ≫ MB.tensorHom (𝟙 X) f ◁ (ρ_ (𝟙 _)).inv) :=
  core_serreSqNat_reduces (F := MB.tensorHom (𝟙 X) f) (t := MB.tensorHom (𝟙 X) (𝟙 Y))
    (c := 𝟙 (MB.tensorObj X Y)) (t' := MB.tensorHom (𝟙 X) (𝟙 Z)) (c' := 𝟙 (MB.tensorObj X Z))
    (TensorComparison.χNatLeft (monoidalId MB.tensorUnit).χ.hom X f) (chiNatLeft_inv_reduces X f) _
    (tensorCompLeft_idNat_reduces MB.toTensorAssociator X f)

/-- The third square of the comparison of Serre automorphisms for the identity. -/
theorem serreSq₃_reduces (X Y : M) :
    Reduces (f := (MB.tensorHom (𝟙 X) (𝟙 (MB.tensorObj X Y)) ≫ 𝟙 _) ≫ MB.assocInvApp X X Y)
      (g := MB.assocInvApp X X Y ≫ MB.tensorHom (𝟙 (MB.tensorObj X X)) (𝟙 Y) ≫ 𝟙 _)
      ((braidedId Sm).serreSq₃ X Y).hom
      ((α_ _ _ _).hom ≫ (λ_ _).hom ≫ (λ_ (MB.assocInvApp X X Y)).hom ≫
        (ρ_ (MB.assocInvApp X X Y)).inv ≫ MB.assocInvApp X X Y ◁ (ρ_ (𝟙 _)).inv) := by
  refine core_serreSqMate_reduces (q := MB.assocInvApp X X Y) (r := MB.assocApp X X Y)
    (t := MB.tensorHom (𝟙 X) (𝟙 (MB.tensorObj X Y))) (c := 𝟙 _)
    (t' := MB.tensorHom (𝟙 (MB.tensorObj X X)) (𝟙 Y)) (c' := 𝟙 _)
    (MB.assocCounitIso X X Y) (MB.assocUnitIso X X Y)
    (MB.assocInvAdjunction X X Y).left_triangle ((monoidalId MB.tensorUnit).ωFig X X Y) ?_ _ ?_
  · refine Reduces.of_eq (Reduces.iso_inv (omega X X Y)
      (λ_ _ ≪≫ λ_ (MB.assocApp X X Y) ≪≫ (ρ_ (MB.assocApp X X Y)).symm ≪≫
        whiskerLeftIso (MB.assocApp X X Y) (ρ_ _).symm) (omega_reduces X X Y)) ?_
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, Category.assoc]
    rfl
  · exact (Category.id_comp _).trans (Category.comp_id _)

/-- The fourth square of the comparison of Serre automorphisms for the identity. -/
theorem serreSq₄_reduces (X Y : M) :
    Reduces (f := (MB.tensorHom (𝟙 (MB.tensorObj X X)) (𝟙 Y) ≫ 𝟙 _) ≫
        MB.tensorHom (Sm.braiding.bApp X X) (𝟙 Y))
      (g := MB.tensorHom (Sm.braiding.bApp X X) (𝟙 Y) ≫
        MB.tensorHom (𝟙 (MB.tensorObj X X)) (𝟙 Y) ≫ 𝟙 _)
      ((braidedId Sm).serreSq₄ X Y).hom
      ((α_ _ _ _).hom ≫ (λ_ _).hom ≫ (λ_ (MB.tensorHom (Sm.braiding.bApp X X) (𝟙 Y))).hom ≫
        (ρ_ (MB.tensorHom (Sm.braiding.bApp X X) (𝟙 Y))).inv ≫
        MB.tensorHom (Sm.braiding.bApp X X) (𝟙 Y) ◁ (ρ_ (𝟙 _)).inv) :=
  core_serreSqNat_reduces (F := MB.tensorHom (Sm.braiding.bApp X X) (𝟙 Y))
    (t := MB.tensorHom (𝟙 (MB.tensorObj X X)) (𝟙 Y)) (c := 𝟙 _)
    (t' := MB.tensorHom (𝟙 (MB.tensorObj X X)) (𝟙 Y)) (c' := 𝟙 _)
    (TensorComparison.χNatRight (monoidalId MB.tensorUnit).χ.hom (Sm.braiding.bApp X X) Y)
    (chiNatRight_inv_reduces (Sm.braiding.bApp X X) Y) _
    (tensorCompRight_idNat_reduces MB.toTensorAssociator (Sm.braiding.bApp X X) Y)

/-- The fifth square of the comparison of Serre automorphisms for the identity. -/
theorem serreSq₅_reduces (X Y : M) :
    Reduces (f := (MB.tensorHom (𝟙 (MB.tensorObj X X)) (𝟙 Y) ≫ 𝟙 _) ≫ MB.assocApp X X Y)
      (g := MB.assocApp X X Y ≫ MB.tensorHom (𝟙 X) (𝟙 (MB.tensorObj X Y)) ≫ 𝟙 _)
      ((braidedId Sm).serreSq₅ X Y).hom
      ((α_ _ _ _).hom ≫ (λ_ _).hom ≫ (λ_ (MB.assocApp X X Y)).hom ≫
        (ρ_ (MB.assocApp X X Y)).inv ≫ MB.assocApp X X Y ◁ (ρ_ (𝟙 _)).inv) :=
  Reduces.comp (f := (MB.tensorHom (𝟙 (MB.tensorObj X X)) (𝟙 Y) ≫ 𝟙 _) ≫ MB.assocApp X X Y)
    (g := MB.tensorHom (𝟙 (MB.tensorObj X X)) (𝟙 Y) ≫ 𝟙 _ ≫ MB.assocApp X X Y)
    (h := MB.assocApp X X Y ≫ MB.tensorHom (𝟙 X) (𝟙 (MB.tensorObj X Y)) ≫ 𝟙 _)
    (Reduces.associator_hom (MB.tensorHom (𝟙 (MB.tensorObj X X)) (𝟙 Y)) (𝟙 _)
      (MB.assocApp X X Y)) (omega_reduces X X Y)

/-- The seventh square of the comparison of Serre automorphisms for the identity. -/
theorem serreSq₇_reduces (X : M) :
    Reduces (f := (MB.tensorHom (𝟙 X) (𝟙 MB.tensorUnit.unit) ≫ 𝟙 _) ≫ MB.tensorUnit.rApp X)
      (g := MB.tensorUnit.rApp X ≫ 𝟙 X)
      ((braidedId Sm).serreSq₇ X).hom
      ((α_ _ _ _).hom ≫ ((λ_ _).hom ≫ (λ_ (MB.tensorUnit.rApp X)).hom) ≫
        (ρ_ (MB.tensorUnit.rApp X)).inv) :=
  Reduces.comp (f := (MB.tensorHom (𝟙 X) (𝟙 MB.tensorUnit.unit) ≫ 𝟙 _) ≫ MB.tensorUnit.rApp X)
    (g := MB.tensorHom (𝟙 X) (𝟙 MB.tensorUnit.unit) ≫ 𝟙 _ ≫ MB.tensorUnit.rApp X)
    (h := MB.tensorUnit.rApp X ≫ 𝟙 X)
    (Reduces.associator_hom (MB.tensorHom (𝟙 X) (𝟙 MB.tensorUnit.unit)) (𝟙 _)
      (MB.tensorUnit.rApp X))
    (Reduces.comp (g := MB.tensorUnit.rApp X) (delta_reduces X) (Reduces.rightUnitor_inv _))

/-- The comparison of Serre automorphisms under the identity homomorphism, formed with the unit
squares of the two 1-cells, is the identity 2-cell. -/
theorem braidedId_serreSquarePasting_hom {X Y : M}
    (ev : MB.tensorObj X Y ⟶ MB.tensorUnit.unit) (evR : MB.tensorUnit.unit ⟶ MB.tensorObj X Y) :
    (TensorComparison.serreSquarePasting (braidedId Sm).χ.hom (braidedId Sm).ι.hom
      (braidedId Sm).ω (braidedId Sm).δ (braidedId Sm).u ev evR ev evR (idNat ev)
      (idNat evR)).hom = 𝟙 _ := by
  refine Eq.trans (congrArg Iso.hom (BraidedMonoidalHomomorphismData.serreSquarePasting_eq
    (braidedId Sm) ev evR ev evR (idNat ev) (idNat evR))) ?_
  exact core_serre_paste (t₁ := MB.tensorHom (𝟙 X) (𝟙 MB.tensorUnit.unit)) (c₁ := 𝟙 _)
    (t₂ := MB.tensorHom (𝟙 X) (𝟙 (MB.tensorObj X Y))) (c₂ := 𝟙 _)
    (t₃ := MB.tensorHom (𝟙 (MB.tensorObj X X)) (𝟙 Y)) (c₃ := 𝟙 _)
    _ (serreSq₁_reduces Sm X) _ (serreSqLeft_reduces Sm X evR) _ (serreSq₃_reduces Sm X Y)
    _ (serreSq₄_reduces Sm X Y) _ (serreSq₅_reduces Sm X Y) _ (serreSqLeft_reduces Sm X ev)
    _ (serreSq₇_reduces Sm X)

end Identity

end SymBicatId

namespace CategoryTheory.Bicategory.SymMonBicat

/-- The image of an adjunction under the identity homomorphism of a symmetric monoidal
bicategory is the adjunction itself. -/
theorem idHom_mapAdjunction (M : SymMonBicat.{w₁, v₁, u₁}) {a b : M} {f : a ⟶ b} {g : b ⟶ a}
    (adj : f ⊣ g) : (idHom M).toPseudofunctor.mapAdjunction adj = adj := by
  obtain ⟨unit, counit, lt, rt⟩ := adj
  have hu : (𝟙 (𝟙 a) ≫ unit ≫ 𝟙 (f ≫ g) : 𝟙 a ⟶ f ≫ g) = unit := by simp
  have hc : (𝟙 (g ≫ f) ≫ counit ≫ 𝟙 (𝟙 b) : g ≫ f ⟶ 𝟙 b) = counit := by simp
  change Adjunction.mk (𝟙 (𝟙 a) ≫ unit ≫ 𝟙 (f ≫ g)) (𝟙 (g ≫ f) ≫ counit ≫ 𝟙 (𝟙 b)) _ _ = _
  congr 1

/-- The comparison of Serre automorphisms under the identity homomorphism of a symmetric
monoidal bicategory, formed with the unit squares of the two 1-cells, has the identity 2-cell
as its inverse. -/
theorem idHom_serreSquarePasting_inv (M : SymMonBicat.{w₁, v₁, u₁}) {X Y : M}
    (ev : M.monoidal.tensorObj X Y ⟶ M.monoidal.tensorUnit.unit)
    (evR : M.monoidal.tensorUnit.unit ⟶ M.monoidal.tensorObj X Y) :
    (TensorComparison.serreSquarePasting (idHom M).χ.hom (idHom M).ι.hom (idHom M).ω (idHom M).δ (idHom M).u ev evR ev evR (idNat ev)
      (idNat evR)).inv = 𝟙 _ :=
  Iso.inv_ext ((Category.comp_id _).trans
    (SymBicatId.braidedId_serreSquarePasting_hom M.symmetric ev evR))

end CategoryTheory.Bicategory.SymMonBicat
