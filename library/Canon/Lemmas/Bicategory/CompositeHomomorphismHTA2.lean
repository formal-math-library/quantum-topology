/-
Composites of monoidal homomorphism data satisfy the axiom (HTA2).
-/
import Canon.Lemmas.Bicategory.CompositeUnitSquares
import Canon.Lemmas.Bicategory.CompositeHomomorphismHTA1

/-!
# Composites satisfy (HTA2)

The three unit squares of a composite `KH` are, through the comparisons of the ends, the pastings
of those of `K` with the images of those of `H` (`compUnitFirst`, `compUnitMiddle`,
`compUnitLast`), and the unit square of its `χ` is that of the pasting; so the relation of
`hta2_iff` for `KH` follows from those of `K` and `H` (`compMonoidal_hta2`).
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- The unit squares of two 1-cells paste to that of their composite. -/
theorem pasteNat_unitSquare {D : Type*} [Bicategory D] {a b c : D} (x : a ⟶ b) (y : b ⟶ c) :
    pasteNat (unitSquare x) (unitSquare y) = unitSquare (x ≫ y) := by
  ext
  simp only [pasteNat, unitSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- The image of a unit square is a unit square, through the unit comparisons. -/
theorem mapSquare_unitSquare {B D : Type*} [Bicategory B] [Bicategory D] (F : B ⥤ᵖ D) {a b : B}
    (x : a ⟶ b) :
    LegsComm (F.mapSquare (unitSquare x)) (unitSquare (F.map x)) (F.mapId a).hom
      (F.mapId b).hom := by
  have hρ : F.map₂ (ρ_ x).inv =
      (ρ_ (F.map x)).inv ≫ F.map x ◁ (F.mapId b).inv ≫ (F.mapComp x (𝟙 b)).inv := by
    rw [← cancel_epi (F.map₂ (ρ_ x).hom), ← F.map₂_comp]
    simp [Pseudofunctor.map₂_right_unitor]
  simp only [LegsComm, unitSquare, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_left_unitor, hρ]
  simp

namespace MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M'']

/-- The image of a 2-cell from three 1-cells to an identity, for a composite of homomorphisms. -/
theorem map₂_conj₃₀_comp {B C D : Type*} [Bicategory B] [Bicategory C] [Bicategory D]
    (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) {a b c : B} {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ a}
    (θ : p ≫ q ≫ r ≅ 𝟙 a) :
    (((F.comp G).mapComp₃ p q r).symm ≪≫ (F.comp G).map₂Iso θ ≪≫ (F.comp G).mapId a).hom =
      (G.mapComp₃ _ _ _).inv ≫ G.map₂ (((F.mapComp₃ p q r).symm ≪≫ F.map₂Iso θ ≪≫
        F.mapId a).hom) ≫ (G.mapId _).hom := by
  change (G.map (F.map p) ◁ ((G.mapComp _ _).inv ≫ G.map₂ (F.mapComp q r).inv) ≫
      (G.mapComp _ _).inv ≫ G.map₂ (F.mapComp p _).inv) ≫ G.map₂ (F.map₂ θ.hom) ≫
      G.map₂ (F.mapId a).hom ≫ (G.mapId _).hom = _
  simp [Pseudofunctor.mapComp₃, Pseudofunctor.map₂_whisker_left]

section

variable {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}
  {U : TensorUnit S} {U' : TensorUnit S'} {U'' : TensorUnit S''}
  (H : MonoidalHomomorphismData U U') (K : MonoidalHomomorphismData U' U'')

/-- The first unit square of a composite. -/
theorem compUnitFirst (A B : M) :
    SquareComm (pasteNat (K.unitFirst (H.obj A) (H.obj B)) (K.mapSquare (H.unitFirst A B)))
      ((SymBicatComp.compMonoidal H K).unitFirst A B)
      (Iso.refl ((SymBicatComp.compMonoidal H K).χApp A B)).hom
      (compTensorEnd (H.unitEndRight K A) (H.idEndIso K B)).hom := by
  have hω := compTensorSquare (H.compδSquare K A) (H.compIdSquare K B)
  have hc := SquareComm.pasteNat_conjSquare K.toPseudofunctor
    (K.tensorSquare (K.δSquare (H.obj A)) (K.idSquare (H.obj B)))
    (H.tensorSquare (H.δSquare A) (H.idSquare B)) (K.unitEnd (H.obj A) (H.obj B)) (Iso.refl _)
    (H.unitEnd A B) (Iso.refl _)
  have h := ((SquareComm.inv _ _ hc).comp hω).comp (conjSquare_squareComm _
    ((SymBicatComp.compMonoidal H K).unitEnd A B) (Iso.refl _))
  refine (congrArg₂ (SquareComm _ _) ?_ ?_).mp h
  · exact core_inv_comp _ ((Category.comp_id _).trans (H.unitEnd_compTensorEnd K A B))
  · exact core_refl_end _ _

/-- The middle unit square of a composite. -/
theorem compUnitMiddle (A B : M) :
    SquareComm (pasteNat (K.unitMiddle (H.obj A) (H.obj B)) (K.mapSquare (H.unitMiddle A B)))
      ((SymBicatComp.compMonoidal H K).unitMiddle A B)
      (compTensorEnd (H.unitEndRight K A) (H.idEndIso K B)).hom
      (compTensorEnd (H.idEndIso K A) (H.unitEndLeft K B)).hom :=
  compωSquareAt H K (H.idEndIso K A) (X₂ := K.ι.hom) (Y₂ := H.ι.hom)
    (Z₂ := (SymBicatComp.compMonoidal H K).ι.hom) (Iso.refl _) (H.idEndIso K B)

/-- The last unit square of a composite. -/
theorem compUnitLast (A B : M) :
    SquareComm (pasteNat (K.unitLast (H.obj A) (H.obj B)) (K.mapSquare (H.unitLast A B)))
      ((SymBicatComp.compMonoidal H K).unitLast A B)
      (compTensorEnd (H.idEndIso K A) (H.unitEndLeft K B)).hom
      (Iso.refl ((SymBicatComp.compMonoidal H K).χApp A B)).hom := by
  have hω := compTensorSquare (H.compIdSquare K A) (H.compγSquare K B)
  have hc := SquareComm.pasteNat_conjSquare K.toPseudofunctor
    (K.tensorSquare (K.idSquare (H.obj A)) (K.γSquare (H.obj B)))
    (H.tensorSquare (H.idSquare A) (H.γSquare B)) (Iso.refl _) (K.unitEnd (H.obj A) (H.obj B))
    (Iso.refl _) (H.unitEnd A B)
  have h := ((SquareComm.inv _ _ hc).comp hω).comp (conjSquare_squareComm _ (Iso.refl _)
    ((SymBicatComp.compMonoidal H K).unitEnd A B))
  refine (congrArg₂ (SquareComm _ _) ?_ ?_).mp h
  · exact core_refl_end _ _
  · exact core_inv_comp _ ((Category.comp_id _).trans (H.unitEnd_compTensorEnd K A B))

end

/-- A composite of homomorphisms satisfying (HTA2) satisfies (HTA2). -/
theorem compMonoidal_hta2 {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
    {MB'' : MonoidalBicategory M''} (H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit)
    (K : MonoidalHomomorphismData MB'.tensorUnit MB''.tensorUnit) (hH : H.HTA2 MB MB')
    (hK : K.HTA2 MB' MB'') : (SymBicatComp.compMonoidal H K).HTA2 MB MB'' := by
  rw [hta2_iff]
  intro A B
  have hH' := (hta2_iff H).1 hH A B
  have hK' := (hta2_iff K).1 hK (H.obj A) (H.obj B)
  have hM := (K.toPseudofunctor.mapSquare_sqVPaste₃ _ _ _).comp
    ((K.toPseudofunctor.mapSquare_legsComm hH').comp (mapSquare_unitSquare _ _))
  have hP : LegsComm _ _ _ _ := SymBicatComp.core_pasteNat_natural _ _ _ hK' hM
  rw [pasteNat_sqVPaste, pasteNat_sqVPaste, pasteNat_unitSquare] at hP
  have hA := (H.compUnitFirst K A B).sqVPaste
    ((H.compUnitMiddle K A B).sqVPaste (H.compUnitLast K A B))
  have h := hP.congr_ends (Iso.refl _) (Iso.refl _) hA (SquareComm.refl _)
  exact (map₂_conj₃₀_comp H.toPseudofunctor K.toPseudofunctor _).symm ▸ h

end MonoidalHomomorphismData

end CategoryTheory.Bicategory
