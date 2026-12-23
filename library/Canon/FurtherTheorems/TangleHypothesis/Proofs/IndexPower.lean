import Canon.CobordismProgram.Powers.Proofs.HomSpacesExp
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.MappingSpaces
import Canon.FurtherTheorems.TangleHypothesis.Proofs.ArrowObjects

/-!
# Powers of diagrams by indices

The power of a diagram `Z` of simplicial sets by an index `j` is the exponential by the diagram
that `j` corepresents.  Maps from `A` into it are the level `j` of the exponential of `Z` by `A`,
naturally in `A` and `j`.

## Main definitions and results

* `FurtherTheorems.TangleHypothesis.indexPower`
* `FurtherTheorems.TangleHypothesis.powerMaps`, `postcomp_comp_powerMaps`, `precomp_comp_powerMaps`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace FurtherTheorems.TangleHypothesis

open Canon

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {J : Type} [SmallCategory J] (Z : J ⥤ SSet.{0})

/-- The powers of a diagram by the indices. -/
def indexPower : J ⥤ J ⥤ SSet.{0} where
  obj j := diagramExp (mapSpace.corep j) Z
  map g := (MonoidalClosed.pre (mapSpace.corepMap g)).app Z
  map_id j := by
    rw [show mapSpace.corepMap (𝟙 j) = 𝟙 _ by simp [mapSpace.corepMap], MonoidalClosed.pre_id]
    rfl
  map_comp g h := by
    rw [show mapSpace.corepMap (g ≫ h) = mapSpace.corepMap h ≫ mapSpace.corepMap g by
      simp [mapSpace.corepMap], MonoidalClosed.pre_map]
    rfl

variable (A : J ⥤ SSet.{0})

/-- Maps into the power by an index are the level of the exponential at that index. -/
def powerMaps (j : J) : mapSpace A ((indexPower Z).obj j) ≅ (diagramExp A Z).obj j :=
  mapSpace.diagramExpIso (mapSpace.corep j) A Z ≪≫ mapSpaceIso (β_ _ _) Z ≪≫
    (mapSpace.diagramExpIso A (mapSpace.corep j) Z).symm ≪≫ mapSpace.evalCorep j _

/-- Restriction of the second factor commutes with the passage to the exponential. -/
theorem precomp_comp_diagramExpIso_inv {X X' : J ⥤ SSet.{0}} (f : X ⟶ X') :
    mapSpace.precomp (A ◁ f) Z ≫ (mapSpace.diagramExpIso A X Z).inv =
      (mapSpace.diagramExpIso A X' Z).inv ≫ mapSpace.precomp f (diagramExp A Z) := by
  rw [Iso.comp_inv_eq, Category.assoc, diagramExpIso_precomp, Iso.inv_hom_id_assoc]

/-- The correspondence is natural in the index. -/
theorem postcomp_comp_powerMaps {j j' : J} (g : j ⟶ j') :
    mapSpace.postcomp A ((indexPower Z).map g) ≫ (powerMaps Z A j').hom =
      (powerMaps Z A j).hom ≫ (diagramExp A Z).map g := by
  have h : mapSpace.precomp (mapSpace.corepMap g ▷ A) Z ≫
      mapSpace.precomp (β_ (mapSpace.corep j') A).inv Z =
        mapSpace.precomp (β_ (mapSpace.corep j) A).inv Z ≫
          mapSpace.precomp (A ◁ mapSpace.corepMap g) Z := by
    rw [← precomp_comp, ← precomp_comp,
      BraidedCategory.braiding_inv_naturality_right]
  change mapSpace.postcomp A ((MonoidalClosed.pre (mapSpace.corepMap g)).app Z) ≫
      (mapSpace.diagramExpIso (mapSpace.corep j') A Z).hom ≫
        mapSpace.precomp (β_ (mapSpace.corep j') A).inv Z ≫ _ ≫ _ =
    ((mapSpace.diagramExpIso (mapSpace.corep j) A Z).hom ≫
        mapSpace.precomp (β_ (mapSpace.corep j) A).inv Z ≫ _ ≫ _) ≫ _
  rw [reassoc_of% diagramExpIso_postcomp (mapSpace.corepMap g) A Z, reassoc_of% h,
    Iso.symm_hom, Iso.symm_hom, reassoc_of% precomp_comp_diagramExpIso_inv Z A,
    precomp_corepMap]
  simp only [Category.assoc]

/-- The correspondence is natural in the diagram. -/
theorem precomp_comp_powerMaps {A A' : J ⥤ SSet.{0}} (x : A' ⟶ A) (j : J) :
    mapSpace.precomp x ((indexPower Z).obj j) ≫ (powerMaps Z A' j).hom =
      (powerMaps Z A j).hom ≫ ((MonoidalClosed.pre x).app Z).app j := by
  let C := mapSpace.corep j
  have h : mapSpace.precomp (C ◁ x) Z ≫ mapSpace.precomp (β_ C A').inv Z =
      mapSpace.precomp (β_ C A).inv Z ≫ mapSpace.precomp (x ▷ C) Z := by
    rw [← precomp_comp, ← precomp_comp,
      BraidedCategory.braiding_inv_naturality_left]
  have h' : mapSpace.precomp (x ▷ C) Z ≫ (mapSpace.diagramExpIso A' C Z).inv =
      (mapSpace.diagramExpIso A C Z).inv ≫ mapSpace.postcomp C ((MonoidalClosed.pre x).app Z) := by
    rw [Iso.comp_inv_eq, Category.assoc, diagramExpIso_postcomp, Iso.inv_hom_id_assoc]
  change mapSpace.precomp x (diagramExp C Z) ≫ (mapSpace.diagramExpIso C A' Z).hom ≫
      mapSpace.precomp (β_ C A').inv Z ≫ _ ≫ _ =
    ((mapSpace.diagramExpIso C A Z).hom ≫ mapSpace.precomp (β_ C A).inv Z ≫ _ ≫ _) ≫ _
  rw [reassoc_of% diagramExpIso_precomp x C Z, reassoc_of% h, Iso.symm_hom, Iso.symm_hom,
    reassoc_of% h', postcomp_evalCorep]
  simp only [Category.assoc]
  rfl

/-- The levels of the power by an index are those of the exponentials by corepresented diagrams. -/
def powerLevel (p j : J) :
    ((indexPower Z).obj j).obj p ≅ (diagramExp (mapSpace.corep p) Z).obj j :=
  (mapSpace.evalCorep p _).symm ≪≫ powerMaps Z (mapSpace.corep p) j

/-- The identification of the levels is natural in the index of the power. -/
theorem map_app_comp_powerLevel (p : J) {j j' : J} (g : j ⟶ j') :
    ((indexPower Z).map g).app p ≫ (powerLevel Z p j').hom =
      (powerLevel Z p j).hom ≫ (diagramExp (mapSpace.corep p) Z).map g := by
  rw [← cancel_epi (mapSpace.evalCorep p ((indexPower Z).obj j)).hom]
  simp only [powerLevel, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% postcomp_evalCorep, Iso.hom_inv_id_assoc, postcomp_comp_powerMaps]

/-- The value at a point of a map into a power is the restriction along the point of the cell of
the exponential that corresponds to the map. -/
theorem powerLevel_hom_app {j : J} (u : A ⟶ (indexPower Z).obj j) {p : J}
    (x : mapSpace.corep p ⟶ A) :
    (powerLevel Z p j).hom.app (op ⦋0⦌) ((u.app p).app (op ⦋0⦌) ((x.app p).app (op ⦋0⦌) (𝟙 p))) =
      (((MonoidalClosed.pre x).app Z).app j).app (op ⦋0⦌)
        ((powerMaps Z A j).hom.app (op ⦋0⦌) (mapSpace.ofHom u)) := by
  have e : (mapSpace.evalCorep p _).inv.app (op ⦋0⦌)
      ((u.app p).app (op ⦋0⦌) ((x.app p).app (op ⦋0⦌) (𝟙 p))) = mapSpace.ofHom (x ≫ u) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (mapSpace.evalCorep p _).hom_inv_id (op ⦋0⦌))
      (mapSpace.ofHom (x ≫ u))
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (precomp_comp_powerMaps Z x j) (op ⦋0⦌)) (mapSpace.ofHom u)
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, precomp_ofHom, ← e] at h
  exact h

end FurtherTheorems.TangleHypothesis
