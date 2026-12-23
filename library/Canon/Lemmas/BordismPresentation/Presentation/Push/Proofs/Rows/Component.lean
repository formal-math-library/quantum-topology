/-
Moves behind a standard component.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Bouquet
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapMaps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Collide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairCarries
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares.Carried
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Newest

/-!
# Moves behind a standard component

A map of colours behind a further slot commutes with the scan of a component in that slot, whatever
the map is, as the merge, the absorption and the exchange of the newest colour are natural in what
stands behind them.  So a move behind the pairs of a component is the move beside its surface.

## Main definitions

* `Push.loopsSquare`: the pairs of a component along a map of colours behind it.

## Main results

* `Push.isCompatible_componentScan`: the scan of a component is natural in the colours behind it.
* `Push.componentState_pushAt`: the push of a move behind a component is the surface beside that
  of the move.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.BicatSquare
open Canon.SymmetricMonoidalBicategoryData (nest Layers tensorHom)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r : ℕ}

section Component

variable (F : ColourMap D q r) (hF : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r)

/-- The square of a map behind a further slot at the forest of one circle of the newest colour. -/
abbrev newestSquare :=
  Forest.mapSquare F.behind (Forest.addBehind D.unit hF) (newestLetter.{u} q)

/-- The pairs of a component along a map of colours behind it. -/
def loopsSquare : (g : ℕ) →
    BicatSquare (pairsRun D (loops q g)) (pairsRun D (loops r g)) F.behind.hom F.behind.hom
  | 0 => BicatSquare.id _
  | g + 1 => BicatSquare.paste (ColourMap.pairNat F.behind 0 0) (loopsSquare g)

variable (h : D.RigidityLaw)

/-- The scan of a torus is natural in the colours behind it. -/
theorem isCompatible_torusScan :
    IsCompatible
      (BicatSquare.paste (idSides (pathValue D (torusPath.{w, v, u₁, u} D h)))
        (newestSquare.{w, v, u₁, u} F hF))
      (BicatSquare.paste (newestSquare F hF) (ColourMap.pairNat F.behind 0 0))
      (torusScan D h q) (torusScan D h r) :=
  isCompatible_keptTorus (Fin.succ ∘ F.toFun) F.behind.hom F.behind.carries
    (Forest.addBehind D.unit hF) h (Forest.pantsAssoc_natural D.mul D.assoc F.hom)

/-- The scan of a row of handles is natural in the colours behind it. -/
theorem isCompatible_handlesScan : ∀ g : ℕ,
    IsCompatible
      (BicatSquare.paste (idSides (pathValue D (handlesPath.{w, v, u₁, u} D h g)))
        (newestSquare.{w, v, u₁, u} F hF))
      (BicatSquare.paste (newestSquare F hF) (loopsSquare F g))
      (handlesScan D h q g) (handlesScan D h r g)
  | 0 => by
    rw [show idSides (pathValue D (handlesPath.{w, v, u₁, u} D h 0)) = BicatSquare.id _ from
      (id_id _).symm]
    exact (isCompatible_id_paste _).trans (isCompatible_paste_id _).symm
  | g + 1 =>
    ((isCompatible_idSides _).pasteRight _).trans <| by
      rw [← paste_idSides]
      exact (isCompatible_paste_assoc _ _ _).trans
        (((isCompatible_handlesScan g).pasteLeft _).trans
          ((isCompatible_paste_assoc _ _ _).symm.trans
            (((isCompatible_torusScan F hF h).pasteRight _).trans
              (isCompatible_paste_assoc _ _ _))))

/-- The square of a map of colours at the added slots. -/
abbrev addedSquare : BicatSquare (Forest.addAll D.unit q) (Forest.addAll D.unit r) (𝟙 _) F.hom :=
  λ_ _ ≪≫ hF.symm

/-- The scan of a component is natural in the colours behind it. -/
theorem isCompatible_componentScan (g : ℕ) :
    IsCompatible
      (BicatSquare.paste (addedSquare F hF)
        (BicatSquare.paste (Forest.cupHeadNat D.unit F.hom)
          (BicatSquare.paste (loopsSquare F g) (Forest.capHeadNat D.counit F.hom))))
      (BicatSquare.paste (idSides (MappingClass.surface D g)) (addedSquare F hF))
      (componentScan.{w, v, u₁, u} D h q g) (componentScan.{w, v, u₁, u} D h r g) := by
  have eS : Forest.mapSquare F.behind (Forest.addBehind D.unit hF) (L := ([] : List PUnit.{u + 1}))
      (PUnit.unit : NestColouring (q + 1) []) =
        BicatSquare.paste (addedSquare F hF) (Forest.cupHeadNat D.unit F.hom) := by
    ext
    change (λ_ (Forest.addAll D.unit r ≫ Forest.cupHead D.unit (Forest.slots D.obj r))).hom ≫
        (Forest.addBehind D.unit hF).inv = _
    simp only [Forest.addBehind, addedSquare, BicatSquare.paste, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    bicategory
  let cs : NestColouring q ([] : List PUnit.{u + 1}) := PUnit.unit
  have eC : Forest.mapCell (Forest.ColourMap.add D.mul D.unit r) (Iso.refl _) (cs.map F.toFun) =
      Forest.movedAdd D.unit F hF cs :=
    eq_of_heq (Sigma.mk.inj (Forest.mapped_add_behind F hF cs)).2
  have c₀ := Forest.isCompatible_mapSquare_cap D.counit D.rightUnit F hF cs
  rw [← eC] at c₀
  have c₁ := ((isCompatible_idSides (capLayerIso D ([] : List PUnit.{u + 1}))).pasteRight
    (addedSquare F hF)).trans c₀
  let us : NestColouring (q + 1) ([] : List PUnit.{u + 1}) := PUnit.unit
  have u₀ := Forest.isCompatible_mapSquare_unit (F := F.behind) D.leftUnit
    (Forest.addBehind D.unit hF) (c := 0) (Forest.pantsLeftUnit_natural F.hom D.leftUnit) us
  have k₀ := Forest.isCompatible_mapSquare_keep F.behind (Forest.addBehind D.unit hF)
    (L := ([] : List PUnit.{u + 1})) (L' := [letter.{u}]) (cs := newestLetter.{u} q) (col := us)
    (S := Forest.unitCell D.leftUnit 0 us)
    (S' := Forest.unitCell D.leftUnit (F.behind.toFun 0) (us.map F.behind.toFun))
    (cupLayerIso D ([] : List PUnit.{u + 1}))
  have u₂ := (k₀ u₀).trans (isCompatible_paste_id _)
  rw [eS] at u₂
  have hp := (isCompatible_idSides (componentPathIso.{w, v, u₁, u} D h g)).pasteRight
    (addedSquare F hF)
  conv at hp =>
    arg 2
    rw [← paste_idSides (layerValue D (RibbonLayer.cup ([] : List PUnit.{u + 1}))),
      ← paste_idSides (pathValue D (handlesPath.{w, v, u₁, u} D h g))]
  exact (hp.trans ((isCompatible_paste_assoc _ _ _).trans
    ((((isCompatible_paste_assoc _ _ _).trans ((c₁.pasteLeft _).trans
      ((isCompatible_paste_assoc _ _ _).symm.trans
        (((isCompatible_handlesScan F hF h g).pasteRight _).trans
          (isCompatible_paste_assoc _ _ _))))).pasteLeft _).trans
      ((isCompatible_paste_assoc _ _ _).symm.trans ((u₂.pasteRight _).trans
        (isCompatible_paste_assoc _ _ _)))))).symm

end Component

section Cells

variable {B : Type*} [Bicategory B] {o Q R Q₁ R₁ Z : B} {A : o ⟶ Q} {A' : o ⟶ R} {U : Q ⟶ Q₁}
  {U' : R ⟶ R₁} {X : Q₁ ⟶ Q} {X' : R₁ ⟶ R} {F : Q ⟶ R} {H : Q₁ ⟶ R₁} {t : Q ⟶ Z} {t' : R ⟶ Z}
  {t₁ : Q₁ ⟶ Z} {t₁' : R₁ ⟶ Z} {S : o ⟶ o} (i : t₁ ≅ X ≫ t) (i' : t₁' ≅ X' ≫ t')
  (hF : A ≫ F ≅ A') (φ : BicatSquare U U' F H) (σ : BicatSquare X X' H F)
  (K : A ≫ U ≫ X ≅ S ≫ A) (K' : A' ≫ U' ≫ X' ≅ S ≫ A')
  (hK : IsCompatible (BicatSquare.paste (λ_ A' ≪≫ hF.symm) (BicatSquare.paste φ σ))
    (BicatSquare.paste (idSides S) (λ_ A' ≪≫ hF.symm)) K K')
include hK

/-- The compatibility of the scan, solved for the cell of the map. -/
theorem componentScan_whiskerRight :
    (BicatSquare.paste (λ_ A' ≪≫ hF.symm) (BicatSquare.paste φ σ)).inv ≫ 𝟙 o ◁ K'.hom ≫
        (BicatSquare.paste (idSides S) (λ_ A' ≪≫ hF.symm)).hom = K.hom ▷ F := by
  rw [Iso.inv_comp_eq]
  exact hK

/-- A cell forward behind a component is the cell beside it. -/
theorem componentForward (d : t ⟶ F ≫ t') :
    ((A ≫ U) ◁ (i.hom ≫ passForward σ d ≫ H ◁ i'.inv) ≫ (α_ _ _ _).inv ≫
        (α_ A U H ≪≫ whiskerLeftIso A φ.symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso hF U').hom ▷ t₁') ≫
        ((α_ A' U' t₁') ≪≫ whiskerLeftIso A' (whiskerLeftIso U' i' ≪≫ (α_ _ _ _).symm) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso K' t' ≪≫ α_ _ _ _).hom =
      (α_ A U t₁ ≪≫ whiskerLeftIso A (whiskerLeftIso U i ≪≫ (α_ _ _ _).symm) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso K t ≪≫ α_ _ _ _).hom ≫
        S ◁ (A ◁ d ≫ (α_ _ _ _).inv ≫ hF.hom ▷ t') := by
  have key := componentScan_whiskerRight hF φ σ K K' hK
  dsimp [whiskerLeftIso, whiskerRightIso] at key ⊢
  refine Eq.symm ?_
  calc
    _ = 𝟙 _ ⊗≫ (A ≫ U) ◁ i.hom ⊗≫ (K.hom ▷ t ≫ (S ≫ A) ◁ d) ⊗≫ S ◁ hF.hom ▷ t' ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (A ≫ U) ◁ i.hom ⊗≫ (A ≫ U ≫ X) ◁ d ⊗≫ (K.hom ▷ F) ▷ t' ⊗≫
          S ◁ hF.hom ▷ t' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (A ≫ U) ◁ i.hom ⊗≫ (A ≫ U ≫ X) ◁ d ⊗≫ A ◁ U ◁ σ.inv ▷ t' ⊗≫
          A ◁ φ.inv ▷ X' ▷ t' ⊗≫ hF.hom ▷ (U' ≫ X') ▷ t' ⊗≫ K'.hom ▷ t' ⊗≫
            S ◁ (hF.inv ≫ hF.hom) ▷ t' ⊗≫ 𝟙 _ := by
      rw [← key]; bicategory
    _ = 𝟙 _ ⊗≫ (A ≫ U) ◁ i.hom ⊗≫ (A ≫ U ≫ X) ◁ d ⊗≫ A ◁ U ◁ σ.inv ▷ t' ⊗≫
          (A ◁ φ.inv ▷ (X' ≫ t')) ⊗≫ hF.hom ▷ (U' ≫ X' ≫ t') ⊗≫
            (A' ≫ U') ◁ (i'.inv ≫ i'.hom) ⊗≫ K'.hom ▷ t' ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (A ≫ U) ◁ i.hom ⊗≫ (A ≫ U ≫ X) ◁ d ⊗≫ A ◁ U ◁ σ.inv ▷ t' ⊗≫
          (A ◁ φ.inv ▷ (X' ≫ t') ⊗≫ hF.hom ▷ U' ▷ (X' ≫ t') ≫ (A' ≫ U') ◁ i'.inv) ⊗≫
            (A' ≫ U') ◁ i'.hom ⊗≫ K'.hom ▷ t' ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (A ≫ U) ◁ i.hom ⊗≫ (A ≫ U ≫ X) ◁ d ⊗≫ A ◁ U ◁ σ.inv ▷ t' ⊗≫
          ((A ◁ φ.inv) ▷ (X' ≫ t') ≫ (A ≫ F ≫ U') ◁ i'.inv) ⊗≫
            hF.hom ▷ U' ▷ t₁' ⊗≫ (A' ≫ U') ◁ i'.hom ⊗≫ K'.hom ▷ t' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [← whisker_exchange]; bicategory

end Cells

section Steps

variable {B : Type*} [Bicategory B] {Q Q₁ R R₁ Z : B} {P L M E : Q₁ ⟶ Q₁} {C : Q₁ ⟶ Q}
  {P' L' M' E' : R₁ ⟶ R₁} {C' : R₁ ⟶ R} {F : Q ⟶ R} {H : Q₁ ⟶ R₁} {z : Q₁ ⟶ Z} {z' : R₁ ⟶ Z}
  {t : Q ⟶ Z} {t' : R ⟶ Z} (a : E ≅ L ≫ M) (b : M ≫ z ≅ C ≫ t) (a' : E' ≅ L' ≫ M')
  (b' : M' ≫ z' ≅ C' ≫ t') (π : BicatSquare P P' H H) (φ : BicatSquare L L' H H)
  (σ : BicatSquare C C' H F)

/-- A further pair before a cell forward behind a component. -/
theorem componentForward_cons (d : t ⟶ F ≫ t') :
    (α_ P E z).hom ≫ P ◁ ((whiskerRightIso a z ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso L b ≪≫
          (α_ _ _ _).symm).hom ≫ passForward (BicatSquare.paste φ σ) d ≫
        H ◁ (whiskerRightIso a' z' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso L' b' ≪≫ (α_ _ _ _).symm).inv) ≫
      (α_ _ _ _).inv ≫ π.inv ▷ (E' ≫ z') ≫ (α_ _ _ _).hom ≫ H ◁ (α_ P' E' z').inv =
    (whiskerRightIso (whiskerLeftIso P a ≪≫ (α_ _ _ _).symm) z ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (P ≫ L) b ≪≫ (α_ _ _ _).symm).hom ≫
      passForward (BicatSquare.paste (BicatSquare.paste π φ) σ) d ≫
      H ◁ (whiskerRightIso (whiskerLeftIso P' a' ≪≫ (α_ _ _ _).symm) z' ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (P' ≫ L') b' ≪≫ (α_ _ _ _).symm).inv := by
  simp only [passForward, BicatSquare.paste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  refine Eq.symm ?_
  calc
    _ = 𝟙 _ ⊗≫ P ◁ a.hom ▷ z ⊗≫ P ◁ L ◁ b.hom ⊗≫ P ◁ L ◁ C ◁ d ⊗≫
          P ◁ L ◁ σ.inv ▷ t' ⊗≫ P ◁ φ.inv ▷ C' ▷ t' ⊗≫
            (π.inv ▷ (L' ≫ C' ≫ t') ≫ (H ≫ P') ◁ L' ◁ b'.inv) ⊗≫
              H ◁ P' ◁ a'.inv ▷ z' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ P ◁ a.hom ▷ z ⊗≫ P ◁ L ◁ b.hom ⊗≫ P ◁ L ◁ C ◁ d ⊗≫
          P ◁ L ◁ σ.inv ▷ t' ⊗≫ P ◁ φ.inv ▷ C' ▷ t' ⊗≫ P ◁ H ◁ L' ◁ b'.inv ⊗≫
            (π.inv ▷ ((L' ≫ M') ≫ z') ≫ (H ≫ P') ◁ (a'.inv ▷ z')) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A further pair before a cell backward behind a component. -/
theorem componentBackward_cons (e : F ≫ t' ⟶ t) :
    H ◁ (α_ P' E' z').hom ≫ (α_ _ _ _).inv ≫ π.hom ▷ (E' ≫ z') ≫ (α_ _ _ _).hom ≫
        P ◁ (H ◁ (whiskerRightIso a' z' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso L' b' ≪≫
            (α_ _ _ _).symm).hom ≫ passBackward (BicatSquare.paste φ σ) e ≫
          (whiskerRightIso a z ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso L b ≪≫ (α_ _ _ _).symm).inv) ≫
      (α_ P E z).inv =
    H ◁ (whiskerRightIso (whiskerLeftIso P' a' ≪≫ (α_ _ _ _).symm) z' ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (P' ≫ L') b' ≪≫ (α_ _ _ _).symm).hom ≫
      passBackward (BicatSquare.paste (BicatSquare.paste π φ) σ) e ≫
      (whiskerRightIso (whiskerLeftIso P a ≪≫ (α_ _ _ _).symm) z ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (P ≫ L) b ≪≫ (α_ _ _ _).symm).inv := by
  simp only [passBackward, BicatSquare.paste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ (π.hom ▷ (E' ≫ z') ≫ (P ≫ H) ◁ (a'.hom ▷ z')) ⊗≫ P ◁ H ◁ L' ◁ b'.hom ⊗≫
          P ◁ φ.hom ▷ C' ▷ t' ⊗≫ P ◁ L ◁ σ.hom ▷ t' ⊗≫ P ◁ L ◁ C ◁ e ⊗≫
            P ◁ L ◁ b.inv ⊗≫ P ◁ a.inv ▷ z ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ H ◁ P' ◁ (a'.hom ▷ z') ⊗≫
          (π.hom ▷ (L' ≫ M' ≫ z') ≫ (P ≫ H) ◁ (L' ◁ b'.hom)) ⊗≫
            P ◁ φ.hom ▷ C' ▷ t' ⊗≫ P ◁ L ◁ σ.hom ▷ t' ⊗≫ P ◁ L ◁ C ◁ e ⊗≫
              P ◁ L ◁ b.inv ⊗≫ P ◁ a.inv ▷ z ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end Steps

section Moves

variable (D) in
/-- The pairs and drops of a component and of what stands behind it. -/
def componentTail (q g : ℕ) (ps : List (Fin q × Fin q)) :
    tail D (loops q g ++ ps.map fun x => (x.1.succ, x.2.succ)) ≅
      (pairsRun D (loops q g) ≫ Forest.capHead D.counit (Forest.slots D.obj q)) ≫ tail D ps :=
  whiskerRightIso (pairsRunAppend D _ _) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (tailBehind D ps) ≪≫ (α_ _ _ _).symm

/-- The pairs and the cap of a component along a map of colours behind it. -/
abbrev componentSquare (F : ColourMap D q r) (g : ℕ) :=
  BicatSquare.paste (loopsSquare F g) (Forest.capHeadNat D.counit F.hom)

variable (T : TailMove D q r)

/-- A move behind the pairs of a component, by its cells. -/
theorem behind_withPairs_loops : ∀ g : ℕ,
    T.behind.withPairs (loops q g) =
      { map := T.map.behind
        cups := Forest.addBehind D.unit T.cups
        source := loops q g ++ T.source.map fun x => (x.1.succ, x.2.succ)
        target := loops r g ++ T.target.map fun x => (x.1.succ, x.2.succ)
        hom := (componentTail D q g T.source).hom ≫ passForward (componentSquare T.map g) T.hom ≫
          T.map.behind.hom ◁ (componentTail D r g T.target).inv
        inv := T.map.behind.hom ◁ (componentTail D r g T.target).hom ≫
          passBackward (componentSquare T.map g) T.inv ≫ (componentTail D q g T.source).inv }
  | 0 => by
    obtain ⟨F, c, ps, ps', d, e⟩ := T
    simp only [List.replicate_zero, TailMove.withPairs, TailMove.behind]
    congr 1 <;>
    · dsimp [componentTail, componentSquare, loopsSquare, loops, List.replicate_zero,
        pairsRunAppend, pairsRun, passForward, passBackward, BicatSquare.paste, BicatSquare.id,
        whiskerLeftIso, whiskerRightIso]
      bicategory
  | g + 1 => by
    change (T.behind.withPairs (loops q g)).cons 0 0 = _
    rw [behind_withPairs_loops g]
    obtain ⟨F, c, ps, ps', d, e⟩ := T
    simp only [TailMove.cons]
    congr 1
    · exact componentForward_cons (pairsRunAppend D (loops q g) _) (tailBehind D ps)
        (pairsRunAppend D (loops r g) _) (tailBehind D ps') (ColourMap.pairNat F.behind 0 0)
        (loopsSquare F g) (Forest.capHeadNat D.counit F.hom) d
    · exact componentBackward_cons (pairsRunAppend D (loops q g) _) (tailBehind D ps)
        (pairsRunAppend D (loops r g) _) (tailBehind D ps') (ColourMap.pairNat F.behind 0 0)
        (loopsSquare F g) (Forest.capHeadNat D.counit F.hom) e

variable (h : D.RigidityLaw) (g : ℕ)

/-- **A push behind a component is the surface beside the push.** -/
theorem componentState_pushAt
    (e : (T.behind.withPairs (loops q g)).source =
      loops q g ++ T.source.map fun x => (x.1.succ, x.2.succ))
    (e' : (T.behind.withPairs (loops q g)).target =
      loops r g ++ T.target.map fun x => (x.1.succ, x.2.succ)) :
    (T.behind.withPairs (loops q g)).pushAt.{w, v, u₁, u} e e' ≫
        (componentState D h g (⟨r, PUnit.unit, T.target⟩ : State.{u} [])).hom =
      (componentState D h g (⟨q, PUnit.unit, T.source⟩ : State.{u} [])).hom ≫
        MappingClass.surface D g ◁ T.pushAt rfl rfl := by
  revert e e'
  rw [behind_withPairs_loops T g]
  intro e e'
  simp only [TailMove.pushAt, TailMove.homAt_rfl]
  exact componentForward (componentTail D q g T.source) (componentTail D r g T.target) T.cups
    (Forest.cupHeadNat D.unit T.map.hom) (componentSquare T.map g)
    (componentScan.{w, v, u₁, u} D h q g) (componentScan.{w, v, u₁, u} D h r g)
    (isCompatible_componentScan T.map T.cups h g) T.hom

end Moves

end BordismPresentation.Push
