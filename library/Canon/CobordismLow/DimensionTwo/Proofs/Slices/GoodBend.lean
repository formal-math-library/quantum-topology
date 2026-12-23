import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.EdgeArr
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapPairings
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.EdgeReading
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ElbowDuality
import Canon.Lemmas.Bordism.Higher.BoxVertex
import Canon.Lemmas.HigherCat.ObjZeroInjective

/-!
# Bent good pairings are good

The values of a theory of pairings read in the truncation are the readings of its cells, so the
morphism of the pairing is that of the 1-morphism of its arrow.  When this 1-morphism, followed
by an invertible one, is that of a good pairing bent out by an invertible endomorphism of the
first object, the two morphisms differ by isomorphisms over two labels and of the target; so the
pairing is good as well.

## Main definitions and results

* `CobordismLow.Slices.pairingArrowCell`: the arrow of a pairing read in two directions.
* `CobordismLow.Slices.exists_pairingHom_eq_edgeReading`: the morphism of a pairing is that of its
  arrow.
* `CobordismLow.Slices.isGoodPairing_of_iso_bendOut`: pairings bent from good ones are good.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismLow.Slices

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The arrow of a pairing read in two directions. -/
def pairingArrowCell (u : forgetLast ⋙ DimensionOne.dualBase ⟶ Local.model C) :
    Bridge.levelPoint (diagramCells (Local.model C)) 1 :=
  curveCell u ((DimensionOne.dualBase.arrow.app (DimensionOne.Index.mk 1 1)).app (op ⦋0⦌) (𝟙 _))

/-- An index with a zero appended, written with the first entry apart. -/
theorem unit_comp_appendLast_map {m k : ℕ}
    (t : DimensionOne.Index.mk m k ⟶
      (((m : SegalGamma), op ((consFunctor 0).obj (⦋k⦌, zeroIndex 0))) : Local.Index 1))
    (h₁ : t.1 = 𝟙 _) (h₂ : t.2.unop 0 = 𝟙 ⦋k⦌) :
    appendLastAdjunction.unit.app (DimensionOne.Index.mk m k) ≫
        forgetLast.map (appendLast.map t) =
      cellRead m k ≫ forgetLast.map (columnArrow (m : SegalGamma) ⦋k⦌) := by
  refine Prod.ext ((Category.id_comp _).trans (h₁.trans (Category.id_comp _).symm))
    (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  match i with
  | 0 =>
    show t.2.unop 0 ≫ (initAppendAdjunction 1).counit.app (fun _ ↦ ⦋k⦌) 0 = 𝟙 ⦋k⦌ ≫ 𝟙 ⦋k⦌
    rw [initAppendAdjunction, eqToHom_app, Functor.eqToHom_proj, h₂]
    exact congrArg (𝟙 ⦋k⦌ ≫ ·) (eqToHom_refl _ rfl)

/-- **The values of a read theory are the readings of its cells.** -/
theorem map_evalCorep_truncationReading {W : Local.Diagram 1}
    (u : forgetLast ⋙ W ⟶ Local.model C) {m k : ℕ}
    (g : Local.corep (DimensionOne.Index.mk m k) ⟶ W)
    (t : DimensionOne.Index.mk m k ⟶
      (((m : SegalGamma), op ((consFunctor 0).obj (⦋k⦌, zeroIndex 0))) : Local.Index 1))
    (h₁ : t.1 = 𝟙 _) (h₂ : t.2.unop 0 = 𝟙 ⦋k⦌) :
    ((Local.model (C ⋙ NUpleSimplicialSpace.truncation 1 1)).map t).app (op ⦋0⦌)
        ((Canon.mapSpace.precomp g _ ≫ (Canon.mapSpace.evalCorep _ _).hom).app (op ⦋0⦌)
          ((truncationReading C W).app (op ⦋0⦌) (Canon.mapSpace.ofHom u))) =
      ((levelReading C (m : SegalGamma)).app (op ⦋k⦌)).app (op ⦋0⦌)
        (curveCell u ((g.app _).app (op ⦋0⦌) (𝟙 _))) := by
  let d := DimensionOne.Index.mk m k
  let x := (g.app d).app (op ⦋0⦌) (𝟙 d)
  refine (congrArg (((Local.model
    (C ⋙ NUpleSimplicialSpace.truncation 1 1)).map t).app (op ⦋0⦌))
      (show _ = (readAt C d).app (op ⦋0⦌) ((u.app (appendLast.obj d)).app (op ⦋0⦌)
        ((W.map (appendLastAdjunction.unit.app d)).app (op ⦋0⦌) x)) from rfl)).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Canon.InjectiveReplacement.reindex appendLast (Functor.uncurry.obj C)).naturality t)
      (op ⦋0⦌)) _).symm.trans (congrArg ((readAt C _).app (op ⦋0⦌)) ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (u.naturality (appendLast.map t))
    (op ⦋0⦌)) _).symm.trans (Eq.trans (congrArg ((u.app _).app (op ⦋0⦌)) ?_)
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (u.naturality (columnArrow (m : SegalGamma) ⦋k⦌)) (op ⦋0⦌)) _))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (((W.map_comp _ _).symm.trans
    (congrArg W.map (unit_comp_appendLast_map t h₁ h₂))).trans (W.map_comp _ _)) (op ⦋0⦌)) x

variable (u : forgetLast ⋙ DimensionOne.dualBase ⟶ Local.model C)

/-- The pairing of a theory in the truncation. -/
abbrev readPairing : (Canon.mapSpace DimensionOne.dualBase
    (Local.model (C ⋙ NUpleSimplicialSpace.truncation 1 1))) _⦋0⦌ :=
  (truncationReading C DimensionOne.dualBase).app (op ⦋0⦌) (Canon.mapSpace.ofHom u)

/-- The points of the pairing are read from the cell of the theory at the points. -/
theorem pairingPoints_readPairing :
    DimensionOne.pairingPoints (readPairing u) =
      levelObject C twoLabel (curveCell u
        ((DimensionOne.dualBase.points.app (DimensionOne.Index.mk 2 0)).app (op ⦋0⦌) (𝟙 _))) :=
  HigherBord.objZero_injective ((readLevels C).obj twoLabel)
    ((map_evalCorep_truncationReading u DimensionOne.dualBase.points
      (DimensionOne.objectsLevel 2) rfl (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)).trans
      (objZero_readObj _).symm)

/-- The edge of the pairing is the reading of the cell of its arrow. -/
theorem levelEdge_readPairing :
    DimensionOne.levelEdge (DimensionOne.pairingArrow (readPairing u)) =
      ((levelReading C oneLabel).app (op ⦋1⦌)).app (op ⦋0⦌) (pairingArrowCell u) :=
  map_evalCorep_truncationReading u DimensionOne.dualBase.arrow DimensionOne.arrowLevel rfl rfl

variable {u} (hC : IsSymmetricMonoidalComplete C)

/-- **The morphism of a pairing is that of the 1-morphism of its arrow.** -/
theorem exists_pairingHom_eq_edgeReading
    {S T : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (hs : startOf (pairingArrowCell u) = S.mark) (ht : endOf (pairingArrowCell u) = T.mark) :
    ∃ (a : _ = objectReading S) (b : objectReading T = _),
      DimensionOne.pairingHom (readPairing u) = eqToHom a ≫
        edgeReading hC (edgeArr (pairingArrowCell u) hs ht) ≫ eqToHom b := by
  have hs' : edgeSource ((readLevels C).obj oneLabel).zeroSlice
      (((levelReading C oneLabel).app (op ⦋1⦌)).app (op ⦋0⦌) (pairingArrowCell u)) =
        ((readLevels C).obj oneLabel).objZero (levelObject C oneLabel S.mark) := by
    rw [levelObject, objZero_readObj, ← hs]
    exact (edgeSource_map (levelReading C oneLabel) _).trans (congrArg _ (congrArg
      (fun θ ↦ Bridge.levelMap θ (pairingArrowCell u))
        (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2))))
  have ht' : edgeTarget ((readLevels C).obj oneLabel).zeroSlice
      (((levelReading C oneLabel).app (op ⦋1⦌)).app (op ⦋0⦌) (pairingArrowCell u)) =
        ((readLevels C).obj oneLabel).objZero (levelObject C oneLabel T.mark) := by
    rw [levelObject, objZero_readObj, ← ht]
    exact (edgeTarget_map (levelReading C oneLabel) _).trans (congrArg _ (congrArg
      (fun θ ↦ Bridge.levelMap θ (pairingArrowCell u))
        (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2) = SimplexCategory.δ (0 : Fin 2))))
  have hx : NUpleSimplicialSpace.objMap ((readLevels C).map gammaFold)
      (DimensionOne.pairingPoints (readPairing u)) = levelObject C oneLabel S.mark := by
    refine HigherBord.objZero_injective _ (Eq.trans ?_ hs')
    rw [← levelEdge_readPairing]
    exact ((DimensionOne.vertex_levelEdge _ 1 0 rfl).trans
      (congrArg _ (DimensionOne.map_endArrow_one_pairingArrow _))).symm
  have hy : levelObject C oneLabel T.mark = NUpleSimplicialSpace.objMap
      ((readLevels C).map (SegalGamma.ofFun (m' := 1) ![]))
        (DimensionOne.pairingUnit (readPairing u)) := by
    refine HigherBord.objZero_injective _ (Eq.trans ht'.symm ?_)
    rw [← levelEdge_readPairing]
    exact (DimensionOne.vertex_levelEdge _ 0 1 rfl).trans
      (congrArg _ (DimensionOne.map_endArrow_zero_pairingArrow _))
  refine ⟨congrArg hoCat.mk hx, congrArg hoCat.mk hy, ?_⟩
  rw [edgeArr, edgeReading_valueArr hC _ _ _ hs ht hs' ht']
  exact DimensionOne.homOfEdge_eq_eqToHom_comp_of_eq (levelEdge_readPairing u) hx hy _ _ _ _

/-- A theory is good when its reading is a pairing with universal arrow, for targets with
duals. -/
theorem mk_ofHom_mem_pairingClasses (hd : HasDuals C) :
    SSet.π₀.mk (Canon.mapSpace.ofHom u) ∈ pairingClasses hC ↔
      DimensionOne.IsUniversalArrow
        (DimensionOne.levelsOf (Local.model (C ⋙ NUpleSimplicialSpace.truncation 1 1)))
        (DimensionOne.pairingHom (readPairing u)) := by
  have e : (Bridge.coherentNatIso DimensionOne.dualBase
      (Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation 1 1))).hom.app (op ⦋0⦌)
        ((pairingReading C).app (op ⦋0⦌) (Canon.mapSpace.ofHom u)) = readPairing u :=
    Iso.inv_hom_id_app_apply _ _ _
  rw [mk_mem_pairingClasses, DimensionOne.IsGoodPairing, e]
  exact and_iff_right (isDualizable_truncation hC hd _)

/-- Universality passes along a square over two labels and the target with invertible sides. -/
theorem isUniversalArrow_of_comm {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    {T T₀ W : hoCat (A.obj (2 : ℕ))} {U U₀ X R O : hoCat (A.obj (1 : ℕ))}
    {f : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T ⟶ U}
    {f₀ : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T₀ ⟶ U₀}
    (hgood : DimensionOne.IsUniversalArrow A f₀) (hT : T = W) (hT₀ : T₀ = W) (hU : R = U)
    (hU₀ : O = U₀) {a : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T = X}
    {a₀ : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj T₀ = X}
    {c : X ⟶ R} {c₀ : X ⟶ O} (hf : f = eqToHom a ≫ c ≫ eqToHom hU)
    (hf₀ : f₀ = eqToHom a₀ ≫ c₀ ≫ eqToHom hU₀) {φ : W ⟶ W} [IsIso φ] {φ' : X ⟶ X}
    {p : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).obj W = X}
    (hφ : (hoCat.map (A.map (SegalGamma.ofFun (m' := 1) ![1, 1]))).map φ =
      eqToHom p ≫ φ' ≫ eqToHom p.symm)
    {q : R ⟶ O} [IsIso q] (hq : c ≫ q = φ' ≫ c₀) : DimensionOne.IsUniversalArrow A f := by
  subst hT hT₀ hU hU₀ p hf hf₀
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hgood hφ ⊢
  subst hφ
  refine hgood.of_iso (asIso φ) (asIso q).symm ?_
  rw [Iso.symm_hom, asIso_inv, asIso_hom, reassoc_of% hq.symm, IsIso.hom_inv_id, Category.comp_id]

/-- **Pairings bent from good ones are good.** -/
theorem isGoodPairing_of_iso_bendOut (hd : HasDuals C)
    {u u₀ : forgetLast ⋙ DimensionOne.dualBase ⟶ Local.model C}
    {w : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) twoLabel}
    (hw : w.mark = curveCell u
      ((DimensionOne.dualBase.points.app (DimensionOne.Index.mk 2 0)).app (op ⦋0⦌) (𝟙 _)))
    (hw₀ : w.mark = curveCell u₀
      ((DimensionOne.dualBase.points.app (DimensionOne.Index.mk 2 0)).app (op ⦋0⦌) (𝟙 _)))
    {r o : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (hs : startOf (pairingArrowCell u) =
      ((tensorWith (Local.isSymmetricMonoidalComplete_curry_model hC) w).obj
        (Pseudofunctor.EndBicat.pt _)).mark) (ht : endOf (pairingArrowCell u) = r.mark)
    (hs₀ : startOf (pairingArrowCell u₀) =
      ((tensorWith (Local.isSymmetricMonoidalComplete_curry_model hC) w).obj
        (Pseudofunctor.EndBicat.pt _)).mark) (ht₀ : endOf (pairingArrowCell u₀) = o.mark)
    (e : r ⟶ o) (he : IsInvertible e)
    (v : (Pseudofunctor.EndBicat.pt ((labelMap (Local.isSymmetricMonoidalComplete_curry_model hC)
      fstLabel).obj w)) ⟶ Pseudofunctor.EndBicat.pt _) (hv : IsInvertible v.hom)
    (h : Nonempty (edgeArr (pairingArrowCell u) hs ht ≫ e ≅
      (Bicategory.bendOut (x := Pseudofunctor.EndBicat.pt _)
        (tensorWith (Local.isSymmetricMonoidalComplete_curry_model hC) w)
          (edgeArr (pairingArrowCell u₀) hs₀ ht₀)).obj v))
    (hgood : SSet.π₀.mk (Canon.mapSpace.ofHom u₀) ∈ pairingClasses hC) :
    SSet.π₀.mk (Canon.mapSpace.ofHom u) ∈ pairingClasses hC := by
  let hM := Local.isSymmetricMonoidalComplete_curry_model hC
  obtain ⟨i⟩ := h
  rw [mk_ofHom_mem_pairingClasses hC hd] at hgood ⊢
  have hc := isCompleteSegalSpace_cells_row hM oneLabel
  have hc₂ := isCompleteSegalSpace_cells_row hM twoLabel
  -- the endomorphism over two labels
  let S := (labelMap hM fstLabel).sectionAt (labelMap hM sndLabel) w
  let s : w ⟶ w := S.map v
  have hsinv : IsInvertible s := by
    obtain ⟨v', ⟨k⟩, ⟨l⟩⟩ := hv
    let v'' : Pseudofunctor.EndBicat.pt ((labelMap hM fstLabel).obj w) ⟶
        Pseudofunctor.EndBicat.pt _ := Bicategory.InducedBicategory.mkHom v'
    exact ⟨S.map v'', ⟨(S.mapId _).symm ≪≫
        S.map₂Iso (Bicategory.InducedBicategory.isoMk k) ≪≫ S.mapComp v v''⟩,
      ⟨(S.mapComp v'' v).symm ≪≫
        S.map₂Iso (Bicategory.InducedBicategory.isoMk l) ≪≫ S.mapId _⟩⟩
  let f' := (labelMap hM gammaFold).map s
  -- the relation of the morphisms
  have hrel : edgeReading hC (edgeArr (pairingArrowCell u) hs ht) ≫ edgeReading hC e =
      edgeReading hC f' ≫ edgeReading hC (edgeArr (pairingArrowCell u₀) hs₀ ht₀) := by
    rw [← edgeReading_comp hC hc, edgeReading_congr hC hc i]
    exact edgeReading_comp hC hc f' _
  obtain ⟨a, b, hp⟩ := exists_pairingHom_eq_edgeReading hC hs ht
  obtain ⟨a₀, b₀, hp₀⟩ := exists_pairingHom_eq_edgeReading hC hs₀ ht₀
  have hT₀ : objectReading w = hoCat.mk (X := (readLevels C).obj twoLabel)
      (DimensionOne.pairingPoints (readPairing u₀)) :=
    congrArg hoCat.mk ((congrArg (levelObject C twoLabel) hw₀).trans
      (pairingPoints_readPairing u₀).symm)
  have hT : hoCat.mk (X := (readLevels C).obj twoLabel)
      (DimensionOne.pairingPoints (readPairing u)) = objectReading w :=
    congrArg hoCat.mk ((pairingPoints_readPairing u).trans
      (congrArg (levelObject C twoLabel) hw).symm)
  have := isIso_edgeReading hC hc he
  have := isIso_edgeReading hC hc₂ hsinv
  have hfold := map_edgeReading hC gammaFold (a := w) (b := w) (a' := (labelMap hM gammaFold).obj w)
    (b' := (labelMap hM gammaFold).obj w) rfl rfl s f' rfl
  exact isUniversalArrow_of_comm hgood hT hT₀.symm b b₀ hp hp₀ hfold hrel

end CobordismLow.Slices
