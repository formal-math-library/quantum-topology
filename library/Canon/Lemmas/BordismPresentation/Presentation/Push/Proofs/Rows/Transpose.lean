/-
A transposition at a bouquet.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupCapExchange
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.Forward
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Transpose.Colours
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Transpose.State

/-!
# A transposition at a bouquet

A transposition of the two newest colours pushes the state of two components in front of others
to the state with the two in the other order.  Scanned, the push is the braiding of the two
surfaces in front of the rest, which is the standard swap of components.

## Main results

* `Push.transposedHead_eq`: at the heads a transposition scans to the braiding of the surfaces.
* `Push.isMergedPush_transpose_twoColours`, `Push.isMergedPush_transpose_bouquet`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.BicatSquare

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B]

/-- A component scanned past a further cup. -/
theorem scan_succ {o X Y : B} {E₀ S : o ⟶ o} {E : X ⟶ X} {E' : Y ⟶ Y} {A : o ⟶ X} {U : X ⟶ Y}
    (sA : BicatSquare E₀ E A A) (sU : BicatSquare E E' U U) (z : E₀ ≅ S) :
    BicatSquare.comp sA sU ≪≫ whiskerRightIso z _ =
      α_ _ _ _ ≪≫ whiskerLeftIso A sU ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (sA ≪≫ whiskerRightIso z A) U ≪≫ α_ _ _ _ := by
  ext
  simp [BicatSquare.comp]

variable {Z₀ X₀ X₁ X₂ : B} {U : X₀ ⟶ X₁} {U' : X₁ ⟶ X₂} {K' : X₂ ⟶ X₁} {K : X₁ ⟶ X₀}
  {T : X₂ ⟶ X₂} {BU : X₁ ⟶ X₂} {BK : X₂ ⟶ X₁} {A : Z₀ ⟶ X₀} {Sa Sb : Z₀ ⟶ Z₀}
  {Lb La : X₁ ⟶ X₁} {Lb' La' Mb Ma : X₂ ⟶ X₂}

/-- The braiding of the scanned surfaces, with the transposition read as it is pushed. -/
theorem transposed_heads (nU : BicatSquare U U' U BU) (nK : BicatSquare U' U K BK)
    (cU : BicatSquare K K' BU U) (cK : BicatSquare K' K BK K) (φU : U' ≫ T ≅ BU)
    (φC : BK ≅ T ≫ K')
    (hex : nK ≪≫ whiskerLeftIso U' φC ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso φU K' = cU.symm)
    (vb : BicatSquare Lb Lb' BU BU) (wa : BicatSquare La' La BK BK)
    (ub : BicatSquare Lb Mb U' U') (τb : BicatSquare Mb Lb' T T) (τa : BicatSquare La' Ma T T)
    (ka : BicatSquare Ma La K' K') (hv : IsNatural (BicatSquare.comp ub τb) vb φU.hom φU.hom)
    (hw : IsNatural wa (BicatSquare.comp τa ka) φC.hom φC.hom) (kb : BicatSquare Mb Lb K' K')
    (σ : BicatSquare La' La' Mb Mb) (sU : BicatSquare (U ≫ La ≫ K) (U' ≫ La' ≫ K') U U)
    (sL : BicatSquare (U' ≫ La' ≫ K') (U' ≫ La' ≫ K') Lb Lb)
    (hL : sL.hom =
      𝟙 _ ⊗≫ ub.inv ▷ La' ▷ K' ⊗≫ U' ◁ σ.hom ▷ K' ⊗≫ U' ◁ La' ◁ kb.inv ⊗≫ 𝟙 _)
    (tab : A ≫ (U ≫ La ≫ K) ≫ (U ≫ Lb ≫ K) ≅ (Sa ≫ Sb) ≫ A)
    (tba : A ≫ (U ≫ Lb ≫ K) ≫ (U ≫ La ≫ K) ≅ (Sb ≫ Sa) ≫ A) (β : Sa ≫ Sb ≅ Sb ≫ Sa)
    (β' : Sb ≫ Sa ≅ Sa ≫ Sb) (hβ : β' ≪≫ β = Iso.refl _)
    (hbr : whiskerLeftIso A (BicatSquare.comp sU (BicatSquare.comp sL
        (BicatSquare.paste nK (BicatSquare.paste wa cK)))) ≪≫ tab =
      tba ≪≫ whiskerRightIso β' A) :
    A ◁ (pushHeads (BicatSquare.paste τb τa) (cK.symm ≪≫ whiskerRightIso φC K ≪≫ α_ _ _ _)
          (whiskerLeftIso U φU ≪≫ nU.symm) ≫
        splitHeads ka (BicatSquare.paste nU (BicatSquare.paste vb cU))) ≫ tba.hom =
      A ◁ passHeads σ (splitHeads kb sU) ≫
        tab.hom ≫ β.hom ▷ A := by
  have h := transposed_head nU nK cU cK φU φC hex vb wa ub τb τa ka hv hw kb σ sU sL hL tab tba
    β β' hβ hbr
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ A ◁ U ◁ U' ◁ (Mb ≫ La') ◁ cK.inv ⊗≫
        A ◁ U ◁ U' ◁ (Mb ≫ La') ◁ φC.hom ▷ K ⊗≫ A ◁ U ◁ U' ◁ Mb ◁ τa.inv ▷ K' ▷ K ⊗≫
          A ◁ U ◁ U' ◁ τb.inv ▷ Ma ▷ K' ▷ K ⊗≫
          A ◁ U ◁ φU.hom ▷ Lb' ▷ Ma ▷ K' ▷ K ⊗≫ A ◁ nU.inv ▷ Lb' ▷ Ma ▷ K' ▷ K ⊗≫
            A ◁ U ◁ U' ◁ Lb' ◁ ka.inv ▷ K ⊗≫
              A ◁ (BicatSquare.paste nU (BicatSquare.paste vb cU)).hom ▷ La ▷ K ⊗≫ tba.hom :
        A ≫ U ≫ U' ≫ (Mb ≫ La') ≫ K' ≫ K ⟶ (Sb ≫ Sa) ≫ A) := by
      dsimp [pushHeads, splitHeads, BicatSquare.paste, whiskerLeftIso, whiskerRightIso]
      bicategory
    _ = _ := by
      rw [h]
      dsimp [passHeads, splitHeads]
      bicategory

end Cells

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (h : D.RigidityLaw)

/-- The scan of a component past a further cup. -/
theorem componentScan_succ (q g : ℕ) :
    componentScan.{w, v, u₁, u} D h (q + 1) g =
      α_ _ _ _ ≪≫ whiskerLeftIso (Forest.addAll D.unit q)
          (componentSlide D (q := q) (r := q + 1)
            (Forest.cupHead D.unit (Forest.slots D.obj q)) g) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (componentScan.{w, v, u₁, u} D h q g) _ ≪≫
        α_ _ _ _ := by
  rw [componentScan_eq h q g, componentScan_eq h (q + 1) g]
  erw [componentSlide_comp (D := D) (q := 0) (r := q) (s := q + 1) (Forest.addAll D.unit q)
    (Forest.cupHead D.unit (Forest.slots D.obj q)) g]
  exact scan_succ _ _ _

variable (D) in
/-- Two components of a state split off at the heads of their slots. -/
abbrev headSplit (q a b : ℕ) :=
  splitHeads (U := Forest.cupHead D.unit (Forest.slots D.obj q))
    (U' := Forest.cupHead D.unit (Forest.slots D.obj (q + 1)))
    (K' := Forest.capHead D.counit (Forest.slots D.obj (q + 1)))
    (K := Forest.capHead D.counit (Forest.slots D.obj q))
    (La := pairsRun D (loops q a)) (Lb := pairsRun D (loops q b))
    (La' := pairsRun D (loops (q + 1) a)) (Mb := pairsRun D (seconds q b))
    (capPairs D (loops q b))
    (componentSlide D (q := q) (r := q + 1) (Forest.cupHead D.unit (Forest.slots D.obj q)) a)

variable (D) in
/-- A transposition pushed at the heads of the slots of two components. -/
abbrev headPush (q a b : ℕ) :=
  pushHeads (U := Forest.cupHead D.unit (Forest.slots D.obj q))
    (U' := Forest.cupHead D.unit (Forest.slots D.obj (q + 1)))
    (K' := Forest.capHead D.counit (Forest.slots D.obj (q + 1)))
    (K := Forest.capHead D.counit (Forest.slots D.obj q))
    (T := (Forest.ColourMap.transpose D.mul q).hom)
    (BicatSquare.paste (secondsSwap D q b) (loopsSwap D q a))
    (Iso.symm (Forest.capHeadNat D.counit (Forest.capHead D.counit (Forest.slots D.obj q))) ≪≫
      whiskerRightIso ((ρ_ _).symm ≪≫
        (Forest.capSlide D.counit (Forest.slots D.obj q)).symm) _ ≪≫ α_ _ _ _)
    (whiskerLeftIso (Forest.cupHead D.unit (Forest.slots D.obj q))
        (Forest.cupSwap D.unit (Forest.slots D.obj q)) ≪≫
      Iso.symm (Forest.cupHeadNat D.unit (Forest.cupHead D.unit (Forest.slots D.obj q))))

variable (ht : ∀ q, (Forest.ColourMap.transpose D.mul q).IsNatural D.assoc D.leftUnit)
  (hj : ∀ q, (Forest.ColourMap.join D.assoc D.braid q).IsBraidNatural D.unit D.braid D.assoc
    D.leftUnit)
  (ha : ∀ q, (Forest.ColourMap.add D.mul D.unit q).IsNatural D.assoc D.leftUnit)
include ht hj ha

/-- **At the heads a transposition scans to the braiding of the two surfaces.** -/
theorem transposedHead_eq (q a b : ℕ) :
    Forest.addAll D.unit q ◁ (headPush D q a b ≫ headSplit D q b a) ≫
        (twoScans.{w, v, u₁, u} h q b a).hom =
      Forest.addAll D.unit q ◁ passHeads (secondsPass D q a b) (headSplit D q a b) ≫
        (twoScans.{w, v, u₁, u} h q a b).hom ≫
          (Canon.SymmetricMonoidalBicategory.endUnitBraiding (MappingClass.surface D a)
            (MappingClass.surface D b)).hom ▷ Forest.addAll D.unit q := by
  have hL := slide_through
    (ColourMap.pairsNat (Forest.ColourMap.add D.mul D.unit (q + 1)) (loops q b))
    (secondsPass D q a b) (capPairs D (loops q b))
    (Forest.cupHeadNat D.unit (pairsRun D (loops q b)))
    (loopsSlide D (pairsRun D (loops q b)) a)
    (Forest.capHeadNat D.counit (pairsRun D (loops q b))) (secondsBehind D q b)
    (isCompatible_secondsBehind_cup (ha (q + 1)) b)
    (isNatural_secondsPass (ht (q + 1)) (hj q).toIsNatural a b)
    (isCompatible_secondsBehind_cap b)
  have hbr := twoScans_braiding.{w, v, u₁, u} h q b a
  erw [componentSlide_comp (D := D) (q := q) (r := q + 1) (s := q)
      (Forest.cupHead D.unit (Forest.slots D.obj q))
      (pairsRun D (loops q b) ≫ Forest.capHead D.counit (Forest.slots D.obj q)) a,
    componentSlide_comp (D := D) (q := q + 1) (r := q + 1) (s := q) (pairsRun D (loops q b))
      (Forest.capHead D.counit (Forest.slots D.obj q)) a] at hbr
  exact transposed_heads (U := Forest.cupHead D.unit (Forest.slots D.obj q))
    (U' := Forest.cupHead D.unit (Forest.slots D.obj (q + 1)))
    (K' := Forest.capHead D.counit (Forest.slots D.obj (q + 1)))
    (K := Forest.capHead D.counit (Forest.slots D.obj q)) (A := Forest.addAll D.unit q)
    (T := (Forest.ColourMap.transpose D.mul q).hom)
    (La := pairsRun D (loops q a)) (Lb := pairsRun D (loops q b))
    (La' := pairsRun D (loops (q + 1) a)) (Lb' := pairsRun D (loops (q + 1) b))
    (Ma := pairsRun D (seconds q a)) (Mb := pairsRun D (seconds q b))
    (Sa := MappingClass.surface D a) (Sb := MappingClass.surface D b)
    (Forest.cupHeadNat D.unit (Forest.cupHead D.unit (Forest.slots D.obj q)))
    (Forest.cupHeadNat D.unit (Forest.capHead D.counit (Forest.slots D.obj q)))
    (Forest.capHeadNat D.counit (Forest.cupHead D.unit (Forest.slots D.obj q)))
    (Forest.capHeadNat D.counit (Forest.capHead D.counit (Forest.slots D.obj q)))
    (Forest.cupSwap D.unit (Forest.slots D.obj q))
    ((ρ_ _).symm ≪≫ (Forest.capSlide D.counit (Forest.slots D.obj q)).symm)
    (Forest.exchangeCupCap_eq D.unit D.counit _)
    (loopsSlide D (q := q) (r := q + 1) (Forest.cupHead D.unit (Forest.slots D.obj q)) b)
    (loopsSlide D (q := q + 1) (r := q) (Forest.capHead D.counit (Forest.slots D.obj q)) a)
    (ColourMap.pairsNat (Forest.ColourMap.add D.mul D.unit (q + 1)) (loops q b))
    (secondsSwap D q b) (loopsSwap D q a) (capPairs D (loops q a))
    (isNatural_secondsSwap b) (isNatural_loopsSwap a) (capPairs D (loops q b))
    (secondsPass D q a b)
    (componentSlide D (q := q) (r := q + 1) (Forest.cupHead D.unit (Forest.slots D.obj q)) a)
    (componentSlide D (q := q + 1) (r := q + 1) (pairsRun D (loops q b)) a) hL
    (twoScans.{w, v, u₁, u} h q a b) (twoScans.{w, v, u₁, u} h q b a)
    (Canon.SymmetricMonoidalBicategory.endUnitBraiding (MappingClass.surface D a)
      (MappingClass.surface D b))
    (Canon.SymmetricMonoidalBicategory.endUnitBraiding (MappingClass.surface D b)
      (MappingClass.surface D a))
    (by
      rw [Canon.SymmetricMonoidalBicategory.endUnitBraiding_symmetry (MappingClass.surface D a)
        (MappingClass.surface D b)]
      exact Iso.self_symm_id _) hbr

omit ht hj ha in
/-- A state with two components in front of others, read past both caps. -/
theorem componentState_two (a b : ℕ) {q : ℕ} (l : List (Fin q))
    {xs : List (Fin (q + 2) × Fin (q + 2))}
    (s : pairsRun D xs ≅ pairsRun D (loops (q + 1) a) ≫
      pairsRun D ((loops q b ++ (loopsOf l).map fun x => (x.1.succ, x.2.succ)).map
        fun x => (x.1.succ, x.2.succ)))
    (e : (loops q b ++ (loopsOf l).map fun x => (x.1.succ, x.2.succ)).map
      (fun x => (x.1.succ, x.2.succ)) = seconds q b ++ thirds l)
    {F : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
    (M₀ : Forest.addAll D.unit q ≫ pairsRun D (loopsOf l) ≫ Forest.dropAll D.counit q ⟶ F) :
    Forest.addAll D.unit (q + 2) ◁ (s ≪≫ (pairsRunAppend D _ _).symm).hom ▷
          Forest.dropAll D.counit (q + 2) ≫
        (componentState D h a (⟨q + 1, PUnit.unit,
          loops q b ++ (loopsOf l).map fun x => (x.1.succ, x.2.succ)⟩ : State.{u} [])).hom ≫
          MappingClass.surface D a ◁
            ((componentState D h b (⟨q, PUnit.unit, loopsOf l⟩ : State.{u} [])).hom ≫
              MappingClass.surface D b ◁ M₀) =
      readHeads (A := Forest.addAll D.unit q) (d := Forest.dropAll D.counit q)
        (s ≪≫ whiskerLeftIso _ (runs (D := D) e) ≪≫ (α_ _ _ _).symm)
        (BicatSquare.comp (capPairs D ((loopsOf l).map fun x => (x.1.succ, x.2.succ)))
          (capPairs D (loopsOf l))) (headSplit D q a b) (twoScans.{w, v, u₁, u} h q a b).hom
        M₀ := by
  simp only [componentState]
  rw [componentScan_succ h q a]
  exact split_states (A := Forest.addAll D.unit q) (d := Forest.dropAll D.counit q)
    (U := Forest.cupHead D.unit (Forest.slots D.obj q))
    (U' := Forest.cupHead D.unit (Forest.slots D.obj (q + 1)))
    s (pairsRunAppend D (loops (q + 1) a) _) (capPairs D (loops q b ++ _)) (runs (D := D) e)
    (pairsRunAppend D _ _) (capPairs D (loops q b)) (capPairs D _)
    (isCompatible_capPairs_append _ _ e) (capPairs D (loopsOf l)) _ _ _ M₀

omit ht hj ha in
/-- A sorted state of older colours is read as its component and the rest. -/
theorem mergedIso_sorted' (b : ℕ) {q : ℕ} (l : List (Fin q)) :
    eqToHom (congrArg (fun ps => (⟨q + 1, PUnit.unit, ps⟩ : State.{u} []).value D)
        (loopsOf_sorted b l).symm) ≫
      ((componentState D h b (⟨q, PUnit.unit, loopsOf l⟩ : State.{u} [])).hom ≫
        MappingClass.surface D b ◁ (mergedIso.{w, v, u₁, u} D h q l).hom) =
      (mergedIso.{w, v, u₁, u} D h _ (List.replicate b 0 ++ l.map Fin.succ)).hom ≫
        eqToHom (congrArg (StandardHandle.closed D) (handleCounts_sorted b l)) := by
  have key : ∀ {X X' Y Y' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      (ex : X = X') (ey : Y = Y') (M : X' ⟶ Y') (C : X ⟶ Y),
      eqToHom ex ≫ M = C ≫ eqToHom ey → eqToHom ex.symm ≫ C = M ≫ eqToHom ey.symm := by
    rintro X X' Y Y' rfl rfl M C e
    simpa using e.symm
  exact key _ _ _ _ (mergedIso_sorted D h b l)

variable {hR : D.IsRibbon}

/-- **A transposition at two components in front of others is their exchange.** -/
theorem isMergedPush_transpose_twoColours (a b : ℕ) {q : ℕ} (l : List (Fin q)) :
    IsMergedPush.{w, v, u₁, u} D h (IsStandardCell D hR) (TailMove.transpose D q [])
      (twoColours a b l) := by
  refine (isMergedPush_iff (T := TailMove.transpose D q [])
    (δ := (Forest.transposeDrop D.counit q).hom) (δ' := (Forest.transposeDrop D.counit q).inv)
    rfl _).2 ?_
  refine ⟨twoColours a b l,
    (twoColours a b l).map (Forest.ColourMap.transpose D.mul q).toFun, rfl, rfl, ?_⟩
  simp only [eqToHom_refl, Category.id_comp]
  have hc := counts_twoColours a l b
  have hc' : newestCount ((twoColours a b l).map (Forest.ColourMap.transpose D.mul q).toFun) = b ∧
      olders ((twoColours a b l).map (Forest.ColourMap.transpose D.mul q).toFun) =
        List.replicate a 0 ++ l.map Fin.succ := by
    rw [map_twoColours]
    exact counts_sorted b _
  have hP : ∀ g, loopsOf (List.replicate g 0 ++ l.map Fin.succ) =
      loops q g ++ (loopsOf l).map fun x => (x.1.succ, x.2.succ) := fun g =>
    (loopsOf_sorted g l).symm
  have e₂ : ∀ g, (loops q g ++ (loopsOf l).map fun x => (x.1.succ, x.2.succ)).map
      (fun x => (x.1.succ, x.2.succ)) = seconds q g ++ thirds l := fun g => List.map_append
  have hl₂ : loopsOf ((l.map Fin.succ).map Fin.succ) = thirds l := by simp [Function.comp_def]
  have e₀ : loopsOf (List.replicate a 0 ++ (l.map Fin.succ).map Fin.succ) =
      loops (q + 1) a ++ thirds l := by
    rw [← hl₂, loopsOf, List.map_append, List.map_replicate]
  have e₁ : loopsOf (twoColours a b l) =
      seconds q b ++ loopsOf (List.replicate a 0 ++ (l.map Fin.succ).map Fin.succ) := by
    simp [twoColours, seconds, loops]
  have e₃ : loopsOf ((twoColours a b l).map (Forest.ColourMap.transpose D.mul q).toFun) =
      loops (q + 1) b ++ (loops q a ++ (loopsOf l).map fun x => (x.1.succ, x.2.succ)).map
        fun x => (x.1.succ, x.2.succ) := by
    rw [map_twoColours, ← loopsOf_sorted b, hP a]
  have hs : splitTo D ((twoColours a b l).map (Forest.ColourMap.transpose D.mul q).toFun) hc'.1
      ((congrArg loopsOf hc'.2).trans (hP a)) = runs e₃ :=
    splitTo_sorted (map_twoColours a b l) _ _ e₃
  have hA := mergedIso_split.{w, v, u₁, u} h (twoColours a b l) hc.1 hc.2 (hP b)
    (handleCounts_sorted b l) (mergedIso_sorted' h b l)
  have hB := mergedIso_split.{w, v, u₁, u} h
    ((twoColours a b l).map (Forest.ColourMap.transpose D.mul q).toFun) hc'.1 hc'.2 (hP a)
    (handleCounts_sorted a l) (mergedIso_sorted' h a l)
  erw [componentState_two h a b l _ (e₂ b), splitTo_twoColours a b l _ _ e₁ e₀ (e₂ b)] at hA
  erw [hs, componentState_two h b a l _ (e₂ a)] at hB
  have hn := isCompatible_loopsNat_twoColours (D := D) a b l e₁ e₀ e₃ (e₂ a)
  have hz := pushed_regroup (A := Forest.addAll D.unit q) (d := Forest.dropAll D.counit q)
    (U := Forest.cupHead D.unit (Forest.slots D.obj q))
    (U' := Forest.cupHead D.unit (Forest.slots D.obj (q + 1)))
    _ _ (olderSwap D l) _ _ hn _ _ (isNatural_olderSwap l)
    (whiskerLeftIso (Forest.cupHead D.unit (Forest.slots D.obj q))
        (Forest.cupSwap D.unit (Forest.slots D.obj q)) ≪≫
      Iso.symm (Forest.cupHeadNat D.unit (Forest.cupHead D.unit (Forest.slots D.obj q))))
  have key := transposed_value _ _ _ (secondsPass D q a b) _ _ hz _ _ _ _
    (Canon.SymmetricMonoidalBicategory.endUnitBraiding (MappingClass.surface D a)
      (MappingClass.surface D b))
    (mergedIso.{w, v, u₁, u} D h q l).hom (transposedHead_eq h ht hj ha q a b)
  erw [← hA, ← hB] at key
  have eA : handleCounts _ (twoColours a b l) = a :: b :: handleCounts q l :=
    congrArg₂ List.cons hc.1
      ((congrArg (handleCounts (q + 1)) hc.2).trans (handleCounts_sorted b l))
  have eB : b :: a :: handleCounts q l =
      handleCounts _ ((twoColours a b l).map (Forest.ColourMap.transpose D.mul q).toFun) :=
    (congrArg₂ List.cons hc'.1
      ((congrArg (handleCounts (q + 1)) hc'.2).trans (handleCounts_sorted a l))).symm
  have fin : ∀ {X Y : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      {cs ds cs' ds' : List ℕ} (ec : cs = cs') (ed : ds' = ds)
      (M : X ≅ StandardHandle.closed D cs) (M' : Y ≅ StandardHandle.closed D ds) (z : X ⟶ Y)
      (s : StandardHandle.closed D cs' ⟶ StandardHandle.closed D ds'),
      IsStandardCell D hR cs' ds' s →
      z ≫ M'.hom ≫ eqToHom (congrArg (StandardHandle.closed D) ed.symm) =
        (M.hom ≫ eqToHom (congrArg (StandardHandle.closed D) ec)) ≫ s →
      ∀ eY : Y = Y, IsComposite D (IsStandardCell D hR) (M.inv ≫ z ≫ eqToHom eY ≫ M'.hom) := by
    rintro X Y cs ds cs' ds' rfl rfl M M' z s hs e eY
    have e' : M.inv ≫ z ≫ eqToHom eY ≫ M'.hom = s := by
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at e ⊢
      rw [e, Iso.inv_hom_id_assoc]
    rw [e']
    simpa using (IsComposite.id (D := D) (S₀ := IsStandardCell D hR) cs).append hs
  exact fin eA eB _ _ _ _ (.swap a b (handleCounts q l)) key rfl

/-- **A transposition at a bouquet pushes it to a merged cell.** -/
theorem isMergedPush_transpose_bouquet
    (hnat : ∀ {k : ℕ} (x : Fin k), (ColourMap.pair D x x).IsNatural D.assoc D.leftUnit)
    (hinv : ∀ {k : ℕ} (c d : Fin k), c ≠ d →
      (ColourMap.pair D c c).pairNat d d ≪≫ (ColourMap.pair D d d).pairNat c c = Iso.refl _)
    (hsame : HasLoopSwapCells.{w, v, u₁, u} D hR h) (a b : ℕ) (hs : List ℕ) :
    IsMergedPush.{w, v, u₁, u} D h (IsStandardCell D hR) (TailMove.transpose D hs.length [])
      (bouquetColours (a :: b :: hs)) := by
  refine (IsMergedPush.iff_of_perm hnat hinv hsame rfl rfl
    (isBraidNatural_map ht hj ha (IsTailMove.transpose _ _)) ?_).2
    (isMergedPush_transpose_twoColours h ht hj ha a b (bouquetColours hs))
  simp only [bouquetColours, twoColours, List.map_append, List.map_replicate, ← List.append_assoc]
  exact List.perm_append_comm.append_right _

end BordismPresentation.Push
