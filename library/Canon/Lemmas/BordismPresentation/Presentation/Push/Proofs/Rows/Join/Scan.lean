/-
The cells at the seam of two components are the join at their pairs.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Join.Loops
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Join.Prefix
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Join.Seam
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Join.Values

/-!
# A seam scanned from the end

The rows after a seam scan to pairs of the newest colour, where `μ` at the head is the push of the
join; the rows before it and the cup in front pass that push, so the cell at the seam of two
components is the push of the join at the pairs of both, and backward the pull.

## Main results

* `Push.conjugateCell_seam_muHead`, `Push.conjugateCell_seam_muDaggerHead`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (Layers)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B] {Q R Z : B}

/-- A cell forward past the identity square. -/
theorem passForward_id {G : Q ⟶ R} {t : Q ⟶ Z} {t' : R ⟶ Z} (τ : t ⟶ G ≫ t') :
    (λ_ t).inv ≫ passForward (BicatSquare.id G) τ ≫ G ◁ (λ_ t').hom = τ := by
  simp only [passForward, BicatSquare.id, Iso.trans_inv, Iso.symm_inv]
  bicategory

/-- A cell backward past the identity square. -/
theorem passBackward_id {G : Q ⟶ R} {t : Q ⟶ Z} {t' : R ⟶ Z} (τ : G ≫ t' ⟶ t) :
    G ◁ (λ_ t').inv ≫ passBackward (BicatSquare.id G) τ ≫ (λ_ t).hom = τ := by
  simp only [passBackward, BicatSquare.id, Iso.trans_hom, Iso.symm_hom]
  bicategory

/-- A comparison ending at an equal 1-cell. -/
theorem inv_eq_eqToHom_comp {X k k' : Q ⟶ R} (pc : X ≅ k) (I : X ≅ k') (e : k = k')
    (h : pc.hom ≫ eqToHom e = I.hom) : pc.inv = eqToHom e ≫ I.inv := by
  subst e
  obtain rfl : pc = I := Iso.ext (by simpa using h)
  simp

/-- A cell between comparisons ending at equal 1-cells. -/
theorem conjugate_eqToHom {X Y k k' l l' : Q ⟶ R} (pc : X ≅ k) (I : X ≅ k') (qc : Y ≅ l)
    (J : Y ≅ l') (e : k = k') (f : l = l') (hI : pc.hom ≫ eqToHom e = I.hom)
    (hJ : qc.hom ≫ eqToHom f = J.hom) (z : X ⟶ Y) :
    (pc.inv ≫ z ≫ qc.hom) ≫ eqToHom f = eqToHom e ≫ I.inv ≫ z ≫ J.hom := by
  rw [inv_eq_eqToHom_comp pc I e hI, ← hJ]
  simp

/-- Two cells between equal 1-cells in succession. -/
theorem eqToHom_step {x x' y y' k k' : Q ⟶ R} {c : x ⟶ x'} {z : y ⟶ y'} {z' : k ⟶ k'}
    {e : x = y} {e' : x' = y'} {f : y = k} {f' : y' = k'}
    (hc : c ≫ eqToHom e' = eqToHom e ≫ z) (hz : z ≫ eqToHom f' = eqToHom f ≫ z') :
    c ≫ eqToHom (e'.trans f') = eqToHom (e.trans f) ≫ z' := by
  subst e e' f f'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hc hz
  simp [hc, hz]

/-- A cell behind a path of one layer. -/
theorem conjugate_oneLayer {P P' : B} {f : P ⟶ P'} {X Y : P' ⟶ R} {k l : P ⟶ R}
    (s : f ≫ X ≅ k) (s' : f ≫ Y ≅ l) (z : X ⟶ Y) :
    (α_ f (𝟙 P') X ≪≫ whiskerLeftIso f (λ_ X) ≪≫ s).inv ≫ (f ≫ 𝟙 P') ◁ z ≫
        (α_ f (𝟙 P') Y ≪≫ whiskerLeftIso f (λ_ Y) ≪≫ s').hom =
      s.inv ≫ f ◁ z ≫ s'.hom := by
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  bicategory

end Cells

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (h : D.RigidityLaw)
  (hB : D.BiadjointLaw) (hu : Forest.UnitsAgree D.leftUnit D.rightUnit)
  (hb : Forest.BraidUnit D.assoc D.leftUnit D.braid)
  (hn : ∀ q, (Forest.ColourMap.transpose (m := D.mul) q).IsNatural D.assoc D.leftUnit)
  (ht : ∀ q, Forest.HeadTriangle D.assoc D.leftUnit D.rightUnit (Forest.slots D.obj q))
  (hj : ∀ q, (Forest.ColourMap.join D.assoc D.braid q).IsNatural D.assoc D.leftUnit)

include hj

/-- The cup in front is carried along a join. -/
theorem isCompatible_joinCup (q : ℕ) :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.idSides (layerValue D (RibbonLayer.cup ([] : List PUnit.{u + 1}))))
        (λ_ _ ≪≫ (Forest.mapCell (Forest.ColourMap.join D.assoc D.braid q)
          (Forest.addJoin D.leftUnit q) (newestLetter.{u} (q + 1))).symm))
      (BicatSquare.paste (λ_ _ ≪≫ (Forest.addJoin D.leftUnit q).symm)
        (BicatSquare.id (Forest.pantsHead D.mul (Forest.slots D.obj q))))
      (scanActCell D (.of (.cup [])) (newestLetter.{u} (q + 1)))
      (scanActCell D (.of (.cup [])) (newestLetter.{u} q)) := by
  let us : NestColouring (q + 2) ([] : List PUnit.{u + 1}) := PUnit.unit
  have u₀ := Forest.isCompatible_mapSquare_unit (F := Forest.ColourMap.join D.assoc D.braid q)
    D.leftUnit (Forest.addJoin D.leftUnit q) (c := 0) ((hj q).absorb 0) us
  exact Forest.isCompatible_mapSquare_keep (Forest.ColourMap.join D.assoc D.braid q)
    (Forest.addJoin D.leftUnit q) (L := ([] : List PUnit.{u + 1})) (L' := [letter.{u}])
    (cs := newestLetter.{u} (q + 1)) (col := us)
    (S := Forest.unitCell D.leftUnit 0 us)
    (S' := Forest.unitCell D.leftUnit _ (us.map _))
    (cupLayerIso D ([] : List PUnit.{u + 1})) u₀

/-- A row of handles is carried along a join. -/
theorem isCompatible_joinHandles (q g : ℕ) :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.idSides (pathValue D (handlesPath.{w, v, u₁, u} D h g)))
        (λ_ _ ≪≫ (Forest.mapCell (Forest.ColourMap.join D.assoc D.braid q)
          (Forest.addJoin D.leftUnit q) (newestLetter.{u} (q + 1))).symm))
      (BicatSquare.paste
        (λ_ _ ≪≫ (Forest.mapCell (Forest.ColourMap.join D.assoc D.braid q)
          (Forest.addJoin D.leftUnit q) (newestLetter.{u} (q + 1))).symm)
        (keptLoops id (Forest.pantsHead D.mul (Forest.slots D.obj q))
          (Forest.ColourMap.join D.assoc D.braid q).carries g))
      (handlesScan D h (q + 1) g) (handlesScan D h q g) :=
  isCompatible_keptHandles id _ _ (Forest.addJoin D.leftUnit q) h ((hj q).merge 0) g

include hB hu hb hn ht

/-- **The cell at the seam scans to the push of the join.** -/
theorem conjugateCell_seam_muHead {q : ℕ} (a b : ℕ) (ps : List (Fin q × Fin q))
    (hg : (TailMove.join D q (loops (q + 1) a ++
      (loops q b ++ ps.map fun x => (x.1.succ, x.2.succ)).map
        fun x => (x.1.succ, x.2.succ))).target =
      loops q a ++ (loops q b ++ ps.map fun x => (x.1.succ, x.2.succ))) :
    ∃ (e : scanPath (seamedPath.{w, v, u₁, u} D h a b seamPath)
          (⟨q, PUnit.unit, ps⟩ : State.{u} []) =
        ⟨q + 2, PUnit.unit, loops (q + 1) a ++
          (loops q b ++ ps.map fun x => (x.1.succ, x.2.succ)).map
            fun x => (x.1.succ, x.2.succ)⟩)
      (e' : scanPath (seamedPath.{w, v, u₁, u} D h a b (.nil _))
          (⟨q, PUnit.unit, ps⟩ : State.{u} []) =
        ⟨q + 1, PUnit.unit, loops q a ++ (loops q b ++ ps.map fun x => (x.1.succ, x.2.succ))⟩),
      conjugateCell (seamCell D h a b (muHead D [])) (⟨q, PUnit.unit, ps⟩ : State.{u} []) ≫
          eqToHom (congrArg (fun z => State.value D z) e') =
        eqToHom (congrArg (fun z => State.value D z) e) ≫
          (TailMove.join D q _).pushAt rfl hg := by
  let t : State.{u} [] := ⟨q, PUnit.unit, ps⟩
  let ps₂ := loops q b ++ ps.map fun x : Fin q × Fin q => (x.1.succ, x.2.succ)
  let ps₃ := ps₂.map fun x : Fin (q + 1) × Fin (q + 1) => (x.1.succ, x.2.succ)
  let Ca : Layers RibbonLayer [letter] ([] : List PUnit.{u + 1}) := .cons (.of (.cap [])) (.nil _)
  let Cu : Layers RibbonLayer ([] : List PUnit.{u + 1}) [letter] := .cons (.of (.cup [])) (.nil _)
  let H := handlesPath.{w, v, u₁, u} D h a
  let R := (handlesPath.{w, v, u₁, u} D h b).append Ca
  have eR : scanPath R t = (⟨q + 1, newestLetter q, ps₂⟩ : State.{u} [letter]) :=
    (scanPath_append _ Ca t).trans (scanPath_handles D h q b _)
  have h₀ : (TailMove.join D q ps₃).target = ps₂ := by
    simp [ps₃, TailMove.join, TailMove.ofDrop, ColourMap.mapPairs, Forest.ColourMap.join,
      Forest.joinFun, Function.comp_def]
  have k₀ := conjugateCell_muHead_newest.{w, v, u₁, u} D hB hu hb hn ht ps₂ h₀
  have k₁ := (conjugateCell_appendRight (muHead D []) R t eR).trans (congrArg (_ ≫ ·) k₀)
  have k₂ := conjugateCell_appendLeft H _ t
    ((scanPath_append seamPath R t).trans (congrArg (scanPath seamPath) eR))
    ((scanPath_append (.nil _) R t).trans eR) k₁
  have hh := conjugate_eqToHom (pathCell D H ⟨q + 2, newestLetter (q + 1), ps₃⟩)
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (handlesScan D h (q + 1) a) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (appendTail D (loops (q + 1) a) ps₃))
    (pathCell D H ⟨q + 1, newestLetter q, ps₂⟩)
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (handlesScan D h q a) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (appendTail D (loops q a) ps₂))
    _ _ (pathCell_handles h (q + 1) a ps₃) (pathCell_handles h q a ps₂)
  have kH := (hh _).trans (congrArg (_ ≫ ·)
    ((scanned_push (isCompatible_joinHandles.{w, v, u₁, u} D h hj q a) _ _ _).trans
      (congrArg (fun z => _ ◁ z ≫ _) (join_homAt_loops D ps₂ a h₀ hg).symm)))
  have eS : scanPath (H.append (seamPath.append R)) t =
      (⟨q + 2, newestLetter (q + 1), loops (q + 1) a ++ ps₃⟩ : State.{u} [letter]) :=
    (scanPath_append H _ t).trans ((congrArg (scanPath H) ((scanPath_append seamPath R t).trans
      (congrArg (scanPath seamPath) eR))).trans (scanPath_handles D h (q + 1) a ps₃))
  have eT : scanPath (H.append ((Layers.nil _).append R)) t =
      (⟨q + 1, newestLetter q, loops q a ++ ps₂⟩ : State.{u} [letter]) :=
    (scanPath_append H _ t).trans ((congrArg (scanPath H) eR).trans
      (scanPath_handles D h q a ps₂))
  have k₃ := conjugateCell_appendLeft Cu _ t eS eT (eqToHom_step k₂ kH)
  refine ⟨(scanPath_append Cu _ t).trans (congrArg (scanPath Cu) eS),
    (scanPath_append Cu _ t).trans (congrArg (scanPath Cu) eT),
    k₃.trans (congrArg (_ ≫ ·) ?_)⟩
  refine (conjugate_oneLayer (stateCell D (.of (.cup []))
      (⟨q + 2, newestLetter (q + 1), loops (q + 1) a ++ ps₃⟩ : State.{u} [letter]))
    (stateCell D (.of (.cup []))
      (⟨q + 1, newestLetter q, loops q a ++ ps₂⟩ : State.{u} [letter])) _).trans ?_
  refine (scanned_push (isCompatible_joinCup.{w, v, u₁, u} D hj q) (λ_ _) (λ_ _) _).trans ?_
  refine (congrArg (fun z => Forest.addAll D.unit (q + 2) ◁ z ≫ _)
    (passForward_id ((TailMove.join D q (loops (q + 1) a ++ ps₃)).homAt rfl hg))).trans ?_
  rfl

/-- **The cell at the seam backward scans to the pull of the join.** -/
theorem conjugateCell_seam_muDaggerHead {q : ℕ} (a b : ℕ) (ps : List (Fin q × Fin q))
    (hg : (TailMove.join D q (loops (q + 1) a ++
      (loops q b ++ ps.map fun x => (x.1.succ, x.2.succ)).map
        fun x => (x.1.succ, x.2.succ))).target =
      loops q a ++ (loops q b ++ ps.map fun x => (x.1.succ, x.2.succ))) :
    ∃ (e : scanPath (seamedPath.{w, v, u₁, u} D h a b (.nil _))
          (⟨q, PUnit.unit, ps⟩ : State.{u} []) =
        ⟨q + 1, PUnit.unit, loops q a ++ (loops q b ++ ps.map fun x => (x.1.succ, x.2.succ))⟩)
      (e' : scanPath (seamedPath.{w, v, u₁, u} D h a b seamPath)
          (⟨q, PUnit.unit, ps⟩ : State.{u} []) =
        ⟨q + 2, PUnit.unit, loops (q + 1) a ++
          (loops q b ++ ps.map fun x => (x.1.succ, x.2.succ)).map
            fun x => (x.1.succ, x.2.succ)⟩),
      conjugateCell (seamCell D h a b (muDaggerHead D []))
            (⟨q, PUnit.unit, ps⟩ : State.{u} []) ≫
          eqToHom (congrArg (fun z => State.value D z) e') =
        eqToHom (congrArg (fun z => State.value D z) e) ≫
          (TailMove.join D q _).pullAt rfl hg := by
  let t : State.{u} [] := ⟨q, PUnit.unit, ps⟩
  let ps₂ := loops q b ++ ps.map fun x : Fin q × Fin q => (x.1.succ, x.2.succ)
  let ps₃ := ps₂.map fun x : Fin (q + 1) × Fin (q + 1) => (x.1.succ, x.2.succ)
  let Ca : Layers RibbonLayer [letter] ([] : List PUnit.{u + 1}) := .cons (.of (.cap [])) (.nil _)
  let Cu : Layers RibbonLayer ([] : List PUnit.{u + 1}) [letter] := .cons (.of (.cup [])) (.nil _)
  let H := handlesPath.{w, v, u₁, u} D h a
  let R := (handlesPath.{w, v, u₁, u} D h b).append Ca
  have eR : scanPath R t = (⟨q + 1, newestLetter q, ps₂⟩ : State.{u} [letter]) :=
    (scanPath_append _ Ca t).trans (scanPath_handles D h q b _)
  have h₀ : (TailMove.join D q ps₃).target = ps₂ := by
    simp [ps₃, TailMove.join, TailMove.ofDrop, ColourMap.mapPairs, Forest.ColourMap.join,
      Forest.joinFun, Function.comp_def]
  have k₀ := conjugateCell_muDaggerHead_newest.{w, v, u₁, u} D hB hu hb hn ht ps₂ h₀
  have k₁ := (conjugateCell_appendRight (muDaggerHead D []) R t eR).trans (congrArg (_ ≫ ·) k₀)
  have k₂ := conjugateCell_appendLeft H _ t
    ((scanPath_append (.nil _) R t).trans eR)
    ((scanPath_append seamPath R t).trans (congrArg (scanPath seamPath) eR)) k₁
  have hh := conjugate_eqToHom (pathCell D H ⟨q + 1, newestLetter q, ps₂⟩)
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (handlesScan D h q a) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (appendTail D (loops q a) ps₂))
    (pathCell D H ⟨q + 2, newestLetter (q + 1), ps₃⟩)
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (handlesScan D h (q + 1) a) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (appendTail D (loops (q + 1) a) ps₃))
    _ _ (pathCell_handles h q a ps₂) (pathCell_handles h (q + 1) a ps₃)
  have kH := (hh _).trans (congrArg (_ ≫ ·)
    ((scanned_pull (isCompatible_joinHandles.{w, v, u₁, u} D h hj q a) _ _ _).trans
      (congrArg (fun z => _ ≫ _ ≫ _ ◁ z) (join_invAt_loops D ps₂ a h₀ hg).symm)))
  have eS : scanPath (H.append (seamPath.append R)) t =
      (⟨q + 2, newestLetter (q + 1), loops (q + 1) a ++ ps₃⟩ : State.{u} [letter]) :=
    (scanPath_append H _ t).trans ((congrArg (scanPath H) ((scanPath_append seamPath R t).trans
      (congrArg (scanPath seamPath) eR))).trans (scanPath_handles D h (q + 1) a ps₃))
  have eT : scanPath (H.append ((Layers.nil _).append R)) t =
      (⟨q + 1, newestLetter q, loops q a ++ ps₂⟩ : State.{u} [letter]) :=
    (scanPath_append H _ t).trans ((congrArg (scanPath H) eR).trans
      (scanPath_handles D h q a ps₂))
  have k₃ := conjugateCell_appendLeft Cu _ t eT eS (eqToHom_step k₂ kH)
  refine ⟨(scanPath_append Cu _ t).trans (congrArg (scanPath Cu) eT),
    (scanPath_append Cu _ t).trans (congrArg (scanPath Cu) eS),
    k₃.trans (congrArg (_ ≫ ·) ?_)⟩
  refine (conjugate_oneLayer (stateCell D (.of (.cup []))
      (⟨q + 1, newestLetter q, loops q a ++ ps₂⟩ : State.{u} [letter]))
    (stateCell D (.of (.cup []))
      (⟨q + 2, newestLetter (q + 1), loops (q + 1) a ++ ps₃⟩ : State.{u} [letter])) _).trans ?_
  refine (scanned_pull (isCompatible_joinCup.{w, v, u₁, u} D hj q) (λ_ _) (λ_ _) _).trans ?_
  refine (congrArg (fun z => _ ≫ _ ≫ Forest.addAll D.unit (q + 2) ◁ z)
    (passBackward_id ((TailMove.join D q (loops (q + 1) a ++ ps₃)).invAt rfl hg))).trans ?_
  rfl

end BordismPresentation.Push
