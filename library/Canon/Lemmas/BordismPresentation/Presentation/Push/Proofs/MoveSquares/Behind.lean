/-
Squares of moves behind a further colour.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares.Pairs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Products

/-!
# Squares behind a further colour

A comparison of maps behind a further slot, which both keep, respects the colours and the cups
there, so a square of moves gives one behind a further colour and the equations of its cells are
kept.

## Main definitions

* `Push.Forest.behindIso`: a comparison of composites behind a slot.
* `Push.MoveSquare.behind`: a square behind a further colour.

## Main results

* `Push.MoveSquare.IsPush.behind`, `Push.MoveSquare.IsPull.behind`,
  `Push.MoveSquare.IsMate.behind`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

namespace Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {X Y Y' Z : M}

/-- A comparison of composites behind a slot. -/
def behindIso (a : M) {F : X ⟶ Y} {G : Y ⟶ Z} {F' : X ⟶ Y'} {G' : Y' ⟶ Z}
    (φ : F ≫ G ≅ F' ≫ G') :
    tensorHom (𝟙 a) F ≫ tensorHom (𝟙 a) G ≅ tensorHom (𝟙 a) F' ≫ tensorHom (𝟙 a) G' :=
  compTensorLeft a F G ≪≫ tensorIso (Iso.refl _) φ ≪≫ (compTensorLeft a F' G').symm

variable (m : tensorObj a a ⟶ a) (i : unit ⟶ a) (e : a ⟶ unit)

/-- The square of the pants respects a comparison of composites behind a slot. -/
theorem respects_behindIso_pants {F : X ⟶ Y} {G : Y ⟶ Z} {F' : X ⟶ Y'} {G' : Y' ⟶ Z}
    (φ : F ≫ G ≅ F' ≫ G') :
    Respects (behindIso a φ) (Carries.comp (pantsHeadNat m F) (pantsHeadNat m G))
      (Carries.comp (pantsHeadNat m F') (pantsHeadNat m G')) :=
  (respects_pantsHeadNat_comp m F G).trans
    ((show Respects (tensorIso (Iso.refl (𝟙 a)) φ)
        (show Carries (pantsHead m X) (pantsHead m Z) _ from pantsHeadNat m (F ≫ G))
        (pantsHeadNat m (F' ≫ G')) from pantsHeadNat_natural m φ.hom).trans
      (respects_pantsHeadNat_comp m F' G').symm)

/-- A respected comparison behind a slot respects the shifted squares. -/
theorem respects_behindIso_shift {p : tensorObj a X ⟶ X} {p₁ : tensorObj a Y ⟶ Y}
    {p₁' : tensorObj a Y' ⟶ Y'} {p₂ : tensorObj a Z ⟶ Z} {F : X ⟶ Y} {G : Y ⟶ Z} {F' : X ⟶ Y'}
    {G' : Y' ⟶ Z} {φ : F ≫ G ≅ F' ≫ G'} {eF : Carries p p₁ F} {eG : Carries p₁ p₂ G}
    {eF' : Carries p p₁' F'} {eG' : Carries p₁' p₂ G'}
    (h : Respects φ (eF.comp eG) (eF'.comp eG')) :
    Respects (behindIso a φ) (eF.shift.comp eG.shift) (eF'.shift.comp eG'.shift) :=
  (respects_compTensorLeft eF eG).trans (h.shift.trans (respects_compTensorLeft eF' eG').symm)

/-- The square of the cap commutes with a comparison of composites behind a slot. -/
theorem isNatural_behindIso_cap {F : X ⟶ Y} {G : Y ⟶ Z} {F' : X ⟶ Y'} {G' : Y' ⟶ Z}
    (φ : F ≫ G ≅ F' ≫ G') :
    BicatSquare.IsNatural (BicatSquare.comp (capHeadNat e F) (capHeadNat e G))
      (BicatSquare.comp (capHeadNat e F') (capHeadNat e G')) (behindIso a φ).hom φ.hom := by
  have h := capHeadNat_natural e φ.hom
  rw [capHeadNat_comp, capHeadNat_comp] at h
  convert (((BicatSquare.isNatural_changeSides
      (BicatSquare.comp (capHeadNat e F) (capHeadNat e G)) (compTensorLeft a F G)
      (Iso.refl _)).trans h).trans
    (BicatSquare.isNatural_changeSides
      (BicatSquare.comp (capHeadNat e F') (capHeadNat e G')) (compTensorLeft a F' G')
      (Iso.refl _)).inv_cells) using 1
  · simp [behindIso]
  · simp

variable {i} {q r p k : ℕ}

/-- The cups carried behind a slot compose. -/
theorem addBehind_comp {F : slots a q ⟶ slots a r} {G : slots a r ⟶ slots a k}
    (h : addAll i q ≫ F ≅ addAll i r) (h' : addAll i r ≫ G ≅ addAll i k) :
    (α_ _ _ _).symm ≪≫ whiskerRightIso (addBehind i h) _ ≪≫ addBehind i h' =
      whiskerLeftIso _ (compTensorLeft a F G) ≪≫
        addBehind i ((α_ _ _ _).symm ≪≫ whiskerRightIso h G ≪≫ h') := by
  ext
  simp only [addBehind, cupHeadNat_comp, BicatSquare.changeSides, BicatSquare.comp]
  generalize cupHeadNat i F = A, cupHeadNat i G = B, compTensorLeft a F G = C
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ addAll i q ◁ A.inv ▷ tensorHom (𝟙 a) G ⊗≫
          (h.hom ▷ (cupHead i (slots a r) ≫ tensorHom (𝟙 a) G) ≫ addAll i r ◁ B.inv) ⊗≫
            h'.hom ▷ cupHead i (slots a k) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ addAll i q ◁ (cupHead i (slots a q) ◁ (C.hom ≫ C.inv)) ⊗≫
          addAll i q ◁ A.inv ▷ tensorHom (𝟙 a) G ⊗≫
            ((addAll i q ≫ F) ◁ B.inv ≫ h.hom ▷ (G ≫ cupHead i (slots a k))) ⊗≫
              h'.hom ▷ cupHead i (slots a k) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Iso.hom_inv_id]; bicategory
    _ = _ := by bicategory

/-- The cups carried behind a slot commute with comparisons of maps. -/
theorem addBehind_congr {F F' : slots a q ⟶ slots a r} (φ : F ≅ F')
    (h : addAll i q ≫ F' ≅ addAll i r) :
    addBehind i (whiskerLeftIso _ φ ≪≫ h) =
      whiskerLeftIso _ (tensorIso (Iso.refl (𝟙 a)) φ) ≪≫ addBehind i h := by
  ext
  have hn : φ.hom ▷ cupHead i (slots a r) ≫ (cupHeadNat i F').hom =
      (cupHeadNat i F).hom ≫ cupHead i (slots a q) ◁ tensorHom₂ (𝟙 (𝟙 a)) φ.hom :=
    cupHeadNat_natural i φ.hom
  have hn' : cupHead i (slots a q) ◁ tensorHom₂ (𝟙 (𝟙 a)) φ.hom ≫ (cupHeadNat i F').inv =
      (cupHeadNat i F).inv ≫ φ.hom ▷ cupHead i (slots a r) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hn]
  simp only [addBehind]
  generalize cupHeadNat i F = A, cupHeadNat i F' = B at hn' ⊢
  dsimp [whiskerLeftIso, whiskerRightIso]
  change _ = addAll i (q + 1) ◁ tensorHom₂ (𝟙 (𝟙 a)) φ.hom ≫ _
  generalize tensorHom₂ (𝟙 (𝟙 a)) φ.hom = ψ at hn' ⊢
  calc
    _ = 𝟙 _ ⊗≫ addAll i q ◁ (A.inv ≫ φ.hom ▷ cupHead i (slots a r)) ⊗≫
          h.hom ▷ cupHead i (slots a r) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← hn']; bicategory

/-- A respected comparison behind a slot respects the shifted squares of equal colours. -/
theorem respects_behindIso_cast {c : Fin q} {c₁ : Fin r} {c₁' : Fin p} {x y : Fin k}
    {F : slots a q ⟶ slots a r} {G : slots a r ⟶ slots a k} {F' : slots a q ⟶ slots a p}
    {G' : slots a p ⟶ slots a k} {φ : F ≫ G ≅ F' ≫ G'} {eF : Carries (act m q c) (act m r c₁) F}
    {eG : Carries (act m r c₁) (act m k x) G} {eF' : Carries (act m q c) (act m p c₁') F'}
    {eG' : Carries (act m p c₁') (act m k y) G'} (hxy : y = x)
    (he : Respects φ (eF.comp eG) (hxy ▸ eF'.comp eG')) :
    Respects (behindIso a φ)
      (eF.shift.comp eG.shift : Carries (act m (q + 1) c.succ) (act m (k + 1) x.succ) _)
      ((congrArg Fin.succ hxy) ▸ (eF'.shift.comp eG'.shift :
        Carries (act m (q + 1) c.succ) (act m (k + 1) y.succ) _)) := by
  subst hxy
  exact respects_behindIso_shift he

end Forest

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r p k : ℕ}
  {T : TailMove D q r} {U : TailMove D q p} {V : TailMove D r k} {W : TailMove D p k}

/-- A square of moves behind a further colour. -/
def MoveSquare.behind (S : MoveSquare T U V W) :
    MoveSquare T.behind U.behind V.behind W.behind where
  source := congrArg (List.map fun x : Fin q × Fin q => (x.1.succ, x.2.succ)) S.source
  right := congrArg (List.map fun x : Fin r × Fin r => (x.1.succ, x.2.succ)) S.right
  down := congrArg (List.map fun x : Fin p × Fin p => (x.1.succ, x.2.succ)) S.down
  target := congrArg (List.map fun x : Fin k × Fin k => (x.1.succ, x.2.succ)) S.target
  iso := Forest.behindIso D.obj S.iso
  colours := Fin.cases rfl fun c => congrArg Fin.succ (S.colours c)
  respects c := by
    induction c using Fin.cases with
    | zero => exact Forest.respects_behindIso_pants D.mul S.iso
    | succ c => exact Forest.respects_behindIso_cast D.mul (S.colours c) (S.respects c)
  cups := by
    change (α_ _ _ _).symm ≪≫ whiskerRightIso (Forest.addBehind D.unit T.cups) _ ≪≫
        Forest.addBehind D.unit V.cups = whiskerLeftIso _ (Forest.behindIso D.obj S.iso) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (Forest.addBehind D.unit U.cups) _ ≪≫
        Forest.addBehind D.unit W.cups
    rw [Forest.addBehind_comp, Forest.addBehind_comp, S.cups, Forest.addBehind_congr]
    ext
    simp only [Forest.behindIso]
    generalize compTensorLeft D.obj U.map.hom W.map.hom = C,
      compTensorLeft D.obj T.map.hom V.map.hom = C', tensorIso (Iso.refl (𝟙 D.obj)) S.iso = P
    simp

/-- The cell forward of a move behind a further colour, between equal pairs. -/
theorem TailMove.homAt_behind (T : TailMove D q r) {ps : List (Fin q × Fin q)}
    {ps' : List (Fin r × Fin r)} (h : T.source = ps) (h' : T.target = ps') :
    T.behind.homAt
        (congrArg (List.map fun x : Fin q × Fin q => (x.1.succ, x.2.succ)) h)
        (congrArg (List.map fun x : Fin r × Fin r => (x.1.succ, x.2.succ)) h') =
      (tailBehind D ps).hom ≫
        passForward (Forest.capHeadNat D.counit T.map.hom) (T.homAt h h') ≫
          tensorHom (𝟙 D.obj) T.map.hom ◁ (tailBehind D ps').inv := by
  subst h h'
  refine (TailMove.homAt_rfl T.behind).trans ?_
  simp only [TailMove.homAt_rfl, passForward, Category.assoc]
  rfl

/-- The cell backward of a move behind a further colour, between equal pairs. -/
theorem TailMove.invAt_behind (T : TailMove D q r) {ps : List (Fin q × Fin q)}
    {ps' : List (Fin r × Fin r)} (h : T.source = ps) (h' : T.target = ps') :
    T.behind.invAt
        (congrArg (List.map fun x : Fin q × Fin q => (x.1.succ, x.2.succ)) h)
        (congrArg (List.map fun x : Fin r × Fin r => (x.1.succ, x.2.succ)) h') =
      tensorHom (𝟙 D.obj) T.map.hom ◁ (tailBehind D ps').hom ≫
        passBackward (Forest.capHeadNat D.counit T.map.hom) (T.invAt h h') ≫
          (tailBehind D ps).inv := by
  subst h h'
  refine (TailMove.invAt_rfl T.behind).trans ?_
  simp only [TailMove.invAt_rfl, passBackward, Category.assoc]
  rfl

variable {S : MoveSquare T U V W}

/-- The cells forward of a square agree behind a further colour. -/
theorem MoveSquare.IsPush.behind (h : S.IsPush) : S.behind.IsPush := by
  have hT := TailMove.homAt_behind T rfl rfl
  have hU := TailMove.homAt_behind U S.source rfl
  have hV := TailMove.homAt_behind V S.right rfl
  have hW := TailMove.homAt_behind W S.down S.target
  have h0 := h
  rw [MoveSquare.IsPush, ← TailMove.homAt_rfl T] at h0
  have k := passForward_eq _ _ _ _ (Forest.isNatural_behindIso_cap D.counit S.iso) h0
  rw [MoveSquare.IsPush, ← TailMove.homAt_rfl T.behind]
  refine (congrArg₂ (fun x y => x ≫ T.behind.map.hom ◁ y ≫ _) hT hV).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun x y => x ≫ U.behind.map.hom ◁ y) hU hW).symm
  exact forward_ends_eq (tailBehind D _) (tailBehind D _) (tailBehind D _) (tailBehind D _) k

/-- The cells backward of a square agree behind a further colour. -/
theorem MoveSquare.IsPull.behind (h : S.IsPull) : S.behind.IsPull := by
  have hT := TailMove.invAt_behind T rfl rfl
  have hU := TailMove.invAt_behind U S.source rfl
  have hV := TailMove.invAt_behind V S.right rfl
  have hW := TailMove.invAt_behind W S.down S.target
  have h0 := h
  rw [MoveSquare.IsPull, ← TailMove.invAt_rfl T] at h0
  have k := passBackward_eq _ _ _ _ (Forest.isNatural_behindIso_cap D.counit S.iso) h0
  rw [MoveSquare.IsPull, ← TailMove.invAt_rfl T.behind]
  refine (congrArg₂ (fun x y => T.behind.map.hom ◁ y ≫ x) hT hV).trans ?_
  refine Eq.trans ?_ (congrArg₂
    (fun x y => (α_ _ _ _).inv ≫ _ ≫ (α_ _ _ _).hom ≫ U.behind.map.hom ◁ y ≫ x) hU hW).symm
  exact backward_ends_eq (tailBehind D _) (tailBehind D _) (tailBehind D _) (tailBehind D _) k

/-- The cells backward and forward of a square agree behind a further colour. -/
theorem MoveSquare.IsMate.behind (h : S.IsMate) : S.behind.IsMate := by
  have hT := TailMove.invAt_behind T rfl rfl
  have hU := TailMove.homAt_behind U S.source rfl
  have hV := TailMove.homAt_behind V S.right rfl
  have hW := TailMove.invAt_behind W S.down S.target
  have h0 := h
  rw [MoveSquare.IsMate, ← TailMove.invAt_rfl T] at h0
  have k := passMate_eq _ _ _ _ (Forest.isNatural_behindIso_cap D.counit S.iso) h0
  rw [MoveSquare.IsMate, ← TailMove.invAt_rfl T.behind]
  refine (congrArg₂ (fun x y => x ≫ y) hT hU).trans ?_
  refine Eq.trans ?_ (congrArg₂
    (fun x y => T.behind.map.hom ◁ x ≫ (α_ _ _ _).inv ≫ _ ≫ (α_ _ _ _).hom ≫
      U.behind.map.hom ◁ y) hV hW).symm
  exact mate_ends_eq (tailBehind D _) (tailBehind D _) (tailBehind D _) (tailBehind D _) k

end BordismPresentation.Push
