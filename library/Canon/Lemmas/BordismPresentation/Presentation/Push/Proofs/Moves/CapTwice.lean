/-
Two caps at the head in either order, as a move of colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapColour
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.OpenShifts
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairPasses

/-!
# Two caps in either order

Two caps at the head are the transposition followed by two caps: the slide of the cap respects
every older colour, so it commutes with the passages of pairs, and in front of all pairs and
dropped colours the comparison is the transposition of the two newest colours.

## Main definitions

* `Push.capSwapIso`: two caps as the transposition followed by two caps.

## Main results

* `Push.respects_capSwapIso`, `Push.effectsShift_capTwice`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type u₁} [Bicategory.{w, v} B]

/-- Two caps without pairs. -/
theorem capTwiceNil_eq {X Y Z : B} {C' : X ⟶ Y} {C : Y ⟶ Z} {T : X ⟶ X}
    (φ : C' ≫ C ≅ T ≫ C' ≫ C) :
    BicatSquare.IsNatural
      (BicatSquare.comp (ρ_ C' ≪≫ (λ_ C').symm : BicatSquare (𝟙 X) (𝟙 Y) C' C')
        (ρ_ C ≪≫ (λ_ C).symm : BicatSquare (𝟙 Y) (𝟙 Z) C C))
      (BicatSquare.comp (ρ_ T ≪≫ (λ_ T).symm : BicatSquare (𝟙 X) (𝟙 X) T T)
        (BicatSquare.comp (ρ_ C' ≪≫ (λ_ C').symm : BicatSquare (𝟙 X) (𝟙 Y) C' C')
          (ρ_ C ≪≫ (λ_ C).symm : BicatSquare (𝟙 Y) (𝟙 Z) C C)))
      φ.hom φ.hom := by
  simp only [BicatSquare.IsNatural]
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

/-- A comparison of two caps which commutes with pairs, in front of dropped colours. -/
theorem capTwiceDrop_eq {X Y Z Q : B} {C' : X ⟶ Y} {C : Y ⟶ Z} {T : X ⟶ X} {P : Z ⟶ Z}
    {P' : Y ⟶ Y} {P'' : X ⟶ X} (φ : C' ≫ C ≅ T ≫ C' ≫ C) (c : C ≫ P ≅ P' ≫ C)
    (c' : C' ≫ P' ≅ P'' ≫ C') (π : T ≫ P'' ≅ P'' ≫ T)
    (h : BicatSquare.IsNatural (BicatSquare.comp (c' : BicatSquare P'' P' C' C') c)
      (BicatSquare.comp (π : BicatSquare P'' P'' T T)
        (BicatSquare.comp (c' : BicatSquare P'' P' C' C') c)) φ.hom φ.hom)
    (d : Z ⟶ Q) :
    (α_ C' (C ≫ 𝟙 Z) (P ≫ d) ≪≫
        whiskerLeftIso C' (α_ C (𝟙 Z) (P ≫ d) ≪≫ whiskerLeftIso C (λ_ (P ≫ d)) ≪≫
          (α_ C P d).symm ≪≫ whiskerRightIso c d ≪≫ α_ P' C d) ≪≫
        (α_ C' P' (C ≫ d)).symm ≪≫ whiskerRightIso c' (C ≫ d) ≪≫ α_ P'' C' (C ≫ d)).symm ≪≫
      whiskerRightIso (whiskerLeftIso C' (ρ_ C) ≪≫ φ ≪≫
        whiskerLeftIso T (whiskerLeftIso C' (ρ_ C).symm)) (P ≫ d) ≪≫
      α_ T (C' ≫ C ≫ 𝟙 Z) (P ≫ d) ≪≫
        whiskerLeftIso T (α_ C' (C ≫ 𝟙 Z) (P ≫ d) ≪≫
          whiskerLeftIso C' (α_ C (𝟙 Z) (P ≫ d) ≪≫ whiskerLeftIso C (λ_ (P ≫ d)) ≪≫
            (α_ C P d).symm ≪≫ whiskerRightIso c d ≪≫ α_ P' C d) ≪≫
          (α_ C' P' (C ≫ d)).symm ≪≫ whiskerRightIso c' (C ≫ d) ≪≫ α_ P'' C' (C ≫ d)) =
    whiskerLeftIso P'' ((α_ C' C d).symm ≪≫ whiskerRightIso φ d ≪≫
        α_ T (C' ≫ C) d ≪≫ whiskerLeftIso T (α_ C' C d)) ≪≫
      (α_ P'' T (C' ≫ C ≫ d)).symm ≪≫ whiskerRightIso π.symm (C' ≫ C ≫ d) ≪≫
        α_ T P'' (C' ≫ C ≫ d) := by
  rw [← Iso.trans_assoc, ← Iso.trans_assoc, ← Iso.trans_assoc]
  ext
  simp only [BicatSquare.IsNatural, BicatSquare.comp, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom] at h
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ c'.inv ▷ (C ≫ d) ⊗≫ C' ◁ c.inv ▷ d ⊗≫
          (φ.hom ▷ P ≫ (α_ _ _ _).hom ≫ T ◁ ((α_ _ _ _).hom ≫ C' ◁ c.hom ≫ (α_ _ _ _).inv ≫
            c'.hom ▷ C ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ▷ d ⊗≫
          (π.hom ≫ π.inv) ▷ (C' ≫ C ≫ d) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ c'.inv ▷ (C ≫ d) ⊗≫ C' ◁ c.inv ▷ d ⊗≫
          (φ.hom ▷ P ≫ (α_ _ _ _).hom ≫ T ◁ ((α_ _ _ _).hom ≫ C' ◁ c.hom ≫ (α_ _ _ _).inv ≫
            c'.hom ▷ C ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ π.hom ▷ (C' ≫ C) ≫
              (α_ _ _ _).hom) ▷ d ⊗≫
          π.inv ▷ (C' ≫ C ≫ d) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ c'.inv ▷ (C ≫ d) ⊗≫ C' ◁ (c.inv ≫ c.hom) ▷ d ⊗≫ c'.hom ▷ (C ≫ d) ⊗≫
          P'' ◁ φ.hom ▷ d ⊗≫ π.inv ▷ (C' ≫ C ≫ d) ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ (c'.inv ≫ c'.hom) ▷ (C ≫ d) ⊗≫
          P'' ◁ φ.hom ▷ d ⊗≫ π.inv ▷ (C' ≫ C ≫ d) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

end Cells

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- Two caps are the transposition followed by two caps. -/
abbrev capSwapIso (q : ℕ) :
    Forest.capHead D.counit (Forest.slots D.obj (q + 1)) ≫
        Forest.capHead D.counit (Forest.slots D.obj q) ≅
      (Forest.ColourMap.transpose D.mul q).hom ≫
        Forest.capHead D.counit (Forest.slots D.obj (q + 1)) ≫
          Forest.capHead D.counit (Forest.slots D.obj q) :=
  (Forest.capHeadNat D.counit (Forest.capHead D.counit (Forest.slots D.obj q))).symm ≪≫
    whiskerRightIso
      ((ρ_ _).symm ≪≫ (Forest.capSlide D.counit (Forest.slots D.obj q)).symm) _ ≪≫ α_ _ _ _

variable {D}

/-- A move which carries all pairs, with its pairs after given. -/
theorem ofDrop_congr {q r : ℕ} (F : ColourMap D q r)
    (h : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r)
    (d : Forest.dropAll D.counit q ≅ F.hom ≫ Forest.dropAll D.counit r)
    {ps : List (Fin q × Fin q)} {l : List (Fin r × Fin r)}
    {π : F.hom ≫ pairsRun D l ≅ pairsRun D ps ≫ F.hom}
    (e : (⟨F.mapPairs ps, F.pairsNat ps⟩ :
      Σ l : List (Fin r × Fin r), F.hom ≫ pairsRun D l ≅ pairsRun D ps ≫ F.hom) = ⟨l, π⟩) :
    TailMove.ofDrop D F h d.hom d.inv ps =
      ⟨F, h, ps, l,
        (whiskerLeftIso (pairsRun D ps) d ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso π.symm _ ≪≫
          α_ _ _ _).hom,
        (whiskerLeftIso (pairsRun D ps) d ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso π.symm _ ≪≫
          α_ _ _ _).inv⟩ := by
  obtain ⟨rfl, hπ⟩ := Sigma.mk.inj e
  cases eq_of_heq hπ
  simp [TailMove.ofDrop]

/-- The comparison of two caps respects each older colour. -/
theorem respects_capSwapIso {q : ℕ} (c : Fin q) :
    Forest.Respects (capSwapIso D q)
      ((Effect.colour.carries D c.succ).comp (Effect.colour.carries D c))
      (((Forest.ColourMap.transpose D.mul q).carries c.succ.succ).comp
        ((Effect.colour.carries D c.succ).comp (Effect.colour.carries D c))) :=
  ((Forest.respects_capHeadNat D.counit
      (Forest.capCarries D.counit (Forest.act D.mul q c))).symm.trans
    ((Forest.Respects.whiskerRight
      (Forest.respects_capSlide_older D.counit (Forest.act D.mul q c)) _).trans
        (Forest.respects_assoc _ _ _)))

/-- The pairs past two caps, along the transposition. -/
theorem exists_pairsNat_transpose {q : ℕ} : ∀ ps : List (Fin q × Fin q),
    ∃ π : (Forest.ColourMap.transpose D.mul q).hom ≫
          pairsRun D ((ps.map fun x => (x.1.succ, x.2.succ)).map fun x => (x.1.succ, x.2.succ)) ≅
        pairsRun D ((ps.map fun x => (x.1.succ, x.2.succ)).map fun x => (x.1.succ, x.2.succ)) ≫
          (Forest.ColourMap.transpose D.mul q).hom,
      (⟨_, ColourMap.pairsNat (Forest.ColourMap.transpose D.mul q)
          ((ps.map fun x => (x.1.succ, x.2.succ)).map fun x => (x.1.succ, x.2.succ))⟩ :
        Σ l : List (Fin (q + 2) × Fin (q + 2)),
          (Forest.ColourMap.transpose D.mul q).hom ≫ pairsRun D l ≅
            pairsRun D ((ps.map fun x => (x.1.succ, x.2.succ)).map
              fun x => (x.1.succ, x.2.succ)) ≫ (Forest.ColourMap.transpose D.mul q).hom) =
        ⟨_, π⟩ ∧
      BicatSquare.IsNatural
        (BicatSquare.comp (capPairs D (ps.map fun x => (x.1.succ, x.2.succ)) : BicatSquare _ _ _ _)
          (capPairs D ps))
        (BicatSquare.comp (π : BicatSquare _ _ _ _) (BicatSquare.comp
          (capPairs D (ps.map fun x => (x.1.succ, x.2.succ)) : BicatSquare _ _ _ _)
          (capPairs D ps)))
        (capSwapIso D q).hom (capSwapIso D q).hom
  | [] => ⟨_, rfl, capTwiceNil_eq (capSwapIso D q)⟩
  | (a, b) :: ps => by
    obtain ⟨π, e, h⟩ := exists_pairsNat_transpose ps
    let step : (Σ l : List (Fin (q + 2) × Fin (q + 2)),
          (Forest.ColourMap.transpose D.mul q).hom ≫ pairsRun D l ≅
            pairsRun D ((ps.map fun x => (x.1.succ, x.2.succ)).map
              fun x => (x.1.succ, x.2.succ)) ≫ (Forest.ColourMap.transpose D.mul q).hom) →
        Σ l : List (Fin (q + 2) × Fin (q + 2)),
          (Forest.ColourMap.transpose D.mul q).hom ≫ pairsRun D l ≅
            pairsRun D (((a.succ.succ, b.succ.succ) ::
              (ps.map fun x => (x.1.succ, x.2.succ)).map fun x => (x.1.succ, x.2.succ))) ≫
              (Forest.ColourMap.transpose D.mul q).hom :=
      fun z => ⟨(a.succ.succ, b.succ.succ) :: z.1, BicatSquare.paste
        (ColourMap.pairNat (Forest.ColourMap.transpose D.mul q) a.succ.succ b.succ.succ :
          BicatSquare _ _ _ _) z.2⟩
    refine ⟨_, congrArg step e, ?_⟩
    have hp := pairPass_congr D (q := q + 1 + 1) (r := q) (a := a.succ.succ) (b := b.succ.succ)
      (respects_capSwapIso (D := D) a) (respects_capSwapIso (D := D) b)
    erw [pairPass_comp, pairPass_comp, pairPass_comp] at hp
    have k := hp.paste h
    erw [BicatSquare.comp_paste, BicatSquare.comp_paste, BicatSquare.comp_paste] at k
    exact k

/-- Two caps in either order are a shift along the transposition. -/
theorem effectsShift_capTwice (q : ℕ) :
    EffectsShift D ((Effects.nil.snoc (Effect.colour (q := q))).snoc Effect.colour)
      ((Effects.nil.snoc (Effect.colour (q := q))).snoc Effect.colour)
      (Forest.ColourMap.transpose D.mul q) (Forest.addTranspose D.unit q)
      (whiskerLeftIso _ (ρ_ _) ≪≫ capSwapIso D q ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _).symm)) where
  carries c := ⟨_, rfl,
    (Forest.Respects.whiskerLeft _ (Forest.respects_rightUnitor _)).trans
      ((respects_capSwapIso c).trans
        (Forest.Respects.whiskerLeft _
          (Forest.Respects.whiskerLeft _ (Forest.respects_rightUnitor _).symm)))⟩
  drop ps := by
    obtain ⟨π, e, h⟩ := exists_pairsNat_transpose (D := D) ps
    have k := (fun hh => capTwiceDrop_eq
      (C' := Forest.capHead D.counit (Forest.slots D.obj (q + 1))) (capSwapIso D q) (capPairs D ps)
      (capPairs D (ps.map fun x => (x.1.succ, x.2.succ))) π hh (Forest.dropAll D.counit q)) h
    have hT := ofDrop_congr (Forest.ColourMap.transpose D.mul q)
      (Forest.addTranspose D.unit q) (Forest.transposeDrop D.counit q) e
    refine (congrArg (IsTailMove D) (hT.trans ?_)).mp
      (IsTailMove.transpose q
        ((ps.map fun x => (x.1.succ, x.2.succ)).map fun x => (x.1.succ, x.2.succ)))
    refine (TailMove.mk.injEq ..).mpr ⟨rfl, HEq.rfl, rfl, rfl,
      heq_of_eq (congrArg Iso.hom k).symm, heq_of_eq (congrArg Iso.inv k).symm⟩

end BordismPresentation.Push
