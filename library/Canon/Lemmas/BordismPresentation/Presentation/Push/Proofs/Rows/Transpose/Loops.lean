/-
The pairs of the two newest colours along the cups, caps and exchange of their slots.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapMerge
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapPantsPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadIdentities
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares.Neutral
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Transpose.PairBehindPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Transpose.Slide

/-!
# The pairs of the two newest colours

Read as pairs behind the newest slot, the pairs of the second colour pass the cup and the cap of
the newest as those pass what stands behind them, and the pairs of the newest as these pass it.
Transposed, the pairs of either colour pass as those of the other.

## Main definitions

* `Push.seconds`, `Push.secondsBehind`: the pairs of the second colour, and as pairs behind.
* `Push.secondsSwap`, `Push.loopsSwap`: their passage along the transposition, and the reverse.
* `Push.secondsPass`: the pairs of the second colour past those of the newest.

## Main results

* `Push.isCompatible_secondsBehind_cup`, `Push.isCompatible_secondsBehind_cap`,
  `Push.isNatural_secondsPass`.
* `Push.isNatural_secondsSwap`, `Push.isNatural_loopsSwap`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.BicatSquare
open Canon.SymmetricMonoidalBicategoryData (tensorHom tensorId compTensorLeft swapHead)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B] {x y z : B}

/-- No pairs behind a cup are no pairs. -/
theorem isCompatible_id_changeSides_right (u : x ⟶ y) {g : y ⟶ y} (T : g ≅ 𝟙 y) :
    IsCompatible (BicatSquare.id u)
      (Iso.symm (BicatSquare.changeSides (Iso.refl _) T.symm (BicatSquare.idSides u)) :
        BicatSquare (𝟙 x) g u u) (Iso.refl _) T.symm := by
  simp [IsCompatible, BicatSquare.changeSides, BicatSquare.idSides, BicatSquare.id]

/-- No pairs behind a cap are no pairs. -/
theorem isCompatible_id_changeSides_left (u : x ⟶ y) {g : x ⟶ x} (T : g ≅ 𝟙 x) :
    IsCompatible (BicatSquare.id u)
      (Iso.symm (BicatSquare.changeSides T.symm (Iso.refl _) (BicatSquare.idSides u)) :
        BicatSquare g (𝟙 y) u u) T.symm (Iso.refl _) := by
  simp [IsCompatible, BicatSquare.changeSides, BicatSquare.idSides, BicatSquare.id]

/-- No pairs pass along a composite as along its factors. -/
theorem isNatural_id_comp_id {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (φ : f ≫ g ⟶ h) :
    IsNatural (BicatSquare.comp (BicatSquare.id f) (BicatSquare.id g)) (BicatSquare.id h) φ φ := by
  simp [IsNatural, BicatSquare.comp, BicatSquare.id]

/-- No pairs pass along nothing. -/
theorem isNatural_id_idSides {f : x ⟶ x} (φ : f ≅ 𝟙 x) :
    IsNatural (BicatSquare.id f) (BicatSquare.idSides (𝟙 x)) φ.hom φ.hom := by
  simp [IsNatural, BicatSquare.id, BicatSquare.idSides, unitors_equal]

end Cells

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- A further pair of a colour passes along a composite as along one 1-cell. -/
theorem isNatural_pair_cons {n r t : ℕ} {F : Forest.slots D.obj n ⟶ Forest.slots D.obj r}
    {G : Forest.slots D.obj r ⟶ Forest.slots D.obj t}
    {H : Forest.slots D.obj n ⟶ Forest.slots D.obj t} {φ : F ≫ G ≅ H} (x : Fin n) (y : Fin r)
    (z : Fin t) {ea : Forest.Carries (Forest.act D.mul n x) (Forest.act D.mul r y) F}
    {ga : Forest.Carries (Forest.act D.mul r y) (Forest.act D.mul t z) G}
    {e : Forest.Carries (Forest.act D.mul n x) (Forest.act D.mul t z) H}
    (hr : Forest.Respects φ (ea.comp ga) e)
    {L : Forest.slots D.obj n ⟶ Forest.slots D.obj n}
    {L' : Forest.slots D.obj r ⟶ Forest.slots D.obj r}
    {L'' : Forest.slots D.obj t ⟶ Forest.slots D.obj t}
    {s₁ : BicatSquare L L' F F} {s₂ : BicatSquare L' L'' G G} {s : BicatSquare L L'' H H}
    (ih : IsNatural (BicatSquare.comp s₁ s₂) s φ.hom φ.hom) :
    IsNatural
      (BicatSquare.comp (BicatSquare.paste (pairPass D ea ea) s₁)
        (BicatSquare.paste (pairPass D ga ga) s₂))
      (BicatSquare.paste (Forest.pairSquare (D.unit ≫ D.comul) e e) s) φ.hom φ.hom := by
  have h := pairPass_congr D hr hr
  rw [pairPass_comp, pairPass_eq (fa := e) (fb := e)] at h
  have k := h.paste ih
  rw [BicatSquare.comp_paste] at k
  exact k

/-- A further pair passes along a composite behind a slot. -/
theorem isNatural_pair_split {n r t : ℕ} {F : Forest.slots D.obj n ⟶ Forest.slots D.obj r}
    {G : Forest.slots D.obj r ⟶ Forest.slots D.obj t}
    {H : Forest.slots D.obj n ⟶ Forest.slots D.obj t} {φ : H ≅ F ≫ G} (x : Fin n) (y : Fin r)
    (z : Fin t) {ea : Forest.Carries (Forest.act D.mul n x) (Forest.act D.mul r y) F}
    {ga : Forest.Carries (Forest.act D.mul r y) (Forest.act D.mul t z) G}
    {e : Forest.Carries (Forest.act D.mul n x) (Forest.act D.mul t z) H}
    (hr : Forest.Respects φ e (ea.comp ga))
    {L : Forest.slots D.obj n ⟶ Forest.slots D.obj n}
    {L' : Forest.slots D.obj r ⟶ Forest.slots D.obj r}
    {L'' : Forest.slots D.obj t ⟶ Forest.slots D.obj t}
    {s₁ : BicatSquare L L' F F} {s₂ : BicatSquare L' L'' G G} {s : BicatSquare L L'' H H}
    (ih : IsNatural s (BicatSquare.comp s₁ s₂) φ.hom φ.hom) :
    IsNatural (BicatSquare.paste (Forest.pairSquare (D.unit ≫ D.comul) e e) s)
      (BicatSquare.comp (BicatSquare.paste (pairPass D ea ea) s₁)
        (BicatSquare.paste (pairPass D ga ga) s₂)) φ.hom φ.hom :=
  (isNatural_pair_cons (φ := φ.symm) x y z hr.symm ih.inv_cells).inv_cells

/-- A further pair passes nothing by nothing. -/
theorem isNatural_pair_id {n : ℕ} {F : Forest.slots D.obj n ⟶ Forest.slots D.obj n}
    {φ : F ≅ 𝟙 _} (x : Fin n)
    {e : Forest.Carries (Forest.act D.mul n x) (Forest.act D.mul n x) F}
    (hr : Forest.Respects φ e (Forest.Carries.id _))
    {L : Forest.slots D.obj n ⟶ Forest.slots D.obj n} {s : BicatSquare L L F F}
    (ih : IsNatural s (BicatSquare.idSides L) φ.hom φ.hom) :
    IsNatural (BicatSquare.paste (Forest.pairSquare (D.unit ≫ D.comul) e e) s)
      (BicatSquare.idSides (Forest.pairAct D.mul (D.unit ≫ D.comul) x x ≫ L)) φ.hom φ.hom := by
  have h := pairPass_congr D hr hr
  have hi : pairPass D (Forest.Carries.id (Forest.act D.mul n x))
      (Forest.Carries.id (Forest.act D.mul n x)) = BicatSquare.idSides _ := pairPass_id D x x
  rw [hi] at h
  rw [pairPass_eq] at h
  have k := h.paste ih
  rw [BicatSquare.paste_idSides] at k
  exact k

/-- A further pair passes as along a 1-cell with the same carrying. -/
theorem isNatural_pair_same {n r : ℕ} {F G : Forest.slots D.obj n ⟶ Forest.slots D.obj r}
    {φ : F ≅ G} (x : Fin n) (y : Fin r)
    {e : Forest.Carries (Forest.act D.mul n x) (Forest.act D.mul r y) F}
    {e' : Forest.Carries (Forest.act D.mul n x) (Forest.act D.mul r y) G}
    (hr : Forest.Respects φ e e') {L : Forest.slots D.obj n ⟶ Forest.slots D.obj n}
    {L' : Forest.slots D.obj r ⟶ Forest.slots D.obj r}
    {s : BicatSquare L L' F F} {s' : BicatSquare L L' G G}
    (ih : IsNatural s s' φ.hom φ.hom) :
    IsNatural (BicatSquare.paste (pairPass D e e) s)
      (BicatSquare.paste (Forest.pairSquare (D.unit ≫ D.comul) e' e') s') φ.hom φ.hom := by
  have h := pairPass_congr D hr hr
  rw [pairPass_eq (fa := e') (fb := e')] at h
  exact h.paste ih

variable (q : ℕ)

/-- The pairs of the second newest colour. -/
abbrev seconds (g : ℕ) : List (Fin (q + 2) × Fin (q + 2)) :=
  (loops q g).map fun x => (x.1.succ, x.2.succ)

variable (D) in
/-- The pairs of the second colour are pairs behind the newest slot. -/
def secondsBehind : (g : ℕ) →
    (pairsRun D (seconds q g) ≅ tensorHom (𝟙 D.obj) (pairsRun D (loops q g)))
  | 0 => (tensorId _ _).symm
  | g + 1 => whiskerRightIso (Forest.pairBehind D.mul D.assoc _ (0 : Fin (q + 1))) _ ≪≫
      whiskerLeftIso _ (secondsBehind g) ≪≫ compTensorLeft D.obj _ _

variable (D) in
/-- The transposition carries the pairs of the second colour to those of the newest. -/
def secondsSwap : (g : ℕ) →
    BicatSquare (pairsRun D (seconds q g)) (pairsRun D (loops (q + 1) g))
      (Forest.ColourMap.transpose D.mul q).hom (Forest.ColourMap.transpose D.mul q).hom
  | 0 => BicatSquare.id _
  | g + 1 => BicatSquare.paste
      (ColourMap.pairNat (Forest.ColourMap.transpose D.mul q) (Fin.succ 0) (Fin.succ 0))
      (secondsSwap g)

variable (D) in
/-- The transposition carries the pairs of the newest colour to those of the second. -/
def loopsSwap : (g : ℕ) →
    BicatSquare (pairsRun D (loops (q + 1) g)) (pairsRun D (seconds q g))
      (Forest.ColourMap.transpose D.mul q).hom (Forest.ColourMap.transpose D.mul q).hom
  | 0 => BicatSquare.id _
  | g + 1 => BicatSquare.paste (ColourMap.pairNat (Forest.ColourMap.transpose D.mul q) 0 0)
      (loopsSwap g)

variable (D) in
/-- The pairs of the second colour pass those of the newest. -/
def secondsPass (g : ℕ) : (b : ℕ) →
    BicatSquare (pairsRun D (loops (q + 1) g)) (pairsRun D (loops (q + 1) g))
      (pairsRun D (seconds q b)) (pairsRun D (seconds q b))
  | 0 => BicatSquare.idSides _
  | b + 1 => BicatSquare.comp (passLoops D (Fin.succ 0) g) (secondsPass g b)

variable {q}

/-- The pairs of the colour behind pass the cup of the newest as it passes them. -/
theorem isCompatible_secondsBehind_cup
    (ha : (Forest.ColourMap.add D.mul D.unit (q + 1)).IsNatural D.assoc D.leftUnit) : ∀ g : ℕ,
    IsCompatible
      (ColourMap.pairsNat (Forest.ColourMap.add D.mul D.unit (q + 1)) (loops q g))
      (Iso.symm (Forest.cupHeadNat D.unit (pairsRun D (loops q g))) :
        BicatSquare (pairsRun D (loops q g)) (tensorHom (𝟙 D.obj) (pairsRun D (loops q g)))
          (Forest.cupHead D.unit (Forest.slots D.obj (q + 1)))
          (Forest.cupHead D.unit (Forest.slots D.obj (q + 1))))
      (Iso.refl _) (secondsBehind D q g)
  | 0 => by
    erw [Forest.cupHeadNat_id]
    exact isCompatible_id_changeSides_right _ (tensorId _ _)
  | g + 1 => by
    let P := Forest.pairAct D.mul (D.unit ≫ D.comul) (0 : Fin (q + 1)) 0
    let L := pairsRun D (loops q g)
    have h₁ := Forest.isCompatible_pairBehind_cup (m := D.mul) (α := D.assoc) (D.unit ≫ D.comul)
      (0 : Fin (q + 1)) D.unit (ha.merge 0)
    erw [← pairPass_eq] at h₁
    have hN := (BicatSquare.isNatural_changeSides
      (BicatSquare.comp (Forest.cupHeadNat D.unit P) (Forest.cupHeadNat D.unit L))
      (Iso.refl _) (compTensorLeft D.obj P L)).isCompatible_symm
    rw [← Forest.cupHeadNat_comp, BicatSquare.comp_symm] at hN
    have h := (h₁.pasteRight _).trans
      (((isCompatible_secondsBehind_cup ha g).pasteLeft _).trans hN)
    have e : whiskerRightIso (Iso.refl P) L ≪≫ whiskerLeftIso P (Iso.refl L) ≪≫ Iso.refl _ =
        Iso.refl _ := by ext; simp
    rw [e] at h
    exact h

/-- The pairs of the colour behind pass the cap of the newest as it passes them. -/
theorem isCompatible_secondsBehind_cap : ∀ g : ℕ,
    IsCompatible (capPairs D (loops q g))
      (Iso.symm (Forest.capHeadNat D.counit (pairsRun D (loops q g))) :
        BicatSquare (tensorHom (𝟙 D.obj) (pairsRun D (loops q g))) (pairsRun D (loops q g))
          (Forest.capHead D.counit (Forest.slots D.obj (q + 1)))
          (Forest.capHead D.counit (Forest.slots D.obj (q + 1))))
      (secondsBehind D q g) (Iso.refl _)
  | 0 => by
    erw [Forest.capHeadNat_id]
    exact isCompatible_id_changeSides_left _ (tensorId _ _)
  | g + 1 => by
    let P := Forest.pairAct D.mul (D.unit ≫ D.comul) (0 : Fin (q + 1)) 0
    let L := pairsRun D (loops q g)
    have h₁ := Forest.isCompatible_pairBehind_cap (m := D.mul) (α := D.assoc) (D.unit ≫ D.comul)
      (0 : Fin (q + 1)) D.counit (Forest.isCompatible_capMerge D.counit D.mul D.assoc 0)
    erw [← pairPass_eq] at h₁
    have hc := (BicatSquare.isNatural_changeSides
      (BicatSquare.comp (Forest.capHeadNat D.counit P) (Forest.capHeadNat D.counit L))
      (compTensorLeft D.obj P L) (Iso.refl _)).isCompatible_symm
    rw [← Forest.capHeadNat_comp, BicatSquare.comp_symm] at hc
    have h := (h₁.pasteRight _).trans
      (((isCompatible_secondsBehind_cap g).pasteLeft _).trans hc)
    have e : whiskerRightIso (Iso.refl P) L ≪≫ whiskerLeftIso P (Iso.refl L) ≪≫ Iso.refl _ =
        Iso.refl _ := by ext; simp
    rw [e] at h
    exact h

/-- The transposition carries the pairs of the second colour as a cup behind the newest slot. -/
theorem isNatural_secondsSwap : ∀ g : ℕ,
    IsNatural
      (BicatSquare.comp
        (ColourMap.pairsNat (Forest.ColourMap.add D.mul D.unit (q + 1)) (loops q g))
        (secondsSwap D q g))
      (loopsSlide D (q := q) (r := q + 1) (Forest.cupHead D.unit (Forest.slots D.obj q)) g)
      (Forest.cupSwap D.unit (Forest.slots D.obj q)).hom
      (Forest.cupSwap D.unit (Forest.slots D.obj q)).hom
  | 0 => isNatural_id_comp_id _
  | g + 1 => isNatural_pair_cons (0 : Fin (q + 1)) (Fin.succ 0 : Fin (q + 2)) (0 : Fin (q + 2))
      (Forest.respects_cupSwap_newest D.unit D.mul) (isNatural_secondsSwap g)

/-- The transposition carries the pairs of the newest colour as a cap behind the newest slot. -/
theorem isNatural_loopsSwap : ∀ g : ℕ,
    IsNatural
      (loopsSlide D (q := q + 1) (r := q) (Forest.capHead D.counit (Forest.slots D.obj q)) g)
      (BicatSquare.comp (loopsSwap D q g) (capPairs D (loops q g)))
      ((ρ_ _).symm ≪≫ (Forest.capSlide D.counit (Forest.slots D.obj q)).symm).hom
      ((ρ_ _).symm ≪≫ (Forest.capSlide D.counit (Forest.slots D.obj q)).symm).hom
  | 0 => (isNatural_id_comp_id
      ((ρ_ _).symm ≪≫ (Forest.capSlide D.counit (Forest.slots D.obj q)).symm).inv).inv_cells
        (p := ((ρ_ _).symm ≪≫ (Forest.capSlide D.counit (Forest.slots D.obj q)).symm).symm)
        (q := ((ρ_ _).symm ≪≫ (Forest.capSlide D.counit (Forest.slots D.obj q)).symm).symm)
  | g + 1 => isNatural_pair_split (0 : Fin (q + 2)) (Fin.succ 0 : Fin (q + 2)) (0 : Fin (q + 1))
      (Forest.respects_capSlide_newest D.counit D.mul) (isNatural_loopsSwap g)

/-- Pairs behind a composite pass as behind one after the other. -/
theorem loopsSlide_comp {r s : ℕ} (F : Forest.slots D.obj q ⟶ Forest.slots D.obj r)
    (G : Forest.slots D.obj r ⟶ Forest.slots D.obj s) : ∀ g : ℕ,
    IsNatural (BicatSquare.comp (loopsSlide D F g) (loopsSlide D G g)) (loopsSlide D (F ≫ G) g)
      (compTensorLeft D.obj F G).hom (compTensorLeft D.obj F G).hom
  | 0 => isNatural_id_comp_id _
  | g + 1 => by
    have h := isNatural_pair_cons (0 : Fin (q + 1)) (0 : Fin (r + 1)) (0 : Fin (s + 1))
      (Forest.respects_pantsHeadNat_comp D.mul F G) (loopsSlide_comp F G g)
    erw [pairPass_eq, pairPass_eq] at h
    exact h

/-- Pairs behind an identity pass by nothing. -/
theorem loopsSlide_id : ∀ g : ℕ,
    IsNatural (loopsSlide D (𝟙 (Forest.slots D.obj q)) g) (BicatSquare.idSides _)
      (tensorId D.obj (Forest.slots D.obj q)).hom (tensorId D.obj (Forest.slots D.obj q)).hom
  | 0 => isNatural_id_idSides (tensorId D.obj (Forest.slots D.obj q))
  | g + 1 => isNatural_pair_id (0 : Fin (q + 1)) (Forest.respects_tensorId_pants D.mul)
      (loopsSlide_id g)

/-- The pairs of the second colour pass those of the newest as these pass what is behind. -/
theorem isNatural_secondsPass
    (ht : (Forest.ColourMap.transpose D.mul (q + 1)).IsNatural D.assoc D.leftUnit)
    (hj : (Forest.ColourMap.join D.assoc D.braid q).IsNatural D.assoc D.leftUnit) (g : ℕ) :
    ∀ b : ℕ, IsNatural (secondsPass D q g b) (loopsSlide D (pairsRun D (loops q b)) g)
      (secondsBehind D q b).hom (secondsBehind D q b).hom
  | 0 => by
    have h := (loopsSlide_id (D := D) (q := q + 1) g).inv_cells
    exact h
  | b + 1 => by
    let P := Forest.pairAct D.mul (D.unit ≫ D.comul) (0 : Fin (q + 1)) 0
    let L := pairsRun D (loops q b)
    have hw := Forest.respects_pairBehind_newest D.braid (D.unit ≫ D.comul) ht hj
    have h₁ : ∀ n : ℕ, IsNatural (passLoops D (Fin.succ (0 : Fin (q + 1))) n) (loopsSlide D P n)
        (Forest.pairBehind D.mul D.assoc (D.unit ≫ D.comul) (0 : Fin (q + 1))).hom
        (Forest.pairBehind D.mul D.assoc (D.unit ≫ D.comul) (0 : Fin (q + 1))).hom := by
      intro n
      induction n with
      | zero =>
        exact isNatural_id
          (Forest.pairBehind D.mul D.assoc (D.unit ≫ D.comul) (0 : Fin (q + 1))).hom
      | succ n ih => exact isNatural_pair_same (0 : Fin (q + 2)) (0 : Fin (q + 2)) hw ih
    have k := ((h₁ g).comp (isNatural_secondsPass ht hj g b)).trans (loopsSlide_comp P L g)
    simp only [Category.assoc] at k
    exact k

end BordismPresentation.Push
