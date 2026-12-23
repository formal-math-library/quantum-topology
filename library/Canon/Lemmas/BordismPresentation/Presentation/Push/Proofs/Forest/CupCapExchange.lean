/-
A cap and a cup exchanged with the slots they act on.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.NamedCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadsNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.LetterCells

/-!
# A cap and a cup in either order

A cap followed by a cup is the cup followed by the cap on the other factor, in two ways: by the
square of the cap at the cup, and by the square of the cup at the cap and the exchange of the two
factors.  These agree: between units they are structural cells, and both are natural in the cap
and in the cup.

## Main results

* `Push.Forest.exchangeCupCap_eq`: the two ways agree.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b a' b' c : M}

/-- A factor `b` slides past the cup of `a`. -/
def cupPassing (i : unit ⟶ a) (b c : M) :
    BicatSquare (tensorHom (𝟙 b) (cupHead i c)) (cupHead i (tensorObj b c))
      (𝟙 (tensorObj b c)) (swapHead b a c) :=
  BicatSquare.changeEnds (compTensorLeft b _ _) (Iso.refl _)
    (BicatSquare.paste
      (λ_ _ ≪≫ (leftUnitorInvSwapHead b c).symm :
        BicatSquare (tensorHom (𝟙 b) (leftUnitor c).inv) (leftUnitor (tensorObj b c)).inv
          (𝟙 (tensorObj b c)) (swapHead b unit c))
      (swapElbowSquare i b c))

/-- A factor `a` slides past the cap of `b`. -/
def capPassing (e : b ⟶ unit) (a c : M) :
    BicatSquare (tensorHom (𝟙 a) (capHead e c)) (capHead e (tensorObj a c))
      (swapHead a b c) (𝟙 (tensorObj a c)) :=
  BicatSquare.changeEnds (compTensorLeft a _ _) (Iso.refl _)
    (BicatSquare.paste (swapElbowSquare e a c) (swapUnitSquare a c))

/-- A cap followed by a cup, exchanged by the square of the cup and the exchange of factors. -/
def exchangeCupCap (i : unit ⟶ a) (e : b ⟶ unit) (c : M) :
    capHead e c ≫ cupHead i c ≅ tensorHom (𝟙 b) (cupHead i c) ≫ capHead e (tensorObj a c) :=
  cupHeadNat i (capHead e c) ≪≫
    whiskerLeftIso _ ((ρ_ _).symm ≪≫ (capPassing e a c).symm) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (whiskerRightIso ((λ_ _).symm ≪≫ cupPassing i b c) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (swapHeadInvolution b a _) ≪≫ ρ_ _) _

section Natural

variable {c' d d' X Y : M} {i : unit ⟶ a} {i' : unit ⟶ a'} {e : b ⟶ unit} {e' : b' ⟶ unit}
  {g : a ⟶ a'} {f : b ⟶ b'} (sI : BicatSquare i i' (𝟙 (unit : M)) g)
  (sE : BicatSquare e e' f (𝟙 (unit : M)))

/-- The square of a cup at the head along a square of cups. -/
abbrev cupNat (F : X ⟶ Y) :
    BicatSquare (cupHead i X) (cupHead i' Y) F (tensorHom g F) :=
  BicatSquare.paste (leftUnitorNat F).mate (BicatSquare.tensor sI (BicatSquare.id F))

/-- The square of a cap at the head along a square of caps. -/
abbrev capNat (F : X ⟶ Y) :
    BicatSquare (capHead e X) (capHead e' Y) (tensorHom f F) F :=
  BicatSquare.paste (BicatSquare.tensor sE (BicatSquare.id F)) (leftUnitorNat F)

/-- The square of the cup along a square of cups commutes with squares behind it. -/
theorem isCompatible_cupNat {u : c ⟶ d} {v : c' ⟶ d'} {h : c ⟶ c'} {k : d ⟶ d'}
    (s : BicatSquare u v h k) :
    IsCompatible (BicatSquare.paste s (cupNat sI k))
      (BicatSquare.paste (cupNat sI h) (BicatSquare.tensor (BicatSquare.id g) s))
      (cupHeadNat i u) (cupHeadNat i' v) := by
  have hi : IsCompatible
      (BicatSquare.paste (BicatSquare.id (𝟙 (unit : M))) sI)
      (BicatSquare.paste sI (BicatSquare.id g))
      (BicatSquare.idSides i) (BicatSquare.idSides i') := by
    simp only [IsCompatible]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
  have hu : IsCompatible (BicatSquare.paste s (BicatSquare.id k))
      (BicatSquare.paste (BicatSquare.id h) s) (BicatSquare.id u) (BicatSquare.id v) := by
    simp only [IsCompatible]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
  have hT := (isCompatible_tensor_paste _ _ _ _).symm.trans
    ((hi.tensor hu).trans (isCompatible_tensor_paste _ _ _ _))
  have hL := isCompatible_leftUnitorNat_mate_squares s
  exact (isCompatible_paste_assoc _ _ _).symm.trans ((hL.pasteRight _).trans
    ((isCompatible_paste_assoc _ _ _).trans ((hT.pasteLeft _).trans
      (isCompatible_paste_assoc _ _ _).symm)))

/-- The square of the cap along a square of caps commutes with squares behind it. -/
theorem isCompatible_capNat {u : c ⟶ d} {v : c' ⟶ d'} {h : c ⟶ c'} {k : d ⟶ d'}
    (s : BicatSquare u v h k) :
    IsCompatible (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) s) (capNat sE k))
      (BicatSquare.paste (capNat sE h) s) (capHeadNat e u) (capHeadNat e' v) := by
  have hi : IsCompatible
      (BicatSquare.paste (BicatSquare.id f) sE)
      (BicatSquare.paste sE (BicatSquare.id (𝟙 (unit : M))))
      (BicatSquare.idSides e) (BicatSquare.idSides e') := by
    simp only [IsCompatible]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
  have hu : IsCompatible (BicatSquare.paste s (BicatSquare.id k))
      (BicatSquare.paste (BicatSquare.id h) s) (BicatSquare.id u) (BicatSquare.id v) := by
    simp only [IsCompatible]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
  have hT := (isCompatible_tensor_paste _ _ _ _).symm.trans
    ((hi.tensor hu).trans (isCompatible_tensor_paste _ _ _ _))
  have hL := isCompatible_leftUnitorNat_squares s
  exact (isCompatible_paste_assoc _ _ _).symm.trans ((hT.pasteRight _).trans
    ((isCompatible_paste_assoc _ _ _).trans ((hL.pasteLeft _).trans
      (isCompatible_paste_assoc _ _ _).symm)))

/-- The passage of a factor past a cup is natural in the cup. -/
theorem cupPassing_natural (f : b ⟶ b') (F : X ⟶ Y) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.id (tensorHom f F)) (cupNat sI (tensorHom f F)))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (cupNat sI F))
        (swapHeadNat f g F))
      (cupPassing i b X) (cupPassing i' b' Y) := by
  have hU : IsCompatible
      (BicatSquare.paste (BicatSquare.id (tensorHom f F)) (leftUnitorNat (tensorHom f F)).mate)
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (leftUnitorNat F).mate)
        (swapHeadNat f (𝟙 (unit : M)) F))
      (λ_ _ ≪≫ (leftUnitorInvSwapHead b X).symm) (λ_ _ ≪≫ (leftUnitorInvSwapHead b' Y).symm) :=
    (isCompatible_id_paste _).trans (leftUnitorInvSwapHead_natural f F).symm
  have hE : IsCompatible
      (BicatSquare.paste (swapHeadNat f (𝟙 (unit : M)) F)
        (BicatSquare.tensor sI (BicatSquare.id (tensorHom f F))))
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id f) (BicatSquare.tensor sI (BicatSquare.id F)))
        (swapHeadNat f g F))
      (swapElbowSquare i b X) (swapElbowSquare i' b' Y) := by
    dsimp only [swapElbowSquare]
    refine IsCompatible.trans
      (((isCompatible_refl sI).tensor (isCompatible_tensor_id f F).symm).pasteLeft _) ?_
    exact (isCompatible_swapHeadNat_squares (BicatSquare.id f) sI (BicatSquare.id F)).symm
  exact ((isCompatible_refl _).symm.pasteLeft _).trans ((hU.pasteFaces hE).trans
    ((isCompatible_compTensorLeft f _ _).pasteRight _))

/-- The passage of a factor past a cap is natural in the cap. -/
theorem capPassing_natural (g : a ⟶ a') (F : X ⟶ Y) :
    IsCompatible
      (BicatSquare.paste (swapHeadNat g f F) (capNat sE (tensorHom g F)))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id g) (capNat sE F))
        (BicatSquare.id (tensorHom g F)))
      (capPassing e a X) (capPassing e' a' Y) := by
  have hE : IsCompatible
      (BicatSquare.paste (swapHeadNat g f F)
        (BicatSquare.tensor sE (BicatSquare.id (tensorHom g F))))
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id g) (BicatSquare.tensor sE (BicatSquare.id F)))
        (swapHeadNat g (𝟙 unit) F))
      (swapElbowSquare e a X) (swapElbowSquare e' a' Y) := by
    dsimp only [swapElbowSquare]
    refine IsCompatible.trans
      (((isCompatible_refl sE).tensor (isCompatible_tensor_id g F).symm).pasteLeft _) ?_
    exact (isCompatible_swapHeadNat_squares (BicatSquare.id g) sE (BicatSquare.id F)).symm
  have hU : IsCompatible
      (BicatSquare.paste (swapHeadNat g (𝟙 unit) F) (leftUnitorNat (tensorHom g F)))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id g) (leftUnitorNat F))
        (BicatSquare.id (tensorHom g F)))
      (swapUnitSquare a X) (swapUnitSquare a' Y) :=
    (swapHeadLeftUnitor_natural g F).trans (isCompatible_paste_id _).symm
  exact ((isCompatible_refl _).symm.pasteLeft _).trans ((hE.pasteFaces hU).trans
    ((isCompatible_compTensorLeft g _ _).pasteRight _))

/-- The exchange of a cap and a cup is natural in both. -/
theorem exchangeCupCap_natural (F : X ⟶ Y) :
    IsCompatible (BicatSquare.paste (capNat sE F) (cupNat sI F))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id f) (cupNat sI F))
        (capNat sE (tensorHom g F)))
      (exchangeCupCap i e X) (exchangeCupCap i' e' Y) := by
  dsimp only [exchangeCupCap]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact cupPassing_natural sI f F
      | exact (capPassing_natural sE g F).symm
      | exact isCompatible_cupNat sI (capNat sE F)
      | exact swapHeadInvolution_natural _ _ _
      | exact isCompatible_paste_id _
      | exact (isCompatible_paste_id _).symm
      | exact isCompatible_id_paste _
      | exact (isCompatible_id_paste _).symm
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

end Natural

/-- Between units the two exchanges agree, as structural cells do. -/
theorem exchangeCupCap_unit (c : M) :
    exchangeCupCap (𝟙 (unit : M)) (𝟙 (unit : M)) c =
      (capHeadNat (𝟙 (unit : M)) (cupHead (𝟙 (unit : M)) c)).symm := by
  let c' := CobordismLow.Named.letter (fun _ : Unit => c) ()
  exact Iso.ext (Eq.mp (by rfl) (CobordismLow.Named.val_hom_eq
    (exchangeCupCap (𝟙 unit) (𝟙 unit) c')
    (capHeadNat (𝟙 unit) (cupHead (𝟙 unit) c')).symm))

section Determined

variable {B : Type*} [Bicategory B] {x x' y y' : B} {u u' : x ⟶ y} {v v' : x' ⟶ y'}

/-- Compatible squares over an identity at the bottom determine the first comparison. -/
theorem isCompatible_eq_fst {f : x ⟶ x'} {u u' : x ⟶ y} {v v' : x' ⟶ y} {g : y ⟶ y}
    (ε : g ≅ 𝟙 y) {s : BicatSquare u v f g} {t : BicatSquare u' v' f g} {p p₁ : u ≅ u'}
    {q : v ≅ v'} (h : IsCompatible s t p q) (h₁ : IsCompatible s t p₁ q) : p = p₁ := by
  ext
  simp only [IsCompatible] at h h₁
  have e : p.hom ▷ g = p₁.hom ▷ g := by rw [← cancel_epi s.hom, ← h, ← h₁]
  have e' : p.hom ▷ 𝟙 y = p₁.hom ▷ 𝟙 y := by
    rw [← cancel_epi (u ◁ ε.hom), whisker_exchange, whisker_exchange, e]
  simpa using e'

/-- Compatible squares over an identity at the top determine the second comparison. -/
theorem isCompatible_eq_snd {f : x ⟶ x} {u u' : x ⟶ y} {v v' : x ⟶ y'} {g : y ⟶ y'}
    (ε : f ≅ 𝟙 x) {s : BicatSquare u v f g} {t : BicatSquare u' v' f g} {p : u ≅ u'}
    {q q₁ : v ≅ v'} (h : IsCompatible s t p q) (h₁ : IsCompatible s t p q₁) : q = q₁ := by
  ext
  simp only [IsCompatible] at h h₁
  have e : f ◁ q.hom = f ◁ q₁.hom := by rw [← cancel_mono t.hom, h, h₁]
  have e' : 𝟙 x ◁ q.hom = 𝟙 x ◁ q₁.hom := by
    rw [← cancel_epi (ε.hom ▷ v), ← whisker_exchange, ← whisker_exchange, e]
  simpa using e'

end Determined

/-- A cap followed by a cup exchanged by the square of the cup and the exchange of factors is
exchanged by the square of the cap. -/
theorem exchangeCupCap_eq (i : unit ⟶ a) (e : b ⟶ unit) (c : M) :
    exchangeCupCap i e c = (capHeadNat e (cupHead i c)).symm := by
  have h₁ : exchangeCupCap (𝟙 (unit : M)) e c =
      (capHeadNat e (cupHead (𝟙 (unit : M)) c)).symm := by
    let sE : BicatSquare e (𝟙 (unit : M)) e (𝟙 (unit : M)) := Iso.refl _
    let sI := BicatSquare.idSides (𝟙 (unit : M))
    have h := exchangeCupCap_natural (a := (unit : M)) (a' := (unit : M)) sI sE (𝟙 c)
    rw [exchangeCupCap_unit] at h
    exact isCompatible_eq_fst (tensorId _ c) h (isCompatible_capNat sE (cupNat sI (𝟙 c))).symm
  let sI : BicatSquare (𝟙 (unit : M)) i (𝟙 (unit : M)) i := Iso.refl _
  let sE := BicatSquare.idSides e
  have h := exchangeCupCap_natural sI sE (𝟙 c)
  rw [h₁] at h
  exact isCompatible_eq_snd (tensorId b c) h (isCompatible_capNat sE (cupNat sI (𝟙 c))).symm

end BordismPresentation.Push.Forest
