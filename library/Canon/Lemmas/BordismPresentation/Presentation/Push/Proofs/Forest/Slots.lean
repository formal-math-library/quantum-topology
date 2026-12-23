/-
The slots of colours, the action of each colour and the exchange and merge of colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Heads

/-!
# Slots of colours

The slots of `q` colours are the product of `q` copies of `a`, nested to the right.  The newest
colour is the first slot and acts by the pants at the head; an older one acts by its shifted
action.  Every colour is associative and unital by the cells of the algebra; two different colours
pass each other by exchanges and slides alone, a colour passes itself by the braiding of the
algebra.

## Main definitions

* `Push.Forest.slots`, `Push.Forest.act`, `Push.Forest.addAll`, `Push.Forest.dropAll`.
* `Push.Forest.passOlder`, `Push.Forest.passDistinct`, `Push.Forest.merge`, `Push.Forest.absorb`,
  `Push.Forest.pass`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}

variable (a) in
/-- The product of `q` slots. -/
@[reducible]
def slots : ℕ → M
  | 0 => unit
  | q + 1 => tensorObj a (slots q)

variable (m : tensorObj a a ⟶ a) (i : unit ⟶ a) (e : a ⟶ unit)

/-- The action of a colour, counted from the newest. -/
def act : (q : ℕ) → Fin q → (tensorObj a (slots a q) ⟶ slots a q)
  | 0, c => c.elim0
  | q + 1, c => Fin.cases (pantsHead m (slots a q)) (fun c => shift (act q c)) c

/-- All slots added by cups. -/
@[reducible]
def addAll : (q : ℕ) → (unit ⟶ slots a q)
  | 0 => 𝟙 _
  | q + 1 => addAll q ≫ cupHead i (slots a q)

/-- All slots removed by caps. -/
@[reducible]
def dropAll : (q : ℕ) → (slots a q ⟶ unit)
  | 0 => 𝟙 _
  | q + 1 => capHead e (slots a q) ≫ dropAll q

/-- A colour passes a newer one. -/
def passOlder : (q : ℕ) → (c d : Fin q) → d < c →
    Carries (shift (act m q c)) (act m q c) (act m q d)
  | 0, c, _ => c.elim0
  | q + 1, c, d =>
    Fin.cases
      (motive := fun c => ∀ d, d < c →
        Carries (shift (act m (q + 1) c)) (act m (q + 1) c) (act m (q + 1) d))
      (fun d h => absurd h (Fin.not_lt_zero d))
      (fun c d => Fin.cases
        (motive := fun d => d < c.succ →
          Carries (shift (act m (q + 1) c.succ)) (act m (q + 1) c.succ) (act m (q + 1) d))
        (fun _ => pantsCarries m (act m q c))
        (fun d h => (swapCarries (act m q c)).comp
          (passOlder q c d (Fin.succ_lt_succ_iff.1 h)).shift) d) c d

/-- An older colour passes the newest by the slide of the pants. -/
theorem passOlder_succ_zero (q : ℕ) (c : Fin q) (h : 0 < c.succ) :
    passOlder m (q + 1) c.succ 0 h = pantsCarries m (act m q c) :=
  rfl

/-- Two older colours pass behind the newest slot. -/
theorem passOlder_succ_succ (q : ℕ) (c d : Fin q) (h : d.succ < c.succ) :
    passOlder m (q + 1) c.succ d.succ h =
      (swapCarries (act m q c)).comp (passOlder m q c d (Fin.succ_lt_succ_iff.1 h)).shift :=
  rfl

/-- Two different colours pass each other, the newer one by the flip. -/
def passDistinct (q : ℕ) (c d : Fin q) (h : c ≠ d) :
    Carries (shift (act m q c)) (act m q c) (act m q d) :=
  if hd : d < c then passOlder m q c d hd
  else (passOlder m q d c (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hd) fun e => h (Fin.ext e))).flip

variable (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)

/-- A colour acting twice is the pants, then the colour acting once. -/
def merge : (q : ℕ) → (c : Fin q) → Carries (pantsHead m (slots a q)) (act m q c) (act m q c)
  | 0, c => c.elim0
  | q + 1, c => Fin.cases
      (motive := fun c => Carries (pantsHead m (slots a (q + 1))) (act m (q + 1) c)
        (act m (q + 1) c))
      (pantsAssoc α (slots a q))
      (fun c => (pantsSwap m (slots a q)).comp (merge q c).shift) c

variable {i} (l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom)

/-- A letter inserted by the cup disappears into its colour. -/
def absorb : (q : ℕ) → (c : Fin q) → (cupHead i (slots a q) ≫ act m q c ≅ 𝟙 (slots a q))
  | 0, c => c.elim0
  | q + 1, c => Fin.cases
      (motive := fun c => cupHead i (slots a (q + 1)) ≫ act m (q + 1) c ≅ 𝟙 _)
      (pantsLeftUnit l (slots a q))
      (fun c => (α_ _ _ _).symm ≪≫ whiskerRightIso (cupSwap i (slots a q)) _ ≪≫
        compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (absorb q c) ≪≫ tensorId _ _) c

variable (β : m ≅ braiding a a ≫ m)

/-- The pants at the head absorb an exchange of their two factors. -/
def pantsBraid (c : M) : pantsHead m c ≅ swapHead a a c ≫ pantsHead m c :=
  whiskerLeftIso _ (tensorIso β (Iso.refl _) ≪≫ (compTensorRight (braiding a a) m c).symm ≪≫
      whiskerLeftIso _ ((λ_ _).symm ≪≫ whiskerRightIso (associator a a c).unit _)) ≪⊗≫
    Iso.refl _

/-- A colour passes itself by the braiding. -/
def passSelf (q : ℕ) (c : Fin q) : Carries (shift (act m q c)) (act m q c) (act m q c) :=
  merge m α q c ≪≫ whiskerRightIso (pantsBraid m β (slots a q)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (merge m α q c).symm ≪≫ (α_ _ _ _).symm

/-- Any two colours pass each other. -/
def pass (q : ℕ) (c d : Fin q) : Carries (shift (act m q c)) (act m q c) (act m q d) :=
  if h : c = d then h ▸ passSelf m α β q c else passDistinct m q c d h

end BordismPresentation.Push.Forest
