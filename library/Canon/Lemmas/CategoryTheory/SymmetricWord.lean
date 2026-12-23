/-
The coherence of a symmetric monoidal category on tensor products of words.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Tensor products of words in a symmetric monoidal category

For a family `X : ν → C` of objects of a symmetric monoidal category, `SymmetricWord.obj X l` is
the tensor product `X a₁ ⊗ (X a₂ ⊗ ⋯ ⊗ 𝟙)` of a word `l`.  A word and a rearrangement of it have
canonically isomorphic products: the `k`-th occurrence of every letter goes to its `k`-th
occurrence.  These isomorphisms are `SymmetricWord.perm`; they compose
(`SymmetricWord.perm_trans`), respect concatenation (`SymmetricWord.perm_append`), and the
exchange of two blocks without a common letter is the braiding (`SymmetricWord.perm_swap`).

## Main definitions

* `SymmetricWord.obj X l`: the product of a word.
* `SymmetricWord.perm X h`: the isomorphism of a rearrangement.
* `SymmetricWord.append X l m`: `obj (l ++ m) ≅ obj l ⊗ obj m`.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace SymmetricWord

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ν : Type w} (X : ν → C)

/-- The tensor product of the objects of a word, bracketed to the right and closed by the unit. -/
@[implicit_reducible]
def obj : List ν → C
  | [] => 𝟙_ C
  | a :: l => X a ⊗ obj l

/-- The identification of the products of two equal words. -/
def cast {l m : List ν} (h : l = m) : obj X l ≅ obj X m := eqToIso (by rw [h])

/-- An identification of a word with itself is the identity. -/
@[simp]
theorem cast_refl (l : List ν) (h : l = l) : cast X h = Iso.refl _ := rfl

/-- Identifications compose. -/
@[reassoc (attr := simp)]
theorem cast_trans {l m n : List ν} (h : l = m) (h' : m = n) :
    (cast X h).hom ≫ (cast X h').hom = (cast X (h.trans h')).hom := by
  subst h; subst h'; simp

/-- The inverse of an identification is the identification of the reversed equality. -/
@[simp]
theorem cast_inv {l m : List ν} (h : l = m) : (cast X h).inv = (cast X h.symm).hom := by
  subst h; simp

/-- An identification of tails, with a letter in front. -/
theorem whiskerLeft_cast {l m : List ν} (a : ν) (h : l = m) :
    X a ◁ (cast X h).hom = (cast X (congrArg (a :: ·) h)).hom := by
  subst h
  simp [obj]

variable [SymmetricCategory C]

/-- The exchange of the first two of three factors, `A ⊗ (B ⊗ R) ≅ B ⊗ (A ⊗ R)`. -/
def leftComm (A B R : C) : A ⊗ B ⊗ R ≅ B ⊗ A ⊗ R :=
  (α_ A B R).symm ≪≫ whiskerRightIso (β_ A B) R ≪≫ α_ B A R

/-- The exchange of the first two factors is natural in the third. -/
@[reassoc]
theorem leftComm_naturality_right (A B : C) {R S : C} (f : R ⟶ S) :
    A ◁ B ◁ f ≫ (leftComm A B S).hom = (leftComm A B R).hom ≫ B ◁ A ◁ f := by
  simp only [leftComm, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]

/-- The exchange of the first two factors is an involution. -/
@[reassoc (attr := simp)]
theorem leftComm_leftComm (A B R : C) :
    (leftComm A B R).hom ≫ (leftComm B A R).hom = 𝟙 _ := by
  simp [leftComm, ← comp_whiskerRight_assoc]

/-- The braid relation of the exchanges of neighbouring factors. -/
@[reassoc]
theorem leftComm_braid (A B D R : C) :
    A ◁ (leftComm B D R).hom ≫ (leftComm A D (B ⊗ R)).hom ≫ D ◁ (leftComm A B R).hom =
      (leftComm A B (D ⊗ R)).hom ≫ B ◁ (leftComm A D R).hom ≫ (leftComm B D (A ⊗ R)).hom := by
  calc _ = 𝟙 _ ⊗≫ (A ◁ (β_ B D).hom ⊗≫ (β_ A D).hom ▷ B ⊗≫ D ◁ (β_ A B).hom) ▷ R ⊗≫ 𝟙 _ := by
          simp only [leftComm, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
          monoidal
    _ = 𝟙 _ ⊗≫ ((β_ A B).hom ▷ D ⊗≫ B ◁ (β_ A D).hom ⊗≫ (β_ B D).hom ▷ A) ▷ R ⊗≫ 𝟙 _ := by
          rw [BraidedCategory.yang_baxter' A B D]
          monoidal
    _ = _ := by
          simp only [leftComm, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
          monoidal

variable [DecidableEq ν]

/-- The first occurrence of a letter, moved to the front. -/
def takeOut (a : ν) : ∀ l : List ν, a ∈ l → (obj X l ≅ X a ⊗ obj X (l.erase a))
  | [], h => absurd h List.not_mem_nil
  | b :: l, h =>
    if hb : b = a then eqToIso (show X b ⊗ obj X l = X a ⊗ obj X ((b :: l).erase a) by subst hb; simp)
    else whiskerLeftIso (X b) (takeOut a l (List.mem_of_ne_of_mem (Ne.symm hb) h)) ≪≫
      leftComm (X b) (X a) (obj X (l.erase a)) ≪≫
      whiskerLeftIso (X a) (cast X (l := b :: l.erase a) (by simp [hb]))

/-- The first occurrence of a letter, when it is the first one. -/
theorem takeOut_cons_self (a : ν) (l : List ν) (h : a ∈ a :: l) :
    (takeOut X a (a :: l) h).hom =
      X a ◁ (cast X (l := l) (m := (a :: l).erase a) (by simp)).hom := by
  simp [takeOut, cast]

/-- The first occurrence of a letter, when it is a later one. -/
theorem takeOut_cons_ne {a b : ν} (hb : b ≠ a) (l : List ν) (h : a ∈ b :: l) :
    (takeOut X a (b :: l) h).hom =
      X b ◁ (takeOut X a l (List.mem_of_ne_of_mem (Ne.symm hb) h)).hom ≫
        (leftComm (X b) (X a) (obj X (l.erase a))).hom ≫
        X a ◁ (cast X (l := b :: l.erase a) (by simp [hb])).hom := by
  simp only [takeOut, hb, ↓reduceDIte]
  rfl

/-- The isomorphism of a rearrangement: the `k`-th occurrence of every letter goes to its `k`-th
occurrence. -/
def perm : ∀ {m l : List ν}, l.Perm m → (obj X l ≅ obj X m)
  | [], _, h => cast X h.eq_nil
  | a :: _, l, h => takeOut X a l (h.mem_iff.2 List.mem_cons_self) ≪≫
      whiskerLeftIso (X a) (perm (by simpa using h.erase a))

/-- The isomorphism of a rearrangement of the empty word. -/
theorem perm_nil {l : List ν} (h : l.Perm []) : (perm X h).hom = (cast X h.eq_nil).hom := rfl

/-- The isomorphism of a rearrangement, letter by letter. -/
theorem perm_cons {a : ν} {m l : List ν} (h : l.Perm (a :: m)) :
    (perm X h).hom = (takeOut X a l (h.mem_iff.2 List.mem_cons_self)).hom ≫
      X a ◁ (perm X (by simpa using h.erase a : (l.erase a).Perm m)).hom := by
  rfl

/-- The first occurrence of a letter is unchanged by an identification of words. -/
@[reassoc]
theorem cast_takeOut {a : ν} {l m : List ν} (e : l = m) (h : a ∈ m) :
    (cast X e).hom ≫ (takeOut X a m h).hom =
      (takeOut X a l (e ▸ h)).hom ≫ X a ◁ (cast X (congrArg (List.erase · a) e)).hom := by
  subst e
  simp

/-- An identification of words before a rearrangement. -/
@[reassoc (attr := simp)]
theorem cast_perm {l l' m : List ν} (e : l = l') (h : l'.Perm m) :
    (cast X e).hom ≫ (perm X h).hom = (perm X (e ▸ h)).hom := by
  subst e
  simp

/-- An identification of words after a rearrangement. -/
@[reassoc (attr := simp)]
theorem perm_cast {l m m' : List ν} (h : l.Perm m) (e : m = m') :
    (perm X h).hom ≫ (cast X e).hom = (perm X (e ▸ h)).hom := by
  subst e
  simp

/-- The rearrangement that changes nothing is the identity. -/
@[simp]
theorem perm_refl : ∀ {l : List ν} (h : l.Perm l), (perm X h).hom = 𝟙 (obj X l)
  | [], h => by simp [perm_nil]
  | a :: m, h => by
    rw [perm_cons, takeOut_cons_self, ← whiskerLeft_comp, cast_perm, perm_refl (l := m),
      whiskerLeft_id]
    rfl

/-- A rearrangement that is an equality is the identification. -/
theorem perm_eq_cast {l m : List ν} (h : l.Perm m) (e : l = m) :
    (perm X h).hom = (cast X e).hom := by
  subst e
  simp

/-- The first occurrence of a letter in an equal word. -/
theorem takeOut_congr {a : ν} {l m : List ν} (e : l = m) (h : a ∈ l) :
    (takeOut X a l h).hom = (cast X e).hom ≫ (takeOut X a m (e ▸ h)).hom ≫
      X a ◁ (cast X (congrArg (List.erase · a) e.symm)).hom := by
  subst e
  simp

omit [SymmetricCategory C] [DecidableEq ν] in
/-- Identifications compose inside a whiskering. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_cast_trans (A : C) {l m n : List ν} (h : l = m) (h' : m = n) :
    A ◁ (cast X h).hom ≫ A ◁ (cast X h').hom = A ◁ (cast X (h.trans h')).hom := by
  rw [← whiskerLeft_comp, cast_trans]

omit [SymmetricCategory C] [DecidableEq ν] in
/-- Identifications compose inside two whiskerings. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_whiskerLeft_cast_trans (A B : C) {l m n : List ν} (h : l = m) (h' : m = n) :
    A ◁ B ◁ (cast X h).hom ≫ A ◁ B ◁ (cast X h').hom =
      A ◁ B ◁ (cast X (h.trans h')).hom := by
  rw [← whiskerLeft_comp, whiskerLeft_cast_trans]

/-- The first occurrences of two letters can be taken out in either order. -/
theorem takeOut_takeOut {a b : ν} (hab : a ≠ b) : ∀ (l : List ν) (ha : a ∈ l) (hb : b ∈ l),
    (takeOut X b l hb).hom ≫
        X b ◁ (takeOut X a (l.erase b) ((List.mem_erase_of_ne hab).2 ha)).hom ≫
        (leftComm (X b) (X a) (obj X ((l.erase b).erase a))).hom =
      (takeOut X a l ha).hom ≫
        X a ◁ (takeOut X b (l.erase a) ((List.mem_erase_of_ne hab.symm).2 hb)).hom ≫
        X a ◁ X b ◁ (cast X (List.erase_comm a b)).hom
  | [], ha, _ => absurd ha List.not_mem_nil
  | c :: l, ha, hb => by
    by_cases hca : c = a
    · subst hca
      have e : (c :: l).erase b = c :: l.erase b := by simp [hab]
      have e' : (c :: l).erase c = l := by simp
      rw [takeOut_congr X e, takeOut_congr X e', takeOut_cons_ne X hab, takeOut_cons_self,
        takeOut_cons_self]
      simp [leftComm_naturality_right]
    · by_cases hcb : c = b
      · subst hcb
        have e : (c :: l).erase c = l := by simp
        have e' : (c :: l).erase a = c :: l.erase a := by simp [hca]
        rw [takeOut_congr X e, takeOut_congr X e', takeOut_cons_ne X hca, takeOut_cons_self,
          takeOut_cons_self]
        simp [leftComm_naturality_right]
      · have ha' : a ∈ l := List.mem_of_ne_of_mem (Ne.symm hca) ha
        have hb' : b ∈ l := List.mem_of_ne_of_mem (Ne.symm hcb) hb
        have e : (c :: l).erase a = c :: l.erase a := by simp [hca]
        have e' : (c :: l).erase b = c :: l.erase b := by simp [hcb]
        have ih := takeOut_takeOut hab l ha' hb'
        rw [takeOut_congr X e, takeOut_congr X e', takeOut_cons_ne X hca, takeOut_cons_ne X hcb,
          takeOut_cons_ne X hcb, takeOut_cons_ne X hca]
        simp only [whiskerLeft_comp, Category.assoc]
        simp [leftComm_naturality_right_assoc, leftComm_naturality_right]
        rw [← leftComm_naturality_right_assoc (X c) (X b), ← leftComm_braid_assoc,
          ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc, ih]
        simp only [whiskerLeft_comp, Category.assoc]
        simp [leftComm_naturality_right_assoc, ← whiskerLeft_comp]
        simp [whiskerLeft_cast]

/-- A rearrangement and the first occurrence of a letter commute. -/
theorem perm_takeOut (a : ν) : ∀ {m l : List ν} (h : l.Perm m) (ha : a ∈ m),
    (perm X h).hom ≫ (takeOut X a m ha).hom =
      (takeOut X a l (h.mem_iff.2 ha)).hom ≫ X a ◁ (perm X (h.erase a)).hom
  | [], _, _, ha => absurd ha List.not_mem_nil
  | b :: m, l, h, ha => by
    by_cases hb : b = a
    · subst hb
      rw [takeOut_cons_self, perm_cons, Category.assoc, ← whiskerLeft_comp, perm_cast]
    · have ha' : a ∈ m := List.mem_of_ne_of_mem (Ne.symm hb) ha
      have hl : (l.erase b).Perm m := by simpa using h.erase b
      have hal : a ∈ l := h.mem_iff.2 ha
      have hbl : b ∈ l.erase a := (List.mem_erase_of_ne hb).2 (h.mem_iff.2 List.mem_cons_self)
      have hm : (l.erase a).Perm (b :: m.erase a) := by simpa [hb] using h.erase a
      have e : b :: m.erase a = (b :: m).erase a := by simp [hb]
      have h1 := perm_takeOut a hl ha'
      have h2 := takeOut_takeOut X (Ne.symm hb) l hal (h.mem_iff.2 List.mem_cons_self)
      rw [takeOut_cons_ne X hb, perm_cons, Category.assoc, ← whiskerLeft_comp_assoc, h1,
        ← perm_cast X hm e, perm_cons X hm]
      simp only [whiskerLeft_comp, Category.assoc]
      rw [leftComm_naturality_right_assoc, reassoc_of% h2]
      simp [← whiskerLeft_comp, ← whiskerLeft_comp_assoc]

/-- Rearrangements compose. -/
@[reassoc (attr := simp)]
theorem perm_trans : ∀ {n m l : List ν} (h : l.Perm m) (h' : m.Perm n),
    (perm X h).hom ≫ (perm X h').hom = (perm X (h.trans h')).hom
  | [], m, l, h, h' => by
    rw [perm_nil, perm_cast]
  | a :: n, m, l, h, h' => by
    rw [perm_cons X h', ← Category.assoc, perm_takeOut, Category.assoc, ← whiskerLeft_comp,
      perm_trans, ← perm_cons]

/-- The product of a concatenation is the product of the products. -/
def append : ∀ l m : List ν, obj X (l ++ m) ≅ obj X l ⊗ obj X m
  | [], m => (λ_ (obj X m)).symm
  | a :: l, m => whiskerLeftIso (X a) (append l m) ≪≫ (α_ (X a) (obj X l) (obj X m)).symm

omit [SymmetricCategory C] [DecidableEq ν] in
/-- The product of a concatenation with the empty word in front. -/
theorem append_nil_left (m : List ν) : (append X [] m).hom = (λ_ (obj X m)).inv := rfl

omit [SymmetricCategory C] [DecidableEq ν] in
/-- The inverse identification for a concatenation with the empty word in front. -/
theorem append_nil_left_inv (m : List ν) : (append X [] m).inv = (λ_ (obj X m)).hom := rfl

omit [SymmetricCategory C] [DecidableEq ν] in
/-- The product of a concatenation, letter by letter. -/
theorem append_cons (a : ν) (l m : List ν) :
    (append X (a :: l) m).hom =
      X a ◁ (append X l m).hom ≫ (α_ (X a) (obj X l) (obj X m)).inv := rfl

omit [SymmetricCategory C] [DecidableEq ν] in
/-- The inverse identification for a concatenation, letter by letter. -/
theorem append_cons_inv (a : ν) (l m : List ν) :
    (append X (a :: l) m).inv =
      (α_ (X a) (obj X l) (obj X m)).hom ≫ X a ◁ (append X l m).inv := rfl

omit [SymmetricCategory C] [DecidableEq ν] in
/-- Concatenation with the empty word behind is the right unitor. -/
theorem append_nil_right : ∀ l : List ν,
    (append X l []).hom = (cast X (List.append_nil l)).hom ≫ (ρ_ (obj X l)).inv
  | [] => by simp [append_nil_left, obj]; monoidal
  | a :: l => by
    rw [append_cons, append_nil_right l, whiskerLeft_comp, Category.assoc, whiskerLeft_cast]
    congr 1
    simp [obj]

omit [SymmetricCategory C] [DecidableEq ν] in
/-- Concatenation respects identifications of the first word. -/
@[reassoc]
theorem cast_append {l l' : List ν} (e : l = l') (m : List ν) :
    (cast X (congrArg (· ++ m) e)).hom ≫ (append X l' m).hom =
      (append X l m).hom ≫ (cast X e).hom ▷ obj X m := by
  subst e
  simp

omit [SymmetricCategory C] [DecidableEq ν] in
/-- The inverse identification of a concatenation respects identifications of the first word. -/
@[reassoc]
theorem cast_append_inv {l l' : List ν} (e : l = l') (m : List ν) :
    (cast X e).hom ▷ obj X m ≫ (append X l' m).inv =
      (append X l m).inv ≫ (cast X (congrArg (· ++ m) e)).hom := by
  subst e
  simp

omit [SymmetricCategory C] [DecidableEq ν] in
/-- The inverse identification of a concatenation respects identifications of the second word. -/
@[reassoc]
theorem cast_append_inv_right (l : List ν) {m m' : List ν} (e : m = m') :
    obj X l ◁ (cast X e).hom ≫ (append X l m').inv =
      (append X l m).inv ≫ (cast X (congrArg (l ++ ·) e)).hom := by
  subst e
  simp

/-- The first occurrence of a letter of the first of two concatenated words. -/
theorem takeOut_append_left (a : ν) : ∀ (l m : List ν) (h : a ∈ l),
    (takeOut X a (l ++ m) (List.mem_append_left m h)).hom =
      (append X l m).hom ≫ (takeOut X a l h).hom ▷ obj X m ≫
        (α_ (X a) (obj X (l.erase a)) (obj X m)).hom ≫ X a ◁ (append X (l.erase a) m).inv ≫
        X a ◁ (cast X (List.erase_append_left m h).symm).hom
  | [], _, h => absurd h List.not_mem_nil
  | b :: l, m, h => by
    by_cases hb : b = a
    · subst hb
      have e : l = (b :: l).erase b := by simp
      change (takeOut X b (b :: (l ++ m)) _).hom = _
      rw [takeOut_cons_self, takeOut_cons_self, append_cons]
      simp [← whiskerLeft_comp, ← cast_append_assoc X e m]
    · have h' : b ∈ b :: l := List.mem_cons_self
      have ha : a ∈ l := List.mem_of_ne_of_mem (Ne.symm hb) h
      have e : b :: l.erase a = (b :: l).erase a := by simp [hb]
      change (takeOut X a (b :: (l ++ m)) _).hom = _
      rw [takeOut_cons_ne X hb, takeOut_cons_ne X hb, takeOut_append_left a l m ha, append_cons]
      simp only [whiskerLeft_comp, Category.assoc, leftComm, Iso.trans_hom, Iso.symm_hom,
        whiskerRightIso_hom, comp_whiskerRight]
      rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc (X a),
        cast_append_inv X e m, append_cons_inv]
      simp only [obj, whiskerLeft_comp, Category.assoc, whiskerLeft_cast_trans]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_naturality_right_assoc, associator_inv_naturality_right_assoc,
        whisker_exchange_assoc, associator_naturality_right_assoc]
      simp only [whiskerLeft_cast, cast_trans]
      monoidal

omit [DecidableEq ν] in
/-- The exchange of a product of two factors with a third is the composite of two exchanges. -/
theorem leftComm_tensor (A B D R : C) :
    (leftComm (A ⊗ B) D R).hom = (α_ A B (D ⊗ R)).hom ≫ A ◁ (leftComm B D R).hom ≫
      (leftComm A D (B ⊗ R)).hom ≫ D ◁ (α_ A B R).inv := by
  simp only [leftComm, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    BraidedCategory.braiding_tensor_left_hom]
  monoidal

/-- The first occurrence of a letter of the second of two concatenated words. -/
theorem takeOut_append_right (a : ν) : ∀ (l m : List ν) (hl : a ∉ l) (h : a ∈ m),
    (takeOut X a (l ++ m) (List.mem_append_right l h)).hom =
      (append X l m).hom ≫ obj X l ◁ (takeOut X a m h).hom ≫
        (leftComm (obj X l) (X a) (obj X (m.erase a))).hom ≫
        X a ◁ (append X l (m.erase a)).inv ≫
        X a ◁ (cast X (List.erase_append_right m hl).symm).hom
  | [], m, _, h => by
    simp [append_nil_left, append_nil_left_inv, leftComm, obj, braiding_tensorUnit_left]
  | b :: l, m, hl, h => by
    have hb : b ≠ a := fun e => hl (e ▸ List.mem_cons_self)
    have hl' : a ∉ l := fun e => hl (List.mem_cons_of_mem b e)
    change (takeOut X a (b :: (l ++ m)) _).hom = _
    rw [takeOut_cons_ne X hb, takeOut_append_right a l m hl' h, append_cons, append_cons_inv]
    simp only [obj, leftComm_tensor, whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_right_assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc,
      leftComm_naturality_right_assoc, leftComm_naturality_right_assoc]
    simp [whiskerLeft_cast]

/-- Concatenated rearrangements. -/
theorem perm_append : ∀ {l' m' l m : List ν} (h : l.Perm l') (h' : m.Perm m'),
    (perm X (h.append h')).hom =
      (append X l m).hom ≫ ((perm X h).hom ⊗ₘ (perm X h').hom) ≫ (append X l' m').inv
  | [], m', l, m, h, h' => by
    obtain rfl := h.eq_nil
    have e : (perm X (h.append h')).hom = (perm X h').hom := rfl
    simp [e, append_nil_left, append_nil_left_inv, obj]
  | a :: l', m', l, m, h, h' => by
    have ha : a ∈ l := h.mem_iff.2 List.mem_cons_self
    have hl : (l.erase a).Perm l' := by simpa using h.erase a
    rw [perm_cons, takeOut_append_left X a l m ha, perm_cons X h, append_cons_inv]
    simp only [Category.assoc, ← whiskerLeft_comp, cast_perm]
    rw [perm_append hl h', tensorHom_def]
    simp only [tensorHom_def, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      whiskerLeft_inv_hom_assoc]
    simp [obj]

/-- The exchange of two concatenated words without a common letter is the braiding. -/
theorem perm_swap : ∀ (m l : List ν), (∀ a ∈ m, a ∉ l) →
    (perm X (List.perm_append_comm : (l ++ m).Perm (m ++ l))).hom =
      (append X l m).hom ≫ (β_ (obj X l) (obj X m)).hom ≫ (append X m l).inv
  | [], l, _ => by
    rw [perm_eq_cast X _ (List.append_nil l), append_nil_right, append_nil_left_inv]
    simp [braiding_tensorUnit_right, obj]
  | a :: m, l, h => by
    have ha : a ∉ l := h a List.mem_cons_self
    rw [perm_cons, takeOut_append_right X a l (a :: m) ha List.mem_cons_self, takeOut_cons_self]
    have hh : (l ++ m).Perm (m ++ l) := List.perm_append_comm
    have e : l ++ m = (l ++ a :: m).erase a := by simp [List.erase_append_right _ ha]
    have e' : m = (a :: m).erase a := by simp
    have h1 : (cast X e).hom ≫ (perm X (by simpa using
        ((List.perm_append_comm : (l ++ a :: m).Perm (a :: m ++ l))).erase a :
          ((l ++ a :: m).erase a).Perm (m ++ l))).hom = (perm X hh).hom := cast_perm X e _
    have h2 := perm_swap m l fun x hx => h x (List.mem_cons_of_mem a hx)
    rw [append_cons_inv]
    simp only [Category.assoc, obj]
    rw [leftComm_naturality_right_assoc, ← whiskerLeft_comp_assoc (X a) (obj X l ◁ _),
      cast_append_inv_right X l e']
    simp only [← whiskerLeft_comp, Category.assoc, cast_perm]
    rw [show (perm X _).hom = (perm X hh).hom from rfl, h2]
    simp [leftComm, BraidedCategory.braiding_tensor_right_hom]

end SymmetricWord
