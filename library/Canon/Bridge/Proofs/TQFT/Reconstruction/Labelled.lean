/-
Objects labelled by lists of letters in a symmetric monoidal category.
-/
import Canon.Other.Proofs.Lemmas.Category.Monoidal.ClosedComposites
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

/-!
# Objects labelled by lists of letters

In a symmetric monoidal category an object may be identified with the nested product of a list of
letters.  A morphism between labelled objects is coherent when it becomes an exchange of letters.
Coherent morphisms are closed under composition and products and contain the structural
isomorphisms; between two objects labelled by lists without repetitions there is at most one.

## Main definitions

* `Canon.MonoidalElbows.Lab`, `Canon.MonoidalElbows.Lab.IsCoh`.

## Main results

* `Canon.MonoidalElbows.Lab.IsCoh.unique`, `Canon.MonoidalElbows.Lab.exists_isCoh`.
-/

namespace Canon.MonoidalElbows

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {O O' O'' : Type}
  {obj : O → C} {obj' : O' → C} {obj'' : O'' → C}

/-- The product of a list read in other letters. -/
def mapNest (f : O → O') (hf : ∀ o, obj' (f o) = obj o) :
    ∀ L : List O, nest obj L ≅ nest obj' (L.map f)
  | [] => Iso.refl _
  | o :: L => tensorIso (eqToIso (hf o).symm) (mapNest f hf L)

/-- Two products nested after one another. -/
def appendIso (obj : O → C) : ∀ L L' : List O, nest obj L ⊗ nest obj L' ≅ nest obj (L ++ L')
  | [], L' => λ_ (nest obj L')
  | o :: L, L' => α_ _ _ _ ≪≫ whiskerLeftIso (obj o) (appendIso obj L L')

/-- An object identified with the product of a list of letters. -/
structure Lab (obj : O → C) (A : C) where
  /-- The letters. -/
  word : List O
  /-- The identification. -/
  iso : A ≅ nest obj word

namespace Lab

/-- Read in other letters. -/
def map {A : C} (a : Lab obj A) (f : O → O') (hf : ∀ o, obj' (f o) = obj o) : Lab obj' A :=
  ⟨a.word.map f, a.iso ≪≫ mapNest f hf a.word⟩

/-- The product of two labelled objects. -/
def tensor {A B : C} (a : Lab obj A) (b : Lab obj B) : Lab obj (A ⊗ B) :=
  ⟨a.word ++ b.word, tensorIso a.iso b.iso ≪≫ appendIso obj a.word b.word⟩

/-- The unit, labelled by no letters. -/
def unit (obj : O → C) : Lab obj (𝟙_ C) := ⟨[], Iso.refl _⟩

variable [SymmetricCategory C]

/-- A morphism which exchanges the letters. -/
def IsCoh {A B : C} (a : Lab obj A) (b : Lab obj B) (p : A ⟶ B) : Prop :=
  IsExchange obj (a.iso.inv ≫ p ≫ b.iso.hom)

end Lab

variable [SymmetricCategory C]

/-- The letter brought to the front is brought in one way only. -/
theorem Pull.unique {x : O} : ∀ {L L₀ L₁ : List O} (B : Pull x L L₀) (B' : Pull x L L₁),
    L.Nodup → ∃ h : L₀ = L₁, B.hom obj ≫ eqToHom (congrArg (fun l => nest obj (x :: l)) h) =
      B'.hom obj := by
  intro L L₀ L₁ B B' hL
  induction B generalizing L₁ with
  | head L =>
    cases B' with
    | head _ => exact ⟨rfl, by simp⟩
    | cons _ B'' =>
      exfalso
      refine (List.nodup_cons.1 hL).1 ?_
      clear hL
      induction B'' with
      | head _ => simp
      | cons _ _ ih => exact List.mem_cons_of_mem _ ih
  | cons y B ih =>
    cases B' with
    | head _ =>
      exfalso
      refine (List.nodup_cons.1 hL).1 ?_
      clear ih hL
      induction B with
      | head _ => simp
      | cons _ _ ih => exact List.mem_cons_of_mem _ ih
    | cons _ B'' =>
      obtain ⟨rfl, h⟩ := ih B'' (List.nodup_cons.1 hL).2
      rw [eqToHom_refl, Category.comp_id] at h
      exact ⟨rfl, by simp [Pull.hom, h]⟩

/-- A morphism equal to an exchange is an exchange. -/
theorem IsExchange.of_eq {L L' : List O} {p q : nest obj L ⟶ nest obj L'}
    (h : IsExchange obj p) (e : q = p) : IsExchange obj q :=
  e ▸ h

/-- Exchanges are invertible. -/
theorem IsExchange.exists_inverse {L L' : List O} {p : nest obj L ⟶ nest obj L'}
    (h : IsExchange obj p) : ∃ q, IsExchange obj q ∧ p ≫ q = 𝟙 _ ∧ q ≫ p = 𝟙 _ := by
  induction h with
  | id => exact ⟨_, .id _, by simp, by simp⟩
  | swap x y L => exact ⟨_, .swap y x L, swap_swap _ _ _, swap_swap _ _ _⟩
  | comp _ _ hp hq =>
    obtain ⟨p', hp', h₁, h₂⟩ := hp
    obtain ⟨q', hq', h₃, h₄⟩ := hq
    exact ⟨_, hq'.comp hp', by simp [reassoc_of% h₃, h₁], by simp [reassoc_of% h₂, h₄]⟩
  | cons x _ hp =>
    obtain ⟨p', hp', h₁, h₂⟩ := hp
    exact ⟨_, hp'.cons x, by rw [← whiskerLeft_comp, h₁, whiskerLeft_id],
      by rw [← whiskerLeft_comp, h₂, whiskerLeft_id]⟩

/-- An exchange keeps the letters. -/
theorem IsExchange.perm {L L' : List O} {p : nest obj L ⟶ nest obj L'}
    (h : IsExchange obj p) : L.Perm L' := by
  induction h with
  | id => exact .refl _
  | swap x y L => exact .swap _ _ _
  | comp _ _ hp hq => exact hp.trans hq
  | cons x _ hp => exact hp.cons x

/-- Between lists without repetitions there is at most one exchange. -/
theorem IsExchange.unique : ∀ {L L' : List O} {p q : nest obj L ⟶ nest obj L'},
    IsExchange obj p → IsExchange obj q → L.Nodup → p = q
  | L, [], p, q, hp, hq, _ => by
    obtain ⟨rfl, rfl⟩ := hp.eq_eqToHom (hp.length_eq ▸ rfl)
    obtain ⟨_, rfl⟩ := hq.eq_eqToHom rfl
    rfl
  | L, x :: L', p, q, hp, hq, hL => by
    obtain ⟨L₀, B, p', hp', rfl⟩ := hp.factor
    obtain ⟨L₁, B', q', hq', rfl⟩ := hq.factor
    obtain ⟨rfl, hB⟩ := Pull.unique (obj := obj) B B' hL
    rw [eqToHom_refl, Category.comp_id] at hB
    have hnd : L₀.Nodup :=
      (List.nodup_cons.1
        ((IsExchange.perm (obj := obj) (B.isExchange (obj := obj))).nodup_iff.1 hL)).2
    rw [hB, IsExchange.unique hp' hq' hnd]

/-- Permuted lists are exchanged. -/
theorem exists_isExchange (obj : O → C) {L L' : List O} (h : L.Perm L') :
    ∃ p : nest obj L ⟶ nest obj L', IsExchange obj p := by
  induction h with
  | nil => exact ⟨_, .id _⟩
  | cons x _ ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨_, hp.cons x⟩
  | swap x y l => exact ⟨_, .swap y x l⟩
  | trans _ _ ih ih' =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := ih'
    exact ⟨_, hp.comp hq⟩

omit [SymmetricCategory C] in
/-- The product of two transports along equalities is the transport along the product equality. -/
theorem eqToHom_tensorHom {A A' B B' : C} (a : A = A') (b : B = B') :
    eqToHom a ⊗ₘ eqToHom b = eqToHom (congrArg₂ (· ⊗ ·) a b) := by
  subst a b
  simp

/-- An equality of lists is an exchange. -/
theorem isExchange_eqToHom {L L' : List O} (h : L = L') :
    IsExchange obj (eqToHom (congrArg (nest obj) h)) := by
  subst h
  exact .id _

/-- Relabelling the letters carries exchanges to exchanges. -/
theorem mapNest_hom_exchange (f : O → O') (hf : ∀ o, obj' (f o) = obj o) {L L' : List O}
    {p : nest obj L ⟶ nest obj L'} (h : IsExchange obj p) :
    IsExchange obj' ((mapNest f hf L).inv ≫ p ≫ (mapNest f hf L').hom) := by
  induction h with
  | id L => simpa using IsExchange.id _
  | @comp L L' L'' p q _ _ hp hq => simpa using hp.comp hq
  | @cons x L L' p _ hp =>
    refine (hp.cons (f x)).of_eq ?_
    simp [mapNest, ← id_tensorHom]
  | swap x y L =>
    refine (IsExchange.swap (obj := obj') (f x) (f y) (L.map f)).of_eq ?_
    · simp [mapNest]
      have key : ∀ {X X' Y Y' Z Z' : C} (a : X' ≅ X) (b : Y' ≅ Y) (e : Z ≅ Z'),
          (a.hom ⊗ₘ b.hom ⊗ₘ e.inv) ≫ swap X Y Z ≫ (b.inv ⊗ₘ a.inv ⊗ₘ e.hom) =
            swap X' Y' Z' := by
        intro X X' Y Y' Z Z' a b e
        simp only [swap]
        rw [← cancel_epi (a.inv ⊗ₘ b.inv ⊗ₘ e.hom), ← Category.assoc, tensorHom_comp_tensorHom,
          tensorHom_comp_tensorHom]
        simp only [Iso.inv_hom_id, Iso.hom_inv_id, tensorHom_id, id_whiskerRight,
          Category.id_comp, Category.assoc]
        rw [associator_inv_naturality_assoc, ← tensorHom_id, ← tensorHom_id,
          tensorHom_comp_tensorHom_assoc, BraidedCategory.braiding_naturality,
          ← associator_naturality, tensorHom_comp_tensorHom_assoc]
        simp
      exact key (eqToIso (hf x)) (eqToIso (hf y)) (mapNest f hf L)

/-- An exchange after a fixed list is an exchange of the concatenated lists. -/
theorem appendIso_hom_left (L : List O) {L₁ L₂ : List O} {q : nest obj L₁ ⟶ nest obj L₂}
    (h : IsExchange obj q) :
    IsExchange obj ((appendIso obj L L₁).inv ≫ nest obj L ◁ q ≫ (appendIso obj L L₂).hom) := by
  induction L with
  | nil =>
    refine IsExchange.of_eq h ?_
    simp [appendIso]
  | cons x L ih =>
    refine (ih.cons x).of_eq ?_
    simp [appendIso]

/-- An exchange before a fixed list is an exchange of the concatenated lists. -/
theorem appendIso_hom_right (L : List O) {L₁ L₂ : List O} {q : nest obj L₁ ⟶ nest obj L₂}
    (h : IsExchange obj q) :
    IsExchange obj ((appendIso obj L₁ L).inv ≫ q ▷ nest obj L ≫ (appendIso obj L₂ L).hom) := by
  induction h with
  | id L₁ => simpa using IsExchange.id _
  | @comp _ L' _ p q _ _ hp hq =>
    refine (hp.comp hq).of_eq ?_
    simp
  | @cons x _ _ p _ hp =>
    refine (hp.cons x).of_eq ?_
    simp [appendIso]
  | swap x y L₁ =>
    refine (IsExchange.swap (obj := obj) x y (L₁ ++ L)).of_eq ?_
    · have key : ∀ {X Y Z W V : C} (e : Z ⊗ W ≅ V),
          ((α_ X (Y ⊗ Z) W) ≪≫ whiskerLeftIso X (α_ Y Z W ≪≫ whiskerLeftIso Y e)).inv ≫
            swap X Y Z ▷ W ≫
            ((α_ Y (X ⊗ Z) W) ≪≫ whiskerLeftIso Y (α_ X Z W ≪≫ whiskerLeftIso X e)).hom =
          swap X Y V := by
        intro X Y Z W V e
        have h := swap_naturality X Y e.hom
        rw [← cancel_epi ((α_ X (Y ⊗ Z) W) ≪≫ whiskerLeftIso X (α_ Y Z W ≪≫
          whiskerLeftIso Y e)).hom]
        rw [Iso.hom_inv_id_assoc]
        simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc]
        rw [h]
        simp only [← Category.assoc]
        congr 1
        simp only [swap]
        monoidal
      exact key (appendIso obj L₁ L)

namespace Lab

variable {A B D A' B' : C} {a : Lab obj A} {b : Lab obj B} {d : Lab obj D}

/-- The identity is coherent. -/
theorem IsCoh.id (a : Lab obj A) : a.IsCoh a (𝟙 A) := by
  simpa [IsCoh] using IsExchange.id _

/-- A composite of coherent morphisms is coherent. -/
theorem IsCoh.comp {p : A ⟶ B} {q : B ⟶ D} (hp : a.IsCoh b p) (hq : b.IsCoh d q) :
    a.IsCoh d (p ≫ q) := by
  refine (IsExchange.comp hp hq).of_eq ?_
  simp

/-- The inverse of a coherent isomorphism is coherent. -/
theorem IsCoh.inv {e : A ≅ B} (h : a.IsCoh b e.hom) : b.IsCoh a e.inv := by
  obtain ⟨q, hq, h₁, -⟩ := IsExchange.exists_inverse h
  refine hq.of_eq ?_
  rw [← cancel_epi (a.iso.inv ≫ e.hom ≫ b.iso.hom), h₁]
  simp

/-- A coherent identity in the other direction. -/
theorem IsCoh.symm {a a' : Lab obj A} (h : a.IsCoh a' (𝟙 A)) : a'.IsCoh a (𝟙 A) :=
  IsCoh.inv (e := Iso.refl A) h

/-- Coherence is kept when the label of the source is replaced by a coherently identical one. -/
theorem IsCoh.congr_left {a' : Lab obj A} {p : A ⟶ B} (h : a.IsCoh a' (𝟙 A))
    (hp : a'.IsCoh b p) : a.IsCoh b p :=
  Category.id_comp p ▸ h.comp hp

/-- Coherence is kept when the label of the target is replaced by a coherently identical one. -/
theorem IsCoh.congr_right {b' : Lab obj B} {p : A ⟶ B} (hp : a.IsCoh b p)
    (h : b.IsCoh b' (𝟙 B)) : a.IsCoh b' p :=
  Category.comp_id p ▸ hp.comp h

/-- Parallel coherent morphisms are equal. -/
theorem IsCoh.unique {p q : A ⟶ B} (hp : a.IsCoh b p) (hq : a.IsCoh b q) (h : a.word.Nodup) :
    p = q := by
  simpa using IsExchange.unique hp hq h

/-- Objects labelled by lists that are permutations of each other have a coherent morphism between
them. -/
theorem exists_isCoh (a : Lab obj A) (b : Lab obj B) (h : a.word.Perm b.word) :
    ∃ p, a.IsCoh b p := by
  obtain ⟨p, hp⟩ := exists_isExchange obj h
  exact ⟨a.iso.hom ≫ p ≫ b.iso.inv, by simpa [IsCoh] using hp⟩

/-- A coherent isomorphism of objects whose letters are the same. -/
noncomputable def cohIso (a : Lab obj A) (b : Lab obj B) (h : a.word.Perm b.word)
    (hn : a.word.Nodup) : A ≅ B where
  hom := (exists_isCoh a b h).choose
  inv := (exists_isCoh b a h.symm).choose
  hom_inv_id := IsCoh.unique
    ((exists_isCoh a b h).choose_spec.comp (exists_isCoh b a h.symm).choose_spec) (.id a) hn
  inv_hom_id := IsCoh.unique
    ((exists_isCoh b a h.symm).choose_spec.comp (exists_isCoh a b h).choose_spec) (.id b)
    (h.nodup_iff.1 hn)

/-- The chosen coherent isomorphism is coherent. -/
theorem isCoh_cohIso_hom (a : Lab obj A) (b : Lab obj B) (h : a.word.Perm b.word)
    (hn : a.word.Nodup) : a.IsCoh b (cohIso a b h hn).hom :=
  (exists_isCoh a b h).choose_spec

/-- Relabelling keeps morphisms coherent. -/
theorem IsCoh.map {p : A ⟶ B} (hp : a.IsCoh b p) (f : O → O') (hf : ∀ o, obj' (f o) = obj o) :
    (a.map f hf).IsCoh (b.map f hf) p := by
  refine (mapNest_hom_exchange f hf hp).of_eq ?_
  simp [Lab.map]

/-- Relabelling along the identity is coherent with the identity. -/
theorem isCoh_map_id {hf : ∀ o, obj (id o) = obj o} (a : Lab obj A) :
    (a.map id hf).IsCoh a (𝟙 A) := by
  have key : ∀ L : List O, (mapNest id hf L).inv =
      eqToHom (congrArg (nest obj) (List.map_id L)) := by
    intro L
    induction L with
    | nil => rfl
    | cons o L ih =>
      show ((eqToIso (hf o).symm).inv ⊗ₘ (mapNest id hf L).inv) = _
      rw [ih, eqToIso.inv, eqToHom_tensorHom]
  refine (isExchange_eqToHom (obj := obj) (List.map_id a.word)).of_eq ?_
  simp [Lab.map, key]

/-- Relabelling twice is coherent with relabelling along the composite. -/
theorem isCoh_map_map (a : Lab obj A) (f : O → O') (hf : ∀ o, obj' (f o) = obj o) (g : O' → O'')
    (hg : ∀ o, obj'' (g o) = obj' o) (h : ∀ o, obj'' ((g ∘ f) o) = obj o) :
    ((a.map f hf).map g hg).IsCoh (a.map (g ∘ f) h) (𝟙 A) := by
  have key : ∀ L : List O, (mapNest g hg (L.map f)).inv ≫ (mapNest f hf L).inv ≫
      (mapNest (g ∘ f) h L).hom =
      eqToHom (congrArg (nest obj'') List.map_map) := by
    intro L
    induction L with
    | nil =>
      show 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = _
      simp
    | cons o L ih =>
      show ((eqToIso (hg (f o)).symm).inv ⊗ₘ (mapNest g hg (L.map f)).inv) ≫
        ((eqToIso (hf o).symm).inv ⊗ₘ (mapNest f hf L).inv) ≫
        ((eqToIso (h o).symm).hom ⊗ₘ (mapNest (g ∘ f) h L).hom) = _
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ih]
      simp only [eqToIso.inv, eqToIso.hom, eqToHom_trans]
      exact eqToHom_tensorHom _ _
  refine (isExchange_eqToHom (obj := obj'')
    (List.map_map : List.map g (a.word.map f) = _)).of_eq ?_
  rw [← key]
  simp [Lab.map]

/-- A product of coherent morphisms is coherent. -/
theorem IsCoh.tensor {a' : Lab obj A'} {b' : Lab obj B'} {p : A ⟶ B} {q : A' ⟶ B'}
    (hp : a.IsCoh b p) (hq : a'.IsCoh b' q) :
    (a.tensor a').IsCoh (b.tensor b') (p ⊗ₘ q) := by
  refine ((appendIso_hom_right a'.word hp).comp (appendIso_hom_left b.word hq)).of_eq ?_
  simp only [Lab.tensor, Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp

/-- Relabelling a product is coherent with the product of the relabellings. -/
theorem isCoh_map_tensor {a : Lab obj A} {b : Lab obj B} (f : O → O')
    (hf : ∀ o, obj' (f o) = obj o) :
    ((a.tensor b).map f hf).IsCoh ((a.map f hf).tensor (b.map f hf)) (𝟙 (A ⊗ B)) := by
  have key : ∀ L L' : List O, (mapNest f hf (L ++ L')).inv ≫ (appendIso obj L L').inv ≫
      ((mapNest f hf L).hom ⊗ₘ (mapNest f hf L').hom) ≫
      (appendIso obj' (L.map f) (L'.map f)).hom =
      eqToHom (congrArg (nest obj') List.map_append) := by
    intro L L'
    induction L with
    | nil =>
      show (mapNest f hf L').inv ≫ (λ_ _).inv ≫ (𝟙 _ ⊗ₘ (mapNest f hf L').hom) ≫ (λ_ _).hom = _
      simp
    | cons o L ih =>
      show ((eqToIso (hf o).symm).inv ⊗ₘ (mapNest f hf (L ++ L')).inv) ≫
        ((obj o ◁ (appendIso obj L L').inv) ≫ (α_ _ _ _).inv) ≫
        (((eqToIso (hf o).symm).hom ⊗ₘ (mapNest f hf L).hom) ⊗ₘ (mapNest f hf L').hom) ≫
        (α_ _ _ _).hom ≫ obj' (f o) ◁ (appendIso obj' (L.map f) (L'.map f)).hom = _
      rw [Category.assoc, associator_naturality_assoc, Iso.inv_hom_id_assoc, ← id_tensorHom,
        ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom]
      simp only [Category.id_comp, Category.comp_id, eqToIso.inv, eqToIso.hom, eqToHom_trans]
      rw [ih]
      exact eqToHom_tensorHom _ _
  refine (isExchange_eqToHom (obj := obj')
    (List.map_append : List.map f (a.word ++ b.word) = _)).of_eq ?_
  rw [← key]
  simp [Lab.map, Lab.tensor]

/-- Relabelling the unit is coherent with the unit. -/
theorem isCoh_map_unit (f : O → O') (hf : ∀ o, obj' (f o) = obj o) :
    ((unit obj).map f hf).IsCoh (unit obj') (𝟙 _) := by
  simpa [IsCoh, Lab.map, unit, mapNest] using IsExchange.id (obj := obj') []

/-- The associator is coherent. -/
theorem isCoh_associator (a : Lab obj A) (b : Lab obj B) (d : Lab obj D) :
    ((a.tensor b).tensor d).IsCoh (a.tensor (b.tensor d)) (α_ A B D).hom := by
  have key : ∀ L M N : List O, (appendIso obj (L ++ M) N).inv ≫
      (appendIso obj L M).inv ▷ nest obj N ≫ (α_ _ _ _).hom ≫
      nest obj L ◁ (appendIso obj M N).hom ≫ (appendIso obj L (M ++ N)).hom =
      eqToHom (congrArg (nest obj) (List.append_assoc L M N)) := by
    intro L M N
    induction L with
    | nil => simp [appendIso]
    | cons o L ih =>
      have h : (appendIso obj ((o :: L) ++ M) N).inv ≫
          (appendIso obj (o :: L) M).inv ▷ nest obj N ≫ (α_ _ _ _).hom ≫
          nest obj (o :: L) ◁ (appendIso obj M N).hom ≫ (appendIso obj (o :: L) (M ++ N)).hom =
          obj o ◁ ((appendIso obj (L ++ M) N).inv ≫
          (appendIso obj L M).inv ▷ nest obj N ≫ (α_ _ _ _).hom ≫
          nest obj L ◁ (appendIso obj M N).hom ≫ (appendIso obj L (M ++ N)).hom) := by
        simp [appendIso]
      rw [h, ih, whiskerLeft_eqToHom]
  unfold IsCoh
  refine (isExchange_eqToHom (obj := obj) (List.append_assoc a.word b.word d.word)).of_eq ?_
  rw [← key]
  simp only [Lab.tensor, Iso.trans_inv, Iso.trans_hom, tensorIso_inv, tensorIso_hom,
    Category.assoc]
  have h₁ : ((appendIso obj a.word b.word).inv ≫ (a.iso.inv ⊗ₘ b.iso.inv)) ⊗ₘ d.iso.inv =
      (appendIso obj a.word b.word).inv ▷ nest obj d.word ≫
        ((a.iso.inv ⊗ₘ b.iso.inv) ⊗ₘ d.iso.inv) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [h₁, Category.assoc, associator_naturality_assoc, tensorHom_comp_tensorHom_assoc,
    Iso.inv_hom_id, ← Category.assoc (b.iso.inv ⊗ₘ d.iso.inv), tensorHom_comp_tensorHom,
    Iso.inv_hom_id, Iso.inv_hom_id]
  simp

/-- The left unitor is coherent. -/
theorem isCoh_leftUnitor (a : Lab obj A) : ((unit obj).tensor a).IsCoh a (λ_ A).hom := by
  simpa [IsCoh, Lab.tensor, unit, appendIso] using IsExchange.id (obj := obj) a.word

omit [SymmetricCategory C] in
/-- Appending the empty list followed by the right unitor is the transport along `L ++ [] = L`. -/
theorem appendIso_nil (L : List O) : (appendIso obj L []).inv ≫ (ρ_ (nest obj L)).hom =
    eqToHom (congrArg (nest obj) (List.append_nil L)) := by
  induction L with
  | nil =>
    show (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C)
    rw [← unitors_equal, Iso.inv_hom_id]
  | cons o L ih =>
    have h : (appendIso obj (o :: L) []).inv ≫ (ρ_ (nest obj (o :: L))).hom =
        obj o ◁ ((appendIso obj L []).inv ≫ (ρ_ (nest obj L)).hom) := by
      simp [appendIso]
    rw [h, ih, whiskerLeft_eqToHom]

/-- The right unitor is coherent. -/
theorem isCoh_rightUnitor (a : Lab obj A) : (a.tensor (unit obj)).IsCoh a (ρ_ A).hom := by
  unfold IsCoh
  refine (isExchange_eqToHom (obj := obj) (List.append_nil a.word)).of_eq ?_
  rw [← appendIso_nil]
  simp [Lab.tensor, unit]

/-- Putting a letter behind a block. -/
theorem exists_braiding_letter (o : O) : ∀ M N : List O,
    IsExchange obj (L := o :: (M ++ N)) (obj o ◁ (appendIso obj M N).inv ≫ (α_ _ _ _).inv ≫
      (β_ (obj o) (nest obj M)).hom ▷ nest obj N ≫ (α_ _ _ _).hom ≫
      (appendIso obj M (o :: N)).hom)
  | [], N => by
    refine (IsExchange.id (obj := obj) (o :: N)).of_eq ?_
    simp [appendIso, braiding_tensorUnit_right]
  | y :: M, N => by
    refine ((IsExchange.swap (obj := obj) o y (M ++ N)).comp
      ((exists_braiding_letter o M N).cons y)).of_eq ?_
    simp only [appendIso, swap, BraidedCategory.braiding_tensor_right_hom, Iso.trans_inv,
      Iso.trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom, whiskerLeft_comp, comp_whiskerRight,
      Category.assoc]
    rw [← cancel_epi (obj o ◁ obj y ◁ (appendIso obj M N).hom)]
    simp only [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc (obj y) (obj o ◁ _),
      ← whiskerLeft_comp_assoc (obj o), Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
    monoidal

/-- The braiding is coherent. -/
theorem isCoh_braiding (a : Lab obj A) (b : Lab obj B) :
    (a.tensor b).IsCoh (b.tensor a) (β_ A B).hom := by
  have key : ∀ L M : List O, IsExchange obj ((appendIso obj L M).inv ≫
      (β_ (nest obj L) (nest obj M)).hom ≫ (appendIso obj M L).hom) := by
    intro L M
    induction L with
    | nil =>
      refine (isExchange_eqToHom (obj := obj) (List.append_nil M).symm).of_eq ?_
      rw [← cancel_mono (eqToHom (congrArg (nest obj) (List.append_nil M))), eqToHom_trans,
        eqToHom_refl, ← appendIso_nil]
      simp [appendIso, braiding_tensorUnit_left]
    | cons o L ih =>
      refine ((ih.cons o).comp (exists_braiding_letter o M L)).of_eq ?_
      simp [appendIso, BraidedCategory.braiding_tensor_left_hom]
  unfold IsCoh
  refine (key a.word b.word).of_eq ?_
  simp [Lab.tensor]

end Lab

end Canon.MonoidalElbows
