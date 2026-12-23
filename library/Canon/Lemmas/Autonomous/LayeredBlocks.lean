/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.LayeredBraid

/-!
# Words of crossings of blocks

A word of crossings of blocks of factors is a word of crossings of the factors, each block
passing another one factor at a time, and it is natural in the objects of the blocks.  So a
morphism between two blocks passes every word that moves its block as a whole.

## Main definitions

* `Autonomous.blockWord`, `Autonomous.expandWord`: a word on blocks as a word on factors.

## Main results

* `Autonomous.braidMap_expandWord`: the expanded word gives the crossings of the blocks.
* `Autonomous.braidMap_naturality`: words of crossings are natural.
-/

universe v u w w₁

open CategoryTheory MonoidalCategory

namespace Autonomous

variable {L : Type w} {L₁ : Type w₁} {D : Type u} [Category.{v} D] [MonoidalCategory D]
  [BraidedCategory D] (o : L → D)

/-- The list and the morphism of a word of crossings, followed by `s`. -/
def braidThen (w : List (ℕ × Bool)) (l : List L) : Σ m : List L, (listObj o l ⟶ listObj o m) :=
  ⟨braidList w l, braidMap o w l⟩

theorem braidThen_nil (l : List L) : braidThen o [] l = ⟨l, 𝟙 _⟩ :=
  rfl

theorem braidThen_cons (s : ℕ × Bool) (w : List (ℕ × Bool)) (l : List L) :
    braidThen o (s :: w) l = precomp o (crossAt o s.2 s.1 l) (braidThen o w (swapAt s.1 l)) :=
  rfl

/-- A word after a word. -/
theorem braidThen_append : ∀ (w w' : List (ℕ × Bool)) (l : List L),
    braidThen o (w ++ w') l = precomp o (braidMap o w l) (braidThen o w' (braidList w l))
  | [], _, _ => (precomp_id o _).symm
  | s :: w, w', l => by
    rw [List.cons_append, braidThen_cons, braidThen_append w w', precomp_precomp]
    rfl

/-- A word moved on by one place. -/
def shiftWord (w : List (ℕ × Bool)) : List (ℕ × Bool) :=
  w.map fun s => (s.1 + 1, s.2)

theorem braidThen_shiftWord : ∀ (w : List (ℕ × Bool)) (x : L) (l : List L),
    braidThen o (shiftWord w) (x :: l) = consThen o x (braidThen o w l)
  | [], x, l => Sigma.ext rfl (heq_of_eq (MonoidalCategory.whiskerLeft_id _ _).symm)
  | s :: w, x, l => by
    show precomp o (o x ◁ crossAt o s.2 s.1 l) (braidThen o (shiftWord w) (x :: swapAt s.1 l)) = _
    rw [braidThen_shiftWord w, ← consThen_precomp]
    rfl

/-- The first factor passing the next `n`. -/
def passWord (p : Bool) : ℕ → List (ℕ × Bool)
  | 0 => []
  | n + 1 => (0, p) :: shiftWord (passWord p n)

theorem braidThen_passWord (p : Bool) (y : L) : ∀ a r : List L,
    braidThen o (passWord p a.length) (y :: (a ++ r)) = ⟨a ++ y :: r, passMap o p y a r⟩
  | [], r => Sigma.ext rfl (heq_of_eq (passMap_nil o p y r).symm)
  | t :: a, r => by
    show precomp o (swapFirst p (o y) (o t) _)
      (braidThen o (shiftWord (passWord p a.length)) (t :: y :: (a ++ r))) = _
    rw [braidThen_shiftWord, braidThen_passWord p y a r]
    refine Sigma.ext rfl (heq_of_eq ?_)
    show swapFirst p (o y) (o t) _ ≫ o t ◁ passMap o p y a r = _
    rw [passMap_cons]
    simp [swapFirst]

/-- The first block of `m` factors passing the block of the next `n`, last factor first. -/
def blockWord (p : Bool) : ℕ → ℕ → List (ℕ × Bool)
  | 0, _ => []
  | m + 1, n => shiftWord (blockWord p m n) ++ passWord p n

theorem braidThen_blockWord (p : Bool) : ∀ A B R : List L,
    braidThen o (blockWord p A.length B.length) (A ++ (B ++ R)) =
      ⟨B ++ (A ++ R), (appIso o A (B ++ R)).hom ≫ listObj o A ◁ (appIso o B R).hom ≫
        swapFirst p (listObj o A) (listObj o B) (listObj o R) ≫
        listObj o B ◁ (appIso o A R).inv ≫ (appIso o B (A ++ R)).inv⟩
  | [], B, R => by
    refine Sigma.ext rfl (heq_of_eq ?_)
    show 𝟙 _ = (λ_ _).inv ≫ 𝟙_ D ◁ (appIso o B R).hom ≫
      swapFirst p (𝟙_ D) (listObj o B) (listObj o R) ≫
      listObj o B ◁ (λ_ _).hom ≫ (appIso o B R).inv
    have e : crossMap p (𝟙_ D) (listObj o B) = (λ_ _).hom ≫ (ρ_ _).inv := by
      cases p
      · exact braiding_inv_tensorUnit_right _
      · exact braiding_tensorUnit_left _
    simp [swapFirst, e]
  | y :: A, B, R => by
    have ih := braidThen_blockWord p A B R
    have e := braidThen_append o (shiftWord (blockWord p A.length B.length))
      (passWord p B.length) (y :: (A ++ (B ++ R)))
    have hs := braidThen_shiftWord o (blockWord p A.length B.length) y (A ++ (B ++ R))
    rw [ih] at hs
    refine e.trans ?_
    show precomp o (braidThen o _ (y :: (A ++ (B ++ R)))).2
      (braidThen o _ (braidThen o _ (y :: (A ++ (B ++ R)))).1) = _
    rw [hs]
    show precomp o _ (braidThen o (passWord p B.length) (y :: (B ++ (A ++ R)))) = _
    rw [braidThen_passWord]
    refine Sigma.ext rfl (heq_of_eq ?_)
    have ht : crossMap p (o y ⊗ listObj o A) (listObj o B) = (α_ _ _ _).hom ≫
        o y ◁ crossMap p (listObj o A) (listObj o B) ≫ (α_ _ _ _).inv ≫
        crossMap p (o y) (listObj o B) ▷ listObj o A ≫ (α_ _ _ _).hom := by
      cases p
      · exact BraidedCategory.braiding_tensor_right_inv _ _ _
      · exact BraidedCategory.braiding_tensor_left_hom _ _ _
    show o y ◁ _ ≫ passMap o p y B (A ++ R) = (appIso o (y :: A) (B ++ R)).hom ≫ _
    simp only [passMap, swapFirst]
    show _ = ((o y ◁ (appIso o A (B ++ R)).hom) ≫ (α_ _ _ _).inv) ≫
      (o y ⊗ listObj o A) ◁ (appIso o B R).hom ≫
      ((α_ _ _ _).inv ≫ crossMap p (o y ⊗ listObj o A) (listObj o B) ▷ listObj o R ≫
        (α_ _ _ _).hom) ≫
      listObj o B ◁ ((α_ _ _ _).hom ≫ o y ◁ (appIso o A R).inv) ≫
      (appIso o B (y :: (A ++ R))).inv
    rw [ht]
    calc _ = 𝟙 _ ⊗≫ o y ◁ ((appIso o A (B ++ R)).hom ≫ listObj o A ◁ (appIso o B R).hom) ⊗≫
          o y ◁ (crossMap p (listObj o A) (listObj o B) ▷ listObj o R) ⊗≫
          (o y ⊗ listObj o B) ◁ (appIso o A R).inv ⊗≫
          (o y ◁ ((appIso o B (A ++ R)).inv ≫ (appIso o B (A ++ R)).hom)) ⊗≫
          crossMap p (o y) (listObj o B) ▷ listObj o (A ++ R) ⊗≫
          (appIso o B (y :: (A ++ R))).inv := by monoidal
      _ = 𝟙 _ ⊗≫ o y ◁ ((appIso o A (B ++ R)).hom ≫ listObj o A ◁ (appIso o B R).hom) ⊗≫
          o y ◁ (crossMap p (listObj o A) (listObj o B) ▷ listObj o R) ⊗≫
          ((o y ⊗ listObj o B) ◁ (appIso o A R).inv ≫
            crossMap p (o y) (listObj o B) ▷ listObj o (A ++ R)) ⊗≫
          (appIso o B (y :: (A ++ R))).inv := by
        rw [Iso.inv_hom_id]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal

/-! ### Blocks -/

variable (E : L₁ → List L)

/-- A word on blocks as a word on their factors. -/
def expandCross (p : Bool) : ℕ → List L₁ → List (ℕ × Bool)
  | 0, x :: y :: _ => blockWord p (E x).length (E y).length
  | i + 1, x :: l => Nat.iterate shiftWord (E x).length (expandCross p i l)
  | _, _ => []

/-- A word on blocks as a word on their factors. -/
def expandWord : List (ℕ × Bool) → List L₁ → List (ℕ × Bool)
  | [], _ => []
  | s :: w, l => expandCross E s.2 s.1 l ++ expandWord w (swapAt s.1 l)

/-- The factors of a row of blocks. -/
def flatMap' (l : List L₁) : List L :=
  l.flatMap E

/-- A row of blocks as the row of its factors. -/
def flatIso : (l : List L₁) → (listObj (fun x => listObj o (E x)) l ≅ listObj o (flatMap' E l))
  | [] => Iso.refl _
  | x :: l => whiskerLeftIso (listObj o (E x)) (flatIso l) ≪≫ (appIso o (E x) (flatMap' E l)).symm

theorem braidThen_iterate_shiftWord : ∀ (X : List L) (w : List (ℕ × Bool)) (l : List L),
    braidThen o (shiftWord^[X.length] w) (X ++ l) =
      ⟨X ++ braidList w l, listWhiskerLeft o X (braidMap o w l)⟩
  | [], _, _ => rfl
  | x :: X, w, l => by
    show braidThen o (shiftWord^[X.length + 1] w) (x :: (X ++ l)) = _
    rw [Function.iterate_succ_apply', braidThen_shiftWord, braidThen_iterate_shiftWord X w l]
    rfl

/-- A crossing of blocks is the expanded word. -/
theorem braidThen_expandCross (p : Bool) : ∀ (i : ℕ) (l : List L₁),
    precomp o (flatIso o E l).hom (braidThen o (expandCross E p i l) (flatMap' E l)) =
      ⟨flatMap' E (swapAt i l),
        crossAt (fun x => listObj o (E x)) p i l ≫ (flatIso o E (swapAt i l)).hom⟩
  | 0, x :: y :: r => by
    refine (congrArg (precomp o _) (braidThen_blockWord o p (E x) (E y) (flatMap' E r))).trans ?_
    refine Sigma.ext rfl (heq_of_eq ?_)
    show (listObj o (E x) ◁ (listObj o (E y) ◁ (flatIso o E r).hom ≫ (appIso o (E y) _).inv) ≫
      (appIso o (E x) _).inv) ≫ _ = swapFirst p _ _ _ ≫
        listObj o (E y) ◁ (listObj o (E x) ◁ (flatIso o E r).hom ≫ (appIso o (E x) _).inv) ≫
        (appIso o (E y) _).inv
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, reassoc_of% swapFirst_naturality p _ _ (flatIso o E r).hom]
    simp
  | i + 1, x :: r => by
    have ih := braidThen_expandCross p i r
    refine (congrArg (precomp o _)
      (braidThen_iterate_shiftWord o (E x) (expandCross E p i r) (flatMap' E r))).trans ?_
    have key : ∀ (m m' : List L) (f : listObj o (flatMap' E r) ⟶ listObj o m)
        (f' : listObj (fun z => listObj o (E z)) r ⟶ listObj o m'),
        precomp o (flatIso o E r).hom ⟨m, f⟩ = ⟨m', f'⟩ →
        precomp o (flatIso o E (x :: r)).hom ⟨E x ++ m, listWhiskerLeft o (E x) f⟩ =
          ⟨E x ++ m', listObj o (E x) ◁ f' ≫ (appIso o (E x) m').inv⟩ := by
      intro m m' f f' h
      simp only [precomp, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain rfl := eq_of_heq h
      refine Sigma.ext rfl (heq_of_eq ?_)
      show (listObj o (E x) ◁ (flatIso o E r).hom ≫ (appIso o (E x) _).inv) ≫
        listWhiskerLeft o (E x) f = _
      rw [listWhiskerLeft_eq]
      simp
    refine (key _ _ _ _ ih).trans (Sigma.ext rfl (heq_of_eq ?_))
    show listObj o (E x) ◁ (crossAt _ p i r ≫ _) ≫ _ = listObj o (E x) ◁ crossAt _ p i r ≫ _ ≫ _
    simp
  | 0, [] => Sigma.ext rfl (heq_of_eq ((Category.comp_id _).trans (Category.id_comp _).symm))
  | 0, [_] => Sigma.ext rfl (heq_of_eq ((Category.comp_id _).trans (Category.id_comp _).symm))
  | _ + 1, [] => Sigma.ext rfl (heq_of_eq ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- **A word of crossings of blocks is the expanded word.** -/
theorem braidMap_expandWord : ∀ (w : List (ℕ × Bool)) (l : List L₁),
    precomp o (flatIso o E l).hom (braidThen o (expandWord E w l) (flatMap' E l)) =
      ⟨flatMap' E (braidList w l),
        braidMap (fun x => listObj o (E x)) w l ≫ (flatIso o E (braidList w l)).hom⟩
  | [], l => Sigma.ext rfl (heq_of_eq ((Category.comp_id _).trans (Category.id_comp _).symm))
  | s :: w, l => by
    have h₁ := braidThen_expandCross o E s.2 s.1 l
    have key : ∀ (m : List L) (f : listObj o (flatMap' E l) ⟶ listObj o m),
        precomp o (flatIso o E l).hom ⟨m, f⟩ = ⟨flatMap' E (swapAt s.1 l),
          crossAt (fun x => listObj o (E x)) s.2 s.1 l ≫
            (flatIso o E (swapAt s.1 l)).hom⟩ →
        precomp o ((flatIso o E l).hom ≫ f) (braidThen o (expandWord E w (swapAt s.1 l)) m) =
          precomp o (crossAt (fun x => listObj o (E x)) s.2 s.1 l)
            (precomp o (flatIso o E (swapAt s.1 l)).hom
              (braidThen o (expandWord E w (swapAt s.1 l)) (flatMap' E (swapAt s.1 l)))) := by
      intro m f h
      simp only [precomp, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [eq_of_heq h, precomp_precomp]
    show precomp o _ (braidThen o (_ ++ _) _) = _
    rw [braidThen_append, precomp_precomp]
    refine (key _ _ h₁).trans ?_
    rw [braidMap_expandWord w]
    exact Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _).symm)

/-! ### Naturality -/

/-- Morphisms of the factors of a row, side by side. -/
def mapList {o' : L → D} (φ : ∀ x, o x ⟶ o' x) : (l : List L) → (listObj o l ⟶ listObj o' l)
  | [] => 𝟙 _
  | x :: l => φ x ⊗ₘ mapList φ l

theorem crossAt_naturality {o' : L → D} (φ : ∀ x, o x ⟶ o' x) (p : Bool) :
    ∀ (i : ℕ) (l : List L),
      mapList o φ l ≫ crossAt o' p i l = crossAt o p i l ≫ mapList o φ (swapAt i l)
  | 0, x :: y :: r => by
    have hc : (φ x ⊗ₘ φ y) ≫ crossMap p (o' x) (o' y) =
        crossMap p (o x) (o y) ≫ (φ y ⊗ₘ φ x) := by
      cases p
      · exact BraidedCategory.braiding_inv_naturality (φ x) (φ y)
      · exact BraidedCategory.braiding_naturality (φ x) (φ y)
    show (φ x ⊗ₘ φ y ⊗ₘ mapList o φ r) ≫ swapFirst p (o' x) (o' y) _ =
      swapFirst p (o x) (o y) _ ≫ (φ y ⊗ₘ φ x ⊗ₘ mapList o φ r)
    calc _ = 𝟙 _ ⊗≫ (((φ x ⊗ₘ φ y) ⊗ₘ mapList o φ r) ≫
            (crossMap p (o' x) (o' y) ⊗ₘ 𝟙 _)) ⊗≫ 𝟙 _ := by simp [swapFirst]; monoidal
      _ = 𝟙 _ ⊗≫ ((crossMap p (o x) (o y) ⊗ₘ 𝟙 _) ≫
            ((φ y ⊗ₘ φ x) ⊗ₘ mapList o φ r)) ⊗≫ 𝟙 _ := by
          rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hc, Category.comp_id,
            Category.id_comp]
      _ = _ := by simp [swapFirst]; monoidal
  | i + 1, x :: r => by
    show (φ x ⊗ₘ mapList o φ r) ≫ o' x ◁ crossAt o' p i r =
      o x ◁ crossAt o p i r ≫ (φ x ⊗ₘ mapList o φ (swapAt i r))
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      crossAt_naturality φ p i r, Category.comp_id, Category.id_comp]
  | 0, [] => by simp [crossAt, swapAt]
  | 0, [_] => by simp [crossAt, swapAt]
  | _ + 1, [] => by simp [crossAt, swapAt]

/-- **Words of crossings are natural.** -/
theorem braidMap_naturality {o' : L → D} (φ : ∀ x, o x ⟶ o' x) :
    ∀ (w : List (ℕ × Bool)) (l : List L),
      mapList o φ l ≫ braidMap o' w l = braidMap o w l ≫ mapList o φ (braidList w l)
  | [], l => by simp [braidMap, braidList]
  | s :: w, l => by
    show mapList o φ l ≫ crossAt o' s.2 s.1 l ≫ braidMap o' w _ = _
    rw [reassoc_of% crossAt_naturality o φ s.2 s.1 l, braidMap_naturality φ w]
    exact (Category.assoc _ _ _).symm

end Autonomous
