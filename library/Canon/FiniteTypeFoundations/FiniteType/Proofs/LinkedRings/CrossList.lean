/-
Words of crossings on lists of bands.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PositionWords
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.BorromeanWindow

/-!
# Words of crossings on lists of bands

In a braided category a word of crossings at positions acts on the product of any list of objects,
the bands.  The strands of a pure word may so be doubled, deleted or renamed by the choice of the
bands.  In each band the action is an event family, whatever the other bands are.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.prodList`, `bandAt`: products of bands.
* `FiniteTypeFoundations.LinkedRings.crossList`, `crossWord`, `wordMap`: the action.
* `FiniteTypeFoundations.LinkedRings.IsEventFamilyEach`: event families in each band.

## Main results

* `FiniteTypeFoundations.LinkedRings.isEventFamilyEach_wordMap`.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product of a list of objects, bracketed to the right. -/
def prodList : List C → C
  | [] => 𝟙_ C
  | a :: r => a ⊗ prodList r

variable [BraidedCategory C]

/-- The place of a band `a` between the bands `l` and `r`: it comes from the right, braided past
`r`. -/
def bandAt : ∀ (l r : List C) (a : C), prodList (l ++ r) ⊗ a ≅ prodList (l ++ a :: r)
  | [], r, a => β_ (prodList r) a
  | b :: l, r, a => α_ b (prodList (l ++ r)) a ≪≫ whiskerLeftIso b (bandAt l r a)

/-- The braiding of two neighbours, or the inverse of the opposite one. -/
def crossPair (p : Bool) (a b : C) : a ⊗ b ⟶ b ⊗ a :=
  if p then (β_ a b).hom else (β_ b a).inv

/-- The crossing of the sign `p` at a position of a list of bands. -/
def crossList (p : Bool) : ∀ (i : ℕ) (L : List C), prodList L ⟶ prodList (swapAt i L)
  | 0, a :: b :: r => (α_ a b (prodList r)).inv ≫ crossPair p a b ▷ prodList r ≫
      (α_ b a (prodList r)).hom
  | i + 1, a :: r => a ◁ crossList p i r
  | 0, [] => 𝟙 _
  | 0, [_] => 𝟙 _
  | _ + 1, [] => 𝟙 _

/-- A word of crossings on a list of bands. -/
def crossWord : ∀ (w : List (ℕ × Bool)) (L : List C), prodList L ⟶ prodList (permuteBy w L)
  | [], _ => 𝟙 _
  | c :: w, L => crossList c.2 c.1 L ≫ crossWord w (swapAt c.1 L)

/-- A word which returns the list, as an endomorphism of the product of the bands. -/
def wordMap (w : List (ℕ × Bool)) (L : List C) : prodList L ⟶ prodList L :=
  open Classical in
  if h : permuteBy w L = L then crossWord w L ≫ eqToHom (congrArg prodList h) else 𝟙 _

omit [BraidedCategory C] in
private theorem whiskerLeft_eqToHom_prodList (b : C) {L L' : List C} (h : L = L')
    (h' : b :: L = b :: L') :
    b ◁ eqToHom (congrArg prodList h) = eqToHom (congrArg prodList h') := by
  subst h
  exact MonoidalCategory.whiskerLeft_id b _

private theorem crossWord_congr (w : List (ℕ × Bool)) {L L' M : List C} (h : L = L')
    (k : permuteBy w L = M) (k' : permuteBy w L' = M) :
    crossWord w L ≫ eqToHom (congrArg prodList k) =
      eqToHom (congrArg prodList h) ≫ crossWord w L' ≫ eqToHom (congrArg prodList k') := by
  subst h
  simp

/-- A list with one marked place. -/
private def marked {α : Type*} (l r : List α) : List (Option α) :=
  l.map some ++ none :: r.map some

private theorem marked_injective {α : Type*} : ∀ {l l' r r' : List α},
    marked l r = marked l' r' → l = l' ∧ r = r'
  | [], [], r, r', h => ⟨rfl, List.map_injective_iff.2 (Option.some_injective α) (by
      simpa [marked] using h)⟩
  | [], b :: l', r, r', h => by simp [marked] at h
  | a :: l, [], r, r', h => by simp [marked] at h
  | a :: l, b :: l', r, r', h => by
    simp only [marked, List.map_cons, List.cons_append, List.cons.injEq,
      Option.some.injEq] at h
    obtain ⟨h1, h2⟩ := marked_injective (l := l) (l' := l') h.2
    exact ⟨by rw [h.1, h1], h2⟩

private theorem map_marked {α : Type*} (l r : List α) (a : α) :
    (marked l r).map (·.getD a) = l ++ a :: r := by
  simp [marked, List.map_map, Function.comp_def]

variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)
variable (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

include hpair in
/-- One crossing is an event family in a band. -/
private theorem exists_isEventFamily_crossList (p : Bool) : ∀ (i : ℕ) (l r : List C),
    ∃ l' r', swapAt i (marked l r) = marked l' r' ∧
      ∀ h : ∀ a, swapAt i (l ++ a :: r) = l' ++ a :: r',
        IsEventFamily Ψ fun a => (bandAt l r a).hom ≫ crossList p i (l ++ a :: r) ≫
          eqToHom (congrArg prodList (h a)) ≫ (bandAt l' r' a).inv
  | 0, [], [] => ⟨[], [], rfl, fun h => (isEventFamily_whiskerRight (Ψ := Ψ)
      (𝟙 (prodList ([] : List C)))).congr fun a => by
        simp [bandAt, crossList, swapAt]
        exact (Iso.hom_inv_id _).symm⟩
  | 0, [], b :: r => by
    refine ⟨[b], r, rfl, fun h => ?_⟩
    cases p
    · refine (isEventFamily_whiskerRight (Ψ := Ψ) (𝟙 (prodList (b :: r)))).congr fun a => ?_
      show 𝟙 (b ⊗ prodList r) ▷ a = (β_ (b ⊗ prodList r) a).hom ≫
        ((α_ a b (prodList r)).inv ≫ (β_ b a).inv ▷ prodList r ≫ (α_ b a (prodList r)).hom) ≫
          𝟙 _ ≫ ((b ◁ (β_ (prodList r) a).inv) ≫ (α_ b (prodList r) a).inv)
      rw [BraidedCategory.braiding_tensor_left_hom]
      simp [← comp_whiskerRight_assoc]
    · refine ((isEventFamily_clasp η ev hpair true b).passOver η ev hpair (prodList r)).congr
        fun a => ?_
      show _ = (β_ (b ⊗ prodList r) a).hom ≫
        ((α_ a b (prodList r)).inv ≫ (β_ a b).hom ▷ prodList r ≫ (α_ b a (prodList r)).hom) ≫
          𝟙 _ ≫ ((b ◁ (β_ (prodList r) a).inv) ≫ (α_ b (prodList r) a).inv)
      rw [BraidedCategory.braiding_tensor_left_hom]
      simp only [LinkedRings.passOver, clasp, Pivotal.monodromy]
      monoidal
  | 0, [b], r => by
    refine ⟨[], b :: r, rfl, fun h => ?_⟩
    cases p
    · refine ((isEventFamily_clasp η ev hpair false b).passOver η ev hpair (prodList r)).congr
        fun a => ?_
      show _ = ((α_ b (prodList r) a).hom ≫ b ◁ (β_ (prodList r) a).hom) ≫
        ((α_ b a (prodList r)).inv ≫ (β_ a b).inv ▷ prodList r ≫ (α_ a b (prodList r)).hom) ≫
          𝟙 _ ≫ (β_ (b ⊗ prodList r) a).inv
      rw [BraidedCategory.braiding_tensor_left_inv]
      simp only [LinkedRings.passOver, clasp]
      monoidal
    · refine (isEventFamily_whiskerRight (Ψ := Ψ) (𝟙 (prodList (b :: r)))).congr fun a => ?_
      show 𝟙 (b ⊗ prodList r) ▷ a =
        ((α_ b (prodList r) a).hom ≫ b ◁ (β_ (prodList r) a).hom) ≫
          ((α_ b a (prodList r)).inv ≫ (β_ b a).hom ▷ prodList r ≫ (α_ a b (prodList r)).hom) ≫
            𝟙 _ ≫ (β_ (b ⊗ prodList r) a).inv
      rw [BraidedCategory.braiding_tensor_left_inv]
      simp [← comp_whiskerRight_assoc]
  | 0, b :: c :: l, r => by
    refine ⟨c :: b :: l, r, rfl, fun h => ?_⟩
    refine (isEventFamily_whiskerRight (Ψ := Ψ) ((α_ b c (prodList (l ++ r))).inv ≫
      crossPair p b c ▷ prodList (l ++ r) ≫ (α_ c b (prodList (l ++ r))).hom)).congr fun a => ?_
    show ((α_ b c (prodList (l ++ r))).inv ≫ crossPair p b c ▷ prodList (l ++ r) ≫
        (α_ c b (prodList (l ++ r))).hom) ▷ a =
      ((α_ b (c ⊗ prodList (l ++ r)) a).hom ≫
          b ◁ ((α_ c (prodList (l ++ r)) a).hom ≫ c ◁ (bandAt l r a).hom)) ≫
        ((α_ b c (prodList (l ++ a :: r))).inv ≫ crossPair p b c ▷ prodList (l ++ a :: r) ≫
          (α_ c b (prodList (l ++ a :: r))).hom) ≫ 𝟙 _ ≫
          (c ◁ (b ◁ (bandAt l r a).inv ≫ (α_ b (prodList (l ++ r)) a).inv)) ≫
            (α_ c (b ⊗ prodList (l ++ r)) a).inv
    calc _ = 𝟙 _ ⊗≫ crossPair p b c ▷ (prodList (l ++ r) ⊗ a) ⊗≫
          (c ⊗ b) ◁ ((bandAt l r a).hom ≫ (bandAt l r a).inv) ⊗≫
            𝟙 ((c ⊗ (b ⊗ prodList (l ++ r))) ⊗ a) := by
          rw [Iso.hom_inv_id]; monoidal
      _ = 𝟙 _ ⊗≫ (crossPair p b c ▷ (prodList (l ++ r) ⊗ a) ≫ (c ⊗ b) ◁ (bandAt l r a).hom) ⊗≫
          (c ⊗ b) ◁ (bandAt l r a).inv ⊗≫ 𝟙 ((c ⊗ (b ⊗ prodList (l ++ r))) ⊗ a) := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  | i + 1, [], r => by
    refine ⟨[], swapAt i r, congrArg (none :: ·) (map_swapAt some i r).symm, fun h => ?_⟩
    refine (isEventFamily_whiskerRight (Ψ := Ψ) (crossList p i r)).congr fun a => ?_
    show crossList p i r ▷ a = (β_ (prodList r) a).hom ≫ a ◁ crossList p i r ≫ 𝟙 _ ≫
      (β_ (prodList (swapAt i r)) a).inv
    rw [Category.id_comp, ← BraidedCategory.braiding_naturality_left_assoc]
    simp
  | i + 1, b :: l, r => by
    obtain ⟨l', r', hm, hfam⟩ := exists_isEventFamily_crossList p i l r
    refine ⟨b :: l', r', congrArg (some b :: ·) hm, fun h => ?_⟩
    have h' : ∀ a, swapAt i (l ++ a :: r) = l' ++ a :: r' := fun a => List.tail_eq_of_cons_eq (h a)
    refine ((hfam h').whiskerLeft b).congr fun a => ?_
    show _ = ((α_ b (prodList (l ++ r)) a).hom ≫ b ◁ (bandAt l r a).hom) ≫
      b ◁ crossList p i (l ++ a :: r) ≫ eqToHom (congrArg prodList (h a)) ≫
        (b ◁ (bandAt l' r' a).inv ≫ (α_ b (prodList (l' ++ r')) a).inv)
    simp only [MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom_prodList b (h' a) (h a),
      Category.assoc]
    congr 3
    exact Category.assoc _ _ _

include hpair in
/-- A word of crossings is an event family in a band. -/
private theorem exists_isEventFamily_crossWord : ∀ (ws : List (ℕ × Bool)) (l r : List C),
    ∃ l' r', permuteBy ws (marked l r) = marked l' r' ∧
      ∀ h : ∀ a, permuteBy ws (l ++ a :: r) = l' ++ a :: r',
        IsEventFamily Ψ fun a => (bandAt l r a).hom ≫ crossWord ws (l ++ a :: r) ≫
          eqToHom (congrArg prodList (h a)) ≫ (bandAt l' r' a).inv
  | [], l, r => ⟨l, r, rfl, fun h =>
      (isEventFamily_whiskerRight (Ψ := Ψ) (𝟙 (prodList (l ++ r)))).congr fun a => by
        show _ = (bandAt l r a).hom ≫ 𝟙 _ ≫ 𝟙 _ ≫ (bandAt l r a).inv
        simp⟩
  | c :: ws, l, r => by
    obtain ⟨l₁, r₁, hm₁, h₁⟩ := exists_isEventFamily_crossList η ev hpair c.2 c.1 l r
    obtain ⟨l₂, r₂, hm₂, h₂⟩ := exists_isEventFamily_crossWord ws l₁ r₁
    have e₁ : ∀ a, swapAt c.1 (l ++ a :: r) = l₁ ++ a :: r₁ := fun a => by
      rw [← map_marked l r a, ← map_swapAt, hm₁, map_marked]
    have e₂ : ∀ a, permuteBy ws (l₁ ++ a :: r₁) = l₂ ++ a :: r₂ := fun a => by
      rw [← map_marked l₁ r₁ a, ← map_permuteBy, hm₂, map_marked]
    refine ⟨l₂, r₂, (congrArg (permuteBy ws) hm₁).trans hm₂, fun h =>
      ((h₁ e₁).comp (h₂ e₂)).congr fun a => ?_⟩
    show _ = (bandAt l r a).hom ≫
      (crossList c.2 c.1 (l ++ a :: r) ≫ crossWord ws (swapAt c.1 (l ++ a :: r))) ≫
        eqToHom (congrArg prodList (h a)) ≫ (bandAt l₂ r₂ a).inv
    have k : permuteBy ws (swapAt c.1 (l ++ a :: r)) = l₂ ++ a :: r₂ := h a
    have e := crossWord_congr ws (e₁ a) k (e₂ a)
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% e]

variable (Ψ) in
/-- A family over lists of bands is, on the lists of length `m`, an event family in each band. -/
def IsEventFamilyEach {X Y : C} (m : ℕ) (F : ∀ P : List C, X ⊗ prodList P ⟶ Y ⊗ prodList P) :
    Prop :=
  ∀ l r : List C, l.length + r.length + 1 = m → IsEventFamily Ψ fun a =>
    (α_ X (prodList (l ++ r)) a).hom ≫ X ◁ (bandAt l r a).hom ≫ F (l ++ a :: r) ≫
      Y ◁ (bandAt l r a).inv ≫ (α_ Y (prodList (l ++ r)) a).inv

/-- A word which returns the list of the first `m` numbers returns every list of length `m`. -/
theorem permuteBy_eq_self {β : Type*} {ws : List (ℕ × Bool)} {m : ℕ}
    (h : permuteBy ws (List.range m) = List.range m) {L : List β} (hL : L.length = m) :
    permuteBy ws L = L := by
  rcases isEmpty_or_nonempty β with hβ | ⟨⟨d⟩⟩
  · cases L with
    | nil => exact List.eq_nil_of_length_eq_zero (length_permuteBy ws [])
    | cons b => exact isEmptyElim b
  have e : L = (List.range m).map fun j => L.getD j d := by
    subst hL
    exact List.ext_getElem (by simp) fun n h1 h2 => by simp [h1]
  rw [e, ← map_permuteBy, h]

include hpair in
/-- **A pure word is an event family in each of its bands.** -/
theorem isEventFamilyEach_wordMap (X : C) {ws : List (ℕ × Bool)} {m : ℕ}
    (hw : permuteBy ws (List.range m) = List.range m) :
    IsEventFamilyEach Ψ m fun P : List C => X ◁ wordMap ws P := fun l r hm => by
  obtain ⟨l', r', hmark, hfam⟩ := exists_isEventFamily_crossWord η ev hpair ws l r
  obtain ⟨e1, e2⟩ := marked_injective ((permuteBy_eq_self hw
    (L := marked l r) (by simp [marked]; omega)).symm.trans hmark)
  subst e1 e2
  have hp : ∀ a, permuteBy ws (l ++ a :: r) = l ++ a :: r := fun a =>
    permuteBy_eq_self hw (by simp; omega)
  refine ((hfam hp).whiskerLeft X).congr fun a => ?_
  simp [wordMap, hp a]

end FiniteTypeFoundations.LinkedRings

end
