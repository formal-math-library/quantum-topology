/-
Rows of a Frobenius object before further points, filled by absorbed words.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.CouponMiddle
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Insertion
import Canon.Lemmas.DefectTQFT.FRS.Slicing.ModuleWord
import Canon.Lemmas.DefectTQFT.FRS.Slicing.TurnSlab

/-!
# Rows before the line

A row of signed copies of `A` before a fixed tail is a power of `A` before the object of the tail.
A morphism into such a row fills it by a word when it is the morphism of the word whose last end
is absorbed by a morphism into the tail.  Pieces beside the tail continue the word, and a coupon
on the tail with legs on its left splits the last end.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.tailIso`: the row before the tail.
* `DefectTQFT.FrobeniusNetwork.spreadTail`: an absorbed end comultiplied into a tail.
* `DefectTQFT.FrobeniusNetwork.Fills`: a morphism filling a row by a word.

## Main results

* `DefectTQFT.FrobeniusNetwork.fills_start`: the empty word.
* `DefectTQFT.FrobeniusNetwork.Fills.beside`: pieces beside the tail.
* `DefectTQFT.FrobeniusNetwork.Fills.exists_line`: coupons on the tail.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj TangleB.RibbonCat Autonomous

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

/-- The colours of a colouring with one colour more. -/
theorem ofFn_ofCol_snoc : ∀ {n : ℕ} (t : Col n) (b : Bool),
    List.ofFn (ofCol (Col.snoc t b)) = List.ofFn (ofCol t) ++ [b]
  | 0, t, b => by
    obtain rfl : t = () := rfl
    exact (ofFn_ofCol_cons (n := 0) b ()).trans rfl
  | n + 1, (a, t), b => by
    show List.ofFn (ofCol (n := n + 1 + 1) (a, Col.snoc t b)) = _
    rw [ofFn_ofCol_cons, ofFn_ofCol_cons, ofFn_ofCol_snoc t b]
    rfl

/-- A word with a split of its last end has the colouring of the last end on both. -/
theorem count_lastSplit_list {m : ℕ} (w : Word (m + 1)) (α : List Bool) (a b : Bool)
    (T : Col (m + 1 + 1)) (hT : List.ofFn (ofCol T) = α ++ [a] ++ [b])
    (S : Col (m + 1)) (hS : List.ofFn (ofCol S) = α ++ [a]) :
    (Word.snoc w (Step.lastSplit m)).count T = if a = b then w.count S else 0 := by
  obtain ⟨t, b', rfl⟩ := Col.exists_eq_snoc T
  obtain ⟨u, a', rfl⟩ := Col.exists_eq_snoc t
  obtain ⟨u', a'', rfl⟩ := Col.exists_eq_snoc S
  rw [ofFn_ofCol_snoc, ofFn_ofCol_snoc] at hT
  rw [ofFn_ofCol_snoc] at hS
  obtain ⟨h1, h2⟩ := List.append_inj' hT rfl
  obtain ⟨h3, h4⟩ := List.append_inj' h1 rfl
  obtain ⟨h5, h6⟩ := List.append_inj' hS rfl
  simp only [List.cons.injEq, and_true] at h2 h4 h6
  subst h2 h4 h6
  rw [ofFn_ofCol_injective (h5.trans h3.symm)]
  exact Step.count_lastSplit w.count u _ _

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section

variable [RightRigidCategory C] (A : C) [FrobeniusObj A]

/-- A signed row before a tail is a power of the object before the tail. -/
def tailIso (τ : List (C × Bool)) :
    ∀ l : List Bool, listObj signedObj (row A l ++ τ) ≅ powBefore A (listObj signedObj τ) l.length
  | [] => Iso.refl _
  | b :: l => signIso A b ⊗ᵢ tailIso τ l

end

variable (A : C) [FrobeniusObj A]

/-- A power of the object beside `R` and before it. -/
def besideRow (R : C) : ∀ n : ℕ, pow A n ⊗ R ⟶ powBefore A R n
  | 0 => (λ_ R).hom
  | n + 1 => (α_ A (pow A n) R).hom ≫ A ◁ besideRow R n

/-- A piece beside `R` is the piece before it. -/
theorem Step.eval_besideRow (R : C) : ∀ {p q : ℕ} (s : Step p q),
    s.eval A ▷ R ≫ besideRow A R q = besideRow A R p ≫ s.evalBefore A R
  | _, _, .create n => by
    show ((λ_ _).inv ≫ η[A] ▷ _) ▷ R ≫ (α_ A (pow A n) R).hom ≫ A ◁ besideRow A R n =
      besideRow A R n ≫ (λ_ _).inv ≫ η[A] ▷ _
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange]
    monoidal
  | _, _, .delete n => by
    show (ε[A] ▷ _ ≫ (λ_ _).hom) ▷ R ≫ besideRow A R n =
      ((α_ A (pow A n) R).hom ≫ A ◁ besideRow A R n) ≫ ε[A] ▷ _ ≫ (λ_ _).hom
    rw [Category.assoc, whisker_exchange_assoc, leftUnitor_naturality]
    monoidal
  | _, _, .split n => by
    show (Δ[A] ▷ _ ≫ (α_ A A _).hom) ▷ R ≫ (α_ A _ R).hom ≫
        A ◁ ((α_ A (pow A n) R).hom ≫ A ◁ besideRow A R n) =
      ((α_ A (pow A n) R).hom ≫ A ◁ besideRow A R n) ≫ Δ[A] ▷ _ ≫ (α_ A A _).hom
    rw [Category.assoc, whisker_exchange_assoc, associator_naturality_right]
    monoidal
  | _, _, .merge n => by
    show ((α_ A A _).inv ≫ μ[A] ▷ _) ▷ R ≫ (α_ A (pow A n) R).hom ≫ A ◁ besideRow A R n =
      ((α_ A _ R).hom ≫ A ◁ ((α_ A (pow A n) R).hom ≫ A ◁ besideRow A R n)) ≫
        (α_ A A _).inv ≫ μ[A] ▷ _
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      associator_inv_naturality_right_assoc, whisker_exchange]
    monoidal
  | p + 1, q + 1, .cons s => by
    show (A ◁ s.eval A) ▷ R ≫ (α_ A _ R).hom ≫ A ◁ besideRow A R q =
      ((α_ A _ R).hom ≫ A ◁ besideRow A R p) ≫ A ◁ s.evalBefore A R
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Step.eval_besideRow R s, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- A path beside `R` is the path before it. -/
theorem Path.eval_besideRow (R : C) {p : ℕ} : ∀ {q : ℕ} (π : Path p q),
    π.eval A ▷ R ≫ besideRow A R q = besideRow A R p ≫ π.evalBefore A R
  | _, .nil => by simp [Path.eval, Path.evalBefore]
  | _, .snoc π s => by
    show (π.eval A ≫ s.eval A) ▷ R ≫ _ = _ ≫ (_ ≫ _)
    rw [comp_whiskerRight, Category.assoc, Step.eval_besideRow, ← Category.assoc,
      Path.eval_besideRow R π, Category.assoc]

/-- A split of the last end absorbs into one end more. -/
theorem Word.act_lastSplit' {m : ℕ} (w : Word (m + 1)) {R L : C} (ψ : A ⊗ R ⟶ L) :
    (Word.snoc w (Step.lastSplit m)).act ψ =
      w.act (Δ[A] ▷ R ≫ (α_ A A R).hom ≫ A ◁ ψ) ≫ (carry A L m).hom := by
  show (λ_ R).inv ≫ (w.eval A ≫ (Step.lastSplit m).eval A) ▷ R ≫ _ = _
  rw [comp_whiskerRight, Category.assoc, reassoc_of% (Step.eval_lastSplit_lastOut A R m),
    ← carry_naturality ψ m]
  simp only [Word.act, powBeforeMap_comp, Category.assoc]

omit [FrobeniusObj A] in
/-- A morphism behind a row of one more copy is that behind the copy. -/
theorem powBeforeMap_id {R : C} : ∀ n, powBeforeMap A (𝟙 R) n = 𝟙 (powBefore A R n)
  | 0 => rfl
  | n + 1 => by
    show A ◁ powBeforeMap A (𝟙 R) n = _
    rw [powBeforeMap_id n, MonoidalCategory.whiskerLeft_id]
    rfl

variable [RightRigidCategory C]

omit [FrobeniusObj A] [RightRigidCategory C] in
/-- A row beside a further object, one entry longer. -/
theorem tensorHom_besideRow {X X' Y Y' Z W V : C} (a : W ⟶ Y ⊗ Z) (g : X ⟶ X') (r : Y ⟶ Y')
    (b : Y' ⊗ Z ⟶ V) :
    (X ◁ a ≫ (α_ X Y Z).inv) ≫ (g ⊗ₘ r) ▷ Z ≫ (α_ X' Y' Z).hom ≫ X' ◁ b =
      g ⊗ₘ (a ≫ r ▷ Z ≫ b) := by
  simp only [← id_tensorHom, ← tensorHom_id, Category.assoc, associator_naturality_assoc,
    Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

/-- A row beside a tail is the row before it. -/
theorem appIso_besideRow (τ : List (C × Bool)) : ∀ l : List Bool,
    (appIso signedObj (row A l) τ).hom ≫ (rowIso A l).hom ▷ listObj signedObj τ ≫
      besideRow A (listObj signedObj τ) l.length = (tailIso A τ l).hom
  | [] => by
    show (λ_ _).inv ≫ (𝟙 (𝟙_ C)) ▷ _ ≫ (λ_ _).hom = 𝟙 _
    simp
  | b :: l => by
    show ((signedObj (A, b) ◁ (appIso signedObj (row A l) τ).hom) ≫ (α_ _ _ _).inv) ≫
        ((signIso A b).hom ⊗ₘ (rowIso A l).hom) ▷ _ ≫ (α_ A _ _).hom ≫
          A ◁ besideRow A _ l.length = (signIso A b).hom ⊗ₘ (tailIso A τ l).hom
    rw [← appIso_besideRow τ l]
    exact tensorHom_besideRow _ (signIso A b).hom (rowIso A l).hom _

/-- A morphism of rows read as a path acts before the tail as that path. -/
theorem Reads.beside {l l' : List Bool} {G : listObj signedObj (row A l) ⟶
    listObj signedObj (row A l')} {π : Path l.length l'.length} (h : Reads A G (π.eval A))
    (τ : List (C × Bool)) :
    (appIso signedObj (row A l) τ).hom ≫ G ▷ listObj signedObj τ ≫
        (appIso signedObj (row A l') τ).inv ≫ (tailIso A τ l').hom =
      (tailIso A τ l).hom ≫ π.evalBefore A (listObj signedObj τ) := by
  obtain ⟨l₁, l₂, hv, hw, hp, hq, hG⟩ := h
  obtain rfl : l = l₁ := by
    simpa [row, List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) hv
  obtain rfl : l' = l₂ := by
    simpa [row, List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) hw
  simp only [castIso_refl, Iso.refl_hom, Iso.refl_inv, eqToHom_refl, Category.id_comp,
    Category.comp_id] at hG
  have e : G ≫ (rowIso A l').hom = (rowIso A l).hom ≫ π.eval A := by
    rw [hG]; simp
  rw [← appIso_besideRow A τ l', ← appIso_besideRow A τ l]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight_assoc, e]
  simp only [comp_whiskerRight, Category.assoc, Path.eval_besideRow]

/-- A morphism of tails behind a row is the morphism behind the power. -/
theorem listWhiskerLeft_tailIso {τ τ' : List (C × Bool)}
    (G : listObj signedObj τ ⟶ listObj signedObj τ') : ∀ l : List Bool,
    listWhiskerLeft signedObj (row A l) G ≫ (tailIso A τ' l).hom =
      (tailIso A τ l).hom ≫ powBeforeMap A G l.length
  | [] => (Category.comp_id G).trans (Category.id_comp G).symm
  | b :: l => by
    show (signedObj (A, b) ◁ listWhiskerLeft signedObj (row A l) G) ≫
        ((signIso A b).hom ⊗ₘ (tailIso A τ' l).hom) =
      ((signIso A b).hom ⊗ₘ (tailIso A τ l).hom) ≫ A ◁ powBeforeMap A G l.length
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      listWhiskerLeft_tailIso G l, Category.id_comp, Category.comp_id]

omit [FrobeniusObj A] [RightRigidCategory C] in
/-- A transport of powers one longer is one behind a copy. -/
theorem eqToHom_powBefore_succ (R : C) {p q : ℕ} (e : p = q) :
    eqToHom (congrArg (fun n => A ⊗ powBefore A R n) e) =
      A ◁ eqToHom (congrArg (powBefore A R) e) := by
  subst e
  exact (MonoidalCategory.whiskerLeft_id A _).symm

/-- The last signed copy of a row may be counted to the tail. -/
theorem tailIso_snoc (τ : List (C × Bool)) (b : Bool) : ∀ (l : List Bool)
    (h : row A (l ++ [b]) ++ τ = row A l ++ (A, b) :: τ) (e : (l ++ [b]).length = l.length + 1),
    (tailIso A τ (l ++ [b])).hom ≫ eqToHom (congrArg (powBefore A _) e) =
      (castIso signedObj h).hom ≫ (tailIso A ((A, b) :: τ) l).hom ≫
        powBeforeMap A ((signIso A b).hom ▷ listObj signedObj τ) l.length ≫
          (carry A (listObj signedObj τ) l.length).hom
  | [], h, _ => by
    show ((signIso A b).hom ⊗ₘ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ (signIso A b).hom ▷ _ ≫ 𝟙 _
    simp
  | c :: l, h, e => by
    have h' : row A (l ++ [b]) ++ τ = row A l ++ (A, b) :: τ := by simp [row]
    have e' : (l ++ [b]).length = l.length + 1 := by simp
    have ih := tailIso_snoc τ b l h' e'
    rw [show (castIso signedObj h).hom = signedObj (A, c) ◁ (castIso signedObj h').hom from
      castIso_cons signedObj (A, c) h']
    show ((signIso A c).hom ⊗ₘ (tailIso A τ (l ++ [b])).hom) ≫ eqToHom _ =
      signedObj (A, c) ◁ _ ≫ ((signIso A c).hom ⊗ₘ (tailIso A ((A, b) :: τ) l).hom) ≫
        A ◁ powBeforeMap A _ l.length ≫ A ◁ (carry A _ l.length).hom
    erw [eqToHom_powBefore_succ A _ e']
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, ih]

/-- An absorbed end comultiplied into `n` legs before the tail `τ`, and absorbed there. -/
def spreadTail {R : C} (τ : List (C × Bool)) (φ : A ⊗ R ⟶ listObj signedObj τ) :
    ∀ n : ℕ, A ⊗ R ⟶ listObj signedObj (row A (List.replicate n true) ++ τ)
  | 0 => φ
  | n + 1 => Δ[A] ▷ R ≫ (α_ A A R).hom ≫ A ◁ spreadTail τ φ n

/-- The morphism `f` fills its row by the word `w` absorbed by `φ` into the tail `τ`. -/
def Fills {u v : List (C × Bool)} (f : listObj signedObj u ⟶ listObj signedObj v)
    (τ : List (C × Bool)) {m : ℕ} (w : Word (m + 1))
    (φ : A ⊗ listObj signedObj u ⟶ listObj signedObj τ) : Prop :=
  ∃ (l : List Bool) (hv : v = row A l ++ τ) (hm : l.length = m),
    f ≫ (castIso signedObj hv).hom ≫ (tailIso A τ l).hom ≫
      eqToHom (congrArg (powBefore A (listObj signedObj τ)) hm) = w.act φ

variable {A}

/-- A filled row has the length of the word before the tail. -/
theorem Fills.length_eq {u v : List (C × Bool)} {f : listObj signedObj u ⟶ listObj signedObj v}
    {τ : List (C × Bool)} {m : ℕ} {w : Word (m + 1)}
    {φ : A ⊗ listObj signedObj u ⟶ listObj signedObj τ} (h : Fills A f τ w φ) :
    v.length = m + τ.length := by
  obtain ⟨l, hv, hm, -⟩ := h
  simp [hv, hm]

/-- The empty word fills the bottom row. -/
theorem fills_start (u : List (C × Bool)) (φ : A ⊗ listObj signedObj u ⟶ listObj signedObj u)
    (h : η[A] ▷ listObj signedObj u ≫ φ = (λ_ _).hom) :
    Fills A (𝟙 (listObj signedObj u)) u (Word.snoc Word.nil (Step.create 0)) φ := by
  refine ⟨[], rfl, rfl, ?_⟩
  rw [Word.act_create φ h]
  show 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  simp

/-- A filled morphism is determined. -/
theorem Fills.unique {u v : List (C × Bool)} {f f' : listObj signedObj u ⟶ listObj signedObj v}
    {τ : List (C × Bool)} {m : ℕ} {w w' : Word (m + 1)}
    {φ : A ⊗ listObj signedObj u ⟶ listObj signedObj τ} (h : Fills A f τ w φ)
    (h' : Fills A f' τ w' φ) (he : w.eval A = w'.eval A) : f = f' := by
  obtain ⟨l, hv, hm, e⟩ := h
  obtain ⟨l', hv', hm', e'⟩ := h'
  obtain rfl : l = l' := by
    simpa [row, List.map_map, Function.comp_def] using
      congrArg (List.map Prod.snd) (List.append_cancel_right (hv.symm.trans hv'))
  subst hv hm
  have : w.act φ = w'.act φ := by simp only [Word.act, he]
  rw [← this, ← e] at e'
  simpa using e'.symm

/-- **Pieces beside the tail.** -/
theorem Fills.beside {u v v' : List (C × Bool)} {f : listObj signedObj u ⟶ listObj signedObj v}
    {τ : List (C × Bool)} {m q : ℕ} {w : Word (m + 1)}
    {φ : A ⊗ listObj signedObj u ⟶ listObj signedObj τ} (hf : Fills A f τ w φ)
    {l l' : List Bool} (hl : l.length = m) (hl' : l'.length = q) (hv : v = row A l ++ τ)
    (hv' : v' = row A l' ++ τ)
    {G : listObj signedObj (row A l) ⟶ listObj signedObj (row A l')} {π : Path m q}
    (hG : Reads A G (π.eval A)) :
    Fills A (f ≫ (castIso signedObj hv).hom ≫ (appIso signedObj (row A l) τ).hom ≫
      G ▷ listObj signedObj τ ≫ (appIso signedObj (row A l') τ).inv ≫
        (castIso signedObj hv').inv) τ (w.append π.shift) φ := by
  obtain ⟨l₁, hv₁, hm₁, e⟩ := hf
  obtain rfl : l = l₁ := by
    simpa [row, List.map_map, Function.comp_def] using
      congrArg (List.map Prod.snd) (List.append_cancel_right (hv.symm.trans hv₁))
  subst hl hl' hv hv'
  refine ⟨l', rfl, rfl, ?_⟩
  rw [Word.act_append, ← e]
  simp [hG.beside A τ]

/-- A morphism of tails is one behind the filled row. -/
theorem Fills.comp {u v : List (C × Bool)} {f : listObj signedObj u ⟶ listObj signedObj v}
    {τ τ' : List (C × Bool)} {m : ℕ} {w : Word (m + 1)}
    {φ : A ⊗ listObj signedObj u ⟶ listObj signedObj τ} (hf : Fills A f τ w φ) {l : List Bool}
    (hv : v = row A l ++ τ) (G : listObj signedObj τ ⟶ listObj signedObj τ')
    {v' : List (C × Bool)} (hv' : v' = row A l ++ τ') :
    Fills A (f ≫ (castIso signedObj hv).hom ≫ listWhiskerLeft signedObj (row A l) G ≫
      (castIso signedObj hv').inv) τ' w (φ ≫ G) := by
  obtain ⟨l₁, hv₁, hm, e⟩ := hf
  obtain rfl : l = l₁ := by
    simpa [row, List.map_map, Function.comp_def] using
      congrArg (List.map Prod.snd) (List.append_cancel_right (hv.symm.trans hv₁))
  subst hm hv hv'
  refine ⟨l, rfl, rfl, ?_⟩
  rw [Word.act_comp, ← e]
  simp [listWhiskerLeft_tailIso A G l]

/-- **A coupon on the tail** with `n` legs before the line splits the last end. -/
theorem Fills.exists_line {u v : List (C × Bool)} {τ : List (C × Bool)}
    {f : listObj signedObj u ⟶ listObj signedObj v}
    {φ : A ⊗ listObj signedObj u ⟶ listObj signedObj τ} :
    ∀ (n : ℕ) {m : ℕ} {w : Word (m + 1)}
      (_ : Fills A f (row A (List.replicate n true) ++ τ) w (spreadTail A τ φ n)),
    ∃ w' : Word (m + n + 1), Fills A f τ w' φ ∧
      ∀ (α xs : List Bool) (b : Bool) (T : Col (m + n + 1)) (S : Col (m + 1)),
        α.length = m → xs.length = n → List.ofFn (ofCol T) = α ++ xs ++ [b] →
        List.ofFn (ofCol S) = α ++ [b] →
          w'.count T = if ∀ x ∈ xs, x = b then w.count S else 0
  | 0, m, w, hf => by
    refine ⟨w, hf, fun α xs b T S _ hxs hT hS => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 hxs
    rw [List.append_nil] at hT
    rw [if_pos (by simp)]
    exact congrArg w.count (ofFn_ofCol_injective (hT.trans hS.symm))
  | n + 1, m, w, hf => by
    obtain ⟨l, hv, hm, e⟩ := hf
    have hv' : v = row A (l ++ [true]) ++ (row A (List.replicate n true) ++ τ) := by
      rw [hv]; simp [row, List.replicate_succ]
    have hfill : Fills A f (row A (List.replicate n true) ++ τ)
        (Word.snoc w (Step.lastSplit m)) (spreadTail A τ φ n) := by
      refine ⟨l ++ [true], hv', by simp [hm], ?_⟩
      subst hm
      rw [Word.act_lastSplit']
      erw [tailIso_snoc A _ true l (by simp [row]) (by simp)]
      rw [show (signIso A true).hom ▷ listObj signedObj (row A (List.replicate n true) ++ τ) = 𝟙 _
        from id_whiskerRight _ _]
      erw [powBeforeMap_id, Category.id_comp]
      erw [← e]
      simp only [castIso_hom_trans_assoc, eqToHom_refl, Category.comp_id]
      exact ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) (Category.assoc _ _ _))).symm
    obtain ⟨w', hw', hc⟩ := Fills.exists_line n hfill
    have key : ∀ {p q : ℕ} (_ : p = q) (w₀ : Word (p + 1)), Fills A f τ w₀ φ →
        ∃ w₁ : Word (q + 1), Fills A f τ w₁ φ ∧ ∀ (T : Col (q + 1)) (T₀ : Col (p + 1)),
          List.ofFn (ofCol T) = List.ofFn (ofCol T₀) → w₁.count T = w₀.count T₀ := by
      rintro p _ rfl w₀ h₀
      exact ⟨w₀, h₀, fun T T₀ e => congrArg w₀.count (ofFn_ofCol_injective e)⟩
    obtain ⟨w₁, hw₁, hcount⟩ := key (show m + 1 + n = m + (n + 1) by omega) w' hw'
    refine ⟨w₁, hw₁, fun α xs b T S hα hxs hT hS => ?_⟩
    obtain ⟨a, xs, rfl⟩ := List.exists_cons_of_length_eq_add_one hxs
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hxs
    have hlen : ∀ (k : List Bool) {p : ℕ}, k.length = p →
        ∃ T₀ : Col p, List.ofFn (ofCol T₀) = k := by
      rintro k _ rfl
      exact ⟨toCol k.get, by rw [ofCol_toCol, List.ofFn_get]⟩
    obtain ⟨T₀, hT₀⟩ := hlen (α ++ [a] ++ xs ++ [b]) (p := m + 1 + n + 1) (by simp [hα, hxs]; omega)
    obtain ⟨S₀, hS₀⟩ := hlen (α ++ [a] ++ [b]) (p := m + 1 + 1) (by simp [hα])
    obtain ⟨S₁, hS₁⟩ := hlen (α ++ [a]) (p := m + 1) (by simp [hα])
    rw [hcount T T₀ (hT.trans (by rw [hT₀]; simp)),
      hc (α ++ [a]) xs b T₀ S₀ (by simp [hα]) hxs hT₀ hS₀,
      count_lastSplit_list w α a b S₀ hS₀ S₁ hS₁]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, ofFn_ofCol_injective (hS₁.trans hS.symm)]
      simp
    · simp [hab]

end DefectTQFT.FrobeniusNetwork

end
