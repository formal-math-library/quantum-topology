/-
Words whose last end is absorbed by an action.
-/
import Canon.Lemmas.DefectTQFT.FRS.ModuleNetwork
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Path

/-!
# Words absorbed by an action

A word of pieces whose top row has one point more than needed gives, with a morphism `A ⊗ R ⟶ L`,
a morphism from `R` to the row before `L`: the last point is absorbed.  Pieces on the other
points, a vertex on the line of `L` and a morphism after the line all act on the word or on the
morphism.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.powBefore`: copies of the object before another one.
* `DefectTQFT.FrobeniusNetwork.Step.shift`, `DefectTQFT.FrobeniusNetwork.Path.shift`: pieces
  beside one more point on the right.
* `DefectTQFT.FrobeniusNetwork.Word.act`: the absorbed morphism.

## Main results

* `DefectTQFT.FrobeniusNetwork.Word.act_append`: pieces beside the line.
* `DefectTQFT.FrobeniusNetwork.Word.act_comp`: a morphism after the line.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj

noncomputable section

namespace DefectTQFT.FrobeniusNetwork

/-- A piece beside one more point on the right. -/
def Step.shift : ∀ {p q : ℕ}, Step p q → Step (p + 1) (q + 1)
  | _, _, .create n => .create (n + 1)
  | _, _, .delete n => .delete (n + 1)
  | _, _, .split n => .split (n + 1)
  | _, _, .merge n => .merge (n + 1)
  | _, _, .cons s => .cons s.shift

/-- A path beside one more point on the right. -/
def Path.shift {p : ℕ} : ∀ {q : ℕ}, Path p q → Path (p + 1) (q + 1)
  | _, .nil => .nil
  | _, .snoc π s => .snoc π.shift s.shift

/-- The last point of a row split into two. -/
def Step.lastSplit : ∀ m : ℕ, Step (m + 1) (m + 1 + 1)
  | 0 => .split 0
  | m + 1 => .cons (Step.lastSplit m)

/-- A colouring with one more colour on the right. -/
def Col.snoc : ∀ {n : ℕ}, Col n → Bool → Col (n + 1)
  | 0, _, b => (b, ())
  | _ + 1, (a, t), b => (a, Col.snoc t b)

theorem Col.exists_eq_snoc : ∀ {n : ℕ} (t : Col (n + 1)), ∃ s b, t = Col.snoc s b
  | 0, (b, ()) => ⟨(), b, rfl⟩
  | _ + 1, (a, t) => by
    obtain ⟨s, b, rfl⟩ := Col.exists_eq_snoc t
    exact ⟨(a, s), b, rfl⟩

/-- A piece keeps the colour of the point beside it. -/
theorem Step.count_shift : ∀ {p q : ℕ} (s : Step p q) (F : Col (p + 1) → ℕ) (t : Col q) (b : Bool),
    s.shift.count F (Col.snoc t b) = s.count (fun u => F (Col.snoc u b)) t
  | _, _, .create _, _, (_, _), _ => rfl
  | _, _, .delete _, _, _, _ => rfl
  | _, _, .split _, _, (_, _, _), _ => rfl
  | _, _, .merge _, _, (_, _), _ => rfl
  | _, _, .cons s, F, (a, t), b => Step.count_shift s (fun u => F (a, u)) t b

/-- A path keeps the colour of the point beside it. -/
theorem Path.count_shift {p : ℕ} : ∀ {q : ℕ} (π : Path p q) (F : Col (p + 1) → ℕ) (t : Col q)
    (b : Bool), π.shift.count F (Col.snoc t b) = π.count (fun u => F (Col.snoc u b)) t
  | _, .nil, _, _, _ => rfl
  | _, .snoc π s, F, t, b => by
    show s.shift.count (π.shift.count F) (Col.snoc t b) = _
    rw [Step.count_shift, funext fun u => Path.count_shift π F u b]
    rfl

/-- The split of the last point gives its colour to both parts. -/
theorem Step.count_lastSplit : ∀ {m : ℕ} (F : Col (m + 1) → ℕ) (t : Col m) (a b : Bool),
    (Step.lastSplit m).count F (Col.snoc (Col.snoc t a) b) =
      if a = b then F (Col.snoc t a) else 0
  | 0, _, (), _, _ => rfl
  | _ + 1, F, (c, t), a, b => Step.count_lastSplit (fun u => F (c, u)) t a b

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C)

/-- The row of `n` copies of `A` before `R`. -/
def powBefore (R : C) : ℕ → C
  | 0 => R
  | n + 1 => A ⊗ powBefore R n

/-- A morphism behind a row. -/
def powBeforeMap {R R' : C} (φ : R ⟶ R') : ∀ n : ℕ, powBefore A R n ⟶ powBefore A R' n
  | 0 => φ
  | n + 1 => A ◁ powBeforeMap φ n

theorem powBeforeMap_comp {R R' R'' : C} (φ : R ⟶ R') (χ : R' ⟶ R'') :
    ∀ n, powBeforeMap A (φ ≫ χ) n = powBeforeMap A φ n ≫ powBeforeMap A χ n
  | 0 => rfl
  | n + 1 => by
    show A ◁ powBeforeMap A (φ ≫ χ) n = A ◁ _ ≫ A ◁ _
    rw [powBeforeMap_comp φ χ n, MonoidalCategory.whiskerLeft_comp]

/-- The last copy of the row joined to what stands behind. -/
def carry (R : C) : ∀ n : ℕ, powBefore A (A ⊗ R) n ≅ powBefore A R (n + 1)
  | 0 => Iso.refl _
  | n + 1 => whiskerLeftIso A (carry R n)

/-- A tensor power beside `R`, with its last copy joined to `R`. -/
def lastOut (R : C) : ∀ n : ℕ, pow A (n + 1) ⊗ R ⟶ powBefore A (A ⊗ R) n
  | 0 => (ρ_ A).hom ▷ R
  | n + 1 => (α_ A (pow A (n + 1)) R).hom ≫ A ◁ lastOut R n

variable [FrobeniusObj A]

/-- The morphism of a piece on a row before `R`. -/
def Step.evalBefore (R : C) : ∀ {p q : ℕ}, Step p q → (powBefore A R p ⟶ powBefore A R q)
  | _, _, .create n => (λ_ (powBefore A R n)).inv ≫ η[A] ▷ powBefore A R n
  | _, _, .delete n => ε[A] ▷ powBefore A R n ≫ (λ_ (powBefore A R n)).hom
  | _, _, .split n => Δ[A] ▷ powBefore A R n ≫ (α_ A A (powBefore A R n)).hom
  | _, _, .merge n => (α_ A A (powBefore A R n)).inv ≫ μ[A] ▷ powBefore A R n
  | _, _, .cons s => A ◁ s.evalBefore R

/-- The morphism of a path on a row before `R`. -/
def Path.evalBefore (R : C) {p : ℕ} : ∀ {q : ℕ}, Path p q → (powBefore A R p ⟶ powBefore A R q)
  | _, .nil => 𝟙 _
  | _, .snoc π s => π.evalBefore R ≫ s.evalBefore A R

/-- Pieces commute with what happens behind the row. -/
theorem Step.evalBefore_naturality {R R' : C} (φ : R ⟶ R') : ∀ {p q : ℕ} (s : Step p q),
    s.evalBefore A R ≫ powBeforeMap A φ q = powBeforeMap A φ p ≫ s.evalBefore A R'
  | _, _, .create n => by
    show ((λ_ _).inv ≫ η[A] ▷ _) ≫ A ◁ powBeforeMap A φ n = _ ≫ (λ_ _).inv ≫ η[A] ▷ _
    rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]
  | _, _, .delete n => by
    show (ε[A] ▷ _ ≫ (λ_ _).hom) ≫ powBeforeMap A φ n = A ◁ _ ≫ ε[A] ▷ _ ≫ (λ_ _).hom
    rw [Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc]
  | _, _, .split n => by
    show (Δ[A] ▷ _ ≫ (α_ A A _).hom) ≫ A ◁ A ◁ powBeforeMap A φ n =
      A ◁ powBeforeMap A φ n ≫ Δ[A] ▷ _ ≫ (α_ A A _).hom
    rw [Category.assoc, ← associator_naturality_right, ← whisker_exchange_assoc]
  | _, _, .merge n => by
    show ((α_ A A _).inv ≫ μ[A] ▷ _) ≫ A ◁ powBeforeMap A φ n =
      A ◁ A ◁ powBeforeMap A φ n ≫ (α_ A A _).inv ≫ μ[A] ▷ _
    rw [Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc]
  | _, _, .cons s => by
    show A ◁ _ ≫ A ◁ _ = A ◁ _ ≫ A ◁ _
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      Step.evalBefore_naturality φ s]

/-- Paths commute with what happens behind the row. -/
theorem Path.evalBefore_naturality {R R' : C} (φ : R ⟶ R') {p : ℕ} : ∀ {q : ℕ} (π : Path p q),
    π.evalBefore A R ≫ powBeforeMap A φ q = powBeforeMap A φ p ≫ π.evalBefore A R'
  | _, .nil => by simp [Path.evalBefore]
  | _, .snoc π s => by
    show (_ ≫ _) ≫ _ = _ ≫ (_ ≫ _)
    rw [Category.assoc, Step.evalBefore_naturality, ← Category.assoc,
      Path.evalBefore_naturality φ π, Category.assoc]

/-- A piece beside one more point is the piece before that point and `R`. -/
theorem Step.eval_shift_lastOut (R : C) : ∀ {p q : ℕ} (s : Step p q),
    s.shift.eval A ▷ R ≫ lastOut A R q = lastOut A R p ≫ s.evalBefore A (A ⊗ R)
  | _, _, .create n => by
    show ((λ_ _).inv ≫ η[A] ▷ _) ▷ R ≫ (α_ A (pow A (n + 1)) R).hom ≫ A ◁ lastOut A R n =
      lastOut A R n ≫ (λ_ _).inv ≫ η[A] ▷ _
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange]
    monoidal
  | _, _, .delete n => by
    show (ε[A] ▷ _ ≫ (λ_ _).hom) ▷ R ≫ lastOut A R n =
      ((α_ A (pow A (n + 1)) R).hom ≫ A ◁ lastOut A R n) ≫ ε[A] ▷ _ ≫ (λ_ _).hom
    rw [Category.assoc, whisker_exchange_assoc, leftUnitor_naturality]
    monoidal
  | _, _, .split n => by
    show (Δ[A] ▷ _ ≫ (α_ A A _).hom) ▷ R ≫ (α_ A _ R).hom ≫
        A ◁ ((α_ A (pow A (n + 1)) R).hom ≫ A ◁ lastOut A R n) =
      ((α_ A (pow A (n + 1)) R).hom ≫ A ◁ lastOut A R n) ≫ Δ[A] ▷ _ ≫ (α_ A A _).hom
    rw [Category.assoc, whisker_exchange_assoc, associator_naturality_right]
    monoidal
  | _, _, .merge n => by
    show ((α_ A A _).inv ≫ μ[A] ▷ _) ▷ R ≫ (α_ A (pow A (n + 1)) R).hom ≫ A ◁ lastOut A R n =
      ((α_ A _ R).hom ≫ A ◁ ((α_ A (pow A (n + 1)) R).hom ≫ A ◁ lastOut A R n)) ≫
        (α_ A A _).inv ≫ μ[A] ▷ _
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      associator_inv_naturality_right_assoc, whisker_exchange]
    monoidal
  | p + 1, q + 1, .cons s => by
    show (A ◁ s.shift.eval A) ▷ R ≫ (α_ A _ R).hom ≫ A ◁ lastOut A R q =
      ((α_ A _ R).hom ≫ A ◁ lastOut A R p) ≫ A ◁ s.evalBefore A (A ⊗ R)
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Step.eval_shift_lastOut R s, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- A path beside one more point is the path before that point and `R`. -/
theorem Path.eval_shift_lastOut (R : C) {p : ℕ} : ∀ {q : ℕ} (π : Path p q),
    π.shift.eval A ▷ R ≫ lastOut A R q = lastOut A R p ≫ π.evalBefore A (A ⊗ R)
  | _, .nil => by simp [Path.shift, Path.eval, Path.evalBefore]
  | _, .snoc π s => by
    show (π.shift.eval A ≫ s.shift.eval A) ▷ R ≫ _ = _ ≫ (_ ≫ _)
    rw [comp_whiskerRight, Category.assoc, Step.eval_shift_lastOut, ← Category.assoc,
      Path.eval_shift_lastOut R π, Category.assoc]

/-- The split of the last point. -/
theorem Step.eval_lastSplit_lastOut (R : C) : ∀ m : ℕ,
    (Step.lastSplit m).eval A ▷ R ≫ lastOut A R (m + 1) =
      lastOut A R m ≫ powBeforeMap A (Δ[A] ▷ R ≫ (α_ A A R).hom) m ≫ (carry A (A ⊗ R) m).hom
  | 0 => by
    show (Δ[A] ▷ 𝟙_ C ≫ (α_ A A (𝟙_ C)).hom) ▷ R ≫ (α_ A (A ⊗ 𝟙_ C) R).hom ≫ A ◁ (ρ_ A).hom ▷ R =
      (ρ_ A).hom ▷ R ≫ (Δ[A] ▷ R ≫ (α_ A A R).hom) ≫ 𝟙 _
    monoidal
  | m + 1 => by
    show (A ◁ (Step.lastSplit m).eval A) ▷ R ≫ (α_ A _ R).hom ≫ A ◁ lastOut A R (m + 1) =
      ((α_ A _ R).hom ≫ A ◁ lastOut A R m) ≫
        A ◁ powBeforeMap A (Δ[A] ▷ R ≫ (α_ A A R).hom) m ≫ A ◁ (carry A (A ⊗ R) m).hom
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Step.eval_lastSplit_lastOut R m]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

variable {A}

/-- The morphism of a word whose last point is absorbed by `φ`. -/
def Word.act {m : ℕ} (w : Word (m + 1)) {R L : C} (φ : A ⊗ R ⟶ L) : R ⟶ powBefore A L m :=
  (λ_ R).inv ≫ w.eval A ▷ R ≫ lastOut A R m ≫ powBeforeMap A φ m

/-- **Pieces beside the line.** -/
theorem Word.act_append {p q : ℕ} (w : Word (p + 1)) (π : Path p q) {R L : C} (φ : A ⊗ R ⟶ L) :
    (w.append π.shift).act φ = w.act φ ≫ π.evalBefore A L := by
  simp only [Word.act, Word.eval_append, comp_whiskerRight, Category.assoc,
    reassoc_of% (Path.eval_shift_lastOut A R π), Path.evalBefore_naturality]

/-- **A morphism after the line.** -/
theorem Word.act_comp {m : ℕ} (w : Word (m + 1)) {R L L' : C} (φ : A ⊗ R ⟶ L) (χ : L ⟶ L') :
    w.act (φ ≫ χ) = w.act φ ≫ powBeforeMap A χ m := by
  simp only [Word.act, powBeforeMap_comp, Category.assoc]

omit [FrobeniusObj A] in
/-- The last copy joined commutes with what happens behind it. -/
theorem carry_naturality {L L' : C} (χ : L ⟶ L') : ∀ n : ℕ,
    powBeforeMap A (A ◁ χ) n ≫ (carry A L' n).hom =
      (carry A L n).hom ≫ powBeforeMap A χ (n + 1)
  | 0 => (Category.comp_id _).trans (Category.id_comp _).symm
  | n + 1 => by
    show A ◁ _ ≫ A ◁ _ = A ◁ _ ≫ A ◁ _
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      carry_naturality χ n]

/-- The word of the unit acts as the identity. -/
theorem Word.act_create {M : C} (φ : A ⊗ M ⟶ M) (h : η[A] ▷ M ≫ φ = (λ_ M).hom) :
    (Word.snoc Word.nil (Step.create 0)).act φ = 𝟙 M := by
  show (λ_ M).inv ≫ (𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).inv ≫ η[A] ▷ 𝟙_ C) ▷ M ≫ (ρ_ A).hom ▷ M ≫ φ = _
  rw [Category.id_comp, ← comp_whiskerRight_assoc, Category.assoc, rightUnitor_naturality,
    ← unitors_equal, Iso.inv_hom_id_assoc, h, Iso.inv_hom_id]

/-- The action on a module with a further object on its right. -/
def actBeside (A : C) [FrobeniusObj A] (M U : C) [ModObj A M] : A ⊗ (M ⊗ U) ⟶ M ⊗ U :=
  (α_ A M U).inv ≫ γ[A, M] ▷ U

/-- A vertex slides along the action beside a further object. -/
theorem actBeside_comp_coaction (A : C) [FrobeniusObj A] (M U : C) [ModObj A M] :
    actBeside A M U ≫ coaction A M ▷ U ≫ (α_ A M U).hom =
      Δ[A] ▷ (M ⊗ U) ≫ (α_ A A (M ⊗ U)).hom ≫ A ◁ actBeside A M U := by
  rw [actBeside, Category.assoc, ← comp_whiskerRight_assoc, action_comp_coaction]
  monoidal

end DefectTQFT.FrobeniusNetwork
