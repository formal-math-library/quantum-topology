/-
Charts of words in an endomorphism and its inverse by integral powers.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.IntPowers
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Words of twists as powers

A word in an endomorphism `R` and an inverse `L` has a chart to the power of its degree, given
isomorphisms of the letters with the powers `1` and `-1`. The charts turn concatenation into the
sum of exponents and do not see the removal of an adjacent pair of opposite letters by the
cancellation which the powers induce. Conversely any adjoint pair of cancellations is induced by
suitable powers.

## Main definitions

* `CobordismLow.IntPowers.word`, `CobordismLow.IntPowers.degree`: words and their degrees.
* `CobordismLow.IntPowers.chart`: the chart of a word.
* `CobordismLow.IntPowers.cancel`: the induced cancellation of opposite letters.

## Main results

* `CobordismLow.IntPowers.chart_append`: charts are multiplicative.
* `CobordismLow.IntPowers.chart_removePair`: cancellations do not move the charts.
* `CobordismLow.IntPowers.exists_cancel_eq`: powers inducing given cancellations exist.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow.IntPowers

variable {B : Type u} [Bicategory.{w, v} B] {P : B}

section Words

variable (R L : P ⟶ P)

/-- A letter: the endomorphism or its inverse. -/
def letter : Bool → (P ⟶ P)
  | true => R
  | false => L

/-- The exponent of a letter. -/
def sign : Bool → ℤ
  | true => 1
  | false => -1

/-- The degree of a word: the sum of the exponents. -/
def degree : List Bool → ℤ
  | [] => 0
  | x :: w => sign x + degree w

/-- The degree of a concatenation is the sum. -/
theorem degree_append (w w' : List Bool) : degree (w ++ w') = degree w + degree w' := by
  induction w with
  | nil => exact (Int.zero_add _).symm
  | cons x w ih =>
    change sign x + degree (w ++ w') = sign x + degree w + degree w'
    rw [ih, Int.add_assoc]

/-- The degree of a block. -/
theorem degree_replicate (n : ℕ) (b : Bool) :
    degree (List.replicate n b) = (n : ℤ) * sign b := by
  induction n with
  | zero => simp [degree]
  | succ n ih => rw [List.replicate_succ, degree, ih, Int.natCast_succ, Int.add_mul]; omega

/-- Opposite letters have opposite exponents. -/
theorem sign_add_sign_not (x : Bool) : sign x + sign (!x) = 0 := by
  cases x <;> simp [sign]

/-- Removing an adjacent pair of opposite letters keeps the degree. -/
theorem degree_removePair (x : Bool) (w w' : List Bool) :
    degree (w ++ x :: (!x) :: w') = degree (w ++ w') := by
  rw [degree_append, degree_append]
  change _ + (sign x + (sign (!x) + degree w')) = _
  rw [← Int.add_assoc (sign x), sign_add_sign_not, Int.zero_add]

/-- The composite of the letters of a word. -/
abbrev word : List Bool → (P ⟶ P) := endWord (letter R L)

/-- The composite of two words is that of their concatenation. -/
abbrev wordAppend : ∀ w w' : List Bool, word R L w ≫ word R L w' ≅ word R L (w ++ w') :=
  endWordAppend (letter R L)

variable {R L}

/-- An adjacent pair of opposite letters removed from a word by given cancellations. -/
def removePair {x : Bool} (c : letter R L x ≫ letter R L (!x) ≅ 𝟙 P) (w' : List Bool) :
    ∀ w : List Bool, word R L (w ++ x :: (!x) :: w') ≅ word R L (w ++ w')
  | [] => (α_ _ _ _).symm ≪≫ whiskerRightIso c _ ≪≫ λ_ _
  | y :: w => whiskerLeftIso (letter R L y) (removePair c w' w)

end Words

variable (W : IntPowers P)

/-- One more factor in front of a multiplicative chart. -/
theorem step_append {p q q' pq t s : ℤ} {A C D E : P ⟶ P} (f : A ⟶ W.pow p) (g : C ⟶ W.pow q)
    (g' : D ⟶ W.pow q') (k : C ≫ D ⟶ E) (g'' : E ⟶ W.pow t) (hpq : p + q = pq)
    (h : pq + q' = s) (ht : q + q' = t) (h' : p + t = s)
    (ih : g ▷ D ≫ W.pow q ◁ g' ≫ (W.add ht).hom = k ≫ g'') :
    (f ▷ C ≫ W.pow p ◁ g ≫ (W.add hpq).hom) ▷ D ≫ W.pow pq ◁ g' ≫ (W.add h).hom =
      ((α_ A C D).hom ≫ A ◁ k) ≫ f ▷ E ≫ W.pow p ◁ g'' ≫ (W.add h').hom :=
  calc _ = f ▷ C ▷ D ⊗≫ W.pow p ◁ g ▷ D ⊗≫
        ((W.add hpq).hom ▷ D ≫ W.pow pq ◁ g') ≫ (W.add h).hom := by bicategory
    _ = f ▷ C ▷ D ⊗≫ W.pow p ◁ (g ▷ D ≫ W.pow q ◁ g') ⊗≫
        ((W.add hpq).hom ▷ W.pow q' ≫ (W.add h).hom) := by rw [← whisker_exchange]; bicategory
    _ = f ▷ C ▷ D ⊗≫ W.pow p ◁ (g ▷ D ≫ W.pow q ◁ g' ≫ (W.add ht).hom) ⊗≫ (W.add h').hom := by
        rw [W.add_assoc hpq h ht h']; bicategory
    _ = 𝟙 _ ⊗≫ (f ▷ (C ≫ D) ≫ W.pow p ◁ k) ⊗≫ W.pow p ◁ g'' ⊗≫ (W.add h').hom := by
        rw [ih]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- An equal exponent in the second factor. -/
theorem whiskerLeft_eqToHom_add {p q q' s s' : ℤ} (e : q = q') (e' : s = s') (h : p + q = s)
    (h' : p + q' = s') : W.pow p ◁ eqToHom (congrArg W.pow e) ≫ (W.add h').hom =
      (W.add h).hom ≫ eqToHom (congrArg W.pow e') := by
  subst e e'
  simp

/-- The power zero in front, between any exponents. -/
theorem add_zero_left {p q s : ℤ} (hp : p = 0) (h : p + q = s) :
    (W.add h).hom = (eqToHom (congrArg W.pow hp) ≫ W.zero.hom) ▷ W.pow q ≫ (λ_ _).hom ≫
      eqToHom (congrArg W.pow (show q = s by omega)) := by
  subst hp
  obtain rfl : q = s := by omega
  simpa using W.zero_add q

variable {R L : P ⟶ P} (r : R ≅ W.pow 1) (l : L ≅ W.pow (-1))

/-- A letter as a power. -/
def letterChart : ∀ x : Bool, letter R L x ≅ W.pow (sign x)
  | true => r
  | false => l

/-- The chart of a word by the power of its degree. -/
def chart : ∀ w : List Bool, word R L w ≅ W.pow (degree w)
  | [] => W.zero.symm
  | x :: w => whiskerRightIso (W.letterChart r l x) _ ≪≫ whiskerLeftIso _ (chart w) ≪≫ W.add rfl

/-- Opposite letters cancel through the powers. -/
def cancel (x : Bool) : letter R L x ≫ letter R L (!x) ≅ 𝟙 P :=
  whiskerRightIso (W.letterChart r l x) _ ≪≫ whiskerLeftIso _ (W.letterChart r l (!x)) ≪≫
    W.add (sign_add_sign_not x) ≪≫ W.zero

/-- Charts turn concatenation into addition of exponents. -/
theorem chart_append : ∀ (w w' : List Bool) (h : degree w + degree w' = degree (w ++ w')),
    (W.chart r l w).hom ▷ word R L w' ≫ W.pow (degree w) ◁ (W.chart r l w').hom ≫ (W.add h).hom =
      (wordAppend R L w w').hom ≫ (W.chart r l (w ++ w')).hom
  | [], w', h => by
    change W.zero.inv ▷ word R L w' ≫ W.pow 0 ◁ (W.chart r l w').hom ≫
        (W.add (Int.zero_add _)).hom = (λ_ _).hom ≫ (W.chart r l w').hom
    rw [W.zero_add, whisker_exchange_assoc, inv_hom_whiskerRight_assoc, leftUnitor_naturality]
  | x :: w, w', h => W.step_append (W.letterChart r l x).hom _ _ _ _ rfl h
    (degree_append w w').symm rfl (chart_append w w' _)

/-- Removing a pair of opposite letters by its cancellation does not move the charts. -/
theorem chart_removePair (x : Bool) (w' : List Bool) : ∀ w : List Bool,
    (removePair (W.cancel r l x) w' w).hom ≫ (W.chart r l (w ++ w')).hom =
      (W.chart r l (w ++ x :: (!x) :: w')).hom ≫
        eqToHom (congrArg W.pow (degree_removePair x w w'))
  | [] => by
    have e : degree w' = sign x + (sign (!x) + degree w') := by
      rw [← Int.add_assoc, sign_add_sign_not, Int.zero_add]
    change ((α_ _ _ _).inv ≫ ((W.letterChart r l x).hom ▷ _ ≫
        W.pow (sign x) ◁ (W.letterChart r l (!x)).hom ≫ (W.add (sign_add_sign_not x)).hom ≫
          W.zero.hom) ▷ word R L w' ≫ (λ_ _).hom) ≫ (W.chart r l w').hom =
      ((W.letterChart r l x).hom ▷ _ ≫ W.pow (sign x) ◁ ((W.letterChart r l (!x)).hom ▷ _ ≫
        W.pow (sign (!x)) ◁ (W.chart r l w').hom ≫ (W.add rfl).hom) ≫ (W.add rfl).hom) ≫
          eqToHom (congrArg W.pow e.symm)
    symm
    calc _ = 𝟙 _ ⊗≫ (W.letterChart r l x).hom ▷ (letter R L (!x) ≫ word R L w') ⊗≫
          W.pow (sign x) ◁ (W.letterChart r l (!x)).hom ▷ word R L w' ⊗≫
            (W.pow (sign x) ≫ W.pow (sign (!x))) ◁ (W.chart r l w').hom ≫
              ((α_ _ _ _).hom ≫ W.pow (sign x) ◁ (W.add (rfl : sign (!x) + degree w' = _)).hom ≫
                (W.add rfl).hom) ≫ eqToHom (congrArg W.pow e.symm) := by bicategory
      _ = 𝟙 _ ⊗≫ (W.letterChart r l x).hom ▷ (letter R L (!x) ≫ word R L w') ⊗≫
          W.pow (sign x) ◁ (W.letterChart r l (!x)).hom ▷ word R L w' ⊗≫
            ((W.pow (sign x) ≫ W.pow (sign (!x))) ◁ (W.chart r l w').hom ≫
              ((W.add (sign_add_sign_not x)).hom ≫ W.zero.hom) ▷ W.pow (degree w')) ≫
                (λ_ _).hom := by
          rw [← W.add_assoc (sign_add_sign_not x)
            (show 0 + degree w' = sign x + (sign (!x) + degree w') by rw [← e, Int.zero_add]),
            W.add_zero_left rfl]
          simp [bicategoricalComp]
      _ = _ := by rw [whisker_exchange]; simp [bicategoricalComp]
  | y :: w => by
    have ih := chart_removePair x w' w
    change letter R L y ◁ (removePair (W.cancel r l x) w' w).hom ≫
        (W.letterChart r l y).hom ▷ _ ≫ W.pow (sign y) ◁ (W.chart r l (w ++ w')).hom ≫
          (W.add rfl).hom =
      ((W.letterChart r l y).hom ▷ _ ≫
        W.pow (sign y) ◁ (W.chart r l (w ++ x :: (!x) :: w')).hom ≫ (W.add rfl).hom) ≫ _
    rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, ih, whiskerLeft_comp, Category.assoc,
      W.whiskerLeft_eqToHom_add (degree_removePair x w w')
        (congrArg (sign y + ·) (degree_removePair x w w')) rfl rfl]
    exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm

/-- The two cancellations induced by powers satisfy the triangle. -/
theorem cancel_triangle :
    (W.cancel r l true).hom ▷ R ≫ (λ_ R).hom =
      (α_ R L R).hom ≫ R ◁ (W.cancel r l false).hom ≫ (ρ_ R).hom := by
  have h₁ : (1 : ℤ) + -1 = 0 := rfl
  have h₂ : (-1 : ℤ) + 1 = 0 := rfl
  have key : (W.add h₁).hom ▷ W.pow 1 ≫ W.zero.hom ▷ W.pow 1 ≫ (λ_ _).hom =
      (α_ _ _ _).hom ≫ W.pow 1 ◁ (W.add h₂).hom ≫ W.pow 1 ◁ W.zero.hom ≫ (ρ_ _).hom := by
    rw [← W.zero_add 1, W.add_assoc h₁ (Int.zero_add 1) h₂ (Int.add_zero 1), W.add_zero 1]
  refine (cancel_mono r.hom).1 ?_
  change ((r.hom ▷ L ≫ W.pow 1 ◁ l.hom ≫ (W.add h₁).hom ≫ W.zero.hom) ▷ R ≫ (λ_ R).hom) ≫ r.hom =
    ((α_ R L R).hom ≫ R ◁ (l.hom ▷ R ≫ W.pow (-1) ◁ r.hom ≫ (W.add h₂).hom ≫ W.zero.hom) ≫
      (ρ_ R).hom) ≫ r.hom
  calc _ = 𝟙 _ ⊗≫ r.hom ▷ L ▷ R ⊗≫ W.pow 1 ◁ l.hom ▷ R ⊗≫
        (((W.add h₁).hom ≫ W.zero.hom) ▷ R ≫ 𝟙 P ◁ r.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ r.hom ▷ L ▷ R ⊗≫ W.pow 1 ◁ l.hom ▷ R ⊗≫
        (W.pow 1 ≫ W.pow (-1)) ◁ r.hom ⊗≫
          ((W.add h₁).hom ▷ W.pow 1 ≫ W.zero.hom ▷ W.pow 1 ≫ (λ_ _).hom) := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (r.hom ▷ (L ≫ R) ≫ W.pow 1 ◁ (l.hom ▷ R ≫ W.pow (-1) ◁ r.hom ≫
          (W.add h₂).hom ≫ W.zero.hom)) ⊗≫ 𝟙 _ := by
        rw [key]; bicategory
    _ = 𝟙 _ ⊗≫ R ◁ (l.hom ▷ R ≫ W.pow (-1) ◁ r.hom ≫ (W.add h₂).hom ≫ W.zero.hom) ⊗≫
        r.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by bicategory

/-- An adjoint pair of cancellations of two endomorphisms is induced by powers with charts of the
letters. -/
theorem exists_cancel_eq (u : R ≫ L ≅ 𝟙 P) (v : L ≫ R ≅ 𝟙 P)
    (h : u.hom ▷ R ≫ (λ_ R).hom = (α_ R L R).hom ≫ R ◁ v.hom ≫ (ρ_ R).hom) :
    ∃ (W : IntPowers P) (r : R ≅ W.pow 1) (l : L ≅ W.pow (-1)),
      W.cancel r l true = u ∧ W.cancel r l false = v := by
  obtain ⟨W, ⟨r₀⟩, -⟩ := exists_of_weakInverse ⟨u.symm, v⟩
  have := Canon.HomFunctor.isEquivalence_precomp (Canon.WeakInverse.mk u.symm v) P
  let c : R ≫ W.pow (-1) ≅ 𝟙 P :=
    whiskerRightIso r₀.symm _ ≪≫ W.add (show (1 : ℤ) + -1 = 0 from rfl) ≪≫ W.zero
  let l : L ≅ W.pow (-1) := (precomp P R).preimageIso (u ≪≫ c.symm)
  have hu : W.cancel r₀.symm l true = u := by
    ext
    change r₀.inv ▷ L ≫ W.pow 1 ◁ l.hom ≫ (W.add (sign_add_sign_not true)).hom ≫ W.zero.hom = _
    rw [← whisker_exchange_assoc,
      show R ◁ l.hom = (u ≪≫ c.symm).hom from (precomp P R).map_preimage _]
    change (u ≪≫ c.symm).hom ≫ c.hom = u.hom
    simp
  refine ⟨W, r₀.symm, l, hu, ?_⟩
  ext
  refine (precomp P R).map_injective ?_
  change R ◁ _ = R ◁ _
  refine (cancel_epi (α_ R L R).hom).1 ((cancel_mono (ρ_ R).hom).1 ?_)
  have e := W.cancel_triangle r₀.symm l
  rw [hu] at e
  exact (Category.assoc _ _ _).trans ((e.symm.trans h).trans (Category.assoc _ _ _).symm)

end CobordismLow.IntPowers
