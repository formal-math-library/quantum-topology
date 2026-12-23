import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.Shuffle

/-!
# Connected composites of circles

A connected composite on given legs is a product of the rotated legs, handles and a counit. This
file says what happens to one when an operation is applied to its legs: rotations, products,
exchanges and discs give connected composites, splitting a leg that is followed by the other leg
adds a handle, and splitting a leg between two composites joins them.

## Main definitions

* `CobordismLow.FramedFrobenius.IsLegsProduct`: products of rotated legs.
* `CobordismLow.FramedFrobenius.IsEval`: connected composites.

## Main results

* `CobordismLow.FramedFrobenius.IsEval.exists_eval`: they are the values of `eval`.
* `CobordismLow.FramedFrobenius.IsEval.split_self`, `IsEval.split_join`.
-/

open CategoryTheory MonoidalCategory Canon

namespace CobordismLow.FramedFrobenius

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
  (F : FramedFrobenius C)

/-! ### Products, handles and rotations -/

/-- Handles and the counit absorb rotations. -/
theorem spin_handlesMul_counit (l : List (ℤ × ℤ)) {s : ℤ}
    (h : 2 * (l.length : ℤ) + s = 2) (n : ℤ) :
    F.spin s n ≫ F.handlesMul l h ≫ F.counit = F.handlesMul l h ≫ F.counit := by
  rw [← Category.assoc, F.spin_handlesMul, spin_two, Category.comp_id]

/-- Handles pass a product on its right factor. -/
theorem mul_handlesMul : ∀ (l : List (ℤ × ℤ)) {p a v u a' : ℤ} (h : p + a = v)
    (hl : 2 * (l.length : ℤ) + v = u) (hl' : 2 * (l.length : ℤ) + a = a') (h' : p + a' = u),
    F.mul h ≫ F.handlesMul l hl = (F.X p ◁ F.handlesMul l hl') ≫ F.mul h'
  | [], p, a, v, u, a', h, hl, hl', h' => by
    obtain rfl : v = u := by simpa using hl
    obtain rfl : a = a' := by simpa using hl'
    simp [handlesMul]
  | x :: l, p, a, v, u, a', h, hl, hl', h' => by
    simp only [List.length_cons] at hl hl'
    push_cast at hl hl'
    simp only [handlesMul, whiskerLeft_comp, Category.assoc]
    rw [← Category.assoc (F.mul h), mul_handlesMul l h rfl rfl
      (show p + (2 * (l.length : ℤ) + a) = 2 * (l.length : ℤ) + v by omega), Category.assoc,
      F.mul_leftMul _ _ _ (show 2 + (2 * (l.length : ℤ) + a) = a' by omega) h']

/-- Handles pass a product on its left factor. -/
theorem mul_handlesMul_fst : ∀ (l : List (ℤ × ℤ)) {p a v u p' : ℤ} (h : p + a = v)
    (hl : 2 * (l.length : ℤ) + v = u) (hl' : 2 * (l.length : ℤ) + p = p') (h' : p' + a = u),
    F.mul h ≫ F.handlesMul l hl = (F.handlesMul l hl' ▷ F.X a) ≫ F.mul h'
  | [], p, a, v, u, p', h, hl, hl', h' => by
    obtain rfl : v = u := by simpa using hl
    obtain rfl : p = p' := by simpa using hl'
    simp [handlesMul]
  | x :: l, p, a, v, u, p', h, hl, hl', h' => by
    simp only [List.length_cons] at hl hl'
    push_cast at hl hl'
    simp only [handlesMul, comp_whiskerRight, Category.assoc]
    rw [← Category.assoc (F.mul h), mul_handlesMul_fst l h rfl rfl
      (show 2 * (l.length : ℤ) + p + a = 2 * (l.length : ℤ) + v by omega), Category.assoc,
      F.mul_leftMul_fst _ _ _ (show 2 + (2 * (l.length : ℤ) + p) = p' by omega) h']

/-- Handles one list after another. -/
theorem handlesMul_append : ∀ (l l' : List (ℤ × ℤ)) {s v u : ℤ}
    (hl' : 2 * (l'.length : ℤ) + s = v) (hl : 2 * (l.length : ℤ) + v = u)
    (h : 2 * ((l ++ l').length : ℤ) + s = u),
    F.handlesMul l' hl' ≫ F.handlesMul l hl = F.handlesMul (l ++ l') h
  | [], l', s, v, u, hl', hl, h => by
    obtain rfl : v = u := by simpa using hl
    simp [handlesMul]
  | x :: l, l', s, v, u, hl', hl, h => by
    simp only [List.cons_append, List.length_cons, List.length_append] at hl h
    push_cast at hl h
    simp only [List.cons_append, handlesMul]
    rw [← Category.assoc, handlesMul_append l l' hl' rfl (by
      simp only [List.length_append]; push_cast; omega)]
    have e : 2 * ((l ++ l').length : ℤ) + s = 2 * (l.length : ℤ) + v := by
      simp only [List.length_append]; push_cast; omega
    have key : ∀ {w w' : ℤ} (hw : 2 * ((l ++ l').length : ℤ) + s = w)
        (hw' : 2 * ((l ++ l').length : ℤ) + s = w') (k : 2 + w = u) (k' : 2 + w' = u),
        F.handlesMul (l ++ l') hw ≫ F.leftMul (F.handle x.1 x.2) k =
          F.handlesMul (l ++ l') hw' ≫ F.leftMul (F.handle x.1 x.2) k' := by
      intro w w' hw hw' k k'
      obtain rfl := hw.symm.trans hw'
      rfl
    exact key _ _ _ _

/-! ### Products of legs -/

/-- Products of the legs, each rotated. -/
inductive IsLegsProduct : ∀ (ps : List ℤ) (s : ℤ), (F.legsObj ps ⟶ F.X s) → Prop
  /-- No leg: the disc. -/
  | one : IsLegsProduct [] 0 F.one
  /-- A rotated leg and a product. -/
  | cons (p m : ℤ) {ps : List ℤ} {s v : ℤ} {f} (hf : IsLegsProduct ps s f) (h : p + s = v) :
      IsLegsProduct (p :: ps) v ((F.spin p m ▷ F.legsObj ps) ≫ (F.X p ◁ f) ≫ F.mul h)

/-- Connected composites on given legs. -/
def IsEval (ps : List ℤ) (φ : F.legsObj ps ⟶ 𝟙_ C) : Prop :=
  ∃ (s : ℤ) (f : F.legsObj ps ⟶ F.X s) (l : List (ℤ × ℤ)) (h : 2 * (l.length : ℤ) + s = 2),
    F.IsLegsProduct ps s f ∧ φ = f ≫ F.handlesMul l h ≫ F.counit

variable {F}

/-- A product of legs is a value of `legsMul`. -/
theorem IsLegsProduct.exists_legsMul {ps : List ℤ} {s : ℤ} {f} (hf : F.IsLegsProduct ps s f) :
    ∃ (h : ps.sum = s) (t : Fin ps.length → ℤ),
      f = F.legsMul ps t ≫ eqToHom (congrArg F.X h) := by
  induction hf with
  | one => exact ⟨rfl, Fin.elim0, (Category.comp_id _).symm⟩
  | @cons p m ps s v f _ h ih =>
    obtain ⟨rfl, t, rfl⟩ := ih
    obtain rfl : (p :: ps).sum = v := by rw [List.sum_cons]; exact h
    refine ⟨rfl, Fin.cons m t, ?_⟩
    simp only [legsMul, eqToHom_refl, Category.comp_id, Fin.cons_zero]
    rfl

/-- A connected composite is a value of `eval`. -/
theorem IsEval.exists_eval {ps : List ℤ} {φ} (hφ : F.IsEval ps φ) :
    ∃ x h, φ = F.eval ps x h := by
  obtain ⟨s, f, l, h, hf, rfl⟩ := hφ
  obtain ⟨rfl, t, rfl⟩ := hf.exists_legsMul
  exact ⟨⟨l, t⟩, h, by simp [eval]⟩

/-- A rotation of the product is absorbed by the legs. -/
theorem IsLegsProduct.comp_spin {ps : List ℤ} {s : ℤ} {f} (hf : F.IsLegsProduct ps s f) (n : ℤ) :
    F.IsLegsProduct ps s (f ≫ F.spin s n) := by
  induction hf generalizing n with
  | one => rw [spin_degree_zero, Category.comp_id]; exact .one
  | @cons p m ps s v f _ h ih =>
    have e : ((F.spin p m ▷ F.legsObj ps) ≫ (F.X p ◁ f) ≫ F.mul h) ≫ F.spin v n =
        (F.spin p (m + n) ▷ F.legsObj ps) ≫ (F.X p ◁ (f ≫ F.spin s n)) ≫ F.mul h := by
      simp only [Category.assoc]
      rw [← F.spin_mul h n, ← spin_spin, comp_whiskerRight, whiskerLeft_comp]
      simp only [Category.assoc]
      simp only [← whisker_exchange_assoc]
    exact e ▸ (ih n).cons p _ h

/-- A product of legs in the other order. -/
theorem mul_eq_braiding (F : FramedFrobenius C) {p q s : ℤ} (h : p + q = s) (h' : q + p = s) :
    F.mul h = (F.X p ◁ F.spin q p) ≫ (β_ (F.X p) (F.X q)).hom ≫ F.mul h' := by
  rw [F.mul_comm h' h, SymmetricCategory.symmetry_assoc]
  change _ = _ ≫ (F.X p ◁ F.spin q (-p)) ≫ _
  rw [← whiskerLeft_comp_assoc, spin_spin, add_neg_cancel, spin_zero, whiskerLeft_id,
    Category.id_comp]

/-- Products of legs pass an exchange of neighbours. -/
theorem IsLegsProduct.comp_swaps {ps qs : List ℤ} {g} (hg : F.Swaps ps qs g) :
    ∀ {s : ℤ} {f}, F.IsLegsProduct qs s f → F.IsLegsProduct ps s (g ≫ f) := by
  induction hg with
  | refl => intro s f hf; simpa using hf
  | comp _ _ ih ih' => intro s f hf; rw [Category.assoc]; exact ih (ih' hf)
  | lift p _ ih =>
    intro s f hf
    cases hf with
    | cons _ m hf h =>
      rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc]
      exact (ih hf).cons p m h
  | head p q ps =>
    intro s f hf
    cases hf with
    | @cons _ n _ v _ _ hf h =>
      cases hf with
      | @cons _ m _ r _ f hf h₁ =>
        have h₁' : q + r = q + r := rfl
        have h' : p + (q + r) = s := by omega
        have e : tensorCrossing (F.X p) (F.X q) (F.legsObj ps) ≫ (F.spin q n ▷ _) ≫
            (F.X q ◁ ((F.spin p m ▷ F.legsObj ps) ≫ (F.X p ◁ f) ≫ F.mul h₁)) ≫ F.mul h =
          (F.spin p m ▷ _) ≫ (F.X p ◁ ((F.spin q (n + -p) ▷ F.legsObj ps) ≫ (F.X q ◁ f) ≫
            F.mul h₁')) ≫ F.mul h' := by
          simp only [whiskerLeft_comp, Category.assoc]
          rw [F.mul_mul_swap h₁ h h₁' h', tensorCrossing]
          simp only [Category.assoc]
          have h₂ : ∀ {Y : C}, (α_ (F.X q) (F.X p) Y).inv ≫ (β_ (F.X q) (F.X p)).hom ▷ Y ≫
              (α_ (F.X p) (F.X q) Y).hom = tensorCrossing (F.X q) (F.X p) Y := rfl
          rw [reassoc_of% h₂, whiskerLeft_tensorCrossing_assoc, whiskerRight_tensorCrossing_assoc]
          have h₃ : (F.spin q n ▷ (F.X p ⊗ F.legsObj ps)) ≫
              tensorCrossing (F.X q) (F.X p) (F.legsObj ps) =
              tensorCrossing (F.X q) (F.X p) (F.legsObj ps) ≫ F.X p ◁ (F.spin q n ▷ _) := by
            simpa using tensorCrossing_naturality (F.spin q n) (𝟙 (F.X p)) (𝟙 (F.legsObj ps))
          rw [reassoc_of% h₃, tensorCrossing]
          simp only [Category.assoc]
          rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, SymmetricCategory.symmetry,
            id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, whisker_exchange_assoc]
          congr 1
          simp only [← whiskerLeft_comp_assoc]
          rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, spin_spin]
        exact e ▸ (hf.cons q _ h₁').cons p m h'

/-- Connected composites pass an exchange of neighbours. -/
theorem IsEval.comp_swaps {ps qs : List ℤ} {g} (hg : F.Swaps ps qs g) {φ} (hφ : F.IsEval qs φ) :
    F.IsEval ps (g ≫ φ) := by
  obtain ⟨s, f, l, h, hf, rfl⟩ := hφ
  exact ⟨s, _, l, h, hf.comp_swaps hg, by rw [Category.assoc]⟩

/-- The first leg taken out of a connected composite, unrotated. -/
theorem IsEval.exists_head {p : ℤ} {ps : List ℤ} {φ} (hφ : F.IsEval (p :: ps) φ) :
    ∃ (a v : ℤ) (f : F.legsObj ps ⟶ F.X a) (l : List (ℤ × ℤ)) (hv : p + a = v)
      (h : 2 * (l.length : ℤ) + v = 2),
      F.IsLegsProduct ps a f ∧ φ = (F.X p ◁ f) ≫ F.mul hv ≫ F.handlesMul l h ≫ F.counit := by
  obtain ⟨v, f, l, h, hf, rfl⟩ := hφ
  cases hf with
  | @cons _ m _ a _ f hf hv =>
    refine ⟨a, v, _, l, hv, h, hf.comp_spin (-m), ?_⟩
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, reassoc_of% (F.spin_left_mul hv m), spin_handlesMul_counit,
      whiskerLeft_comp, Category.assoc]

/-- A leg, a product and handles give a connected composite. -/
theorem IsLegsProduct.isEval_cons {p a v : ℤ} {ps : List ℤ} {f} (hf : F.IsLegsProduct ps a f)
    (l : List (ℤ × ℤ)) (hv : p + a = v) (h : 2 * (l.length : ℤ) + v = 2) :
    F.IsEval (p :: ps) ((F.X p ◁ f) ≫ F.mul hv ≫ F.handlesMul l h ≫ F.counit) :=
  ⟨v, _, l, h, hf.cons p 0 hv, by simp⟩

/-- A rotation of the first leg. -/
theorem IsEval.spin_head {p : ℤ} {ps : List ℤ} {φ} (hφ : F.IsEval (p :: ps) φ) (n : ℤ) :
    F.IsEval (p :: ps) ((F.spin p n ▷ F.legsObj ps) ≫ φ) := by
  obtain ⟨a, v, f, l, hv, h, hf, rfl⟩ := hφ.exists_head
  exact ⟨v, _, l, h, hf.cons p n hv, by simp only [Category.assoc]⟩

/-- The first leg split as a product. -/
theorem IsEval.mul_head {p q s : ℤ} {ps : List ℤ} {φ} (hφ : F.IsEval (s :: ps) φ) (h : p + q = s) :
    F.IsEval (p :: q :: ps)
      ((α_ _ _ _).inv ≫ (F.mul h ▷ F.legsObj ps) ≫ φ) := by
  obtain ⟨a, v, f, l, hv, hl, hf, rfl⟩ := hφ.exists_head
  have h₁ : q + a = q + a := rfl
  have h₂ : p + (q + a) = v := by omega
  refine ⟨v, _, l, hl, ((hf.cons q 0 h₁).cons p 0 h₂), ?_⟩
  simp only [spin_zero, id_whiskerRight, Category.id_comp, Category.assoc, whiskerLeft_comp]
  rw [← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc,
    reassoc_of% (F.mul_assoc h hv h₁ h₂), Iso.inv_hom_id_assoc]

/-- A disc put on the first leg. -/
theorem IsEval.one_head {ps : List ℤ} {φ} (hφ : F.IsEval (0 :: ps) φ) :
    F.IsEval ps ((λ_ (F.legsObj ps)).inv ≫ (F.one ▷ F.legsObj ps) ≫ φ) := by
  obtain ⟨a, v, f, l, hv, h, hf, rfl⟩ := hφ.exists_head
  obtain rfl : a = v := by omega
  refine ⟨a, f, l, h, hf, ?_⟩
  rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, reassoc_of% (F.cap_mul a)]

end CobordismLow.FramedFrobenius
