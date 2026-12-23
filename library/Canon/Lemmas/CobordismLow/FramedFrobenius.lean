import Canon.Lemmas.CobordismLow.HandleMoves
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Rotating commutative Frobenius structures

In a symmetric monoidal category the framed circles form a family of objects indexed by the degree,
one more than the winding number. Circles may be rotated, merged and created in pairs, merging is
commutative up to a rotation, and the two loops of a handle may be exchanged. From these laws alone
every move of `CobordismLow.HandleMoves` holds, so connected composites are determined by the
lattice class, the divisor and the parity of their parameters.

## Main definitions

* `CobordismLow.FramedFrobenius`: the structure.
* `CobordismLow.FramedFrobenius.handle`: a handle.
* `CobordismLow.FramedFrobenius.eval`: the composite of given parameters.

## Main results

* `CobordismLow.FramedFrobenius.eval_eq_of_equiv`: equivalent parameters have equal composites.
-/

open CategoryTheory MonoidalCategory

namespace CobordismLow

variable (C : Type*) [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- Objects indexed by degree with rotations, products, pairs and a counit, subject to the laws
needed for the moves of handles. -/
structure FramedFrobenius where
  /-- The circle of each degree. -/
  X : ℤ → C
  /-- The rotation of a circle by one step. -/
  rot (q : ℤ) : Aut (X q)
  /-- A circle of degree `q` is fixed by `q - 1` rotations. -/
  rot_zpow_eq_one (q : ℤ) : rot q ^ (q - 1) = 1
  /-- Merging of two circles. -/
  mul {p q s : ℤ} (h : p + q = s) : X p ⊗ X q ⟶ X s
  /-- Rotating both circles rotates the merged one. -/
  rot_mul {p q s : ℤ} (h : p + q = s) :
    ((rot p).hom ▷ X q) ≫ (X p ◁ (rot q).hom) ≫ mul h = mul h ≫ (rot s).hom
  /-- Merging is associative. -/
  mul_assoc {p q r pq qr s : ℤ} (h₁ : p + q = pq) (h₂ : pq + r = s) (h₃ : q + r = qr)
    (h₄ : p + qr = s) :
    (mul h₁ ▷ X r) ≫ mul h₂ = (α_ (X p) (X q) (X r)).hom ≫ (X p ◁ mul h₃) ≫ mul h₄
  /-- Merging is commutative up to a rotation. -/
  mul_comm {p q s : ℤ} (h : p + q = s) (h' : q + p = s) :
    mul h = (β_ (X p) (X q)).hom ≫ (X q ◁ (rot p ^ (-q)).hom) ≫ mul h'
  /-- The circle of degree zero bounds a disc. -/
  one : 𝟙_ C ⟶ X 0
  /-- The circle of degree two bounds a disc on the other side. -/
  counit : X 2 ⟶ 𝟙_ C
  /-- The birth of a pair of circles. -/
  pair {p q : ℤ} (h : p + q = 2) : 𝟙_ C ⟶ X p ⊗ X q
  /-- Capping a merged disc does nothing. -/
  cap_mul (q : ℤ) : (λ_ (X q)).inv ≫ (one ▷ X q) ≫ mul (zero_add q) = 𝟙 (X q)
  /-- A pair followed by a merge and a cap is a straight cylinder. -/
  snake {p q : ℤ} (h : p + q = 2) (h' : q + p = 2) :
    (ρ_ (X q)).inv ≫ (X q ◁ pair h) ≫ (α_ _ _ _).inv ≫ ((mul h' ≫ counit) ▷ X q) ≫
      (λ_ (X q)).hom = 𝟙 (X q)
  /-- A circle may be merged with either end of a pair. -/
  frobenius {s p q p' q' : ℤ} (h : p + q = 2) (h' : p' + q' = 2) (hl : s + p = p')
    (hr : q' + s = q) :
    (ρ_ (X s)).inv ≫ (X s ◁ pair h) ≫ (α_ _ _ _).inv ≫ (mul hl ▷ X q) =
      (λ_ (X s)).inv ≫ (pair h' ▷ X s) ≫ (α_ _ _ _).hom ≫ (X p' ◁ mul hr)
  /-- The two loops of a handle may be exchanged. -/
  turn (a b : ℤ) :
    pair (show a + 1 + (1 - a) = 2 by ring) ≫ ((rot (a + 1) ^ (b + 1)).hom ▷ X (1 - a)) ≫
        mul (show a + 1 + (1 - a) = 2 by ring) =
      pair (show b + 1 + (1 - b) = 2 by ring) ≫ ((rot (b + 1) ^ (-a + 1)).hom ▷ X (1 - b)) ≫
        mul (show b + 1 + (1 - b) = 2 by ring)

namespace FramedFrobenius

variable {C} (F : FramedFrobenius C)

/-! ### Rotations -/

/-- The rotation of a circle by any number of steps. -/
def spin (q n : ℤ) : F.X q ⟶ F.X q :=
  (F.rot q ^ n).hom

/-- Rotations add. -/
@[simp]
theorem spin_spin (q m n : ℤ) : F.spin q m ≫ F.spin q n = F.spin q (m + n) := by
  rw [spin, spin, spin, add_comm, zpow_add]
  rfl

/-- No rotation is the identity. -/
@[simp]
theorem spin_zero (q : ℤ) : F.spin q 0 = 𝟙 _ := by
  rw [spin, zpow_zero]
  rfl

/-- One step is the given rotation. -/
theorem spin_one (q : ℤ) : F.spin q 1 = (F.rot q).hom := by
  rw [spin, zpow_one]

instance (q n : ℤ) : IsIso (F.spin q n) :=
  Iso.isIso_hom (F.rot q ^ n)

/-- Rotations by multiples of the winding are trivial. -/
theorem spin_eq_of_dvd {q m n : ℤ} (h : q - 1 ∣ m - n) : F.spin q m = F.spin q n := by
  obtain ⟨k, hk⟩ := h
  rw [spin, spin, show m = (q - 1) * k + n by omega, zpow_add, zpow_mul, F.rot_zpow_eq_one,
    one_zpow, one_mul]

/-- The circle of degree two has no rotation. -/
@[simp]
theorem spin_two (n : ℤ) : F.spin 2 n = 𝟙 _ := by
  rw [F.spin_eq_of_dvd (n := 0) (by norm_num), spin_zero]

/-- The circle of degree zero has no rotation. -/
@[simp]
theorem spin_degree_zero (n : ℤ) : F.spin 0 n = 𝟙 _ := by
  rw [F.spin_eq_of_dvd (n := 0) (by norm_num), spin_zero]

/-- Rotating both circles by `n` steps rotates the merged one by `n` steps. -/
@[reassoc]
theorem spin_mul {p q s : ℤ} (h : p + q = s) (n : ℤ) :
    (F.spin p n ▷ F.X q) ≫ (F.X p ◁ F.spin q n) ≫ F.mul h = F.mul h ≫ F.spin s n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← spin_spin, ← spin_spin, ← spin_spin, comp_whiskerRight, whiskerLeft_comp,
      Category.assoc, Category.assoc, ← whisker_exchange_assoc, spin_one, spin_one, spin_one,
      F.rot_mul, reassoc_of% ih]
  | pred n ih =>
    rw [← cancel_mono (F.spin s 1)]
    simp only [Category.assoc, spin_spin, sub_add_cancel]
    rw [← ih, spin_one, ← F.rot_mul, ← spin_one, ← spin_one, whisker_exchange_assoc,
      ← whiskerLeft_comp_assoc, spin_spin, ← comp_whiskerRight_assoc, spin_spin, sub_add_cancel]

/-- Rotating the second circle is rotating the first backwards and then the result. -/
theorem spin_left_mul {p q s : ℤ} (h : p + q = s) (n : ℤ) :
    (F.spin p n ▷ F.X q) ≫ F.mul h = (F.X p ◁ F.spin q (-n)) ≫ F.mul h ≫ F.spin s n := by
  rw [← F.spin_mul h n, ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc]
  simp

/-! ### Multiplication by an element -/

/-- Multiplication on the left by an element. -/
def leftMul {p s u : ℤ} (x : 𝟙_ C ⟶ F.X p) (h : p + s = u) : F.X s ⟶ F.X u :=
  (λ_ (F.X s)).inv ≫ (x ▷ F.X s) ≫ F.mul h

/-- Multiplication on the right by an element. -/
def rightMul {p s u : ℤ} (x : 𝟙_ C ⟶ F.X p) (h : s + p = u) : F.X s ⟶ F.X u :=
  (ρ_ (F.X s)).inv ≫ (F.X s ◁ x) ≫ F.mul h

/-- An element of degree two commutes with every circle. -/
theorem rightMul_eq_leftMul {s u : ℤ} (x : 𝟙_ C ⟶ F.X 2) (h : s + 2 = u) (h' : 2 + s = u) :
    F.rightMul x h = F.leftMul x h' := by
  unfold rightMul leftMul
  rw [F.mul_comm h' h]
  change _ = _ ≫ _ ≫ _ ≫ (F.X s ◁ F.spin 2 (-s)) ≫ _
  rw [spin_two, whiskerLeft_id, Category.id_comp, BraidedCategory.braiding_naturality_left_assoc,
    ← Category.assoc (λ_ _).inv, leftUnitor_inv_braiding]

/-- A circle passes an element of degree two at the price of two rotations. -/
theorem leftMul_eq_spin_comp {s u : ℤ} (x : 𝟙_ C ⟶ F.X 2) (h : 2 + s = u) :
    F.leftMul x h = F.spin s (-2) ≫ F.leftMul x h := by
  conv_lhs => rw [← F.rightMul_eq_leftMul x (by omega) h]
  unfold rightMul leftMul
  rw [F.mul_comm (show s + 2 = u by omega) h]
  change _ ≫ _ ≫ _ ≫ (F.X 2 ◁ F.spin s (-2)) ≫ _ = _
  rw [BraidedCategory.braiding_naturality_right_assoc, ← Category.assoc (ρ_ _).inv,
    rightUnitor_inv_braiding, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

/-- An element of degree two acts on a product through its first factor. -/
theorem mul_leftMul_fst {p s v u w : ℤ} (x : 𝟙_ C ⟶ F.X 2) (h : p + s = v) (hv : 2 + v = u)
    (hp : 2 + p = w) (hw : w + s = u) :
    F.mul h ≫ F.leftMul x hv = (F.leftMul x hp ▷ F.X s) ≫ F.mul hw := by
  unfold leftMul
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  rw [F.mul_assoc hp hw h hv]
  monoidal

/-- An element of degree two passes through a product. -/
theorem mul_leftMul {p s v u w : ℤ} (x : 𝟙_ C ⟶ F.X 2) (h : p + s = v) (hv : 2 + v = u)
    (hs : 2 + s = w) (hw : p + w = u) :
    F.mul h ≫ F.leftMul x hv = (F.X p ◁ F.leftMul x hs) ≫ F.mul hw := by
  rw [F.mul_leftMul_fst x h hv rfl (show 2 + p + s = u by omega),
    ← F.rightMul_eq_leftMul x (by omega) rfl, rightMul]
  simp only [comp_whiskerRight, Category.assoc]
  rw [F.mul_assoc _ (show 2 + p + s = u by omega) hs hw, leftMul]
  monoidal

/-- Multiplications by elements of degree two commute. -/
theorem leftMul_comm {s v v' u : ℤ} (x y : 𝟙_ C ⟶ F.X 2) (h : 2 + s = v) (hv : 2 + v = u)
    (h' : 2 + s = v') (hv' : 2 + v' = u) :
    F.leftMul x h ≫ F.leftMul y hv = F.leftMul y h' ≫ F.leftMul x hv' := by
  rw [leftMul, Category.assoc, Category.assoc, F.mul_leftMul y h hv h' hv',
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  rfl

/-! ### Handles -/

/-- The handle with turns `a` and `b`: a pair is born, one circle is rotated, and they merge. -/
def handle (a b : ℤ) : 𝟙_ C ⟶ F.X 2 :=
  F.pair (show a + 1 + (1 - a) = 2 by ring) ≫ (F.spin (a + 1) (b + 1) ▷ F.X (1 - a)) ≫
    F.mul (show a + 1 + (1 - a) = 2 by ring)

/-- Exchanging the two loops of a handle. -/
theorem handle_turn (a b : ℤ) : F.handle a b = F.handle b (-a) :=
  F.turn a b

/-- Rotating one loop of a handle about the other. -/
theorem handle_shear (a b : ℤ) : F.handle a b = F.handle a (b + a) := by
  unfold handle
  rw [F.spin_eq_of_dvd (m := b + 1) (n := b + a + 1) ⟨-1, by ring⟩]

/-- A circle moved through a handle adds its degree to one loop and is rotated by the other. -/
theorem rightMul_handle {p u : ℤ} (a b : ℤ) (h : p + 2 = u) (h' : 2 + p = u) :
    F.rightMul (F.handle a b) h =
      F.spin p (-(b + 1)) ≫ F.leftMul (F.handle (a + p) b) h' := by
  unfold rightMul leftMul handle
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  have hl : p + (a + 1) = a + p + 1 := by ring
  have hr : 1 - (a + p) + p = 1 - a := by ring
  have hass := F.mul_assoc hl (show a + p + 1 + (1 - a) = u by omega)
    (show a + 1 + (1 - a) = 2 by ring) h
  have hass' := F.mul_assoc (show a + p + 1 + (1 - (a + p)) = 2 by ring) h' hr
    (show a + p + 1 + (1 - a) = u by omega)
  rw [show (F.X p ◁ F.mul (show a + 1 + (1 - a) = 2 by ring)) ≫ F.mul h =
      (α_ _ _ _).inv ≫ (F.mul hl ▷ F.X (1 - a)) ≫ F.mul _ by rw [hass, Iso.inv_hom_id_assoc]]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc]
  have hspin : (F.X p ◁ F.spin (a + 1) (b + 1)) ≫ F.mul hl =
      (F.spin p (-(b + 1)) ▷ F.X (a + 1)) ≫ F.mul hl ≫ F.spin (a + p + 1) (b + 1) := by
    rw [← F.spin_mul hl, ← comp_whiskerRight_assoc, spin_spin, neg_add_cancel, spin_zero,
      id_whiskerRight, Category.id_comp]
  rw [hspin]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]
  congr 1
  rw [reassoc_of% (F.frobenius (show a + 1 + (1 - a) = 2 by ring)
    (show a + p + 1 + (1 - (a + p)) = 2 by ring) hl hr), hass', associator_naturality_left_assoc,
    whisker_exchange_assoc]

/-- A circle moved through a handle, inside a product. -/
theorem mul_leftMul_handle {p s v u : ℤ} (a b : ℤ) (h : p + s = v) (hv : 2 + v = u) :
    F.mul h ≫ F.leftMul (F.handle a b) hv =
      (F.spin p (-(b + 1)) ▷ F.X s) ≫ F.mul h ≫ F.leftMul (F.handle (a + p) b) hv := by
  have hw : p + (2 + s) = u := by omega
  rw [F.mul_leftMul _ h hv rfl hw]
  have hs : 2 + p + s = u := by omega
  have e : (F.rightMul (F.handle a b) (add_comm p 2) ▷ F.X s) ≫ F.mul hs =
      (F.X p ◁ F.leftMul (F.handle a b) rfl) ≫ F.mul hw := by
    unfold rightMul leftMul
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [F.mul_assoc (add_comm p 2) hs rfl hw]
    monoidal
  rw [← e, F.rightMul_handle a b (add_comm p 2) rfl, comp_whiskerRight, Category.assoc]
  congr 1
  unfold leftMul
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  rw [F.mul_assoc rfl hs h hv]
  monoidal

/-! ### Composites of given parameters -/

/-- Multiplication by a list of handles. -/
def handlesMul : ∀ (l : List (ℤ × ℤ)) {s u : ℤ}, 2 * (l.length : ℤ) + s = u → (F.X s ⟶ F.X u)
  | [], _, _, h => eqToHom (congrArg F.X (by simpa using h))
  | x :: l, s, _, h =>
    handlesMul l (rfl : 2 * (l.length : ℤ) + s = _) ≫
      F.leftMul (F.handle x.1 x.2) (by simp only [List.length_cons] at h; push_cast at h; omega)

/-- The tensor product of the circles of the legs. -/
abbrev legsObj : List ℤ → C
  | [] => 𝟙_ C
  | p :: ps => F.X p ⊗ legsObj ps

/-- The product of the legs, each rotated. -/
def legsMul : ∀ (ps : List ℤ), (Fin ps.length → ℤ) → (F.legsObj ps ⟶ F.X ps.sum)
  | [], _ => F.one
  | p :: ps, t =>
    (F.spin p (t 0) ▷ F.legsObj ps) ≫ (F.X p ◁ legsMul ps (t ∘ Fin.succ)) ≫
      F.mul List.sum_cons.symm

/-- The connected composite with the given legs and parameters, for surfaces of the right Euler
characteristic. -/
def eval (ps : List ℤ) (x : HandleMoves.Params (Fin ps.length))
    (h : 2 * (x.handles.length : ℤ) + ps.sum = 2) : F.legsObj ps ⟶ 𝟙_ C :=
  F.legsMul ps x.shift ≫ F.handlesMul x.handles h ≫ F.counit

/-- Rotations of the circle commute with multiplication by handles. -/
theorem spin_handlesMul (l : List (ℤ × ℤ)) {s u : ℤ} (h : 2 * (l.length : ℤ) + s = u) (n : ℤ) :
    F.spin s n ≫ F.handlesMul l h = F.handlesMul l h ≫ F.spin u n := by
  induction l generalizing u with
  | nil =>
    obtain rfl : s = u := by simpa using h
    simp [handlesMul]
  | cons x l ih =>
    rw [handlesMul, reassoc_of% (ih rfl), Category.assoc]
    congr 1
    unfold leftMul
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, Category.assoc, Category.assoc,
      ← F.spin_mul, ← comp_whiskerRight_assoc, spin_two, Category.comp_id]

/-- Handles commute. -/
theorem handlesMul_perm {l l' : List (ℤ × ℤ)} (hl : l.Perm l') {s u : ℤ}
    (h : 2 * (l.length : ℤ) + s = u) :
    F.handlesMul l h = F.handlesMul l' (by rw [← hl.length_eq]; exact h) := by
  induction hl generalizing u with
  | nil => rfl
  | cons x hl ih =>
    simp only [handlesMul]
    rw [ih rfl]
    congr! 3 <;> simp [hl.length_eq]
  | @swap x y l =>
    simp only [handlesMul, Category.assoc]
    congr 1
    exact F.leftMul_comm _ _ _ _ _ _
  | trans h₁ _ ih₁ ih₂ =>
    rw [ih₁ h]
    exact ih₂ _

/-- Multiplication by a handle commutes with multiplication by a list of handles. -/
theorem leftMul_handlesMul (x : 𝟙_ C ⟶ F.X 2) (l : List (ℤ × ℤ)) {s v v' u : ℤ} (h : 2 + s = v)
    (hv : 2 * (l.length : ℤ) + v = u) (h' : 2 * (l.length : ℤ) + s = v') (hv' : 2 + v' = u) :
    F.leftMul x h ≫ F.handlesMul l hv = F.handlesMul l h' ≫ F.leftMul x hv' := by
  induction l generalizing v' u with
  | nil =>
    obtain rfl : v = u := by simpa using hv
    obtain rfl : s = v' := by simpa using h'
    simp [handlesMul]
  | cons y l ih =>
    simp only [List.length_cons] at hv h'
    push_cast at hv h'
    simp only [handlesMul]
    rw [← Category.assoc (F.leftMul x h), ih rfl rfl (by omega), Category.assoc, Category.assoc]
    congr 1
    exact F.leftMul_comm _ _ _ _ _ _

/-- The product of the legs depends only on each rotation modulo the winding. -/
theorem legsMul_congr : ∀ (ps : List ℤ) {t t' : Fin ps.length → ℤ},
    (∀ i, ps.get i - 1 ∣ t i - t' i) → F.legsMul ps t = F.legsMul ps t'
  | [], _, _, _ => rfl
  | p :: ps, t, t', h => by
    simp only [legsMul]
    rw [legsMul_congr ps (t := t ∘ Fin.succ) (t' := t' ∘ Fin.succ) (fun i => h i.succ),
      F.spin_eq_of_dvd (q := p) (h 0)]

/-- Rotating all legs rotates their product. -/
theorem legsMul_add_one : ∀ (ps : List ℤ) (t : Fin ps.length → ℤ),
    F.legsMul ps (t + 1) = F.legsMul ps t ≫ F.spin ps.sum 1
  | [], t => by
    simp only [legsMul]
    exact (by rw [spin_degree_zero, Category.comp_id] : F.one = F.one ≫ F.spin 0 1)
  | p :: ps, t => by
    simp only [legsMul, Category.assoc]
    rw [show (t + 1) ∘ Fin.succ = t ∘ Fin.succ + 1 from rfl, legsMul_add_one ps,
      ← F.spin_mul, show (t + 1) 0 = t 0 + 1 from rfl, ← spin_spin, comp_whiskerRight,
      whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc]

/-- A change of the first leg, as a change of the rotations. -/
private theorem comp_succ_add_single_zero {n : ℕ} (t : Fin (n + 1) → ℤ) (m : ℤ) :
    (t + Pi.single 0 m : Fin (n + 1) → ℤ) ∘ Fin.succ = t ∘ Fin.succ := by
  funext i
  simp [Fin.succ_ne_zero]

/-- A change of a later leg, as a change of the rotations of the later legs. -/
private theorem comp_succ_add_single_succ {n : ℕ} (t : Fin (n + 1) → ℤ) (i : Fin n) (m : ℤ) :
    (t + Pi.single i.succ m : Fin (n + 1) → ℤ) ∘ Fin.succ = t ∘ Fin.succ + Pi.single i m := by
  funext j
  simp [Pi.single_apply]

/-- A leg is moved through a handle. -/
theorem legsMul_push : ∀ (ps : List ℤ) (t : Fin ps.length → ℤ) (i : Fin ps.length) (a b : ℤ)
    {u : ℤ} (hu : 2 + ps.sum = u),
    F.legsMul ps t ≫ F.leftMul (F.handle a b) hu =
      F.legsMul ps (t + Pi.single i (-(b + 1))) ≫ F.leftMul (F.handle (a + ps.get i) b) hu
  | [], _, i, _, _, _, _ => i.elim0
  | p :: ps, t, i, a, b, u, hu => by
    have hw : p + (2 + ps.sum) = u := by rw [List.sum_cons] at hu; omega
    simp only [legsMul, Category.assoc]
    cases i using Fin.cases with
    | zero =>
      rw [F.mul_leftMul_handle a b, whisker_exchange_assoc, ← comp_whiskerRight_assoc, spin_spin,
        comp_succ_add_single_zero]
      simp only [Pi.add_apply, Pi.single_eq_same]
      rfl
    | succ i =>
      rw [F.mul_leftMul _ _ hu rfl hw, ← whiskerLeft_comp_assoc, legsMul_push ps _ i a b,
        whiskerLeft_comp_assoc, ← F.mul_leftMul _ _ hu rfl hw, comp_succ_add_single_succ]
      simp only [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm, add_zero]
      rfl

/-- A leg passes an element of degree two twice. -/
theorem legsMul_double : ∀ (ps : List ℤ) (t : Fin ps.length → ℤ) (i : Fin ps.length)
    (x : 𝟙_ C ⟶ F.X 2) {u : ℤ} (hu : 2 + ps.sum = u),
    F.legsMul ps t ≫ F.leftMul x hu =
      F.legsMul ps (t + Pi.single i (-2)) ≫ F.leftMul x hu
  | [], _, i, _, _, _ => i.elim0
  | p :: ps, t, i, x, u, hu => by
    have hw : p + (2 + ps.sum) = u := by rw [List.sum_cons] at hu; omega
    have hs : 2 + p + ps.sum = u := by omega
    simp only [legsMul, Category.assoc]
    cases i using Fin.cases with
    | zero =>
      conv_lhs => rw [F.mul_leftMul_fst x _ hu rfl hs, F.leftMul_eq_spin_comp x rfl,
        comp_whiskerRight, Category.assoc, ← F.mul_leftMul_fst x _ hu rfl hs,
        whisker_exchange_assoc, ← comp_whiskerRight_assoc, spin_spin]
      rw [comp_succ_add_single_zero]
      simp only [Pi.add_apply, Pi.single_eq_same]
    | succ i =>
      rw [F.mul_leftMul _ _ hu rfl hw, ← whiskerLeft_comp_assoc, legsMul_double ps _ i x,
        whiskerLeft_comp_assoc, comp_succ_add_single_succ]
      simp only [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm, add_zero]

/-- Exchanging the first two factors of a product of three. -/
theorem mul_mul_swap {p z w v v' s : ℤ} (h₁ : z + w = v) (h₂ : p + v = s) (h₁' : p + w = v')
    (h₂' : z + v' = s) :
    (F.X p ◁ F.mul h₁) ≫ F.mul h₂ =
      (α_ _ _ _).inv ≫ ((β_ (F.X p) (F.X z)).hom ▷ F.X w) ≫ (α_ _ _ _).hom ≫
        (F.X z ◁ (F.spin p (-z) ▷ F.X w)) ≫ (F.X z ◁ F.mul h₁') ≫ F.mul h₂' := by
  have h₃ : p + z + w = s := by omega
  have hass := F.mul_assoc rfl h₃ h₁ h₂
  have hass' := F.mul_assoc (add_comm z p) h₃ h₁' h₂'
  rw [← cancel_epi (α_ (F.X p) (F.X z) (F.X w)).hom, ← hass,
    F.mul_comm rfl (add_comm z p), Iso.hom_inv_id_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  rw [hass', associator_naturality_middle_assoc]
  rfl

/-- Two legs change places twice, the first being in front. -/
theorem legsMul_pair_head : ∀ (ps : List ℤ) (p : ℤ) (t : Fin ps.length → ℤ) (j : Fin ps.length)
    {s : ℤ} (h : p + ps.sum = s),
    (F.spin p (ps.get j) ▷ F.legsObj ps) ≫ (F.X p ◁ F.legsMul ps (t + Pi.single j p)) ≫ F.mul h =
      (F.X p ◁ F.legsMul ps t) ≫ F.mul h
  | [], _, _, j, _, _ => j.elim0
  | z :: ps, p, t, j, s, h => by
    have h₁ : p + (z + ps.sum) = s := by rw [← List.sum_cons]; exact h
    have h' : z + (p + ps.sum) = s := by omega
    cases j using Fin.cases with
    | zero =>
      change (F.spin p z ▷ (F.X z ⊗ F.legsObj ps)) ≫
        (F.X p ◁ ((F.spin z (t 0 + (Pi.single 0 p : Fin (ps.length + 1) → ℤ) 0) ▷ F.legsObj ps) ≫
          (F.X z ◁ F.legsMul ps ((t + Pi.single 0 p : Fin (ps.length + 1) → ℤ) ∘ Fin.succ)) ≫
          F.mul rfl)) ≫ F.mul h₁ =
        (F.X p ◁ ((F.spin z (t 0) ▷ F.legsObj ps) ≫ (F.X z ◁ F.legsMul ps (t ∘ Fin.succ)) ≫
          F.mul rfl)) ≫ F.mul h₁
      have e : (F.spin p z ▷ F.X z) ≫ (F.X p ◁ F.spin z p) ≫ F.mul (rfl : p + z = p + z) =
          F.mul rfl := by
        have e₀ : F.mul (rfl : p + z = p + z) =
            (F.spin p (-z) ▷ F.X z) ≫ (F.X p ◁ F.spin z (-p)) ≫ F.mul rfl := by
          conv_lhs => rw [F.mul_comm rfl (add_comm z p), F.mul_comm (add_comm z p) rfl]
          change _ ≫ (F.X z ◁ F.spin p (-z)) ≫ _ ≫ (F.X p ◁ F.spin z (-p)) ≫ _ = _
          rw [BraidedCategory.braiding_naturality_right_assoc, SymmetricCategory.symmetry_assoc]
        conv_lhs => rw [e₀, ← whisker_exchange_assoc (F.spin p (-z)),
          ← whiskerLeft_comp_assoc (f := F.spin z p), spin_spin, add_neg_cancel, spin_zero,
          whiskerLeft_id, Category.id_comp, ← comp_whiskerRight_assoc, spin_spin]
        simp
      have key : (F.spin p z ▷ (F.X z ⊗ F.X ps.sum)) ≫ (F.X p ◁ (F.spin z p ▷ F.X ps.sum)) ≫
          (F.X p ◁ F.mul rfl) ≫ F.mul h₁ = (F.X p ◁ F.mul rfl) ≫ F.mul h₁ := by
        rw [← cancel_epi (α_ (F.X p) (F.X z) (F.X ps.sum)).hom,
          ← F.mul_assoc rfl (show p + z + ps.sum = s by omega) rfl h₁,
          ← associator_naturality_left_assoc, ← associator_naturality_middle_assoc,
          ← F.mul_assoc rfl (show p + z + ps.sum = s by omega) rfl h₁,
          ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, e]
      simp only [comp_succ_add_single_zero, Pi.single_eq_same]
      simp only [← whisker_exchange_assoc (F.spin z _)]
      simp only [← spin_spin, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      rw [← whisker_exchange_assoc (F.spin p z), ← whisker_exchange_assoc (F.spin p z), key]
    | succ j =>
      change (F.spin p (ps.get j) ▷ (F.X z ⊗ F.legsObj ps)) ≫
        (F.X p ◁ ((F.spin z (t 0 + (Pi.single j.succ p : Fin (ps.length + 1) → ℤ) 0) ▷
          F.legsObj ps) ≫
          (F.X z ◁ F.legsMul ps ((t + Pi.single j.succ p : Fin (ps.length + 1) → ℤ) ∘ Fin.succ)) ≫
          F.mul rfl)) ≫ F.mul h₁ =
        (F.X p ◁ ((F.spin z (t 0) ▷ F.legsObj ps) ≫ (F.X z ◁ F.legsMul ps (t ∘ Fin.succ)) ≫
          F.mul rfl)) ≫ F.mul h₁
      rw [comp_succ_add_single_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, add_zero]
      simp only [whiskerLeft_comp, Category.assoc]
      rw [← whisker_exchange_assoc]
      congr 1
      -- bring the second circle to the front
      have swap : ∀ (f : F.legsObj ps ⟶ F.X ps.sum),
          (F.X p ◁ (F.X z ◁ f)) ≫ (F.X p ◁ F.mul rfl) ≫ F.mul h₁ =
            ((α_ _ _ _).inv ≫ ((β_ (F.X p) (F.X z)).hom ▷ F.legsObj ps) ≫ (α_ _ _ _).hom) ≫
              (F.X z ◁ ((F.spin p (-z) ▷ F.legsObj ps) ≫ (F.X p ◁ f) ≫
                F.mul (rfl : p + ps.sum = p + ps.sum))) ≫ F.mul h' := by
        intro f
        rw [F.mul_mul_swap rfl h₁ rfl h', associator_inv_naturality_right_assoc,
          whisker_exchange_assoc, associator_naturality_right_assoc]
        simp only [Category.assoc, ← whiskerLeft_comp_assoc]
        rw [whisker_exchange_assoc]
      rw [swap, swap, ← Category.assoc (F.spin p _ ▷ _)]
      have nat : ∀ g : F.X p ⟶ F.X p,
          (g ▷ (F.X z ⊗ F.legsObj ps)) ≫
              ((α_ _ _ _).inv ≫ ((β_ (F.X p) (F.X z)).hom ▷ F.legsObj ps) ≫ (α_ _ _ _).hom) =
            ((α_ _ _ _).inv ≫ ((β_ (F.X p) (F.X z)).hom ▷ F.legsObj ps) ≫ (α_ _ _ _).hom) ≫
              (F.X z ◁ (g ▷ F.legsObj ps)) := by
        intro g
        rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
          BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
          associator_naturality_middle]
        simp only [Category.assoc]
      rw [nat, Category.assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc, spin_spin,
        add_comm (ps.get j), ← spin_spin, comp_whiskerRight_assoc,
        legsMul_pair_head ps p (t ∘ Fin.succ) j rfl]

/-- Two legs change places twice. -/
theorem legsMul_pair : ∀ (ps : List ℤ) (t : Fin ps.length → ℤ) (i j : Fin ps.length), i ≠ j →
    F.legsMul ps (t + (Pi.single i (ps.get j) + Pi.single j (ps.get i))) = F.legsMul ps t
  | [], _, i, _, _ => i.elim0
  | p :: ps, t, i, j, hij => by
    have cons : ∀ u : Fin (ps.length + 1) → ℤ, F.legsMul (p :: ps) u =
        (F.spin p (u 0) ▷ F.legsObj ps) ≫ (F.X p ◁ F.legsMul ps (u ∘ Fin.succ)) ≫
          F.mul List.sum_cons.symm := fun u => rfl
    rw [cons, cons]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j =>
        rw [← add_assoc, comp_succ_add_single_succ, comp_succ_add_single_zero]
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm,
          add_zero]
        rw [← spin_spin, comp_whiskerRight_assoc]
        exact congrArg (_ ≫ ·) (F.legsMul_pair_head ps p _ j _)
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        rw [add_comm (Pi.single _ _) (Pi.single _ _), ← add_assoc, comp_succ_add_single_succ,
          comp_succ_add_single_zero]
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm,
          add_zero]
        rw [← spin_spin, comp_whiskerRight_assoc]
        exact congrArg (_ ≫ ·) (F.legsMul_pair_head ps p _ i _)
      | succ j =>
        rw [← add_assoc, comp_succ_add_single_succ, comp_succ_add_single_succ,
          add_assoc (t ∘ Fin.succ)]
        simp only [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm,
          Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, add_zero]
        exact congrArg (fun k => _ ≫ (F.X p ◁ k) ≫ _)
          (legsMul_pair ps (t ∘ Fin.succ) i j fun e => hij (e ▸ rfl))

/-- A handle passes through another one. -/
theorem handle_through (a b a' b' : ℤ) {s v u : ℤ} (h : 2 + s = v) (hv : 2 + v = u) :
    F.leftMul (F.handle a' b') h ≫ F.leftMul (F.handle a b) hv =
      F.leftMul (F.handle a' b') h ≫ F.leftMul (F.handle (a + 2) b) hv := by
  conv_lhs => rw [leftMul, Category.assoc, Category.assoc, F.mul_leftMul_handle a b, spin_two,
    id_whiskerRight, Category.id_comp]
  conv_rhs => rw [leftMul, Category.assoc, Category.assoc]

/-- One loop of a handle is moved through another handle. -/
theorem handle_slide (a b a' b' : ℤ) {s v u : ℤ} (h : 2 + s = v) (hv : 2 + v = u) :
    F.leftMul (F.handle a' b') h ≫ F.leftMul (F.handle a b) hv =
      F.leftMul (F.handle a' (b' - (b + 1))) h ≫ F.leftMul (F.handle (a + a' + 1) b) hv := by
  have hx : ∀ β : ℤ, F.leftMul (F.handle a' β) h =
      (λ_ (F.X s)).inv ≫ (F.pair (show a' + 1 + (1 - a') = 2 by ring) ▷ F.X s) ≫
        (α_ _ _ _).hom ≫ (F.spin (a' + 1) (β + 1) ▷ (F.X (1 - a') ⊗ F.X s)) ≫
        (F.X (a' + 1) ◁ F.mul (rfl : 1 - a' + s = 1 - a' + s)) ≫
        F.mul (show a' + 1 + (1 - a' + s) = v by omega) := by
    intro β
    simp only [leftMul, handle, comp_whiskerRight, Category.assoc]
    rw [F.mul_assoc _ h rfl (by omega), associator_naturality_left_assoc]
  rw [hx, hx]
  simp only [Category.assoc]
  rw [F.mul_leftMul_handle a b, whisker_exchange_assoc, ← comp_whiskerRight_assoc, spin_spin,
    show b' + 1 + -(b + 1) = b' - (b + 1) + 1 by ring, show a + (a' + 1) = a + a' + 1 by ring]

/-- Parameters related by the moves give the same composite. -/
theorem eval_eq_of_equiv {ps : List ℤ} {x y : HandleMoves.Params (Fin ps.length)}
    (hxy : HandleMoves.Equiv ps.get x y) (hx : 2 * (x.handles.length : ℤ) + ps.sum = 2)
    (hy : 2 * (y.handles.length : ℤ) + ps.sum = 2) : F.eval ps x hx = F.eval ps y hy := by
  induction hxy with
  | refl => rfl
  | symm a b _ ih => exact (ih hy hx).symm
  | trans a b c hab _ ih ih' =>
    have hb : 2 * (b.handles.length : ℤ) + ps.sum = 2 := by
        rw [← HandleMoves.Equiv.length_eq hab]; exact hx
    exact (ih hx hb).trans (ih' hb hy)
  | rel a b st =>
    unfold eval
    cases st with
    | perm t h => simp only [F.handlesMul_perm h]
    | turn a b l t => simp only [handlesMul, ← F.handle_turn a b]
    | shear a b l t => simp only [handlesMul, ← F.handle_shear a b]
    | rot i l t =>
      rw [F.legsMul_congr ps (t := t) (t' := t + Pi.single i (ps.get i - 1)) fun j => by
        by_cases e : j = i
        · subst e; exact ⟨-1, by simp⟩
        · simp [e]]
    | diag l t =>
      rw [legsMul_add_one, Category.assoc, ← Category.assoc (F.spin _ _), spin_handlesMul,
        spin_two, Category.comp_id]
    | pair h l t => rw [F.legsMul_pair ps t _ _ h]
    | double i h l t =>
      simp only [handlesMul]
      rw [← F.leftMul_handlesMul _ l rfl (by simp only [List.length_cons] at hx; push_cast at hx
                                             omega) rfl]
      simp only [← Category.assoc]
      rw [F.legsMul_double ps (t + Pi.single i 2) i, add_assoc, ← Pi.single_add, add_neg_cancel,
        Pi.single_zero, add_zero]
    | push i a b l t =>
      simp only [List.length_cons] at hx
      push_cast at hx
      simp only [handlesMul]
      rw [← F.leftMul_handlesMul (F.handle a b) l rfl (by omega) rfl,
        ← F.leftMul_handlesMul (F.handle (a + ps.get i) b) l rfl (by omega) rfl]
      simp only [← Category.assoc]
      rw [F.legsMul_push ps t i a b, sub_eq_add_neg, ← Pi.single_neg]
    | through a b h l t => simp only [handlesMul, Category.assoc, F.handle_through a b h.1 h.2]
    | slide a b a' b' l t => simp only [handlesMul, Category.assoc, F.handle_slide a b a' b']

end FramedFrobenius

end CobordismLow
