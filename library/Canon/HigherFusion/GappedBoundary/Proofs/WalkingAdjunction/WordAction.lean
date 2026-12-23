import Canon.HigherFusion.GappedBoundary.BarShape
import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.Collage
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.EqToHom

/-!
# Concatenation with the words of a cell of the walking adjunction

In a cell of the walking adjunction the word of the segment from `i` to `j`, followed by a word of
the collage out of the object at `j`, is a word of the collage out of the object at `i`, the
marked letters at `j` being identified. This is a functor of the chain position and the word of
the collage, compatible with longer segments and with restriction, and it keeps unit and counit
arrows.

## Main definitions

* `HigherFusion.FreeAdjunctionCell.concat`: the functor.

## Main results

* `HigherFusion.FreeAdjunctionCell.concat_self`, `HigherFusion.FreeAdjunctionCell.concat_trans`,
  `HigherFusion.FreeAdjunctionCell.concat_restrict`: identity, associativity, restriction.
-/

namespace HigherFusion

open CategoryTheory Simplicial

namespace WordCollage

variable {s : Bool}

@[simp]
theorem val_eqToHom {X Y : WordCollage s} (h : X = Y) (x : Fin X.len) :
    val (eqToHom h) x = x := by
  subst h
  rfl

/-- Functors into the collage with the same words and the same maps of letters are equal. -/
theorem functor_ext {C : Type*} [Category C] {F G : C ⥤ WordCollage s}
    (hr : ∀ X, (F.obj X).right = (G.obj X).right) (hl : ∀ X, (F.obj X).len = (G.obj X).len)
    (hv : ∀ {X Y : C} (f : X ⟶ Y) (x : Fin (F.obj X).len) (x' : Fin (G.obj X).len),
      (x : ℕ) = x' → val (F.map f) x = val (G.map f) x') : F = G := by
  refine CategoryTheory.Functor.ext (fun X ↦ WordCollage.ext (hr X) (hl X))
    fun X Y f ↦ hom_ext fun x ↦ ?_
  rw [val_comp, val_comp, val_eqToHom]
  refine hv f x _ ?_
  exact (val_eqToHom (WordCollage.ext (hr X) (hl X)) x).symm

end WordCollage

namespace FreeAdjunctionCell

open WordCollage (val)

variable {a b : ℕ} (w : FreeAdjunctionCell a b)

/-- Whether the object at `i` is `2`. -/
abbrev atTwo (i : Fin (a + 1)) : Bool :=
  decide (w.obj i = 2)

/-- The number of letters identified at the `j`-th object. -/
abbrev gap (j : Fin (a + 1)) : ℕ :=
  if w.obj j = 2 then 1 else 0

variable {w} {i j k : Fin (a + 1)}

theorem len_add_gap (r : Fin (b + 1)) (h : i ≤ j) (h' : j ≤ k) :
    w.len r i j h + w.len r j k h' = w.len r i k (h.trans h') + w.gap j := by
  simpa using w.len_add r i j k h h'

theorem len_self_gap (r : Fin (b + 1)) (i : Fin (a + 1)) : w.len r i i le_rfl = w.gap i := by
  simpa using w.len_self r i

theorem gap_le_len (r : Fin (b + 1)) (h : i ≤ j) :
    w.gap i ≤ w.len r i j h ∧ w.gap j ≤ w.len r i j h := by
  constructor
  · by_cases hj : w.obj i = 2 <;> simp only [gap, hj, if_true, if_false, zero_le]
    exact w.first_pos r i j h hj
  · by_cases hj : w.obj j = 2 <;> simp only [gap, hj, if_true, if_false, zero_le]
    exact w.last_pos r i j h hj

theorem gap_le_collage (z : WordCollage (w.atTwo j)) : w.gap j ≤ z.len := by
  by_cases hj : w.obj j = 2 <;> simp only [gap, hj, if_true, if_false, zero_le]
  exact z.pos (Or.inr (decide_eq_true hj))

variable (w)

/-- The word of the segment from `i` to `j`, then `z`. -/
def concatObj (h : i ≤ j) (r : Fin (b + 1)) (z : WordCollage (w.atTwo j)) :
    WordCollage (w.atTwo i) where
  right := z.right
  len := w.len r i j h + z.len - w.gap j
  pos hh := by
    have := gap_le_collage z
    have := (gap_le_len r h (w := w)).2
    rcases hh with hh | hh
    · have := z.pos (Or.inl hh)
      have : w.gap j ≤ 1 := by simp only [gap]; split_ifs <;> omega
      omega
    · have hi : w.obj i = 2 := of_decide_eq_true hh
      have := w.first_pos r i j h hi
      omega

variable {r r' r'' : Fin (b + 1)} {z z' z'' : WordCollage (w.atTwo j)}

/-- The letter to which a letter of a concatenation goes. -/
def concatLetter (h : i ≤ j) (hr : r ≤ r') (f : z ⟶ z')
    (x : Fin (w.concatObj h r z).len) : ℕ :=
  if hx : (x : ℕ) < w.len r i j h then w.map r r' hr i j h ⟨x, hx⟩
  else w.len r' i j h + val f ⟨x + w.gap j - w.len r i j h, by
    have : (x : ℕ) < w.len r i j h + z.len - w.gap j := x.isLt
    omega⟩ - w.gap j

variable {w}

/-- A letter of the segment, or a letter of the word of the collage. -/
theorem exists_add (h : i ≤ j) (x : Fin (w.concatObj h r z).len) :
    (x : ℕ) < w.len r i j h ∨ ∃ y : Fin z.len, (x : ℕ) + w.gap j = w.len r i j h + y := by
  refine or_iff_not_imp_left.2 fun hx ↦ ⟨⟨x + w.gap j - w.len r i j h, ?_⟩, ?_⟩
  · have : (x : ℕ) < w.len r i j h + z.len - w.gap j := x.isLt
    omega
  · simp only
    omega

theorem concatLetter_add (h : i ≤ j) (hr : r ≤ r') (f : z ⟶ z')
    (x : Fin (w.concatObj h r z).len) (y : Fin z.len)
    (e : (x : ℕ) + w.gap j = w.len r i j h + y) :
    w.concatLetter h hr f x + w.gap j = w.len r' i j h + val f y := by
  have := (gap_le_len r' h (w := w)).2
  unfold concatLetter
  split_ifs with hx
  · have hj : w.obj j = 2 := by
      by_contra hj
      simp only [gap, hj, if_false] at e
      omega
    simp only [gap, hj, if_true] at e ⊢
    have hy : (y : ℕ) = 0 := by omega
    have h₁ : val f y = 0 := WordCollage.Hom.map_first f (decide_eq_true hj) y hy
    have h₂ := w.map_last r r' hr i j h ⟨x, hx⟩ hj
      (by simp only; omega)
    omega
  · rw [WordCollage.val_congr f (show ((⟨x + w.gap j - w.len r i j h, _⟩ : Fin z.len) : ℕ) = y by
      simp only; omega)]
    omega

theorem concatLetter_lt (h : i ≤ j) (hr : r ≤ r') (f : z ⟶ z')
    (x : Fin (w.concatObj h r z).len) :
    w.concatLetter h hr f x < (w.concatObj h r' z').len := by
  show _ < w.len r' i j h + z'.len - w.gap j
  have := gap_le_collage z'
  rcases exists_add h x with hx | ⟨y, hy⟩
  · rw [show w.concatLetter h hr f x = w.map r r' hr i j h ⟨x, hx⟩ from dif_pos hx]
    have := (w.map r r' hr i j h ⟨x, hx⟩).isLt
    omega
  · have := concatLetter_add h hr f x y hy
    have := (WordCollage.Hom.toOrderHom f y).isLt
    simp only [WordCollage.val] at *
    omega

theorem concatLetter_mono (h : i ≤ j) (hr : r ≤ r') (f : z ⟶ z') :
    Monotone (w.concatLetter h hr f) := fun x x' hxx ↦ by
  have hle : (x : ℕ) ≤ x' := hxx
  rcases exists_add h x' with hx' | ⟨y', hy'⟩
  · rw [concatLetter, dif_pos (hle.trans_lt hx'), concatLetter, dif_pos hx']
    exact (w.map r r' hr i j h).monotone (Fin.mk_le_mk.2 hle)
  · have e' := concatLetter_add h hr f x' y' hy'
    rcases exists_add h x with hx | ⟨y, hy⟩
    · rw [show w.concatLetter h hr f x = w.map r r' hr i j h ⟨x, hx⟩ from dif_pos hx]
      have := (w.map r r' hr i j h ⟨x, hx⟩).isLt
      have := (gap_le_len r' h (w := w)).2
      by_cases hj : w.obj j = 2 <;> simp only [gap, hj, if_true, if_false] at * <;> omega
    · have e := concatLetter_add h hr f x y hy
      have := (WordCollage.Hom.toOrderHom f).monotone (show y ≤ y' from Fin.le_def.2 (by omega))
      simp only [WordCollage.val, Fin.le_def] at *
      omega

variable (w)

/-- The map of concatenations. -/
def concatHom (h : i ≤ j) (hr : r ≤ r') (f : z ⟶ z') :
    w.concatObj h r z ⟶ w.concatObj h r' z' where
  toOrderHom := ⟨fun x ↦ ⟨w.concatLetter h hr f x, concatLetter_lt h hr f x⟩,
    fun _ _ hxx ↦ concatLetter_mono h hr f hxx⟩
  right_of_right := WordCollage.Hom.right_of_right (X := z) (Y := z') f
  map_first hi x hx := by
    have hi' : w.obj i = 2 := of_decide_eq_true hi
    have hp := w.first_pos r i j h hi'
    show w.concatLetter h hr f x = 0
    rw [concatLetter, dif_pos (show (x : ℕ) < w.len r i j h by omega)]
    exact w.map_first r r' hr i j h _ hi' hx
  map_last hz x hx := by
    show w.concatLetter h hr f x + 1 = w.len r' i j h + z'.len - w.gap j
    have hxl : (x : ℕ) + 1 = w.len r i j h + z.len - w.gap j := hx
    have hp := z.pos (Or.inl hz)
    have := gap_le_collage z'
    have := concatLetter_add h hr f x ⟨z.len - 1, by omega⟩ (by simp only; omega)
    have := WordCollage.Hom.map_last f hz ⟨z.len - 1, by omega⟩ (by simp only; omega)
    simp only [WordCollage.val] at *
    omega

variable {w}

theorem val_concatHom_of_lt (h : i ≤ j) (hr : r ≤ r') (f : z ⟶ z')
    (x : Fin (w.concatObj h r z).len) (hx : (x : ℕ) < w.len r i j h) :
    val (w.concatHom h hr f) x = w.map r r' hr i j h ⟨x, hx⟩ :=
  dif_pos hx

theorem val_concatHom_add (h : i ≤ j) (hr : r ≤ r') (f : z ⟶ z')
    (x : Fin (w.concatObj h r z).len) (y : Fin z.len)
    (e : (x : ℕ) + w.gap j = w.len r i j h + y) :
    val (w.concatHom h hr f) x + w.gap j = w.len r' i j h + val f y :=
  concatLetter_add h hr f x y e

/-- Maps of concatenations keep letters when the map of the collage does. -/
theorem val_concatHom_refl (h : i ≤ j) (f : z ⟶ z') (hf : ∀ y, val f y = y)
    (x : Fin (w.concatObj h r z).len) : val (w.concatHom h (le_refl r) f) x = x := by
  rcases exists_add h x with hx | ⟨y, hy⟩
  · rw [val_concatHom_of_lt h _ f x hx, w.map_refl]
  · have := val_concatHom_add h (le_refl r) f x y hy
    rw [hf] at this
    omega

theorem concatHom_comp (h : i ≤ j) (hr : r ≤ r') (hr' : r' ≤ r'') (f : z ⟶ z') (g : z' ⟶ z'') :
    w.concatHom h (hr.trans hr') (f ≫ g) = w.concatHom h hr f ≫ w.concatHom h hr' g := by
  refine WordCollage.hom_ext fun x ↦ ?_
  rw [WordCollage.val_comp]
  rcases exists_add h x with hx | ⟨y, hy⟩
  · have e : (WordCollage.Hom.toOrderHom (w.concatHom h hr f) x : ℕ) =
        w.map r r' hr i j h ⟨x, hx⟩ := val_concatHom_of_lt h hr f x hx
    rw [val_concatHom_of_lt h _ _ x hx, w.map_trans r r' r'' hr hr',
      val_concatHom_of_lt h hr' g _ (by rw [e]; exact Fin.isLt _)]
    exact congrArg (fun u ↦ (w.map r' r'' hr' i j h u : ℕ)) (Fin.ext e.symm)
  · have e₁ := val_concatHom_add h hr f x y hy
    have e₂ := val_concatHom_add h hr' g (WordCollage.Hom.toOrderHom (w.concatHom h hr f) x)
      (WordCollage.Hom.toOrderHom f y) e₁
    have e₃ := val_concatHom_add h (hr.trans hr') (f ≫ g) x y hy
    rw [WordCollage.val_comp] at e₃
    omega

variable (w)

/-- The word of the segment from `i` to `j` at a position of the chain, then a word of the
collage. -/
def concat (h : i ≤ j) : Fin (b + 1) × WordCollage (w.atTwo j) ⥤ WordCollage (w.atTwo i) where
  obj X := w.concatObj h X.1 X.2
  map p := w.concatHom h (leOfHom p.1) p.2
  map_id _ := WordCollage.hom_ext fun x ↦
    val_concatHom_refl h _ (fun y ↦ WordCollage.val_id y) x
  map_comp p q := concatHom_comp h (leOfHom p.1) (leOfHom q.1) p.2 q.2

/-- Concatenation with an identity changes nothing. -/
theorem concat_self (i : Fin (a + 1)) : w.concat (le_refl i) = CategoryTheory.Prod.snd _ _ := by
  refine WordCollage.functor_ext (fun _ ↦ rfl) (fun X ↦ ?_) fun {X Y} p x x' e ↦ ?_
  · show w.len X.1 i i le_rfl + X.2.len - w.gap i = X.2.len
    rw [len_self_gap]
    omega
  · have h₁ := val_concatHom_add (le_refl i) (leOfHom p.1) p.2 x x'
      (by rw [len_self_gap]; omega)
    rw [len_self_gap] at h₁
    show val (w.concatHom (le_refl i) (leOfHom p.1) p.2) x = val p.2 x'
    omega

variable {w} in
/-- The letters of a concatenation in two steps. -/
theorem val_concatHom_concatHom (h : i ≤ j) (h' : j ≤ k) (hr : r ≤ r')
    {z z' : WordCollage (w.atTwo k)} (f : z ⟶ z')
    (x : Fin (w.concatObj h r (w.concatObj h' r z)).len)
    (x' : Fin (w.concatObj (h.trans h') r z).len) (e : (x : ℕ) = x') :
    val (w.concatHom h hr (w.concatHom h' hr f)) x =
      val (w.concatHom (h.trans h') hr f) x' := by
  have hl := len_add_gap r h h' (w := w)
  have hl' := len_add_gap r' h h' (w := w)
  have := (gap_le_len r h' (w := w)).1
  rcases exists_add h x with hx | ⟨u, hu⟩
  · have hx' : (x' : ℕ) < w.len r i k (h.trans h') := by omega
    rw [val_concatHom_of_lt h hr _ x hx, val_concatHom_of_lt _ hr _ x' hx']
    exact w.map_fst r r' hr i j k h h' ⟨x, hx⟩ ⟨x', hx'⟩ e
  · have eo := val_concatHom_add h hr (w.concatHom h' hr f) x u hu
    rcases exists_add h' u with hu' | ⟨y, hy⟩
    · have hx' : (x' : ℕ) < w.len r i k (h.trans h') := by omega
      have ei := val_concatHom_of_lt h' hr f u hu'
      rw [val_concatHom_of_lt _ hr _ x' hx']
      have hg : (if w.obj j = 2 then 1 else 0) = w.gap j := by simp [gap]
      have es := w.map_snd r r' hr i j k h h' ⟨u, hu'⟩ ⟨x', hx'⟩ (by simpa [hg, ← e] using hu)
      rw [hg] at es
      omega
    · have ei := val_concatHom_add h' hr f u y hy
      have ef := val_concatHom_add (h.trans h') hr f x' y (by omega)
      omega

/-- Concatenation in two steps is concatenation with the longer segment. -/
theorem concat_trans (h : i ≤ j) (h' : j ≤ k) :
    Functor.prod' (CategoryTheory.Prod.fst _ _) (w.concat h') ⋙ w.concat h =
      w.concat (h.trans h') := by
  refine WordCollage.functor_ext (fun _ ↦ rfl) (fun X ↦ ?_) fun {X Y} p x x' e ↦
    val_concatHom_concatHom h h' (leOfHom p.1) p.2 x x' e
  show w.len X.1 i j h + (w.len X.1 j k h' + X.2.len - w.gap k) - w.gap j =
    w.len X.1 i k (h.trans h') + X.2.len - w.gap k
  have := len_add_gap X.1 h h' (w := w)
  have := (gap_le_len X.1 h' (w := w)).2
  have := (gap_le_len X.1 h (w := w)).2
  omega

/-- Concatenation keeps unit arrows. -/
theorem isUnitArrow_concat (h : i ≤ j) (r : Fin (b + 1)) {f : z ⟶ z'}
    (hf : WordCollage.IsUnitArrow f) :
    WordCollage.IsUnitArrow
      ((w.concat h).map (X := (r, z)) (Y := (r, z')) (Prod.mkHom (𝟙 r) f)) where
  left := hf.left
  right := hf.right
  len := by
    show w.len r i j h + z'.len - w.gap j = w.len r i j h + z.len - w.gap j + 1
    have := gap_le_collage z
    have := hf.len
    omega
  val := val_concatHom_refl h f hf.val

/-- Concatenation keeps counit arrows. -/
theorem isCounitArrow_concat (h : i ≤ j) (r : Fin (b + 1)) {f : z ⟶ z'}
    (hf : WordCollage.IsCounitArrow f) :
    WordCollage.IsCounitArrow
      ((w.concat h).map (X := (r, z)) (Y := (r, z')) (Prod.mkHom (𝟙 r) f)) where
  left := hf.left
  right := hf.right
  len := by
    show w.len r i j h + z'.len - w.gap j = w.len r i j h + z.len - w.gap j
    have := hf.len
    omega
  val := val_concatHom_refl h f hf.val

/-- Concatenation commutes with restriction of cells. -/
theorem concat_restrict {a b a' b' : SimplexCategory} (w : FreeAdjunctionCell a.len b.len)
    (θ : a' ⟶ a) (φ : b' ⟶ b) {i j : Fin (a'.len + 1)} (h : i ≤ j) :
    (w.restrict θ φ).concat h =
      φ.toOrderHom.monotone.functor.prod (𝟭 (WordCollage ((w.restrict θ φ).atTwo j))) ⋙
        w.concat (θ.toOrderHom.monotone h) :=
  rfl

/-- The left adjoint followed by the word of no letters out of `2` is the word of one letter. -/
theorem leftAdjoint_concat_free :
    (leftAdjoint.concat (i := 0) (j := 1) (Fin.zero_le _)).obj (0, WordCollage.free _) =
      ⟨true, 1, fun _ ↦ Nat.one_pos⟩ :=
  WordCollage.ext rfl rfl

end FreeAdjunctionCell

end HigherFusion
