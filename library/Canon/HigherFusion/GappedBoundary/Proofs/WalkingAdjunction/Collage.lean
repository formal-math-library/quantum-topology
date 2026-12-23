import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.Order.Fin.Basic

/-!
# The collage of words under the right adjoint of the walking adjunction

The words of the walking adjunction out of one of its objects to `1` (left objects) and to `2`
(right objects), with the maps of words, and the maps from a left word to a right one followed by
the right adjoint. The start is marked when the words leave `2`. Every map from left to right
factors through a unit arrow `L n ⟶ R (n + 1)` or a counit arrow `L n ⟶ R n`, according to whether
it misses the marked last letter.
-/

namespace HigherFusion

open CategoryTheory

/-- A word out of `1` (`s = false`) or out of `2` (`s = true`), to `1` or, if `right`, to `2`. -/
@[ext]
structure WordCollage (s : Bool) : Type where
  /-- Whether the word ends at `2`. -/
  right : Bool
  /-- The number of letters. -/
  len : ℕ
  /-- A marked letter is present. -/
  pos : right = true ∨ s = true → 0 < len

namespace WordCollage

variable {s : Bool}

/-- A map of the collage: a monotone map of letters, keeping the marked ones of its source. -/
@[ext]
structure Hom (X Y : WordCollage s) : Type where
  /-- The map of letters. -/
  toOrderHom : Fin X.len →o Fin Y.len
  /-- Nothing leads from right to left. -/
  right_of_right : X.right = true → Y.right = true
  /-- A marked first letter stays first. -/
  map_first : s = true → ∀ x : Fin X.len, (x : ℕ) = 0 → (toOrderHom x : ℕ) = 0
  /-- A marked last letter stays last. -/
  map_last : X.right = true → ∀ x : Fin X.len, (x : ℕ) + 1 = X.len →
    (toOrderHom x : ℕ) + 1 = Y.len

instance : SmallCategory (WordCollage s) where
  Hom := Hom
  id _ := ⟨OrderHom.id, id, fun _ _ h ↦ h, fun _ _ h ↦ h⟩
  comp f g := ⟨g.toOrderHom.comp f.toOrderHom, g.right_of_right ∘ f.right_of_right,
    fun h x hx ↦ g.map_first h _ (f.map_first h x hx),
    fun h x hx ↦ g.map_last (f.right_of_right h) _ (f.map_last h x hx)⟩

/-- The image of a letter. -/
abbrev val {X Y : WordCollage s} (f : X ⟶ Y) (x : Fin X.len) : ℕ :=
  Hom.toOrderHom f x

@[simp]
theorem val_id {X : WordCollage s} (x : Fin X.len) : val (𝟙 X) x = x :=
  rfl

@[simp]
theorem val_comp {X Y Z : WordCollage s} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Fin X.len) :
    val (f ≫ g) x = val g (Hom.toOrderHom f x) :=
  rfl

theorem hom_ext {X Y : WordCollage s} {f g : X ⟶ Y} (h : ∀ x, val f x = val g x) : f = g :=
  Hom.ext (OrderHom.ext _ _ (funext fun x ↦ Fin.ext (h x)))

theorem arrow_ext {X Y X' Y' : WordCollage s} {f : X ⟶ Y} {g : X' ⟶ Y'} (hX : X = X') (hY : Y = Y')
    (h : ∀ (x : Fin X.len) (x' : Fin X'.len), (x : ℕ) = x' → val f x = val g x') :
    Arrow.mk f = Arrow.mk g := by
  subst hX hY
  rw [hom_ext fun x ↦ h x x rfl]

theorem val_congr {X Y : WordCollage s} (f : X ⟶ Y) {x y : Fin X.len} (h : (x : ℕ) = y) :
    val f x = val f y :=
  congrArg _ (Fin.ext h)

/-- The map misses the last letter of its target. -/
def Misses {X Y : WordCollage s} (f : X ⟶ Y) : Prop :=
  ∀ x, val f x + 1 < Y.len

theorem Misses.comp {X Y Z : WordCollage s} {g : Y ⟶ Z} (h : Misses g) (f : X ⟶ Y) :
    Misses (f ≫ g) :=
  fun _ ↦ h _

/-- The unit arrows `L n ⟶ R (n + 1)`. -/
structure IsUnitArrow {X Y : WordCollage s} (f : X ⟶ Y) : Prop where
  left : X.right = false
  right : Y.right = true
  len : Y.len = X.len + 1
  val : ∀ x, WordCollage.val f x = x

/-- The counit arrows `L n ⟶ R n`. -/
structure IsCounitArrow {X Y : WordCollage s} (f : X ⟶ Y) : Prop where
  left : X.right = false
  right : Y.right = true
  len : Y.len = X.len
  val : ∀ x, WordCollage.val f x = x

/-- An arrow is a unit or a counit arrow. -/
def IsBasic (a : Arrow (WordCollage s)) : Prop :=
  IsUnitArrow a.hom ∨ IsCounitArrow a.hom

theorem IsBasic.left {a : Arrow (WordCollage s)} (h : IsBasic a) : a.left.right = false :=
  h.elim (·.left) (·.left)

theorem IsBasic.right {a : Arrow (WordCollage s)} (h : IsBasic a) : a.right.right = true :=
  h.elim (·.right) (·.right)

theorem IsUnitArrow.misses {X Y : WordCollage s} {f : X ⟶ Y} (h : IsUnitArrow f) : Misses f :=
  fun x ↦ by have := h.val x; have := h.len; omega

theorem IsCounitArrow.not_misses {X Y : WordCollage s} {f : X ⟶ Y} (h : IsCounitArrow f) :
    ¬ Misses f := fun hf ↦ by
  have hp := Y.pos (Or.inl h.right)
  have := h.len
  have := hf ⟨X.len - 1, by omega⟩
  have := h.val ⟨X.len - 1, by omega⟩
  simp only at *
  omega

/-- Maps out of the target of a counit arrow hit the last letter. -/
theorem IsCounitArrow.not_misses_comp {X Y Z : WordCollage s} {f : X ⟶ Y} (h : IsCounitArrow f)
    (g : Y ⟶ Z) : ¬ Misses (f ≫ g) := fun hf ↦ by
  have hp := Y.pos (Or.inl h.right)
  have := h.len
  have hx := hf ⟨X.len - 1, by omega⟩
  simp only [WordCollage.val, val_comp] at hx
  have := g.map_last h.right (Hom.toOrderHom f ⟨X.len - 1, by omega⟩)
    (by rw [show (Hom.toOrderHom f ⟨X.len - 1, by omega⟩ : ℕ) = X.len - 1 from h.val _]; omega)
  omega

/-- A left word followed by a unit arrow is basic only for an identity. -/
theorem IsUnitArrow.eq_id_of_basic_comp {X Y Z : WordCollage s} {g : Y ⟶ Z} (h : IsUnitArrow g)
    (f : X ⟶ Y) (hX : X.right = false) (hb : IsBasic (Arrow.mk (f ≫ g))) :
    Arrow.mk f = Arrow.mk (𝟙 X) := by
  rcases hb with hb | hb
  · have := h.len
    have : Z.len = X.len + 1 := hb.len
    refine arrow_ext rfl (WordCollage.ext (h.left.trans hX.symm) (by omega)) fun x x' e ↦ ?_
    have := hb.val x
    simp only [Arrow.mk_hom, val_comp, h.val] at this
    simpa using this.trans e
  · exact (hb.not_misses (h.misses.comp f)).elim

/-- A counit arrow followed by a map is basic only for an identity. -/
theorem IsCounitArrow.eq_id_of_basic_comp {X Y Z : WordCollage s} {f : X ⟶ Y}
    (h : IsCounitArrow f) (g : Y ⟶ Z) (hb : IsBasic (Arrow.mk (f ≫ g))) :
    Arrow.mk g = Arrow.mk (𝟙 Y) := by
  rcases hb with hb | hb
  · exact (h.not_misses_comp g hb.misses).elim
  · have := h.len
    have : Z.len = X.len := hb.len
    refine arrow_ext rfl (WordCollage.ext (hb.right.trans h.right.symm) (by omega))
      fun y y' e ↦ ?_
    have hy : (y : ℕ) < X.len := by have := y.isLt; omega
    have hx := hb.val ⟨y, hy⟩
    simp only [Arrow.mk_hom, val_comp] at hx
    rw [val_id, ← e, ← val_congr g (show (Hom.toOrderHom f ⟨y, hy⟩ : ℕ) = y from h.val _)]
    exact hx

theorem exists_isUnitArrow {Y : WordCollage s} (hY : Y.right = true)
    (hs : s = true → 1 < Y.len) : ∃ (X : WordCollage s) (f : X ⟶ Y), IsUnitArrow f := by
  have hp := Y.pos (Or.inl hY)
  refine ⟨⟨false, Y.len - 1, fun h ↦ ?_⟩, ⟨⟨
      fun x ↦ ⟨x, (Nat.lt_of_lt_of_le x.isLt (Nat.sub_le _ _) : (x : ℕ) < Y.len)⟩,
    fun _ _ h ↦ h⟩, fun h ↦ ?_,
    fun _ _ h ↦ h, fun h ↦ ?_⟩, rfl, hY, by simp only; omega, fun _ ↦ rfl⟩
  · rcases h with h | h
    · simp at h
    · have := hs h
      omega
  all_goals simp at h

theorem exists_isCounitArrow {X : WordCollage s} (hX : X.right = false) (hp : 0 < X.len) :
    ∃ (Y : WordCollage s) (f : X ⟶ Y), IsCounitArrow f :=
  ⟨⟨true, X.len, fun _ ↦ hp⟩, ⟨OrderHom.id, fun _ ↦ rfl, fun _ _ h ↦ h, fun _ _ h ↦ h⟩,
    hX, rfl, rfl, fun _ ↦ rfl⟩

/-- A map missing the last letter factors through the unit arrow of that letter. -/
theorem exists_factor_unit {X Y : WordCollage s} {f : X ⟶ Y} (hX : X.right = false)
    (hY : Y.right = true) (hf : Misses f) :
    ∃ (U : WordCollage s) (g : X ⟶ U) (u : U ⟶ Y), IsUnitArrow u ∧ g ≫ u = f := by
  obtain ⟨U, u, hu⟩ := exists_isUnitArrow hY fun h ↦ by
    have := hf ⟨0, X.pos (Or.inr h)⟩
    omega
  have := hu.len
  exact ⟨U, ⟨⟨fun x ↦ ⟨val f x, by have := hf x; omega⟩, fun _ _ h ↦ (Hom.toOrderHom f).monotone h⟩,
    fun h ↦ by simp [hX] at h, fun h x hx ↦ Hom.map_first f h x hx, fun h ↦ by simp [hX] at h⟩,
    u, hu, hom_ext fun x ↦ hu.val _⟩

/-- A map hitting the last letter factors through the counit arrow of its source. -/
theorem exists_factor_counit {X Y : WordCollage s} {f : X ⟶ Y} (hX : X.right = false)
    (hY : Y.right = true) (hf : ¬ Misses f) :
    ∃ (V : WordCollage s) (c : X ⟶ V) (g : V ⟶ Y), IsCounitArrow c ∧ c ≫ g = f := by
  obtain ⟨x₀, hx₀⟩ := not_forall.1 hf
  have hx : val f x₀ + 1 = Y.len := le_antisymm (Hom.toOrderHom f x₀).isLt (not_lt.1 hx₀)
  obtain ⟨V, c, hc⟩ := exists_isCounitArrow hX (Nat.zero_lt_of_lt x₀.isLt)
  have hl := hc.len
  refine ⟨V, c, ⟨⟨fun y ↦ Hom.toOrderHom f ⟨y, by omega⟩,
    fun _ _ h ↦ (Hom.toOrderHom f).monotone h⟩, fun _ ↦ hY, fun h y hy ↦ ?_, fun _ y hy ↦ ?_⟩,
    hc, hom_ext fun x ↦ ?_⟩
  · exact Hom.map_first f h _ hy
  · refine le_antisymm (Hom.toOrderHom f _).isLt (hx.symm.trans_le (Nat.add_le_add_right ?_ 1))
    exact (Hom.toOrderHom f).monotone (show (x₀ : ℕ) ≤ y by omega)
  · exact val_congr f (hc.val x)

/-- Arrows with equal composites with the unit arrows into one word are equal. -/
theorem arrow_eq_of_comp_unit {X Y X' Y' Z Z' : WordCollage s} {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (hg : IsUnitArrow g) (hg' : IsUnitArrow g') {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (e : Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g')) : Arrow.mk f = Arrow.mk f' := by
  obtain rfl : X = X' := congrArg (·.left) e
  obtain rfl : Z = Z' := congrArg (·.right) e
  have h := Arrow.mk_injective _ _ e
  have := hg.len
  have := hg'.len
  refine arrow_ext rfl (WordCollage.ext (hg.left.trans hg'.left.symm) (by omega)) fun x x' ex ↦ ?_
  obtain rfl := Fin.ext ex
  simpa [hg.val, hg'.val] using congrArg (fun k ↦ val k x) h

/-- Arrows with equal composites after the counit arrows out of one word are equal. -/
theorem arrow_eq_of_counit_comp {X Y X' Y' Z Z' : WordCollage s} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (hf : IsCounitArrow f) (hf' : IsCounitArrow f') {g : Y ⟶ Z} {g' : Y' ⟶ Z'}
    (e : Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g')) : Arrow.mk g = Arrow.mk g' := by
  obtain rfl : X = X' := congrArg (·.left) e
  obtain rfl : Z = Z' := congrArg (·.right) e
  have h := Arrow.mk_injective _ _ e
  have := hf.len
  have := hf'.len
  obtain rfl : Y = Y' := WordCollage.ext (hf.right.trans hf'.right.symm) (by omega)
  refine congrArg Arrow.mk (hom_ext fun y ↦ ?_)
  have h' := congrArg (fun k ↦ val k ⟨y, by omega⟩) h
  simp only [val_comp] at h'
  rwa [val_congr g (show val f ⟨y, by omega⟩ = y from hf.val _),
    val_congr g' (show val f' ⟨y, by omega⟩ = y from hf'.val _)] at h'

/-- Basic arrows of one kind with equal sources, or equal targets, are equal. -/
theorem IsUnitArrow.arrow_eq {X Y X' : WordCollage s} {f : X ⟶ Y} {f' : X' ⟶ Y}
    (h : IsUnitArrow f) (h' : IsUnitArrow f') : Arrow.mk f = Arrow.mk f' := by
  have := h.len
  have := h'.len
  refine arrow_ext (WordCollage.ext (h.left.trans h'.left.symm) (by omega)) rfl fun x x' e ↦ ?_
  rw [h.val, h'.val, e]

theorem IsCounitArrow.arrow_eq {X Y Y' : WordCollage s} {f : X ⟶ Y} {f' : X ⟶ Y'}
    (h : IsCounitArrow f) (h' : IsCounitArrow f') : Arrow.mk f = Arrow.mk f' := by
  have := h.len
  have := h'.len
  refine arrow_ext rfl (WordCollage.ext (h.right.trans h'.right.symm) (by omega)) fun x x' e ↦ ?_
  rw [h.val, h'.val, e]

/-- The word of no letters: `L 0` out of `1` and `R 1` out of `2`. -/
def free (s : Bool) : WordCollage s :=
  ⟨s, if s then 1 else 0, by cases s <;> simp⟩

theorem eq_free_of_hom_to_free {X : WordCollage false} (f : X ⟶ free false) : X = free false := by
  refine WordCollage.ext ?_ ?_
  · by_contra h
    exact Bool.false_ne_true (Hom.right_of_right f (by simpa [free] using h))
  · by_contra h
    exact (Hom.toOrderHom f ⟨0, Nat.pos_of_ne_zero h⟩).elim0

theorem eq_free_of_hom_from_free {Y : WordCollage true} (f : free true ⟶ Y) : Y = free true := by
  have hr : Y.right = true := Hom.right_of_right f rfl
  refine WordCollage.ext hr ?_
  have h₀ := Hom.map_first f rfl ⟨0, by simp [free]⟩ rfl
  have h₁ := Hom.map_last f rfl ⟨0, by simp [free]⟩ rfl
  simp [free]
  omega

instance (s : Bool) : Subsingleton (free s ⟶ free s) where
  allEq f g := hom_ext fun x ↦ by
    have hf := (Hom.toOrderHom f x).isLt
    have hg := (Hom.toOrderHom g x).isLt
    have : (free s).len ≤ 1 := by cases s <;> simp [free]
    show val f x = val g x
    simp only [val]
    omega

end WordCollage

end HigherFusion
