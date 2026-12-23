/-
A linear 2-category with a zero 1-cell and at most one line between two objects, for tests.
-/
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject

/-!
# The pointed line model of a linear 2-category

For a field `K` and a preordered set `P`, the objects are the elements of `P`; between any two
objects there is a zero 1-cell and, from `a` to `b` when `a ≤ b`, one more 1-cell, the line.  The
2-cells between two lines are the scalars of `K`, and the only 2-cell to or from a zero 1-cell
is zero.  Lines compose to lines, and any composite with a zero 1-cell is a zero 1-cell.

This is a linear 2-category whose categories of 1-cells have zero objects.  It has no zero
object, its fully faithful 1-cells are the lines, and a line from `a` to `b` is an equivalence
exactly when `b ≤ a`: so an object above another, inequivalent one has a proper nonzero
subobject.

## Main definitions and results

* `Canon.PointedLineModel.Pt K P`: the objects, with the bicategory structure.
* `Canon.PointedLineModel.locallyLinear`, `Canon.PointedLineModel.locallyPointed`: it is a linear
  2-category with zero 1-cells.
* `Canon.PointedLineModel.not_isZeroObject`, `Canon.PointedLineModel.isFullyFaithful_iff`,
  `Canon.PointedLineModel.isEquivalence_iff`: its zero objects, fully faithful 1-cells and
  equivalences.
-/

open CategoryTheory Bicategory

namespace Canon.PointedLineModel

universe u v

/-- Objects of the pointed line model over a field `K` and a preordered set `P`: the elements of
`P`. -/
@[ext] structure Pt (K : Type u) (P : Type v) : Type v where
  /-- The element of `P`. -/
  pt : P

variable {K : Type u} [Field K] {P : Type v} [Preorder P]

/-- 1-cells of the pointed line model: a zero 1-cell between any two objects, and one more
1-cell, the line, from `a` to `b` when `a ≤ b`. -/
@[ext] structure Arr (a b : Pt K P) : Type where
  /-- Whether the 1-cell is the line rather than the zero 1-cell. -/
  isLine : Bool
  /-- The line goes up in the order. -/
  le : isLine = true → a.pt ≤ b.pt

/-- The scalars allowed as 2-cells between two 1-cells: all of them between two lines, only zero
when one of the 1-cells is zero. -/
def cells (K : Type u) [Field K] (s t : Bool) : Submodule K K :=
  if (s && t) = true then ⊤ else ⊥

/-- A scalar is allowed between two 1-cells exactly when it is zero or both are lines. -/
theorem mem_cells_iff {s t : Bool} {x : K} : x ∈ cells K s t ↔ ((s && t) = false → x = 0) := by
  cases s <;> cases t <;> simp [cells]

/-- The unit scalar of a 1-cell: `1` for the line and `0` for the zero 1-cell. -/
def one (K : Type u) [Field K] (s : Bool) : K := if s = true then 1 else 0

/-- The unit scalar of a 1-cell is allowed between two 1-cells whose composite kind it is. -/
theorem one_mem (s t u : Bool) (h : (t && u) = s) : one K s ∈ cells K t u := by
  subst h; cases t <;> cases u <;> simp [cells, one]

/-- The category of 1-cells between two objects: the 2-cells are the allowed scalars, composed
by multiplication. -/
instance instCategoryArr (a b : Pt K P) : Category.{u} (Arr a b) where
  Hom f g := cells K f.isLine g.isLine
  id f := ⟨one K f.isLine, one_mem _ _ _ (Bool.and_self _)⟩
  comp {f g h} x y := ⟨x.1 * y.1, by
    have hx := mem_cells_iff.1 x.2
    have hy := mem_cells_iff.1 y.2
    refine mem_cells_iff.2 fun e => ?_
    rcases f with ⟨_ | _, _⟩ <;> rcases g with ⟨_ | _, _⟩ <;> rcases h with ⟨_ | _, _⟩ <;>
      simp_all⟩
  id_comp {f g} x := by
    have hx := mem_cells_iff.1 x.2
    apply Subtype.ext
    rcases f with ⟨_ | _, _⟩ <;> rcases g with ⟨_ | _, _⟩ <;> simp_all [one]
  comp_id {f g} x := by
    have hx := mem_cells_iff.1 x.2
    apply Subtype.ext
    rcases f with ⟨_ | _, _⟩ <;> rcases g with ⟨_ | _, _⟩ <;> simp_all [one]
  assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)


/-- The 2-cell given by an allowed scalar. -/
def cell {a b : Pt K P} {f g : Arr a b} (x : K) (h : x ∈ cells K f.isLine g.isLine) : f ⟶ g :=
  ⟨x, h⟩

/-- A 2-cell read as its scalar. -/
def val {a b : Pt K P} {f g : Arr a b} (x : f ⟶ g) : K := x.1

/-- The scalar of a 2-cell is allowed between its source and target. -/
theorem val_mem {a b : Pt K P} {f g : Arr a b} (x : f ⟶ g) :
    val x ∈ cells K f.isLine g.isLine :=
  x.2

/-- Two 2-cells with the same scalar are equal. -/
@[ext] theorem hom_ext {a b : Pt K P} {f g : Arr a b} {x y : f ⟶ g} (h : val x = val y) :
    x = y :=
  Subtype.ext h

/-- A 2-cell to or from a zero 1-cell has scalar zero. -/
theorem val_eq_zero {a b : Pt K P} {f g : Arr a b} (x : f ⟶ g)
    (h : (f.isLine && g.isLine) = false) : val x = 0 :=
  mem_cells_iff.1 x.2 h

/-- The identity 2-cell of a 1-cell has its unit scalar. -/
@[simp] theorem val_id_arr {a b : Pt K P} (f : Arr a b) : val (𝟙 f) = one K f.isLine := rfl

/-- The scalar of a composite of 2-cells is the product of their scalars. -/
@[simp] theorem val_comp_arr {a b : Pt K P} {f g h : Arr a b} (x : f ⟶ g) (y : g ⟶ h) :
    val (x ≫ y) = val x * val y := rfl

/-- The canonical invertible 2-cell between two 1-cells of the same kind. -/
def isoOfEq {a b : Pt K P} {f g : Arr a b} (h : f.isLine = g.isLine) : f ≅ g where
  hom := ⟨one K f.isLine, one_mem _ _ _ (by rw [h, Bool.and_self])⟩
  inv := ⟨one K f.isLine, one_mem _ _ _ (by rw [h, Bool.and_self])⟩
  hom_inv_id := by
    ext
    change one K f.isLine * one K f.isLine = one K f.isLine
    cases f.isLine <;> simp [one]
  inv_hom_id := by
    ext
    change one K f.isLine * one K f.isLine = one K g.isLine
    rw [← h]
    cases f.isLine <;> simp [one]


/-- Whiskering a scalar by a 1-cell: the scalar itself for the line, zero for the zero 1-cell. -/
def whisk (K : Type u) [Field K] (s : Bool) (x : K) : K := if s = true then x else 0

/-- A whiskered scalar is allowed between the composite 1-cells. -/
theorem whisk_mem {s t u t' u' : Bool} {x : K} (hx : x ∈ cells K t u) (ht : t' = (s && t) ∨
    t' = (t && s)) (hu : u' = (s && u) ∨ u' = (u && s)) : whisk K s x ∈ cells K t' u' := by
  have hx := mem_cells_iff.1 hx
  refine mem_cells_iff.2 fun e => ?_
  cases s <;> cases t <;> cases u <;> simp_all [whisk]

/-- The identity 1-cell of an object: the line. -/
def Arr.id (a : Pt K P) : Arr a a :=
  ⟨true, fun _ => le_rfl⟩

/-- The composite of two 1-cells: the line when both are lines, the zero 1-cell otherwise. -/
def Arr.comp {a b c : Pt K P} (f : Arr a b) (g : Arr b c) : Arr a c :=
  ⟨f.isLine && g.isLine, fun h => (f.le (by simp_all)).trans (g.le (by simp_all))⟩

/-- Whiskering a 2-cell on the left by a 1-cell. -/
def whiskerL {a b c : Pt K P} (f : Arr a b) {g h : Arr b c} (η : g ⟶ h) : f.comp g ⟶ f.comp h :=
  cell (whisk K f.isLine (val η)) (whisk_mem (val_mem η) (Or.inl rfl) (Or.inl rfl))

/-- Whiskering a 2-cell on the right by a 1-cell. -/
def whiskerR {a b c : Pt K P} {f g : Arr a b} (η : f ⟶ g) (h : Arr b c) : f.comp h ⟶ g.comp h :=
  cell (whisk K h.isLine (val η)) (whisk_mem (val_mem η) (Or.inr rfl) (Or.inr rfl))

/-- The scalar of a 2-cell whiskered on the left. -/
@[simp] theorem val_whiskerL {a b c : Pt K P} (f : Arr a b) {g h : Arr b c} (η : g ⟶ h) :
    val (whiskerL f η) = whisk K f.isLine (val η) := rfl

/-- The scalar of a 2-cell whiskered on the right. -/
@[simp] theorem val_whiskerR {a b c : Pt K P} {f g : Arr a b} (η : f ⟶ g) (h : Arr b c) :
    val (whiskerR η h) = whisk K h.isLine (val η) := rfl

omit [Field K] in
/-- A composite of 1-cells is the line exactly when both are lines. -/
@[simp] theorem comp_isLine {a b c : Pt K P} (f : Arr a b) (g : Arr b c) :
    (f.comp g).isLine = (f.isLine && g.isLine) := rfl

omit [Field K] in
/-- The identity 1-cell is the line. -/
@[simp] theorem id_isLine (a : Pt K P) : (Arr.id a).isLine = true := rfl

/-- The associator of the pointed line model. -/
def associatorIso {a b c d : Pt K P} (f : Arr a b) (g : Arr b c) (h : Arr c d) :
    (f.comp g).comp h ≅ f.comp (g.comp h) :=
  isoOfEq (Bool.and_assoc _ _ _)

/-- The left unitor of the pointed line model. -/
def leftUnitorIso {a b : Pt K P} (f : Arr a b) : (Arr.id a).comp f ≅ f :=
  isoOfEq (Bool.true_and _)

/-- The right unitor of the pointed line model. -/
def rightUnitorIso {a b : Pt K P} (f : Arr a b) : f.comp (Arr.id b) ≅ f :=
  isoOfEq (Bool.and_true _)

/-- The scalar of the associator. -/
@[simp] theorem val_associatorIso_hom {a b c d : Pt K P} (f : Arr a b) (g : Arr b c)
    (h : Arr c d) : val (associatorIso f g h).hom = one K (f.isLine && g.isLine && h.isLine) := rfl

/-- The scalar of the inverse of the associator. -/
@[simp] theorem val_associatorIso_inv {a b c d : Pt K P} (f : Arr a b) (g : Arr b c)
    (h : Arr c d) : val (associatorIso f g h).inv = one K (f.isLine && g.isLine && h.isLine) := rfl

/-- The scalar of the left unitor. -/
@[simp] theorem val_leftUnitorIso_hom {a b : Pt K P} (f : Arr a b) :
    val (leftUnitorIso f).hom = one K f.isLine := rfl

/-- The scalar of the inverse of the left unitor. -/
@[simp] theorem val_leftUnitorIso_inv {a b : Pt K P} (f : Arr a b) :
    val (leftUnitorIso f).inv = one K f.isLine := rfl

/-- The scalar of the right unitor. -/
@[simp] theorem val_rightUnitorIso_hom {a b : Pt K P} (f : Arr a b) :
    val (rightUnitorIso f).hom = one K (f.isLine && true) := rfl

/-- The scalar of the inverse of the right unitor. -/
@[simp] theorem val_rightUnitorIso_inv {a b : Pt K P} (f : Arr a b) :
    val (rightUnitorIso f).inv = one K (f.isLine && true) := rfl

/-- The pointed line model: composition of 1-cells gives the line when both are lines, and
whiskering by the line is the identity on scalars. -/
instance instBicategoryPt : Bicategory.{u, 0} (Pt K P) where
  Hom := Arr
  id := Arr.id
  comp := Arr.comp
  whiskerLeft f _ _ η := whiskerL f η
  whiskerRight η h := whiskerR η h
  associator := associatorIso
  leftUnitor := leftUnitorIso
  rightUnitor := rightUnitorIso
  whiskerLeft_id := by
    intro a b c f g
    apply hom_ext
    rcases f with ⟨_ | _, _⟩ <;> rcases g with ⟨_ | _, _⟩ <;> simp [whisk, one]
  whiskerLeft_comp := by
    intro a b c f g h i η θ
    apply hom_ext
    rcases f with ⟨_ | _, _⟩ <;> simp [whisk]
  id_whiskerLeft := by
    intro a b f g η
    apply hom_ext
    have h1 := val_eq_zero η
    rcases f with ⟨_ | _, _⟩ <;> rcases g with ⟨_ | _, _⟩ <;> simp_all [whisk, one]
  comp_whiskerLeft := by
    intro a b c d f g h h' η
    apply hom_ext
    have h1 := val_eq_zero η
    rcases f with ⟨_ | _, _⟩ <;> rcases g with ⟨_ | _, _⟩ <;> rcases h with ⟨_ | _, _⟩ <;>
      rcases h' with ⟨_ | _, _⟩ <;> simp_all [whisk, one]
  id_whiskerRight := by
    intro a b c f g
    apply hom_ext
    rcases f with ⟨_ | _, _⟩ <;> rcases g with ⟨_ | _, _⟩ <;> simp [whisk, one]
  comp_whiskerRight := by
    intro a b c f g h η θ i
    apply hom_ext
    rcases i with ⟨_ | _, _⟩ <;> simp [whisk]
  whiskerRight_id := by
    intro a b f g η
    apply hom_ext
    have h1 := val_eq_zero η
    rcases f with ⟨_ | _, _⟩ <;> rcases g with ⟨_ | _, _⟩ <;> simp_all [whisk, one]
  whiskerRight_comp := by
    intro a b c d f f' η g h
    apply hom_ext
    have h1 := val_eq_zero η
    rcases f with ⟨_ | _, _⟩ <;> rcases f' with ⟨_ | _, _⟩ <;> rcases g with ⟨_ | _, _⟩ <;>
      rcases h with ⟨_ | _, _⟩ <;> simp_all [whisk, one]
  whisker_assoc := by
    intro a b c d f g g' η h
    apply hom_ext
    have h1 := val_eq_zero η
    rcases f with ⟨_ | _, _⟩ <;> rcases g with ⟨_ | _, _⟩ <;> rcases g' with ⟨_ | _, _⟩ <;>
      rcases h with ⟨_ | _, _⟩ <;> simp_all [whisk, one]
  whisker_exchange := by
    intro a b c f g h i η θ
    apply hom_ext
    have h1 := val_eq_zero η
    have h2 := val_eq_zero θ
    rcases f with ⟨_ | _, _⟩ <;> rcases g with ⟨_ | _, _⟩ <;> rcases h with ⟨_ | _, _⟩ <;>
      rcases i with ⟨_ | _, _⟩ <;> simp_all [whisk, mul_comm]
  pentagon := by
    intro a b c d e f g h i
    apply hom_ext
    rcases f with ⟨_ | _, _⟩ <;> rcases g with ⟨_ | _, _⟩ <;> rcases h with ⟨_ | _, _⟩ <;>
      rcases i with ⟨_ | _, _⟩ <;> simp [whisk, one]
  triangle := by
    intro a b c f g
    apply hom_ext
    rcases f with ⟨_ | _, _⟩ <;> rcases g with ⟨_ | _, _⟩ <;> simp [whisk, one]


/-- The scalar of a 2-cell whiskered on the left by a 1-cell of the bicategory. -/
@[simp] theorem val_whiskerLeft {a b c : Pt K P} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    val (f ◁ η) = whisk K f.isLine (val η) := rfl

/-- The scalar of a 2-cell whiskered on the right by a 1-cell of the bicategory. -/
@[simp] theorem val_whiskerRight {a b c : Pt K P} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    val (η ▷ h) = whisk K h.isLine (val η) := rfl

/-- The identity 2-cell of a 1-cell of the bicategory has its unit scalar. -/
@[simp] theorem val_id {a b : Pt K P} (f : a ⟶ b) : val (𝟙 f) = one K f.isLine := rfl

/-- The scalar of a composite of 2-cells of the bicategory is the product of their scalars. -/
@[simp] theorem val_comp {a b : Pt K P} {f g h : a ⟶ b} (x : f ⟶ g) (y : g ⟶ h) :
    val (x ≫ y) = val x * val y := rfl

/-- A composite of 1-cells of the bicategory is the line exactly when both are lines. -/
@[simp] theorem isLine_comp {a b c : Pt K P} (f : a ⟶ b) (g : b ⟶ c) :
    Arr.isLine (f ≫ g) = (f.isLine && g.isLine) := rfl

/-- The identity 1-cell of an object of the bicategory is the line. -/
@[simp] theorem isLine_id (a : Pt K P) : Arr.isLine (𝟙 a) = true := rfl

/-- The 2-cells between two parallel 1-cells are added as scalars. -/
instance instPreadditiveHom (a b : Pt K P) : Preadditive (a ⟶ b) where
  homGroup f g := inferInstanceAs (AddCommGroup (cells K f.isLine g.isLine))
  add_comp _ _ _ _ _ _ := Subtype.ext (add_mul _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (mul_add _ _ _)

/-- The 2-cells between two parallel 1-cells are multiplied by scalars as scalars. -/
instance instLinearHom (a b : Pt K P) : Linear K (a ⟶ b) where
  homModule f g := inferInstanceAs (Module K (cells K f.isLine g.isLine))
  smul_comp _ _ _ r _ _ := Subtype.ext (smul_mul_assoc r _ _)
  comp_smul _ _ _ _ r _ := Subtype.ext (mul_smul_comm r _ _)

/-- The zero 2-cell has scalar zero. -/
@[simp] theorem val_zero {a b : Pt K P} (f g : a ⟶ b) : val (0 : f ⟶ g) = 0 := rfl

/-- The scalar of a sum of 2-cells is the sum of their scalars. -/
@[simp] theorem val_add {a b : Pt K P} {f g : a ⟶ b} (x y : f ⟶ g) :
    val (x + y) = val x + val y := rfl

/-- The scalar of a multiple of a 2-cell is the multiple of its scalar. -/
@[simp] theorem val_smul {a b : Pt K P} {f g : a ⟶ b} (r : K) (x : f ⟶ g) :
    val (r • x) = r * val x := rfl

variable (K P) in
/-- The pointed line model is a linear 2-category. -/
theorem locallyLinear : LocallyLinear K (Pt K P) where
  homFinite a b :=
    ⟨fun f g => inferInstanceAs (FiniteDimensional K (cells K f.isLine g.isLine))⟩
  whiskerLeft_add f _ _ η θ := by
    apply hom_ext
    rcases f with ⟨_ | _, _⟩ <;> simp [whisk]
  whiskerLeft_smul f _ _ r η := by
    apply hom_ext
    rcases f with ⟨_ | _, _⟩ <;> simp [whisk]
  add_whiskerRight η θ h := by
    apply hom_ext
    rcases h with ⟨_ | _, _⟩ <;> simp [whisk]
  smul_whiskerRight r η h := by
    apply hom_ext
    rcases h with ⟨_ | _, _⟩ <;> simp [whisk]

/-- The zero 1-cell between two objects. -/
def zeroArr (a b : Pt K P) : a ⟶ b :=
  ⟨false, fun h => absurd h (by simp)⟩

/-- A 1-cell that is not the line is a zero object of its category of 1-cells. -/
theorem isZero_of_isLine_eq_false {a b : Pt K P} (f : a ⟶ b) (h : f.isLine = false) :
    Limits.IsZero f := by
  rw [Limits.IsZero.iff_id_eq_zero]
  apply hom_ext
  simp [h, one]

/-- A 1-cell that is a zero object of its category of 1-cells is not the line. -/
theorem isLine_eq_false_of_isZero {a b : Pt K P} (f : a ⟶ b) (h : Limits.IsZero f) :
    f.isLine = false := by
  rw [Limits.IsZero.iff_id_eq_zero] at h
  by_contra hf
  rw [Bool.not_eq_false] at hf
  have h' := congrArg val h
  rw [val_id, val_zero, hf] at h'
  simp [one] at h'

variable (K P) in
/-- Each category of 1-cells of the pointed line model has a zero object, the zero 1-cell. -/
theorem locallyPointed : LocallyPointed (Pt K P) :=
  ⟨fun a b => ⟨⟨zeroArr a b, isZero_of_isLine_eq_false _ rfl⟩⟩⟩

/-- No object of the pointed line model is a zero object: the identity 2-cell of the identity
1-cell is the scalar one. -/
theorem not_isZeroObject (a : Pt K P) : ¬IsZeroObject a := fun h => by
  have h' := congrArg val (h.hom_ext (𝟙 (𝟙 a)) 0)
  simp [one] at h'

/-- The line from `a` to `b`, for `a ≤ b`. -/
def line {a b : Pt K P} (h : a.pt ≤ b.pt) : a ⟶ b :=
  ⟨true, fun _ => h⟩

/-- A 1-cell of the pointed line model is fully faithful exactly when it is the line. -/
theorem isFullyFaithful_iff {a b : Pt K P} (f : a ⟶ b) :
    IsFullyFaithful f ↔ f.isLine = true := by
  constructor
  · intro h
    by_contra hf
    rw [Bool.not_eq_true] at hf
    have e : (𝟙 (𝟙 a)) ▷ f = (0 : 𝟙 a ⟶ 𝟙 a) ▷ f := by
      apply hom_ext
      simp [whisk, hf, one]
    have := (h a).2
    have h' := congrArg val ((postcomp a f).map_injective e)
    simp [one] at h'
  · intro hf c
    refine ⟨⟨fun {g h} θ => ⟨cell (val θ) ?_, ?_⟩⟩, ⟨fun {g h} η θ e => ?_⟩⟩
    · have := val_mem θ
      simpa [hf] using this
    · apply hom_ext
      change whisk K f.isLine (val θ) = val θ
      simp [whisk, hf]
    · apply hom_ext
      have h' : whisk K f.isLine (val η) = whisk K f.isLine (val θ) := congrArg val e
      simpa [whisk, hf] using h'

/-- A 1-cell `a ⟶ b` of the pointed line model is an equivalence exactly when it is the line
and `b ≤ a`. -/
theorem isEquivalence_iff {a b : Pt K P} (f : a ⟶ b) :
    IsEquivalence f ↔ f.isLine = true ∧ b.pt ≤ a.pt := by
  constructor
  · rintro ⟨g, ⟨η⟩, ⟨ε⟩⟩
    have h1 : (f ≫ g).isLine = true := by
      by_contra h
      rw [Bool.not_eq_true] at h
      have h0 : val η.inv = 0 := val_eq_zero η.inv (by rw [h]; rfl)
      have h' : val η.hom * val η.inv = one K (Arr.isLine (𝟙 a)) := congrArg val η.hom_inv_id
      rw [h0] at h'
      simp [one] at h'
    rw [isLine_comp, Bool.and_eq_true] at h1
    exact ⟨h1.1, Arr.le g h1.2⟩
  · rintro ⟨hf, hba⟩
    exact ⟨line hba, ⟨isoOfEq (by simp [hf, line])⟩, ⟨isoOfEq (by simp [hf, line])⟩⟩

end Canon.PointedLineModel
