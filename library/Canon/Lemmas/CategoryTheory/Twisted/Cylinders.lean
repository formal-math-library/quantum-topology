/-
Mapping cylinders of twisted complexes.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Complexes
import Canon.Lemmas.CategoryTheory.Twisted.Replacement

/-!
# Mapping cylinders of twisted complexes

Every closed morphism of twisted complexes has a cylinder: the direct sum of its target and the cone
of the identity of its source.

## Main definitions

* `CategoryTheory.ConeSum`: direct sums `Y ⊕ X ⊕ X[1]`.
* `CategoryTheory.TwistedComplexes.cylinder`
-/

universe t w v u

noncomputable section

namespace CategoryTheory

open ChainDGCategory

/-- A direct sum `Y ⊕ X ⊕ X[1]` in a dg category. -/
structure ConeSum {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear R C] [ChainDGCategory R C] (X Y : C) where
  /-- The sum. -/
  obj : C
  /-- The inclusion of `Y`. -/
  base : Y ⟶ obj
  base_mem : closedDegZero C base
  /-- The inclusion of `X`. -/
  top : X ⟶ obj
  top_mem : closedDegZero C top
  /-- The inclusion of `X[1]`. -/
  shift : X ⟶ obj
  shift_mem : shift ∈ homDeg X obj 1
  d_shift : d X obj shift = 0
  /-- The projection to `Y`. -/
  toBase : obj ⟶ Y
  toBase_mem : closedDegZero C toBase
  /-- The projection to `X`. -/
  toTop : obj ⟶ X
  toTop_mem : closedDegZero C toTop
  /-- The projection to `X[1]`. -/
  toShift : obj ⟶ X
  toShift_mem : toShift ∈ homDeg obj X (-1)
  d_toShift : d obj X toShift = 0
  base_toBase : base ≫ toBase = 𝟙 Y
  base_toTop : base ≫ toTop = 0
  base_toShift : base ≫ toShift = 0
  top_toBase : top ≫ toBase = 0
  top_toTop : top ≫ toTop = 𝟙 X
  top_toShift : top ≫ toShift = 0
  shift_toBase : shift ≫ toBase = 0
  shift_toTop : shift ≫ toTop = 0
  shift_toShift : shift ≫ toShift = 𝟙 X
  total : toBase ≫ base + toTop ≫ top + toShift ≫ shift = 𝟙 obj

namespace ConeSum

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear R C] [ChainDGCategory R C]

attribute [reassoc] base_toBase base_toTop base_toShift top_toBase top_toTop top_toShift
  shift_toBase shift_toTop shift_toShift

section Twist

variable {X Y : Twisted R C} (W : ConeSum X.obj Y.obj)

/-- The twist of the direct sum of `Y` and the cone of the identity of `X`. -/
def twist : W.obj ⟶ W.obj :=
  W.toBase ≫ Y.twist ≫ W.base + W.toTop ≫ X.twist ≫ W.top - W.toShift ≫ X.twist ≫ W.shift +
    W.toShift ≫ W.top

theorem twist_mem : W.twist ∈ homDeg W.obj W.obj (-1) := by
  refine add_mem (sub_mem (add_mem ?_ ?_) ?_) ?_
  · exact comp_mem_of_left W.toBase_mem.1 (comp_mem_of_right Y.twist_mem W.base_mem.1)
  · exact comp_mem_of_left W.toTop_mem.1 (comp_mem_of_right X.twist_mem W.top_mem.1)
  · simpa using comp_mem W.toShift_mem (comp_mem X.twist_mem W.shift_mem)
  · exact comp_mem_of_right W.toShift_mem W.top_mem.1

theorem d_twist : d W.obj W.obj W.twist = W.toBase ≫ d _ _ Y.twist ≫ W.base +
    W.toTop ≫ d _ _ X.twist ≫ W.top + W.toShift ≫ d _ _ X.twist ≫ W.shift := by
  have h : X.twist ≫ W.shift ∈ homDeg X.obj W.obj 0 := by
    simpa using comp_mem X.twist_mem W.shift_mem
  simp [twist, d_comp_of_left W.toBase_mem, d_comp_of_right _ W.base_mem,
    d_comp_of_left W.toTop_mem, d_comp_of_right _ W.top_mem, d_comp _ h, d_comp _ W.shift_mem,
    W.d_shift, W.d_toShift]

theorem twist_twist : W.twist ≫ W.twist = W.toBase ≫ (Y.twist ≫ Y.twist) ≫ W.base +
    W.toTop ≫ (X.twist ≫ X.twist) ≫ W.top + W.toShift ≫ (X.twist ≫ X.twist) ≫ W.shift := by
  simp [twist, base_toBase_assoc, base_toTop_assoc, base_toShift_assoc, top_toBase_assoc,
    top_toTop_assoc, top_toShift_assoc, shift_toBase_assoc, shift_toTop_assoc, shift_toShift_assoc]
  abel

/-- The direct sum of `Y` and the cone of the identity of `X`. -/
abbrev twisted : Twisted R C where
  obj := W.obj
  twist := W.twist
  twist_mem := W.twist_mem
  maurerCartan := by
    rw [d_twist, twist_twist, Twisted.d_twist, Twisted.d_twist]
    simp
    abel

theorem base_twist : W.base ≫ W.twist = Y.twist ≫ W.base := by
  simp [twist, base_toBase_assoc, base_toTop_assoc, base_toShift_assoc]

theorem top_twist : W.top ≫ W.twist = X.twist ≫ W.top := by
  simp [twist, top_toBase_assoc, top_toTop_assoc, top_toShift_assoc]

theorem shift_twist : W.shift ≫ W.twist = W.top - X.twist ≫ W.shift := by
  simp [twist, shift_toBase_assoc, shift_toTop_assoc, shift_toShift_assoc]
  abel

theorem twist_toBase : W.twist ≫ W.toBase = W.toBase ≫ Y.twist := by
  simp [twist, base_toBase, top_toBase, shift_toBase]

theorem twist_toTop : W.twist ≫ W.toTop = W.toTop ≫ X.twist + W.toShift := by
  simp [twist, base_toTop, top_toTop, shift_toTop]

theorem closed_base : closedDegZero (Twisted R C) (X := Y) (Y := W.twisted) W.base := by
  refine ⟨W.base_mem.1, (Twisted.diff_apply (X := Y) (Y := W.twisted) W.base_mem.1).trans ?_⟩
  rw [W.base_mem.2, base_twist]
  simp

theorem closed_top : closedDegZero (Twisted R C) (X := X) (Y := W.twisted) W.top := by
  refine ⟨W.top_mem.1, (Twisted.diff_apply (X := X) (Y := W.twisted) W.top_mem.1).trans ?_⟩
  rw [W.top_mem.2, top_twist]
  simp

theorem closed_toBase : closedDegZero (Twisted R C) (X := W.twisted) (Y := Y) W.toBase := by
  refine ⟨W.toBase_mem.1, (Twisted.diff_apply (X := W.twisted) (Y := Y) W.toBase_mem.1).trans ?_⟩
  rw [W.toBase_mem.2, twist_toBase]
  simp

theorem homotopy_mem : W.toTop ≫ W.shift ∈ homDeg W.obj W.obj 1 :=
  comp_mem_of_left W.toTop_mem.1 W.shift_mem

theorem d_homotopy : Twisted.diff W.twisted W.twisted (W.toTop ≫ W.shift) =
    𝟙 W.obj - W.toBase ≫ W.base := by
  rw [Twisted.diff_apply (X := W.twisted) (Y := W.twisted) W.homotopy_mem, ← W.total]
  simp [d_comp_of_left W.toTop_mem, W.d_shift, shift_twist, reassoc_of% W.twist_toTop]
  abel

/-- The inclusion of the source of a morphism into its cylinder. -/
def inclusion (f : X.obj ⟶ Y.obj) : X.obj ⟶ W.obj := f ≫ W.base + W.top

theorem closed_inclusion {f : X ⟶ Y} (hf : closedDegZero (Twisted R C) f) :
    closedDegZero (Twisted R C) (X := X) (Y := W.twisted) (W.inclusion f) := by
  have h := (closedDegZero (Twisted R C)).comp_mem _ _ hf W.closed_base
  exact ⟨add_mem h.1 W.top_mem.1, (map_add (Twisted.diff X W.twisted) _ _).trans
    ((congrArg₂ _ h.2 W.closed_top.2).trans (add_zero _))⟩

theorem inclusion_toBase (f : X.obj ⟶ Y.obj) : W.inclusion f ≫ W.toBase = f := by
  simp [inclusion, base_toBase, top_toBase]

theorem inclusion_toTop (f : X.obj ⟶ Y.obj) : W.inclusion f ≫ W.toTop = 𝟙 X.obj := by
  simp [inclusion, base_toTop, top_toTop]

/-- The direct sum of the target of a closed morphism and the cone of the identity of its source is
a cylinder. -/
def cylinder {f : X ⟶ Y} (hf : closedDegZero (Twisted R C) f) :
    ClosedArrow.Cylinder (⟨X, Y, f, hf⟩ : ClosedArrow R (Twisted R C)) where
  obj := W.twisted
  top := W.inclusion f
  top_mem := W.closed_inclusion hf
  base := W.base
  base_mem := W.closed_base
  proj := W.toBase
  proj_mem := W.closed_toBase
  top_proj := W.inclusion_toBase f
  base_proj := W.base_toBase
  exists_retraction := ⟨W.toTop, W.toTop_mem.1, W.inclusion_toTop f⟩
  exists_homotopy := ⟨-(show W.obj ⟶ W.obj from W.toTop ≫ W.shift), neg_mem W.homotopy_mem,
    (map_neg (Twisted.diff W.twisted W.twisted) _).trans
      ((congrArg _ W.d_homotopy).trans (neg_sub _ _))⟩

end Twist

end ConeSum

namespace Shifted

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

/-- The shift of a formal shift by one. -/
abbrev next (X : Shifted C) : Shifted C := ⟨X.obj, X.shift + 1⟩

/-- The identity, as a morphism of degree `1` to the shift. -/
def toNext (X : Shifted C) : X ⟶ X.next := 𝟙 X.obj

/-- The identity, as a morphism of degree `-1` from the shift. -/
def ofNext (X : Shifted C) : X.next ⟶ X := 𝟙 X.obj

omit [Preadditive C] in
theorem toNext_ofNext (X : Shifted C) : X.toNext ≫ X.ofNext = 𝟙 X := Category.comp_id (𝟙 X.obj)

omit [Preadditive C] in
theorem ofNext_toNext (X : Shifted C) : X.ofNext ≫ X.toNext = 𝟙 X.next := Category.comp_id (𝟙 X.obj)

theorem toNext_mem (X : Shifted C) : X.toNext ∈ homDeg X X.next 1 := by
  show 𝟙 X.obj ∈ homDeg X.obj X.obj (1 + (X.shift - (X.shift + 1)))
  rw [sub_add_cancel_left, add_neg_cancel]
  exact id_mem _

theorem ofNext_mem (X : Shifted C) : X.ofNext ∈ homDeg X.next X (-1) := by
  show 𝟙 X.obj ∈ homDeg X.obj X.obj (-1 + (X.shift + 1 - X.shift))
  rw [add_sub_cancel_left, neg_add_cancel]
  exact id_mem _

theorem d_toNext (X : Shifted C) : d X X.next X.toNext = 0 :=
  (congrArg (((X.next.shift.negOnePow : ℤ) : R) • ·) (d_id X.obj)).trans (smul_zero _)

theorem d_ofNext (X : Shifted C) : d X.next X X.ofNext = 0 :=
  (congrArg (((X.shift.negOnePow : ℤ) : R) • ·) (d_id X.obj)).trans (smul_zero _)

end Shifted

namespace Sums

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] (X Y : Sums.{t} R (Shifted C))

/-- The formal direct sum of `Y`, `X` and the shift of `X`. -/
abbrev cone : Sums.{t} R (Shifted C) where
  ι := Y.ι ⊕ X.ι ⊕ X.ι
  obj := Sum.elim Y.obj (Sum.elim X.obj fun i => (X.obj i).next)

variable {X Y} in
/-- A homogeneous matrix, as a morphism. -/
def ofMat (n : ℤ) (f : Mat X Y) (h : f ∈ matDeg X Y n) : X ⟶ Y := ⟨f, matDeg_le_bounded n h⟩

variable {Y} in
theorem single_mem {Z : Shifted C} {j : Y.ι} {a : Z ⟶ Y.obj j} {n : ℤ} (ha : a ∈ homDeg _ _ n)
    (k : Y.ι) : single Y j a k ∈ homDeg Z (Y.obj k) n := by
  by_cases h : k = j
  · subst h
    rwa [single_apply_self]
  · rw [single_apply_of_ne h]
    exact zero_mem _

/-- The inclusion of `Y`. -/
def matBase : Mat Y (cone X Y) := fun j => single (cone X Y) (.inl j) (𝟙 (Y.obj j))

/-- The inclusion of `X`. -/
def matTop : Mat X (cone X Y) := fun i => single (cone X Y) (.inr (.inl i)) (𝟙 (X.obj i))

/-- The inclusion of the shift of `X`. -/
def matShift : Mat X (cone X Y) := fun i => single (cone X Y) (.inr (.inr i)) (X.obj i).toNext

/-- The projection to `Y`. -/
def matToBase : Mat (cone X Y) Y
  | .inl j => single Y j (𝟙 (Y.obj j))
  | .inr _ => 0

theorem matToBase_mem : matToBase X Y ∈ matDeg _ _ 0
  | .inl _ => single_mem (id_mem _)
  | .inr _ => fun _ => zero_mem _

/-- The projection to `X`. -/
def matToTop : Mat (cone X Y) X
  | .inr (.inl i) => single X i (𝟙 (X.obj i))
  | .inl _ => 0
  | .inr (.inr _) => 0

theorem matToTop_mem : matToTop X Y ∈ matDeg _ _ 0
  | .inr (.inl _) => single_mem (id_mem _)
  | .inl _ => fun _ => zero_mem _
  | .inr (.inr _) => fun _ => zero_mem _

/-- The projection to the shift of `X`. -/
def matToShift : Mat (cone X Y) X
  | .inr (.inr i) => single X i (X.obj i).ofNext
  | .inl _ => 0
  | .inr (.inl _) => 0

theorem matToShift_mem : matToShift X Y ∈ matDeg _ _ (-1)
  | .inr (.inr i) => single_mem (X.obj i).ofNext_mem
  | .inl _ => fun _ => zero_mem _
  | .inr (.inl _) => fun _ => zero_mem _

variable {X Y} in
theorem d_ofMat {n : ℤ} {f : Mat X Y} {h : f ∈ matDeg X Y n}
    (hf : ∀ i, rowD (X.obj i) Y (f i) = 0) : d X Y (ofMat n f h) = 0 :=
  Subtype.ext (funext hf)

variable {Y} in
theorem rowD_single_eq_zero {Z : Shifted C} {j : Y.ι} {a : Z ⟶ Y.obj j} (h : d _ _ a = 0) :
    rowD Z Y (single Y j a) = 0 := by rw [rowD_single, h, map_zero]

omit [ChainDGCategory R C] in
variable {X Y} in
theorem mul_single_of_eq_zero {Z : Shifted C} {g : Mat X Y} {j : X.ι} (a : Z ⟶ X.obj j)
    (h : g j = 0) : mul g (single X j a) = 0 := by rw [mul_single, h, map_zero]

omit [ChainDGCategory R C] in
variable {X Y} in
theorem mul_single_of_eq {Z : Shifted C} {g : Mat X Y} {j : X.ι} (a : Z ⟶ X.obj j) {k : Y.ι}
    {b : X.obj j ⟶ Y.obj k} (h : g j = single Y k b) {c : Z ⟶ Y.obj k} (hc : a ≫ b = c) :
    mul g (single X j a) = single Y k c := by rw [mul_single, h, precomp_single, hc]

omit [ChainDGCategory R C] in
theorem cone_total : ∀ i : (cone X Y).ι, mul (matBase X Y) (matToBase X Y i) +
    mul (matTop X Y) (matToTop X Y i) + mul (matShift X Y) (matToShift X Y i) = one (cone X Y) i
  | .inl j => by
    have h : mul (matBase X Y) (matToBase X Y (.inl j)) = one (cone X Y) (.inl j) :=
      mul_single_of_eq (g := matBase X Y) _ rfl (Category.id_comp _)
    rw [h, matToTop, matToShift, map_zero, map_zero, add_zero, add_zero]
  | .inr (.inl i) => by
    have h : mul (matTop X Y) (matToTop X Y (.inr (.inl i))) = one (cone X Y) (.inr (.inl i)) :=
      mul_single_of_eq (g := matTop X Y) _ rfl (Category.id_comp _)
    rw [h, matToBase, matToShift, map_zero, map_zero, zero_add, add_zero]
  | .inr (.inr i) => by
    have h : mul (matShift X Y) (matToShift X Y (.inr (.inr i))) = one (cone X Y) (.inr (.inr i)) :=
      mul_single_of_eq (g := matShift X Y) _ rfl (X.obj i).ofNext_toNext
    rw [h, matToBase, matToTop, map_zero, map_zero, zero_add, zero_add]

/-- The direct sum of `Y`, `X` and the shift of `X`. -/
def coneSum : ConeSum X Y where
  obj := cone X Y
  base := ofMat 0 (matBase X Y) fun _ => single_mem (id_mem _)
  base_mem := ⟨fun _ => single_mem (id_mem _), d_ofMat fun _ => rowD_single_eq_zero (d_id _)⟩
  top := ofMat 0 (matTop X Y) fun _ => single_mem (id_mem _)
  top_mem := ⟨fun _ => single_mem (id_mem _), d_ofMat fun _ => rowD_single_eq_zero (d_id _)⟩
  shift := ofMat 1 (matShift X Y) fun i => single_mem (X.obj i).toNext_mem
  shift_mem i := single_mem (X.obj i).toNext_mem
  d_shift := d_ofMat fun i => rowD_single_eq_zero (X.obj i).d_toNext
  toBase := ofMat 0 _ (matToBase_mem X Y)
  toBase_mem := ⟨matToBase_mem X Y, d_ofMat fun
    | .inl _ => rowD_single_eq_zero (d_id _)
    | .inr _ => map_zero _⟩
  toTop := ofMat 0 _ (matToTop_mem X Y)
  toTop_mem := ⟨matToTop_mem X Y, d_ofMat fun
    | .inr (.inl _) => rowD_single_eq_zero (d_id _)
    | .inl _ => map_zero _
    | .inr (.inr _) => map_zero _⟩
  toShift := ofMat (-1) _ (matToShift_mem X Y)
  toShift_mem := matToShift_mem X Y
  d_toShift := d_ofMat fun
    | .inr (.inr i) => rowD_single_eq_zero (X.obj i).d_ofNext
    | .inl _ => map_zero _
    | .inr (.inl _) => map_zero _
  base_toBase := Subtype.ext (funext fun _ => mul_single_of_eq (X := cone X Y) _ rfl
    (Category.id_comp _))
  base_toTop := Subtype.ext (funext fun _ => mul_single_of_eq_zero (X := cone X Y) _ rfl)
  base_toShift := Subtype.ext (funext fun _ => mul_single_of_eq_zero (X := cone X Y) _ rfl)
  top_toBase := Subtype.ext (funext fun _ => mul_single_of_eq_zero (X := cone X Y) _ rfl)
  top_toTop := Subtype.ext (funext fun _ => mul_single_of_eq (X := cone X Y) _ rfl
    (Category.id_comp _))
  top_toShift := Subtype.ext (funext fun _ => mul_single_of_eq_zero (X := cone X Y) _ rfl)
  shift_toBase := Subtype.ext (funext fun _ => mul_single_of_eq_zero (X := cone X Y) _ rfl)
  shift_toTop := Subtype.ext (funext fun _ => mul_single_of_eq_zero (X := cone X Y) _ rfl)
  shift_toShift := Subtype.ext (funext fun i => mul_single_of_eq (X := cone X Y) _ rfl
    (X.obj i).toNext_ofNext)
  total := Subtype.ext (funext (cone_total X Y))

end Sums

/-- The cylinder of a closed morphism of twisted complexes. -/
def TwistedComplexes.cylinder {R : Type w} [CommRing R] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear R C] [ChainDGCategory R C]
    (A : ClosedArrow R (TwistedComplexes.{t} R C)) : ClosedArrow.Cylinder A :=
  (Sums.coneSum A.source.obj A.target.obj).cylinder A.hom_mem

end CategoryTheory

end
