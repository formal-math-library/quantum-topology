/-
A small symmetric monoidal bicategory with a zero object, for tests.
-/
import Canon.CategoryTheory.Bicategory.Adjunctible
import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# 2-vector spaces of rank at most one

A 2-vector space of rank `n` is a sum of `n` copies of the category of vector spaces, a linear
functor between two of them is a matrix of vector spaces, and a transformation is a matrix of
linear maps.  The bicategory `RankOneTwoVect.Obj` is the part of this picture in which every
number is `0` or `1`, over the field with two elements:

* there are two objects, of rank `0` (the zero object) and of rank `1`;
* a 1-cell `a ⟶ b` carries a label; it stands for a line when the label is `true` and `a` and `b`
  have rank one, and for the zero vector space otherwise (`RankOneTwoVect.Arr.dim`); 1-cells are
  composed by the tensor product through the middle object;
* a 2-cell is a linear map: a scalar `0` or `1` between two lines, and only `0` when its source
  or its target is the zero vector space; the identity of the zero vector space is `0`.

The tensor product multiplies ranks, tensors vector spaces and multiplies scalars; the unit is
the object of rank one.

The model has 1-cells that are adjoint on both sides without being equivalences: every 1-cell
`f` is left and right adjoint to its transpose (`RankOneTwoVect.adjunction`), with unit and
counit the scalar `0` when `f` is a zero vector space, while a 1-cell between objects of
different ranks is never an equivalence (`RankOneTwoVect.rank_eq_of_mem_equivalenceClass`).  The
zero object is its own dual (`RankOneTwoVect.zeroPair`); its evaluation and coevaluation are zero
vector spaces.

## Main definitions

* `RankOneTwoVect.bicategory`, `RankOneTwoVect.monoidal`, `RankOneTwoVect.symmetric`: the
  bicategory, its monoidal structure and its symmetric monoidal structure.
* `RankOneTwoVect.zeroPair`, `RankOneTwoVect.unitPair`: the dual pairs of the two objects.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace RankOneTwoVect

/-- Objects of the model: the 2-vector spaces of rank `0` (`rank = false`) and of rank `1`
(`rank = true`). -/
structure Obj : Type where
  /-- Whether the rank is one. -/
  rank : Bool

/-- 1-cells `a ⟶ b` of the model: a label. The label `true` between objects of rank one stands
for a line; every other 1-cell stands for the zero vector space. -/
structure Arr (a b : Obj) : Type where
  /-- The label. -/
  lab : Bool

/-- Whether the vector space of a 1-cell is a line: both objects have rank one and the label
is `true`. -/
def Arr.dim {a b : Obj} (f : Arr a b) : Bool :=
  a.rank && b.rank && f.lab

/-- 2-cells `f ⟶ g` of the model, the linear maps: a scalar, which is `0` unless the vector
spaces of `f` and of `g` are lines. -/
structure Cell {a b : Obj} (f g : Arr a b) : Type where
  /-- The scalar: `true` for `1`. -/
  val : Bool
  /-- The scalar is zero unless source and target are lines. -/
  le : val = true → f.dim = true ∧ g.dim = true

/-- Two 2-cells with the same scalar are equal. -/
theorem Cell.ext {a b : Obj} {f g : Arr a b} {η θ : Cell f g} (h : η.val = θ.val) : η = θ := by
  cases η
  cases θ
  cases h
  rfl

/-- The category of 1-cells `a ⟶ b`: linear maps compose by multiplying scalars, and the
identity of a line is `1`, that of the zero vector space is `0`. -/
instance homCategory (a b : Obj) : Category.{0} (Arr a b) where
  Hom f g := Cell f g
  id f := ⟨f.dim, fun h => ⟨h, h⟩⟩
  comp η θ := ⟨η.val && θ.val, fun h => by
    rw [Bool.and_eq_true] at h
    exact ⟨(η.le h.1).1, (θ.le h.2).2⟩⟩
  id_comp := by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    rintro ⟨f⟩ ⟨g⟩ ⟨η, hη⟩
    exact Cell.ext (by revert a b f g η; decide +kernel)
  comp_id := by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    rintro ⟨f⟩ ⟨g⟩ ⟨η, hη⟩
    exact Cell.ext (by revert a b f g η; decide +kernel)
  assoc _ _ _ := Cell.ext (Bool.and_assoc _ _ _)

/-- The invertible 2-cell between two 1-cells whose vector spaces have the same dimension. -/
def isoOfDim {a b : Obj} {f g : Arr a b} (h : f.dim = g.dim) : f ≅ g where
  hom := ⟨f.dim, fun hf => ⟨hf, h ▸ hf⟩⟩
  inv := ⟨f.dim, fun hf => ⟨h ▸ hf, hf⟩⟩
  hom_inv_id := Cell.ext (Bool.and_self _)
  inv_hom_id := Cell.ext ((Bool.and_self _).trans h)

/-- Composition of 1-cells: the tensor product of the vector spaces through the middle
object. -/
def comp {a b c : Obj} (f : Arr a b) (g : Arr b c) : Arr a c :=
  ⟨f.lab && b.rank && g.lab⟩

/-- The tensor product of the identity of a vector space with a linear map is zero unless its
source and its target are lines. -/
theorem whiskerLeft_le {a b c : Obj} (f : Arr a b) {g h : Arr b c} (η : Cell g h) :
    (f.dim && η.val) = true → (comp f g).dim = true ∧ (comp f h).dim = true := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨c⟩ := c
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  obtain ⟨h⟩ := h
  obtain ⟨η, hη⟩ := η
  revert a b c f g h η
  decide +kernel

/-- The tensor product of a linear map with the identity of a vector space is zero unless its
source and its target are lines. -/
theorem whiskerRight_le {a b c : Obj} {f g : Arr a b} (η : Cell f g) (h : Arr b c) :
    (η.val && h.dim) = true → (comp f h).dim = true ∧ (comp g h).dim = true := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨c⟩ := c
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  obtain ⟨h⟩ := h
  obtain ⟨η, hη⟩ := η
  revert a b c f g h η
  decide +kernel

/-- Whiskering on the left: the tensor product of the identity of `f` with a linear map. -/
def whiskerLeft {a b c : Obj} (f : Arr a b) {g h : Arr b c} (η : g ⟶ h) : comp f g ⟶ comp f h :=
  ⟨f.dim && η.val, whiskerLeft_le f η⟩

/-- Whiskering on the right: the tensor product of a linear map with the identity of `h`. -/
def whiskerRight {a b c : Obj} {f g : Arr a b} (η : f ⟶ g) (h : Arr b c) : comp f h ⟶ comp g h :=
  ⟨η.val && h.dim, whiskerRight_le η h⟩

/-- The associator of the composition of 1-cells. -/
def assoc {a b c d : Obj} (f : Arr a b) (g : Arr b c) (h : Arr c d) :
    comp (comp f g) h ≅ comp f (comp g h) :=
  isoOfDim (by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain ⟨c⟩ := c
    obtain ⟨d⟩ := d
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    obtain ⟨h⟩ := h
    revert a b c d f g h
    decide +kernel)

/-- The left unitor of the composition of 1-cells. -/
def leftUnit {a b : Obj} (f : Arr a b) : comp (⟨true⟩ : Arr a a) f ≅ f :=
  isoOfDim (by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain ⟨f⟩ := f
    revert a b f
    decide +kernel)

/-- The right unitor of the composition of 1-cells. -/
def rightUnit {a b : Obj} (f : Arr a b) : comp f (⟨true⟩ : Arr b b) ≅ f :=
  isoOfDim (by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain ⟨f⟩ := f
    revert a b f
    decide +kernel)

/-- The bicategory of 2-vector spaces of rank at most one: the identity 1-cell has label
`true`, a line on the object of rank one and the zero vector space on the zero object. -/
instance bicategory : Bicategory.{0, 0} Obj where
  Hom := Arr
  id _ := ⟨true⟩
  comp := comp
  homCategory := homCategory
  whiskerLeft f _ _ η := whiskerLeft f η
  whiskerRight η h := whiskerRight η h
  associator := assoc
  leftUnitor := leftUnit
  rightUnitor := rightUnit
  whiskerLeft_id := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨f⟩ ⟨g⟩
    exact Cell.ext (by revert a b c f g; decide +kernel)
  whiskerLeft_comp := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨f⟩ ⟨g⟩ ⟨h⟩ ⟨i⟩ ⟨η, hη⟩ ⟨θ, hθ⟩
    exact Cell.ext (by revert a b c f g h i η θ; decide +kernel)
  id_whiskerLeft := by
    rintro ⟨a⟩ ⟨b⟩ ⟨f⟩ ⟨g⟩ ⟨η, hη⟩
    exact Cell.ext (by revert a b f g η; decide +kernel)
  comp_whiskerLeft := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ ⟨f⟩ ⟨g⟩ ⟨h⟩ ⟨h'⟩ ⟨η, hη⟩
    exact Cell.ext (by revert a b c d f g h h' η; decide +kernel)
  id_whiskerRight := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨f⟩ ⟨g⟩
    exact Cell.ext (by revert a b c f g; decide +kernel)
  comp_whiskerRight := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨f⟩ ⟨g⟩ ⟨h⟩ ⟨η, hη⟩ ⟨θ, hθ⟩ ⟨i⟩
    exact Cell.ext (by revert a b c f g h i η θ; decide +kernel)
  whiskerRight_id := by
    rintro ⟨a⟩ ⟨b⟩ ⟨f⟩ ⟨g⟩ ⟨η, hη⟩
    exact Cell.ext (by revert a b f g η; decide +kernel)
  whiskerRight_comp := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ ⟨f⟩ ⟨f'⟩ ⟨η, hη⟩ ⟨g⟩ ⟨h⟩
    exact Cell.ext (by revert a b c d f f' g h η; decide +kernel)
  whisker_assoc := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ ⟨f⟩ ⟨g⟩ ⟨g'⟩ ⟨η, hη⟩ ⟨h⟩
    exact Cell.ext (by revert a b c d f g g' h η; decide +kernel)
  whisker_exchange := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨f⟩ ⟨g⟩ ⟨h⟩ ⟨i⟩ ⟨η, hη⟩ ⟨θ, hθ⟩
    exact Cell.ext (by revert a b c f g h i η θ; decide +kernel)
  pentagon := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ ⟨e⟩ ⟨f⟩ ⟨g⟩ ⟨h⟩ ⟨i⟩
    exact Cell.ext (by revert a b c d e f g h i; decide +kernel)
  triangle := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨f⟩ ⟨g⟩
    exact Cell.ext (by revert a b c f g; decide +kernel)

/-- An invertible 2-cell is the scalar `1` between lines and `0` between zero vector spaces:
its scalar is the dimension of its source. -/
theorem val_eq_dim_of_isIso {a b : Obj} {f g : a ⟶ b} (η : f ⟶ g) [IsIso η] :
    η.val = f.dim := by
  have h : (η.val && (inv η).val) = f.dim := congrArg Cell.val (IsIso.hom_inv_id η)
  have hη := Cell.le η
  revert h hη
  generalize η.val = x
  generalize (inv η).val = y
  generalize f.dim = z
  generalize g.dim = w
  revert x y z w
  decide

/-- Two parallel invertible 2-cells of the model are equal. -/
theorem eq_of_isIso {a b : Obj} {f g : a ⟶ b} (η θ : f ⟶ g) [IsIso η] [IsIso θ] : η = θ :=
  Cell.ext ((val_eq_dim_of_isIso η).trans (val_eq_dim_of_isIso θ).symm)

/-- Isomorphic 1-cells have vector spaces of the same dimension. -/
theorem dim_eq_of_iso {a b : Obj} {f g : a ⟶ b} (e : f ≅ g) : f.dim = g.dim := by
  have h₁ : (e.hom.val && e.inv.val) = f.dim := congrArg Cell.val e.hom_inv_id
  have h₂ : (e.inv.val && e.hom.val) = g.dim := congrArg Cell.val e.inv_hom_id
  revert h₁ h₂
  generalize e.hom.val = x
  generalize e.inv.val = y
  generalize f.dim = z
  generalize g.dim = w
  revert x y z w
  decide

/-- The vector space of a composite is a line exactly when both factors are lines. -/
theorem comp_dim {a b c : Obj} (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).dim = (f.dim && g.dim) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨c⟩ := c
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  revert a b c f g
  decide +kernel

/-- A composite of invertible 2-cells through a coherence isomorphism is invertible. -/
theorem isIso_bicategoricalComp {B : Type*} [Bicategory B] {a b : B} {f g h i : a ⟶ b}
    [BicategoricalCoherence g h] (η : f ⟶ g) (θ : h ⟶ i) [IsIso η] [IsIso θ] :
    IsIso (η ⊗≫ θ) := by
  unfold bicategoricalComp
  infer_instance

attribute [local instance] isIso_bicategoricalComp

/-- The tensor product of two linear maps is zero unless its source and its target are
lines. -/
theorem tensor_le {a a' b b' : Obj} {f g : a ⟶ b} {f' g' : a' ⟶ b'} (η : f ⟶ g) (η' : f' ⟶ g') :
    (η.val && η'.val) = true →
      Arr.dim (a := ⟨a.rank && a'.rank⟩) (b := ⟨b.rank && b'.rank⟩) ⟨f.lab && f'.lab⟩ = true ∧
      Arr.dim (a := ⟨a.rank && a'.rank⟩) (b := ⟨b.rank && b'.rank⟩) ⟨g.lab && g'.lab⟩ = true := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨a'⟩ := a'
  obtain ⟨b'⟩ := b'
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  obtain ⟨f'⟩ := f'
  obtain ⟨g'⟩ := g'
  obtain ⟨η, hη⟩ := η
  obtain ⟨η', hη'⟩ := η'
  revert a b a' b' f g f' g' η η'
  decide +kernel

/-- The tensor product of the model: ranks are multiplied, vector spaces are tensored and
scalars are multiplied. -/
def tensor : Obj × Obj ⥤ᵖ Obj where
  obj x := ⟨x.1.rank && x.2.rank⟩
  map f := ⟨f.1.lab && f.2.lab⟩
  map₂ η := ⟨η.1.val && η.2.val, tensor_le η.1 η.2⟩
  mapId := fun ⟨⟨a⟩, ⟨b⟩⟩ => isoOfDim (by revert a b; decide +kernel)
  mapComp := fun {x y z} f g => isoOfDim (by
    obtain ⟨⟨x₁⟩, ⟨x₂⟩⟩ := x
    obtain ⟨⟨y₁⟩, ⟨y₂⟩⟩ := y
    obtain ⟨⟨z₁⟩, ⟨z₂⟩⟩ := z
    obtain ⟨⟨f₁⟩, ⟨f₂⟩⟩ := f
    obtain ⟨⟨g₁⟩, ⟨g₂⟩⟩ := g
    revert x₁ x₂ y₁ y₂ z₁ z₂ f₁ f₂ g₁ g₂
    decide +kernel)
  map₂_id := by
    rintro ⟨⟨x₁⟩, ⟨x₂⟩⟩ ⟨⟨y₁⟩, ⟨y₂⟩⟩ ⟨⟨f₁⟩, ⟨f₂⟩⟩
    exact Cell.ext (by revert x₁ x₂ y₁ y₂ f₁ f₂; decide +kernel)
  map₂_comp := by
    rintro ⟨⟨x₁⟩, ⟨x₂⟩⟩ ⟨⟨y₁⟩, ⟨y₂⟩⟩ ⟨⟨f₁⟩, ⟨f₂⟩⟩ ⟨⟨g₁⟩, ⟨g₂⟩⟩ ⟨⟨h₁⟩, ⟨h₂⟩⟩ ⟨⟨η₁, hη₁⟩, ⟨η₂, hη₂⟩⟩
      ⟨⟨θ₁, hθ₁⟩, ⟨θ₂, hθ₂⟩⟩
    exact Cell.ext (by revert x₁ x₂ y₁ y₂ f₁ f₂ g₁ g₂ h₁ h₂ η₁ η₂ θ₁ θ₂; decide +kernel)
  map₂_whisker_left := by
    rintro ⟨⟨x₁⟩, ⟨x₂⟩⟩ ⟨⟨y₁⟩, ⟨y₂⟩⟩ ⟨⟨z₁⟩, ⟨z₂⟩⟩ ⟨⟨f₁⟩, ⟨f₂⟩⟩ ⟨⟨g₁⟩, ⟨g₂⟩⟩ ⟨⟨h₁⟩, ⟨h₂⟩⟩
      ⟨⟨η₁, hη₁⟩, ⟨η₂, hη₂⟩⟩
    exact Cell.ext (by revert x₁ x₂ y₁ y₂ z₁ z₂ f₁ f₂ g₁ g₂ h₁ h₂ η₁ η₂; decide +kernel)
  map₂_whisker_right := by
    rintro ⟨⟨x₁⟩, ⟨x₂⟩⟩ ⟨⟨y₁⟩, ⟨y₂⟩⟩ ⟨⟨z₁⟩, ⟨z₂⟩⟩ ⟨⟨f₁⟩, ⟨f₂⟩⟩ ⟨⟨g₁⟩, ⟨g₂⟩⟩ ⟨⟨η₁, hη₁⟩, ⟨η₂, hη₂⟩⟩
      ⟨⟨h₁⟩, ⟨h₂⟩⟩
    exact Cell.ext (by revert x₁ x₂ y₁ y₂ z₁ z₂ f₁ f₂ g₁ g₂ h₁ h₂ η₁ η₂; decide +kernel)
  map₂_associator := by
    rintro ⟨⟨x₁⟩, ⟨x₂⟩⟩ ⟨⟨y₁⟩, ⟨y₂⟩⟩ ⟨⟨z₁⟩, ⟨z₂⟩⟩ ⟨⟨w₁⟩, ⟨w₂⟩⟩ ⟨⟨f₁⟩, ⟨f₂⟩⟩ ⟨⟨g₁⟩, ⟨g₂⟩⟩
      ⟨⟨h₁⟩, ⟨h₂⟩⟩
    exact Cell.ext (by revert x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ f₁ f₂ g₁ g₂ h₁ h₂; decide +kernel)
  map₂_left_unitor := by
    rintro ⟨⟨x₁⟩, ⟨x₂⟩⟩ ⟨⟨y₁⟩, ⟨y₂⟩⟩ ⟨⟨f₁⟩, ⟨f₂⟩⟩
    exact Cell.ext (by revert x₁ x₂ y₁ y₂ f₁ f₂; decide +kernel)
  map₂_right_unitor := by
    rintro ⟨⟨x₁⟩, ⟨x₂⟩⟩ ⟨⟨y₁⟩, ⟨y₂⟩⟩ ⟨⟨f₁⟩, ⟨f₂⟩⟩
    exact Cell.ext (by revert x₁ x₂ y₁ y₂ f₁ f₂; decide +kernel)

/-- The two sides of the naturality square of a transformation whose components carry the
label `true` have the same dimension. -/
theorem gate_nat (x y x' y' m m' : Bool) (hx : x = x') (hy : y = y') (hm : m = m') :
    (x && y' && (m && y && true)) = (x && y' && (true && x' && m')) := by
  subst hx hy hm
  revert x y m
  decide

/-- The naturality squares of a transformation whose components carry the label `true` are
natural in 2-cells. -/
theorem gate_nat₂ (x y x' y' f g v v' : Bool) (hx : x = x') (hy : y = y') (hv : v = v')
    (h : v = true → (x && y && f) = true ∧ (x && y && g) = true) :
    (v && (y && y' && true) && (x && y' && (g && y && true))) =
      (x && y' && (f && y && true) && (x && x' && true && v')) := by
  subst hx hy hv
  revert x y f g v
  decide

/-- A strong transformation into the model whose components carry the label `true`, between
pseudofunctors that agree on objects, on labels and on scalars. -/
def trans {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Obj} (hc : ∀ a, F.obj a = G.obj a)
    (hFG : ∀ {a b : B} (f : a ⟶ b), (F.map f).lab = (G.map f).lab)
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η).val = (G.map₂ η).val) : F ⟶ G where
  app _ := ⟨true⟩
  naturality := fun {a b} f => isoOfDim
    (gate_nat _ _ _ _ _ _ (congrArg Obj.rank (hc a)) (congrArg Obj.rank (hc b)) (hFG f))
  naturality_naturality := fun {a b _ _} η => Cell.ext
    (gate_nat₂ _ _ _ _ _ _ _ _ (congrArg Obj.rank (hc a)) (congrArg Obj.rank (hc b)) (h₂ η)
      (Cell.le (F.map₂ η)))
  naturality_id _ := eq_of_isIso _ _
  naturality_comp _ _ := eq_of_isIso _ _

/-- Strong transformations into the model are isomorphic when their components have vector
spaces of the same dimension. -/
def modIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Obj} {η θ : F ⟶ G}
    (h : ∀ a, (η.app a).dim = (θ.app a).dim) : η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun a => isoOfDim (h a)) (fun _ => eq_of_isIso _ _)

/-- An equivalence of pseudofunctors into the model that agree on objects, on labels and on
scalars; its components carry the label `true` in both directions. -/
def equiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ Obj) (hc : ∀ a, F.obj a = G.obj a)
    (hFG : ∀ {a b : B} (f : a ⟶ b), (F.map f).lab = (G.map f).lab)
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η).val = (G.map₂ η).val) :
    Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := trans hc hFG h₂)
    (g := trans (fun a => (hc a).symm) (fun f => (hFG f).symm) (fun η => (h₂ η).symm))
    (modIso fun a => by
      change ((F.obj a).rank && (F.obj a).rank && true) =
        ((F.obj a).rank && (F.obj a).rank && (true && (G.obj a).rank && true))
      rw [← hc a]
      generalize (F.obj a).rank = x
      revert x
      decide)
    (modIso fun a => by
      change ((G.obj a).rank && (G.obj a).rank && (true && (F.obj a).rank && true)) =
        ((G.obj a).rank && (G.obj a).rank && true)
      rw [hc a]
      generalize (G.obj a).rank = x
      revert x
      decide)

/-- Tensor and associator of the model. -/
def tensorAssociator : TensorAssociator Obj :=
  ⟨tensor, equiv _ _ (fun a => congrArg Obj.mk (Bool.and_assoc a.1.1.rank a.1.2.rank a.2.rank))
    (fun f => Bool.and_assoc f.1.1.lab f.1.2.lab f.2.lab)
    (fun η => Bool.and_assoc η.1.1.val η.1.2.val η.2.val)⟩

/-- Pentagonator of the model. -/
def pentagonator : Pentagonator tensorAssociator :=
  ⟨fun ⟨A⟩ ⟨B⟩ ⟨C⟩ ⟨D⟩ => isoOfDim (by revert A B C D; decide +kernel),
    fun _ _ _ _ => eq_of_isIso _ _⟩

/-- The associahedron axiom holds in the model: both sides are invertible. -/
theorem pentagonator_associahedron : pentagonator.Associahedron :=
  fun _ _ _ _ _ => eq_of_isIso _ _

/-- Unit (the object of rank one) and unitors of the model. -/
def tensorUnit : TensorUnit tensorAssociator :=
  ⟨⟨true⟩, equiv _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
    equiv _ _ (fun a => congrArg Obj.mk (Bool.and_true a.rank)) (fun f => Bool.and_true f.lab)
      (fun η => Bool.and_true η.val)⟩

/-- 2-unitors of the model. -/
def twoUnitors : TwoUnitors tensorUnit :=
  ⟨fun ⟨A⟩ ⟨B⟩ => isoOfDim (by revert A B; decide +kernel), fun _ _ => eq_of_isIso _ _,
    fun ⟨A⟩ ⟨B⟩ => isoOfDim (by revert A B; decide +kernel), fun _ _ => eq_of_isIso _ _,
    fun ⟨A⟩ ⟨B⟩ => isoOfDim (by revert A B; decide +kernel), fun _ _ => eq_of_isIso _ _⟩

/-- The monoidal bicategory of 2-vector spaces of rank at most one. -/
def monoidal : MonoidalBicategory Obj where
  toTensorAssociator := tensorAssociator
  pentagonator := pentagonator
  associahedron := pentagonator_associahedron
  tensorUnit := tensorUnit
  twoUnitors := twoUnitors
  unitPrism₂ _ _ _ := eq_of_isIso _ _
  unitPrism₃ _ _ _ := eq_of_isIso _ _

/-- The braiding of the model: the swap of the two factors. -/
def braiding : Braiding tensorAssociator :=
  equiv _ _ (fun a => congrArg Obj.mk (Bool.and_comm a.1.rank a.2.rank))
    (fun f => Bool.and_comm f.1.lab f.2.lab) (fun η => Bool.and_comm η.1.val η.2.val)

/-- The symmetric monoidal structure of the model. -/
def symmetric : SymmetricMonoidalBicategory monoidal.toTensorAssociator monoidal.pentagonator
    monoidal.associahedron monoidal.tensorUnit monoidal.twoUnitors :=
  ⟨⟨⟨braiding, ⟨fun ⟨A⟩ ⟨B⟩ ⟨C⟩ => isoOfDim (by revert A B C; decide +kernel),
        fun _ _ _ => eq_of_isIso _ _,
        fun ⟨A⟩ ⟨B⟩ ⟨C⟩ => isoOfDim (by revert A B C; decide +kernel),
        fun _ _ _ => eq_of_isIso _ _⟩,
      fun ⟨A⟩ ⟨B⟩ ⟨C⟩ ⟨D⟩ => Cell.ext (by revert A B C D; decide +kernel),
      fun ⟨A⟩ ⟨B⟩ ⟨C⟩ ⟨D⟩ => Cell.ext (by revert A B C D; decide +kernel),
      fun ⟨A⟩ ⟨B⟩ ⟨C⟩ ⟨D⟩ => Cell.ext (by revert A B C D; decide +kernel),
      fun ⟨A⟩ ⟨B⟩ ⟨C⟩ => Cell.ext (by revert A B C; decide +kernel)⟩,
    ⟨fun ⟨A⟩ ⟨B⟩ => isoOfDim (by revert A B; decide +kernel), fun _ _ => eq_of_isIso _ _⟩,
      fun ⟨A⟩ ⟨B⟩ ⟨C⟩ => Cell.ext (by revert A B C; decide +kernel),
      fun ⟨A⟩ ⟨B⟩ ⟨C⟩ => Cell.ext (by revert A B C; decide +kernel)⟩,
    fun ⟨A⟩ ⟨B⟩ => Cell.ext (by revert A B; decide +kernel)⟩

/-- The transpose of a 1-cell: the dual vector space, as a 1-cell in the opposite direction. -/
def transpose {a b : Obj} (f : a ⟶ b) : b ⟶ a :=
  ⟨f.lab⟩

/-- The unit of the adjunction of a 1-cell and its transpose is a 2-cell. -/
theorem unit_le {a b : Obj} (f : a ⟶ b) :
    f.dim = true → (𝟙 a : a ⟶ a).dim = true ∧ (f ≫ transpose f).dim = true := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨f⟩ := f
  revert a b f
  decide +kernel

/-- The counit of the adjunction of a 1-cell and its transpose is a 2-cell. -/
theorem counit_le {a b : Obj} (f : a ⟶ b) :
    f.dim = true → (transpose f ≫ f).dim = true ∧ (𝟙 b : b ⟶ b).dim = true := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨f⟩ := f
  revert a b f
  decide +kernel

/-- Every 1-cell is left adjoint to its transpose. Unit and counit are the scalar `1` when the
1-cell is a line and the scalar `0` when it is the zero vector space. -/
def adjunction {a b : Obj} (f : a ⟶ b) : f ⊣ transpose f where
  unit := ⟨f.dim, unit_le f⟩
  counit := ⟨f.dim, counit_le f⟩
  left_triangle := by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain ⟨f⟩ := f
    exact Cell.ext (by revert a b f; decide +kernel)
  right_triangle := by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain ⟨f⟩ := f
    exact Cell.ext (by revert a b f; decide +kernel)

/-- Every 1-cell of the model has all adjoints: its transpose is a left and a right adjoint,
and the transpose of the transpose is the 1-cell. -/
theorem hasAllAdjoints {a b : Obj} (f : a ⟶ b) : HasAllAdjoints f :=
  ⟨fun _ _ _ => True, fun _ _ g _ =>
    ⟨⟨transpose g, trivial, ⟨adjunction (transpose g)⟩⟩, ⟨transpose g, trivial, ⟨adjunction g⟩⟩⟩,
    trivial⟩

/-- A 1-cell that is an equivalence joins objects of the same rank. -/
theorem rank_eq_of_mem_equivalenceClass {a b : Obj} {f : a ⟶ b}
    (h : (equivalenceClass Obj).mem f) : a.rank = b.rank := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h
  have h₁ := dim_eq_of_iso η
  have h₂ := dim_eq_of_iso ε
  rw [comp_dim] at h₁ h₂
  clear η ε
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  revert a b f g
  decide +kernel

/-- The zero object is its own dual: evaluation and coevaluation are zero vector spaces, and
so are both cusp composites and the identity of the zero object. -/
def zeroPair : monoidal.DualPair where
  left := ⟨false⟩
  right := ⟨false⟩
  ev := (⟨true⟩ : Arr _ _)
  coev := (⟨true⟩ : Arr _ _)
  cuspLeft := isoOfDim (by decide +kernel)
  cuspRight := isoOfDim (by decide +kernel)

/-- The object of rank one, the unit, is its own dual: evaluation and coevaluation are
lines. -/
def unitPair : monoidal.DualPair where
  left := ⟨true⟩
  right := ⟨true⟩
  ev := (⟨true⟩ : Arr _ _)
  coev := (⟨true⟩ : Arr _ _)
  cuspLeft := isoOfDim (by decide +kernel)
  cuspRight := isoOfDim (by decide +kernel)

end RankOneTwoVect
