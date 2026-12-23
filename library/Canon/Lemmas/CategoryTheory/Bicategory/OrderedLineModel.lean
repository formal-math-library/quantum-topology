/-
A small monoidal bicategory with non-invertible cells in both dimensions, for tests.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualizableObject
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Monoid.Defs

/-!
# The ordered-line model of a monoidal bicategory

For an ordered commutative monoid `A` the objects are the elements of `A`, there is one 1-cell
`a ⟶ b` when `a ≤ b` and none otherwise, and the 2-cells between two parallel 1-cells are the
scalars of `𝔽₂` under multiplication. The tensor product adds objects and multiplies scalars.

* A 1-cell `a ⟶ b` is an equivalence exactly when `a = b`, so for `A = ℤ` there are 1-cells
  that are not equivalences.
* The 2-cell `0` is not invertible.
* The object `a` has a dual exactly when `a + b = 0` for some `b`, so for `A = ℕ` the only
  dualizable object is `0`.

## Main definitions

* `Canon.OrderedLineModel.Pt A`: the objects.
* `Canon.OrderedLineModel.monoidal A`: the monoidal bicategory.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Canon.OrderedLineModel

/-- The scalars `𝔽₂`. -/
abbrev K : Type := ZMod 2

/-- Objects of the ordered-line model: the elements of `A`. -/
@[ext] structure Pt (A : Type) : Type where
  /-- The element of `A`. -/
  deg : A

variable {A : Type} [PartialOrder A]

/-- 1-cells of the ordered-line model: one from `a` to `b` when `a ≤ b`. -/
structure Arr (a b : Pt A) : Type where
  /-- The inequality of source and target. -/
  deg_le : a.deg ≤ b.deg

/-- The 2-cells between two 1-cells are the scalars `K`, composed by multiplication. -/
instance instCategoryArr (a b : Pt A) : Category.{0} (Arr a b) where
  Hom _ _ := K
  id _ := (1 : K)
  comp x y := (x * y : K)
  id_comp x := one_mul (x : K)
  comp_id x := mul_one (x : K)
  assoc x y z := mul_assoc (x : K) y z

/-- The invertible 2-cell `1` between two 1-cells. -/
def iso₁ {a b : Pt A} (f g : Arr a b) : f ≅ g :=
  ⟨(1 : K), (1 : K), mul_one (1 : K), mul_one (1 : K)⟩

/-- A 2-cell read as its scalar. -/
abbrev val {a b : Pt A} {f g : Arr a b} (x : f ⟶ g) : K := x

/-- `x = 1 · (x · 1)` in `K`. -/
theorem one_mul_mul_one (x : K) : x = 1 * (x * 1) := by rw [one_mul, mul_one]

/-- The ordered-line bicategory (whiskering is the identity on scalars). -/
instance instBicategoryPt : Bicategory.{0, 0} (Pt A) where
  Hom := Arr
  id _ := ⟨le_rfl⟩
  comp f g := ⟨f.deg_le.trans g.deg_le⟩
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := iso₁ _ _
  leftUnitor _ := iso₁ _ _
  rightUnitor _ := iso₁ _ _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; exact one_mul_mul_one _
  comp_whiskerLeft := by intros; exact one_mul_mul_one _
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; exact one_mul_mul_one _
  whiskerRight_comp := by intros; exact one_mul_mul_one _
  whisker_assoc := by intros; exact one_mul_mul_one _
  whisker_exchange := by
    intro _ _ _ _ _ _ _ η θ
    exact mul_comm (show K from θ) (show K from η)
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- Two 1-cells in opposite directions are adjoint, with unit and counit `1`. -/
def adj {a b : Pt A} (f : a ⟶ b) (g : b ⟶ a) : f ⊣ g where
  unit := (1 : K)
  counit := (1 : K)
  left_triangle := rfl
  right_triangle := rfl

/-- A 1-cell with a 1-cell in the opposite direction has all adjoints: the 1-cells that have one
form a class closed under left and right adjoints. -/
theorem hasAllAdjoints {a b : Pt A} (f : a ⟶ b) (g : b ⟶ a) : HasAllAdjoints f :=
  ⟨fun x y _ => Nonempty (y ⟶ x),
    fun _ _ h ⟨k⟩ => ⟨⟨k, ⟨h⟩, ⟨adj k h⟩⟩, k, ⟨h⟩, ⟨adj h k⟩⟩, ⟨g⟩⟩

/-- The 2-cell `0` is not invertible. -/
theorem not_isIso_zero {a b : Pt A} (f g : a ⟶ b) : ¬ IsIso (show f ⟶ g from (0 : K)) := by
  rintro ⟨i, h, -⟩
  exact zero_ne_one ((zero_mul (show K from i)).symm.trans h)

variable [AddCommMonoid A] [IsOrderedAddMonoid A]

/-- The tensor of the ordered-line model: objects add, 2-cells multiply. -/
def tensor : Pt A × Pt A ⥤ᵖ Pt A where
  obj x := ⟨x.1.deg + x.2.deg⟩
  map f := ⟨add_le_add f.1.deg_le f.2.deg_le⟩
  map₂ θ := val θ.1 * val θ.2
  map₂_id := by intros; rfl
  map₂_comp := by
    intro _ _ _ _ _ η θ
    exact mul_mul_mul_comm (val η.1) (val θ.1) (val η.2) (val θ.2)
  mapId _ := iso₁ _ _
  mapComp _ _ := iso₁ _ _
  map₂_whisker_left := by
    intro _ _ _ _ _ _ η
    exact one_mul_mul_one (val η.1 * val η.2)
  map₂_whisker_right := by
    intro _ _ _ _ _ η _
    exact one_mul_mul_one (val η.1 * val η.2)
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

section Trans

variable {X : Type*} [Bicategory X] {F G : X ⥤ᵖ Pt A}

/-- A strong transformation into the ordered-line model, for pseudofunctors agreeing on objects,
on 2-cells and on their structure 2-cells; all components are identities. -/
def trans (hc : ∀ a, F.obj a = G.obj a)
    (h₂ : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hid : ∀ a : X, val (F.mapId a).hom = val (G.mapId a).hom)
    (hcomp : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom) : F ⟶ G where
  app a := ⟨(congrArg Pt.deg (hc a)).le⟩
  naturality _ := iso₁ _ _
  naturality_naturality η := by
    change val (F.map₂ η) * 1 = 1 * val (G.map₂ η)
    rw [h₂]
    ring
  naturality_id a := by
    change (1 : K) * val (G.mapId a).hom = val (F.mapId a).hom * (1 * 1)
    rw [hid]
    ring
  naturality_comp f g := by
    change (1 : K) * val (G.mapComp f g).hom =
      val (F.mapComp f g).hom * (1 * (1 * (1 * (1 * 1))))
    rw [hcomp]
    ring

/-- An equivalence of pseudofunctors into the ordered-line model, for pseudofunctors agreeing on
objects, on 2-cells and on their structure 2-cells. -/
def equiv (F G : X ⥤ᵖ Pt A) (hc : ∀ a, F.obj a = G.obj a)
    (h₂ : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hid : ∀ a : X, val (F.mapId a).hom = val (G.mapId a).hom)
    (hcomp : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom) : Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := trans hc h₂ hid hcomp)
    (g := trans (fun a => (hc a).symm) (fun η => (h₂ η).symm) (fun a => (hid a).symm)
      fun f g => (hcomp f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => iso₁ _ _) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => iso₁ _ _) fun _ => rfl)

end Trans

variable (A)

/-- Tensor and associator of the ordered-line model. -/
def tensorAssociator : TensorAssociator (Pt A) :=
  ⟨tensor, equiv _ _ (fun _ => Pt.ext (add_assoc _ _ _))
    (fun η => mul_assoc (val η.1.1) (val η.1.2) (val η.2)) (fun _ => rfl) fun _ _ => rfl⟩

/-- The ordered-line model as a monoidal bicategory: tensor `+` on objects and product on
2-cells, unit `0`, all structure 2-cells `1`. -/
def monoidal : MonoidalBicategory (Pt A) where
  toTensorAssociator := tensorAssociator A
  pentagonator := ⟨fun _ _ _ _ => iso₁ _ _, fun _ _ _ _ => rfl⟩
  associahedron _ _ _ _ _ := rfl
  tensorUnit := ⟨⟨0⟩,
    equiv _ _ (fun _ => Pt.ext (zero_add _)) (fun η => one_mul (val η))
      (fun _ => rfl) fun _ _ => rfl,
    equiv _ _ (fun _ => Pt.ext (add_zero _)) (fun η => mul_one (val η))
      (fun _ => rfl) fun _ _ => rfl⟩
  twoUnitors := ⟨fun _ _ => iso₁ _ _, fun _ _ => rfl, fun _ _ => iso₁ _ _,
    fun _ _ => rfl, fun _ _ => iso₁ _ _, fun _ _ => rfl⟩
  unitPrism₂ _ _ _ := rfl
  unitPrism₃ _ _ _ := rfl

variable {A}

/-- An object `a` with `a + b = 0` for some `b` is fully dualizable, with dual `b`. -/
theorem isFullyDualizable_of_add_eq_zero {a b : A} (h : a + b = 0) :
    (monoidal A).IsFullyDualizableObject (⟨a⟩ : Pt A) :=
  have h' : b + a = 0 := (add_comm b a).trans h
  ⟨{  left := ⟨a⟩
      right := ⟨b⟩
      ev := (⟨h.le⟩ : Arr _ _)
      coev := (⟨h'.ge⟩ : Arr _ _)
      cuspLeft := iso₁ _ _
      cuspRight := iso₁ _ _ }, rfl,
    hasAllAdjoints _ (⟨h.ge⟩ : Arr _ _), hasAllAdjoints _ (⟨h'.le⟩ : Arr _ _)⟩

/-- A fully dualizable object `a` has `a + b = 0` for some `b`. -/
theorem exists_add_eq_zero_of_isFullyDualizable {a : Pt A}
    (h : (monoidal A).IsFullyDualizableObject a) : ∃ b, a.deg + b = 0 := by
  obtain ⟨P, rfl, -, -⟩ := h
  exact ⟨P.right.deg, le_antisymm P.ev.deg_le ((add_comm _ _).le.trans' P.coev.deg_le)⟩

/-- The unit object `0` is fully dualizable. -/
theorem isFullyDualizable_zero : (monoidal A).IsFullyDualizableObject (⟨0⟩ : Pt A) :=
  isFullyDualizable_of_add_eq_zero (add_zero 0)

end Canon.OrderedLineModel
