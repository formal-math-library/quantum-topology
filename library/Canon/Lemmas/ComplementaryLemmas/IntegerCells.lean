/-
The symmetric monoidal bicategory with one object, one 1-cell and the integers as 2-cells.
-/
import Canon.Lemmas.Bicategory.LocallyDiscreteSymMon

/-!
# Integers as 2-cells

The bicategory with one object, one 1-cell and the integers as 2-cells, which are multiplied in
both directions, is symmetric monoidal: the tensor product of 2-cells is again the product, and all
structure cells are `1`. Most of its 2-cells are not invertible.

## Main definitions

* `ComplementaryLemmas.IntegerCells.sym`: the model, bundled as a symmetric monoidal bicategory.
* `ComplementaryLemmas.IntegerCells.val`: the integer of a 2-cell.
* `ComplementaryLemmas.IntegerCells.isoOfUnit`: the invertible 2-cell of a unit.
* `ComplementaryLemmas.IntegerCells.constHomomorphism V`: the constant homomorphism from a symmetric
  monoidal category `V`.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.IntegerCells

/-- The object. -/
structure Obj : Type where

/-- The 1-cell between two objects. -/
structure Hom (a b : Obj) : Type where

/-- The 2-cells: an integer. -/
@[ext]
structure Hom₂ {a b : Obj} (f g : Hom a b) : Type where
  /-- The integer. -/
  v : ℤ

instance (a b : Obj) : Category (Hom a b) where
  Hom f g := Hom₂ f g
  id _ := ⟨1⟩
  comp x y := ⟨x.v * y.v⟩
  id_comp x := Hom₂.ext (one_mul x.v)
  comp_id x := Hom₂.ext (mul_one x.v)
  assoc x y z := Hom₂.ext (mul_assoc x.v y.v z.v)

/-- The invertible 2-cell `1`. -/
def iso₁ {a b : Obj} (f g : Hom a b) : f ≅ g := ⟨⟨1⟩, ⟨1⟩, rfl, rfl⟩

theorem one_mul_mul_one (x : ℤ) : x = 1 * (x * 1) := by rw [mul_one, one_mul]

instance : Bicategory Obj where
  Hom a b := Hom a b
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  whiskerLeft _ _ _ η := Hom₂.mk (Hom₂.v η)
  whiskerRight η _ := Hom₂.mk (Hom₂.v η)
  associator _ _ _ := iso₁ _ _
  leftUnitor _ := iso₁ _ _
  rightUnitor _ := iso₁ _ _
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := Hom₂.ext (one_mul_mul_one (Hom₂.v η))
  comp_whiskerLeft _ _ _ _ η := Hom₂.ext (one_mul_mul_one (Hom₂.v η))
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := Hom₂.ext (one_mul_mul_one (Hom₂.v η))
  whiskerRight_comp η _ _ := Hom₂.ext (one_mul_mul_one (Hom₂.v η))
  whisker_assoc _ _ _ η _ := Hom₂.ext (one_mul_mul_one (Hom₂.v η))
  whisker_exchange η θ := Hom₂.ext (mul_comm (Hom₂.v θ) (Hom₂.v η))
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- The integer of a 2-cell. -/
def val {a b : Obj} {f g : a ⟶ b} (x : f ⟶ g) : ℤ := Hom₂.v x

/-- The 2-cell of an integer. -/
def cell {a b : Obj} (f g : a ⟶ b) (n : ℤ) : f ⟶ g := Hom₂.mk n

theorem hom₂_ext {a b : Obj} {f g : a ⟶ b} {x y : f ⟶ g} (h : val x = val y) : x = y := Hom₂.ext h

/-- The invertible 2-cell of a unit. -/
def isoOfUnit {a b : Obj} (f g : a ⟶ b) (n : ℤˣ) : f ≅ g :=
  ⟨cell f g n, cell g f ↑n⁻¹, hom₂_ext n.mul_inv, hom₂_ext n.inv_mul⟩

/-- The transformation with naturality cells `1` between homomorphisms with the same 2-cells. -/
def trans {B : Type*} [Bicategory B] (F G : B ⥤ᵖ Obj)
    (hv : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hid : ∀ x, val (F.mapId x).hom = val (G.mapId x).hom)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom) : F ⟶ G where
  app _ := Hom.mk
  naturality _ := iso₁ _ _
  naturality_naturality η := hom₂_ext (show val (F.map₂ η) * 1 = 1 * val (G.map₂ η) by
    rw [hv η, mul_one, one_mul])
  naturality_id x := hom₂_ext (show 1 * val (G.mapId x).hom = val (F.mapId x).hom * (1 * 1) by
    rw [hid x, one_mul, mul_one, mul_one])
  naturality_comp f g := hom₂_ext (show 1 * val (G.mapComp f g).hom =
      val (F.mapComp f g).hom * (1 * (1 * (1 * (1 * 1)))) by
    simp only [hcomp f g, one_mul, mul_one])

/-- Transformations with the same naturality cells are isomorphic. -/
def modIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Obj} (η θ : F ⟶ G)
    (hv : ∀ {a b : B} (f : a ⟶ b), val (η.naturality f).hom = val (θ.naturality f).hom) :
    η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => iso₁ _ _) fun f =>
    hom₂_ext (show 1 * val (θ.naturality f).hom = val (η.naturality f).hom * 1 by
      rw [hv f, mul_one, one_mul])

/-- Homomorphisms with the same 2-cells are equivalent. -/
def equiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ Obj)
    (hv : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), val (F.map₂ η) = val (G.map₂ η))
    (hid : ∀ x, val (F.mapId x).hom = val (G.mapId x).hom)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      val (F.mapComp f g).hom = val (G.mapComp f g).hom) : F ≌ G :=
  .mkOfAdjointifyCounit (f := trans F G hv hid hcomp)
    (g := trans G F (fun η => (hv η).symm) (fun x => (hid x).symm) fun f g => (hcomp f g).symm)
    (modIso _ _ fun _ => rfl) (modIso _ _ fun _ => rfl)

/-- The tensor product. -/
def tensor : Obj × Obj ⥤ᵖ Obj where
  obj _ := ⟨⟩
  map _ := Hom.mk
  map₂ η := Hom₂.mk (Hom₂.v η.1 * Hom₂.v η.2)
  mapId _ := iso₁ _ _
  mapComp _ _ := iso₁ _ _
  map₂_id _ := rfl
  map₂_comp _ _ := Hom₂.ext (mul_mul_mul_comm _ _ _ _)
  map₂_whisker_left := by
    intros _ _ _ _ _ _ η
    exact Hom₂.ext (one_mul_mul_one (Hom₂.v η.1 * Hom₂.v η.2))
  map₂_whisker_right := by
    intros _ _ _ _ _ η _
    exact Hom₂.ext (one_mul_mul_one (Hom₂.v η.1 * Hom₂.v η.2))
  map₂_associator _ _ _ := rfl
  map₂_left_unitor _ := rfl
  map₂_right_unitor _ := rfl

/-- The tensor product with its associator. -/
def S : TensorAssociator Obj :=
  ⟨tensor, equiv _ _ (fun _ => mul_assoc _ _ _) (fun _ => rfl) fun _ _ => rfl⟩

/-- The unit and the unitors. -/
def U : TensorUnit S :=
  ⟨⟨⟩, equiv _ _ (fun _ => one_mul _) (fun _ => rfl) fun _ _ => rfl,
    equiv _ _ (fun _ => mul_one _) (fun _ => rfl) fun _ _ => rfl⟩

/-- The braiding. -/
def β : Braiding S := equiv _ _ (fun _ => mul_comm _ _) (fun _ => rfl) fun _ _ => rfl

/-- The symmetric monoidal bicategory with one object, one 1-cell and the integers as 2-cells. -/
abbrev sym : SymMonBicat.{0, 0, 0} where
  carrier := Obj
  monoidal :=
    { toTensorAssociator := S
      pentagonator := ⟨fun _ _ _ _ => iso₁ _ _, fun _ _ _ _ => rfl⟩
      associahedron := fun _ _ _ _ _ => rfl
      tensorUnit := U
      twoUnitors := ⟨fun _ _ => iso₁ _ _, fun _ _ => rfl, fun _ _ => iso₁ _ _, fun _ _ => rfl,
        fun _ _ => iso₁ _ _, fun _ _ => rfl⟩
      unitPrism₂ := fun _ _ _ => rfl
      unitPrism₃ := fun _ _ _ => rfl }
  sylleptic :=
    { braiding := β
      hexagonators := ⟨fun _ _ _ => iso₁ _ _, fun _ _ _ => rfl, fun _ _ _ => iso₁ _ _,
        fun _ _ _ => rfl⟩
      shuffleOneThree := fun _ _ _ _ => rfl
      shuffleThreeOne := fun _ _ _ _ => rfl
      shuffleTwoTwo := fun _ _ _ _ => rfl
      breenPolytope := fun _ _ _ => rfl
      syllepsis := ⟨fun _ _ => iso₁ _ _, fun _ _ => rfl⟩
      compatR := fun _ _ _ => rfl
      compatS := fun _ _ _ => rfl }
  isSymmetric := fun _ _ => rfl

section Constant

open LocallyDiscrete

variable (V : Type*) [Category V] [MonoidalCategory V] [SymmetricCategory V]

/-- The constant homomorphism from `V`. -/
def const : LocallyDiscrete V ⥤ᵖ Obj where
  obj _ := ⟨⟩
  map _ := Hom.mk
  map₂ _ := 𝟙 _
  mapId _ := iso₁ _ _
  mapComp _ _ := iso₁ _ _
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left _ _ _ _ := rfl
  map₂_whisker_right _ _ := rfl
  map₂_associator _ _ _ := rfl
  map₂_left_unitor _ := rfl
  map₂_right_unitor _ := rfl

/-- The constant homomorphism from `V`, with all constraints `1`. -/
def constHomomorphism : SymmetricMonoidalHomomorphism (symMonBicat V) sym where
  toPseudofunctor := const V
  χ := equiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  ι := .id _
  ω _ _ _ := iso₁ _ _
  ω_naturality _ _ _ := rfl
  γ _ := iso₁ _ _
  γ_naturality _ := rfl
  δ _ := iso₁ _ _
  δ_naturality _ := rfl
  hta1 _ _ _ _ := rfl
  hta2 _ _ := rfl
  u _ _ := iso₁ _ _
  u_naturality _ _ := rfl
  bha1 _ _ _ := rfl
  bha2 _ _ _ := rfl
  sha1 _ _ := rfl

end Constant

end ComplementaryLemmas.IntegerCells
