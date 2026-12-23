import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# A delooping of an abelian group with counted composites

For an abelian group `K`, the bicategory `CountedDeloop K` has one object.  Its 1-cells are the
natural numbers; the identity 1-cell is `0` and the composite of `m` and `n` is `m + n + 1`, so
that a 1-cell counts the compositions that made it.  No composite is an identity 1-cell and
composing with the identity changes a 1-cell: the units of this bicategory are not strict.
Between any two 1-cells there is one 2-cell for each element of `K`; both compositions of
2-cells are the addition of `K`, and the associators and the unitors are `0`.

* `CategoryTheory.Bicategory.CountedDeloop K`: the bicategory; `CountedDeloop.data` reads a
  2-cell as its source, its target and its element of `K`.
* `CountedDeloop.map φ ψ`: the homomorphism that is `φ` on 1-cells and `ψ` on 2-cells.
* `CountedDeloop.trans φ φ' ψ n`: the transformation from `map φ ψ` to `map φ' ψ` with component
  the 1-cell `n`.
* `CountedDeloop.modification φ φ' ψ m n k`: the modification from `trans φ φ' ψ m` to
  `trans φ φ' ψ n` with component the 2-cell `k`.
-/

universe u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

/-- The objects of `CountedDeloop K`: a single object. -/
structure CountedDeloop (K : Type u) : Type where

namespace CountedDeloop

/-- The 1-cells of `CountedDeloop K`: natural numbers. -/
structure Cell (K : Type u) : Type where
  /-- The number of compositions that made the 1-cell. -/
  count : ℕ

variable {K : Type u} [AddCommGroup K]

/-- The category of 1-cells of `CountedDeloop K`: the morphisms between any two 1-cells are the
elements of `K`, composed by addition. -/
instance : Category.{u} (Cell K) where
  Hom _ _ := K
  id _ := (0 : K)
  comp a b := (a + b : K)
  id_comp a := zero_add (a : K)
  comp_id a := add_zero (a : K)
  assoc a b c := add_assoc (a : K) b c

/-- The invertible 2-cell `0` between two 1-cells. -/
def zeroIso (f g : Cell K) : f ≅ g where
  hom := (0 : K)
  inv := (0 : K)
  hom_inv_id := add_zero (0 : K)
  inv_hom_id := add_zero (0 : K)

/-- The bicategory `CountedDeloop K`: one object, 1-cells the natural numbers with identity `0`
and composition `m + n + 1`, 2-cells the elements of `K`; vertical and horizontal composition of
2-cells are the addition of `K`, and the associators and the unitors are `0`. -/
instance : Bicategory.{u, 0} (CountedDeloop K) where
  Hom _ _ := Cell K
  id _ := ⟨0⟩
  comp f g := ⟨f.count + g.count + 1⟩
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := zeroIso _ _
  leftUnitor _ := zeroIso _ _
  rightUnitor _ := zeroIso _ _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intro _ _ _ _ η; exact ((zero_add _).trans (add_zero (η : K))).symm
  comp_whiskerLeft := by
    intro _ _ _ _ _ _ _ _ η; exact ((zero_add _).trans (add_zero (η : K))).symm
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intro _ _ _ _ η; exact ((zero_add _).trans (add_zero (η : K))).symm
  whiskerRight_comp := by
    intro _ _ _ _ _ _ η _ _; exact ((zero_add _).trans (add_zero (η : K))).symm
  whisker_assoc := by
    intro _ _ _ _ _ _ _ η _; exact ((zero_add _).trans (add_zero (η : K))).symm
  whisker_exchange := by intro _ _ _ _ _ _ _ η θ; exact add_comm (θ : K) η
  pentagon := by intros; exact congrArg (fun a : K => (0 : K) + a) (add_zero (0 : K))
  triangle := by intros; exact add_zero (0 : K)

variable {x y : CountedDeloop K}

/-- A 2-cell of `CountedDeloop K` as the triple of its source 1-cell, its target 1-cell and its
element of `K`. -/
def data {f g : x ⟶ y} (η : f ⟶ g) : ℕ × ℕ × K := (Cell.count f, Cell.count g, η)

/-- The identity 1-cell of `CountedDeloop K` is `0`. -/
@[simp] theorem count_id (x : CountedDeloop K) : Cell.count (𝟙 x) = 0 := rfl

/-- The composite of the 1-cells `m` and `n` of `CountedDeloop K` is `m + n + 1`. -/
@[simp] theorem count_comp {z : CountedDeloop K} (f : x ⟶ y) (g : y ⟶ z) :
    Cell.count (f ≫ g) = Cell.count f + Cell.count g + 1 := rfl

/-- Composing with an identity changes every 1-cell of `CountedDeloop K`. -/
theorem id_comp_ne (f : x ⟶ y) : 𝟙 x ≫ f ≠ f := fun h => by
  have h' := congrArg Cell.count h
  simp at h'

/-- Composing with an identity changes every 1-cell of `CountedDeloop K`. -/
theorem comp_id_ne (f : x ⟶ y) : f ≫ 𝟙 y ≠ f := fun h => by
  have h' := congrArg Cell.count h
  simp at h'

/-- The element of `K` that a 2-cell of `CountedDeloop K` is. -/
def val {f g : x ⟶ y} (η : f ⟶ g) : K := η

/-- Two parallel 2-cells of `CountedDeloop K` with the same element of `K` are equal. -/
theorem val_injective {f g : x ⟶ y} {η θ : f ⟶ g} (h : val η = val θ) : η = θ := h

/-- Identity 2-cells of `CountedDeloop K` are `0`. -/
@[simp] theorem val_id (f : x ⟶ y) : val (𝟙 f) = (0 : K) := rfl

/-- Vertical composition of 2-cells of `CountedDeloop K` is addition. -/
@[simp] theorem val_comp {f g h : x ⟶ y} (η : f ⟶ g) (θ : g ⟶ h) :
    val (η ≫ θ) = val η + val θ := rfl

/-- Left whiskering in `CountedDeloop K` does not change the element of a 2-cell. -/
@[simp] theorem val_whiskerLeft {z : CountedDeloop K} (f : x ⟶ y) {g h : y ⟶ z} (η : g ⟶ h) :
    val (f ◁ η) = val η := rfl

/-- Right whiskering in `CountedDeloop K` does not change the element of a 2-cell. -/
@[simp] theorem val_whiskerRight {z : CountedDeloop K} {f g : x ⟶ y} (η : f ⟶ g) (h : y ⟶ z) :
    val (η ▷ h) = val η := rfl

/-- The associators of `CountedDeloop K` are `0`. -/
@[simp] theorem val_associator_hom {z w : CountedDeloop K} (f : x ⟶ y) (g : y ⟶ z)
    (h : z ⟶ w) : val (α_ f g h).hom = (0 : K) := rfl

/-- The inverse associators of `CountedDeloop K` are `0`. -/
@[simp] theorem val_associator_inv {z w : CountedDeloop K} (f : x ⟶ y) (g : y ⟶ z)
    (h : z ⟶ w) : val (α_ f g h).inv = (0 : K) := rfl

/-- The left unitors of `CountedDeloop K` are `0`. -/
@[simp] theorem val_leftUnitor_hom (f : x ⟶ y) : val (λ_ f).hom = (0 : K) := rfl

/-- The inverse left unitors of `CountedDeloop K` are `0`. -/
@[simp] theorem val_leftUnitor_inv (f : x ⟶ y) : val (λ_ f).inv = (0 : K) := rfl

/-- The right unitors of `CountedDeloop K` are `0`. -/
@[simp] theorem val_rightUnitor_hom (f : x ⟶ y) : val (ρ_ f).hom = (0 : K) := rfl

/-- The inverse right unitors of `CountedDeloop K` are `0`. -/
@[simp] theorem val_rightUnitor_inv (f : x ⟶ y) : val (ρ_ f).inv = (0 : K) := rfl

/-- The invertible 2-cell `0` between two 1-cells of `CountedDeloop K`. -/
def zeroIso₂ (f g : x ⟶ y) : f ≅ g := zeroIso f g

/-- The 2-cell `zeroIso₂ f g` is `0`. -/
@[simp] theorem val_zeroIso₂_hom (f g : x ⟶ y) : val (zeroIso₂ f g).hom = (0 : K) := rfl

/-- The inverse of the 2-cell `zeroIso₂ f g` is `0`. -/
@[simp] theorem val_zeroIso₂_inv (f g : x ⟶ y) : val (zeroIso₂ f g).inv = (0 : K) := rfl

/-- The triple of a 2-cell of `CountedDeloop K`: its source, its target and its element. -/
@[simp] theorem data_eq {f g : x ⟶ y} (η : f ⟶ g) :
    data η = (Cell.count f, Cell.count g, val η) := rfl

section Homomorphisms

variable {L : Type u} [AddCommGroup L]

/-- The homomorphism `CountedDeloop K ⥤ᵖ CountedDeloop L` that is the map `φ` on 1-cells and the
group homomorphism `ψ` on 2-cells; its constraints are `0`. -/
def map (φ : ℕ → ℕ) (ψ : K →+ L) : CountedDeloop K ⥤ᵖ CountedDeloop L where
  obj _ := ⟨⟩
  map f := ⟨φ (Cell.count f)⟩
  map₂ η := (ψ (val η) : L)
  mapId _ := zeroIso₂ _ _
  mapComp _ _ := zeroIso₂ _ _
  map₂_id _ := ψ.map_zero
  map₂_comp η θ := ψ.map_add (val η) (val θ)
  map₂_whisker_left _ _ _ η := ((zero_add _).trans (add_zero _)).symm
  map₂_whisker_right η _ := ((zero_add _).trans (add_zero _)).symm
  map₂_associator _ _ _ := val_injective (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_associator_hom,
      val_zeroIso₂_hom, val_zeroIso₂_inv, add_zero]
    exact ψ.map_zero)
  map₂_left_unitor _ := val_injective (by
    simp only [val_comp, val_whiskerRight, val_leftUnitor_hom, val_zeroIso₂_hom, add_zero]
    exact ψ.map_zero)
  map₂_right_unitor _ := val_injective (by
    simp only [val_comp, val_whiskerLeft, val_rightUnitor_hom, val_zeroIso₂_hom, add_zero]
    exact ψ.map_zero)

/-- The homomorphism `map φ ψ` is `φ` on 1-cells. -/
@[simp] theorem count_map_map (φ : ℕ → ℕ) (ψ : K →+ L) (f : x ⟶ y) :
    Cell.count ((map φ ψ).map f) = φ (Cell.count f) := rfl

/-- The homomorphism `map φ ψ` is `ψ` on 2-cells. -/
@[simp] theorem val_map_map₂ (φ : ℕ → ℕ) (ψ : K →+ L) {f g : x ⟶ y} (η : f ⟶ g) :
    val ((map φ ψ).map₂ η) = ψ (val η) := rfl

/-- The unit constraints of `map φ ψ` are `0`. -/
@[simp] theorem val_map_mapId_hom (φ : ℕ → ℕ) (ψ : K →+ L) (a : CountedDeloop K) :
    val ((map φ ψ).mapId a).hom = (0 : L) := rfl

/-- The composition constraints of `map φ ψ` are `0`. -/
@[simp] theorem val_map_mapComp_hom (φ : ℕ → ℕ) (ψ : K →+ L) {z : CountedDeloop K}
    (f : x ⟶ y) (g : y ⟶ z) : val ((map φ ψ).mapComp f g).hom = (0 : L) := rfl

/-- The transformation from `map φ ψ` to `map φ' ψ` whose component is the 1-cell `n` and whose
naturality 2-cells are `0`. -/
def trans (φ φ' : ℕ → ℕ) (ψ : K →+ L) (n : ℕ) : map φ ψ ⟶ map φ' ψ where
  app _ := ⟨n⟩
  naturality _ := zeroIso₂ _ _
  naturality_naturality η := val_injective (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_zeroIso₂_hom, val_map_map₂,
      add_zero, zero_add])
  naturality_id _ := val_injective (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_zeroIso₂_hom,
      val_map_mapId_hom, val_leftUnitor_hom, val_rightUnitor_inv, add_zero])
  naturality_comp _ _ := val_injective (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_zeroIso₂_hom,
      val_map_mapComp_hom, val_associator_hom, val_associator_inv, add_zero])

/-- The component of `trans φ φ' ψ n` is the 1-cell `n`. -/
@[simp] theorem count_trans_app (φ φ' : ℕ → ℕ) (ψ : K →+ L) (n : ℕ) (a : CountedDeloop K) :
    Cell.count ((trans φ φ' ψ n).app a) = n := rfl

/-- The naturality 2-cells of `trans φ φ' ψ n` are `0`. -/
@[simp] theorem val_trans_naturality_hom (φ φ' : ℕ → ℕ) (ψ : K →+ L) (n : ℕ) (f : x ⟶ y) :
    val ((trans φ φ' ψ n).naturality f).hom = (0 : L) := rfl

/-- The modification from `trans φ φ' ψ m` to `trans φ φ' ψ n` whose component is the
2-cell `k`. -/
def modification (φ φ' : ℕ → ℕ) (ψ : K →+ L) (m n : ℕ) (k : L) :
    Pseudofunctor.StrongTrans.Modification (trans φ φ' ψ m) (trans φ φ' ψ n) where
  app _ := (k : L)
  naturality _ := val_injective (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_trans_naturality_hom, add_zero,
      zero_add])

/-- The component of `modification φ φ' ψ m n k` is the 2-cell `k`. -/
@[simp] theorem val_modification_app (φ φ' : ℕ → ℕ) (ψ : K →+ L) (m n : ℕ) (k : L)
    (a : CountedDeloop K) : val ((modification φ φ' ψ m n k).app a) = k := rfl

end Homomorphisms

end CountedDeloop

end CategoryTheory.Bicategory
