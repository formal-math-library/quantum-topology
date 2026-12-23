import Canon.Lemmas.DerivedGeometry.SmoothDescent.SemilinearLift
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Order.Hom.Basic

/-!
# Systems of modules on labelled tuples

The labelled tuples of a set of indices index the initial points of the Čech nerve of an atlas by
affines.  A system of modules on an index category, over a functor to commutative algebras, gives
each index a module and each arrow a semilinear map that exhibits a base change.

## Main definitions

* `DerivedGeometry.LabelledTuple ι`: the category of nonempty finite tuples of indices, with
  `vertex`, `pair` and `LabelledTuple.ofMap`.
* `DerivedGeometry.BaseChangeSystem r`: the category of systems over `r`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

/-- A nonempty finite tuple of elements of `ι`. -/
structure LabelledTuple (ι : Type (u + 1)) : Type (u + 1) where
  /-- One less than the number of positions. -/
  len : ℕ
  /-- The entries. -/
  label : Fin (len + 1) → ι

namespace LabelledTuple

variable {ι : Type (u + 1)}

/-- A monotone map of positions that keeps the entries. -/
@[ext]
structure Hom (a b : LabelledTuple.{u} ι) : Type (u + 1) where
  /-- The map of positions. -/
  toOrderHom : Fin (a.len + 1) →o Fin (b.len + 1)
  /-- It keeps the entries. -/
  label_eq : ∀ p, b.label (toOrderHom p) = a.label p

instance category : SmallCategory (LabelledTuple.{u} ι) where
  Hom := Hom
  id a := ⟨OrderHom.id, fun _ => rfl⟩
  comp f g := ⟨g.toOrderHom.comp f.toOrderHom,
    fun p => (g.label_eq _).trans (f.label_eq p)⟩

/-- The tuple with one entry. -/
abbrev vertex (i : ι) : LabelledTuple.{u} ι :=
  ⟨0, fun _ => i⟩

/-- The tuple with two entries. -/
abbrev pair (i j : ι) : LabelledTuple.{u} ι :=
  ⟨1, ![i, j]⟩

/-- The tuple with three entries. -/
abbrev triple (i j l : ι) : LabelledTuple.{u} ι :=
  ⟨2, ![i, j, l]⟩

/-- A monotone map into the positions of a tuple, as an arrow from the tuple of its entries. -/
abbrev ofMap (b : LabelledTuple.{u} ι) {n : ℕ} (f : Fin (n + 1) →o Fin (b.len + 1)) :
    (⟨n, b.label ∘ f⟩ : LabelledTuple.{u} ι) ⟶ b :=
  ⟨f, fun _ => rfl⟩

/-- A position, as an arrow from the tuple with its one entry. -/
abbrev position (b : LabelledTuple.{u} ι) (p : Fin (b.len + 1)) :
    vertex (b.label p) ⟶ b :=
  ⟨OrderHom.const _ p, fun _ => rfl⟩

theorem hom_ext {a b : LabelledTuple.{u} ι} {f g : a ⟶ b}
    (h : ∀ p, f.toOrderHom p = g.toOrderHom p) : f = g :=
  Hom.ext (OrderHom.ext _ _ (funext h))

/-- Every arrow into a tuple is the arrow of a monotone map. -/
theorem hom_induction {b : LabelledTuple.{u} ι} {motive : ∀ a, (a ⟶ b) → Prop}
    (h : ∀ (n : ℕ) (f : Fin (n + 1) →o Fin (b.len + 1)), motive _ (b.ofMap f))
    {a : LabelledTuple.{u} ι} (θ : a ⟶ b) : motive a θ := by
  obtain ⟨n, l⟩ := a
  have key : ∀ (l : Fin (n + 1) → ι) (f : Fin (n + 1) →o Fin (b.len + 1))
      (hf : ∀ p, b.label (f p) = l p), motive ⟨n, l⟩ ⟨f, hf⟩ := fun l f hf => by
    obtain rfl : l = b.label ∘ f := funext fun p => (hf p).symm
    exact h n f
  exact key l θ.toOrderHom θ.label_eq

end LabelledTuple

variable {k : Type u} [CommRing k] {I : Type (u + 1)} [SmallCategory I]
  (r : I ⥤ CommAlgCat.{u} k)

/-- The map of rings of an arrow of the index category. -/
abbrev ringTransition {a b : I} (θ : a ⟶ b) : r.obj a →+* r.obj b :=
  (r.map θ).hom.toRingHom

/-- A system of modules over `r` whose transition maps are base changes. -/
structure BaseChangeSystem : Type (u + 1) where
  /-- The module at an index. -/
  obj : ∀ a, ModuleCat.{u} (r.obj a)
  /-- The transition maps. -/
  map : ∀ {a b : I} (θ : a ⟶ b), obj a →ₛₗ[ringTransition r θ] obj b
  map_id : ∀ (a : I) (m : obj a), map (𝟙 a) m = m
  map_comp : ∀ {a b c : I} (θ : a ⟶ b) (θ' : b ⟶ c) (m : obj a),
    map (θ ≫ θ') m = map θ' (map θ m)
  isBaseChange : ∀ {a b : I} (θ : a ⟶ b), (map θ).IsSemilinearBaseChange

namespace BaseChangeSystem

variable {r}

/-- A map of systems: linear maps commuting with the transitions. -/
@[ext]
structure Hom (M N : BaseChangeSystem r) : Type (u + 1) where
  /-- The map at an index. -/
  app : ∀ a, M.obj a ⟶ N.obj a
  /-- It commutes with the transitions. -/
  comm : ∀ {a b : I} (θ : a ⟶ b) (m : M.obj a), app b (M.map θ m) = N.map θ (app a m)

instance category : SmallCategory (BaseChangeSystem r) where
  Hom := Hom
  id M := ⟨fun _ => 𝟙 _, fun _ _ => rfl⟩
  comp f g := ⟨fun a => f.app a ≫ g.app a, fun θ m => by
    change g.app _ (f.app _ (_)) = _
    rw [f.comm, g.comm]
    rfl⟩

end BaseChangeSystem

end DerivedGeometry
