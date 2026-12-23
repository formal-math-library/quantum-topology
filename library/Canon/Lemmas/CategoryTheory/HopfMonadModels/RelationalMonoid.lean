/-
Monoids and comonoids of sets and relations, as monads with a comultiplication.
-/
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Relations
import Mathlib.Data.Fintype.Basic

/-!
# Monoids of sets and relations

A set `M` with a monoid and a comonoid structure in sets and relations gives the monad `M × -`
with an opmonoidal functor. Each of the four compatibilities of the two structures gives one
equation between the unit, the multiplication and the comultiplication of the monad. The empty
set, a monoid with a partial product and three elements under `max` each break one of them.

Used by the tests of `Canon.CategoryTheory.Monad.HopfMonad.Bimonad` and by their counter-proofs,
so nothing here imports that module.
-/

namespace CategoryTheory.Monad.HopfMonadSanity

open MonoidalCategory RelObj

/-- A set with a monoid and a comonoid structure of relations, with no compatibility asked. -/
structure RelMonoid where
  /-- The elements. -/
  carrier : Type
  /-- The unit. -/
  one : carrier → Prop
  /-- The multiplication, relating two elements to their products. -/
  mul : carrier → carrier → carrier → Prop
  /-- The comultiplication, relating an element to its parts. -/
  copy : carrier → carrier → carrier → Prop
  /-- The counit. -/
  count : carrier → Prop
  /-- The multiplication is associative. -/
  mul_assoc : ∀ a b c d, (∃ e, mul a b e ∧ mul e c d) ↔ ∃ e, mul b c e ∧ mul a e d
  /-- The unit is a left unit. -/
  one_mul : ∀ a b, (∃ e, one e ∧ mul e a b) ↔ a = b
  /-- The unit is a right unit. -/
  mul_one : ∀ a b, (∃ e, one e ∧ mul a e b) ↔ a = b
  /-- The comultiplication is coassociative. -/
  copy_assoc : ∀ m a b c, (∃ e, copy m e c ∧ copy e a b) ↔ ∃ e, copy m a e ∧ copy e b c
  /-- The counit is a left counit. -/
  count_copy : ∀ m a, (∃ e, count e ∧ copy m e a) ↔ m = a
  /-- The counit is a right counit. -/
  copy_count : ∀ m a, (∃ e, count e ∧ copy m a e) ↔ m = a

namespace RelMonoid

variable (D : RelMonoid)

/-- The set `M × X`. -/
abbrev obj (X : RelObj) : RelObj :=
  ⟨D.carrier × X.carrier⟩

/-- The relation `M × f`. -/
def map {X Y : RelObj} (f : X ⟶ Y) : D.obj X ⟶ D.obj Y :=
  ⟨fun p q => p.1 = q.1 ∧ f.rel p.2 q.2⟩

/-- The unit of `M × -`. -/
def unit (X : RelObj) : X ⟶ D.obj X :=
  ⟨fun x q => D.one q.1 ∧ x = q.2⟩

/-- The multiplication of `M × -`. -/
def join (X : RelObj) : D.obj (D.obj X) ⟶ D.obj X :=
  ⟨fun p q => D.mul p.1 p.2.1 q.1 ∧ p.2.2 = q.2⟩

/-- The comultiplication of `M × -`. -/
def split (X Y : RelObj) : D.obj (X ⊗ Y) ⟶ D.obj X ⊗ D.obj Y :=
  ⟨fun p q => D.copy p.1 q.1.1 q.2.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2.2⟩

/-- The counit of `M × -`. -/
def forget : D.obj (𝟙_ RelObj) ⟶ 𝟙_ RelObj :=
  ⟨fun p _ => D.count p.1⟩

/-- The relation `M × f` on elements. -/
theorem map_rel {X Y : RelObj} (f : X ⟶ Y) (p : (D.obj X).carrier) (q : (D.obj Y).carrier) :
    (D.map f).rel p q ↔ p.1 = q.1 ∧ f.rel p.2 q.2 :=
  Iff.rfl

/-- The unit on elements. -/
theorem unit_rel {X : RelObj} (x : X.carrier) (q : (D.obj X).carrier) :
    (D.unit X).rel x q ↔ D.one q.1 ∧ x = q.2 :=
  Iff.rfl

/-- The multiplication on elements. -/
theorem join_rel {X : RelObj} (p : (D.obj (D.obj X)).carrier) (q : (D.obj X).carrier) :
    (D.join X).rel p q ↔ D.mul p.1 p.2.1 q.1 ∧ p.2.2 = q.2 :=
  Iff.rfl

/-- The comultiplication on elements. -/
theorem split_rel {X Y : RelObj} (p : (D.obj (X ⊗ Y)).carrier)
    (q : (D.obj X ⊗ D.obj Y).carrier) :
    (D.split X Y).rel p q ↔ D.copy p.1 q.1.1 q.2.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2.2 :=
  Iff.rfl

/-- The counit on elements. -/
theorem forget_rel (p : (D.obj (𝟙_ RelObj)).carrier) (q : (𝟙_ RelObj).carrier) :
    D.forget.rel p q ↔ D.count p.1 :=
  Iff.rfl

/-- Elements of `M × X` are pairs. -/
theorem forall_obj {X : RelObj} {P : (D.obj X).carrier → Prop} :
    (∀ p, P p) ↔ ∀ m x, P (m, x) :=
  Prod.forall

/-- The monad `M × -`. -/
def monad : Monad RelObj where
  obj := D.obj
  map := D.map
  map_id _ := hom_ext fun _ _ => Prod.ext_iff.symm
  map_comp f g := hom_ext fun p q =>
    ⟨fun ⟨e, y, h, h'⟩ => ⟨(p.1, y), ⟨rfl, h⟩, e, h'⟩,
      fun ⟨y, ⟨e, h⟩, e', h'⟩ => ⟨e.trans e', y.2, h, h'⟩⟩
  η :=
    { app := D.unit
      naturality := fun X Y f => hom_ext fun x => D.forall_obj.2 fun m y => by
        simp [comp_rel, unit_rel, map_rel]; aesop }
  μ :=
    { app := D.join
      naturality := fun X Y f => hom_ext (D.forall_obj.2 fun m => D.forall_obj.2 fun a x =>
        D.forall_obj.2 fun n y => by
          simp [comp_rel, join_rel, map_rel]; aesop) }
  assoc X := hom_ext (D.forall_obj.2 fun m => D.forall_obj.2 fun a => D.forall_obj.2 fun b x =>
    D.forall_obj.2 fun n y => by
      simp [comp_rel, join_rel, map_rel]
      have := D.mul_assoc m a b n
      grind)
  left_unit X := hom_ext (D.forall_obj.2 fun m x => D.forall_obj.2 fun n y => by
    simp [comp_rel, join_rel, unit_rel, id_rel]
    have := D.one_mul m n
    grind)
  right_unit X := hom_ext (D.forall_obj.2 fun m x => D.forall_obj.2 fun n y => by
    simp [comp_rel, join_rel, unit_rel, map_rel, id_rel]
    have := D.mul_one m n
    grind)

/-- The opmonoidal structure given by the comultiplication and the counit. -/
instance oplax : D.monad.toFunctor.OplaxMonoidal where
  η := D.forget
  δ := D.split
  δ_natural_left f X' := hom_ext (D.forall_obj.2 fun m => forall_tensor.2 fun x x' =>
    forall_tensor.2 <| D.forall_obj.2 fun n y => D.forall_obj.2 fun n' y' => by
      simp [monad, comp_rel, exists_tensor, map_rel, split_rel, whiskerRight_rel]
      aesop)
  δ_natural_right X' f := hom_ext (D.forall_obj.2 fun m => forall_tensor.2 fun x' x =>
    forall_tensor.2 <| D.forall_obj.2 fun n y => D.forall_obj.2 fun n' y' => by
      simp [monad, comp_rel, exists_tensor, map_rel, split_rel, whiskerLeft_rel]
      aesop)
  oplax_associativity X Y Z := hom_ext (D.forall_obj.2 fun m => forall_tensor.2 <|
    forall_tensor.2 fun x y z => forall_tensor.2 <| D.forall_obj.2 fun a x' => forall_tensor.2 <|
      D.forall_obj.2 fun b y' => D.forall_obj.2 fun c z' => by
        simp [monad, comp_rel, exists_tensor, map_rel, split_rel, whiskerLeft_rel,
          whiskerRight_rel, associator_hom_rel]
        have := D.copy_assoc m a b c
        grind)
  oplax_left_unitality X := hom_ext (D.forall_obj.2 fun m x => forall_tensor.2 fun u =>
    D.forall_obj.2 fun a y => by
      simp [monad, comp_rel, exists_tensor, exists_unit, map_rel, split_rel,
        forget_rel, whiskerRight_rel, leftUnitor_inv_rel]
      have := D.count_copy m a
      grind)
  oplax_right_unitality X := hom_ext (D.forall_obj.2 fun m x => forall_tensor.2 <|
    D.forall_obj.2 fun a y u => by
      simp [monad, comp_rel, exists_tensor, exists_unit, map_rel, split_rel,
        forget_rel, whiskerLeft_rel, rightUnitor_inv_rel]
      have := D.copy_count m a
      grind)

open Functor.OplaxMonoidal (δ)

/-- If the parts of the unit are the pairs of units, the unit respects the comultiplications. -/
theorem unit_δ_of (h : ∀ a b, (∃ e, D.one e ∧ D.copy e a b) ↔ D.one a ∧ D.one b)
    (X Y : RelObj) :
    D.monad.η.app (X ⊗ Y) ≫ δ D.monad.toFunctor X Y = D.monad.η.app X ⊗ₘ D.monad.η.app Y :=
  hom_ext fun ⟨x, y⟩ ⟨⟨a, x'⟩, ⟨b, y'⟩⟩ =>
    ⟨fun ⟨⟨e, _⟩, ⟨h₁, e₁⟩, h₂, e₂, e₃⟩ => by
        cases e₁
        exact ⟨⟨((h a b).1 ⟨e, h₁, h₂⟩).1, e₂⟩, ((h a b).1 ⟨e, h₁, h₂⟩).2, e₃⟩,
      fun ⟨⟨h₁, e₁⟩, h₂, e₂⟩ => by
        have ⟨e, he, he'⟩ := (h a b).2 ⟨h₁, h₂⟩
        exact ⟨(e, (x, y)), ⟨he, rfl⟩, he', e₁, e₂⟩⟩

/-- If some unit is counted, the unit respects the counits. -/
theorem unit_counit_of (h : ∃ e, D.one e ∧ D.count e) :
    D.monad.η.app (𝟙_ RelObj) ≫ Functor.OplaxMonoidal.η D.monad.toFunctor = 𝟙 (𝟙_ RelObj) :=
  hom_ext fun ⟨⟩ ⟨⟩ => ⟨fun _ => rfl,
    fun _ => have ⟨e, he, he'⟩ := h; ⟨(e, PUnit.unit), ⟨he, rfl⟩, he'⟩⟩

/-- If the parts of a product are the products of parts, the multiplication respects the
comultiplications. -/
theorem mul_δ_of (h : ∀ m n a b, (∃ e, D.mul m n e ∧ D.copy e a b) ↔
      ∃ a₁ b₁ a₂ b₂, D.copy m a₁ b₁ ∧ D.copy n a₂ b₂ ∧ D.mul a₁ a₂ a ∧ D.mul b₁ b₂ b)
    (X Y : RelObj) :
    D.monad.μ.app (X ⊗ Y) ≫ δ D.monad.toFunctor X Y =
      D.monad.map (δ D.monad.toFunctor X Y) ≫
        δ D.monad.toFunctor (D.monad.obj X) (D.monad.obj Y) ≫
          (D.monad.μ.app X ⊗ₘ D.monad.μ.app Y) :=
  hom_ext fun ⟨m, n, x, y⟩ ⟨⟨a, x'⟩, ⟨b, y'⟩⟩ =>
    ⟨fun ⟨⟨e, _⟩, ⟨h₁, e₁⟩, h₂, e₂, e₃⟩ => by
        cases e₁
        have ⟨a₁, b₁, a₂, b₂, hm, hn, ha, hb⟩ := (h m n a b).1 ⟨e, h₁, h₂⟩
        exact ⟨(m, ((a₂, x), (b₂, y))), ⟨rfl, hn, rfl, rfl⟩,
          ((a₁, (a₂, x)), (b₁, (b₂, y))), ⟨hm, rfl, rfl⟩, ⟨ha, e₂⟩, hb, e₃⟩,
      fun ⟨⟨m', ⟨a₂, _⟩, b₂, _⟩, ⟨e₀, hn, e₁, e₂⟩, ⟨⟨a₁, _⟩, b₁, _⟩, ⟨hm, e₃, e₄⟩, ⟨ha, e₅⟩,
          hb, e₆⟩ => by
        cases e₀; cases e₁; cases e₂; cases e₃; cases e₄
        have ⟨e, he, he'⟩ := (h m n a b).2 ⟨a₁, b₁, a₂, b₂, hm, hn, ha, hb⟩
        exact ⟨(e, (x, y)), ⟨he, rfl⟩, he', e₅, e₆⟩⟩

/-- If a product is counted exactly when both factors are, the multiplication respects the
counits. -/
theorem mul_counit_of (h : ∀ m n, (∃ e, D.mul m n e ∧ D.count e) ↔ D.count m ∧ D.count n) :
    D.monad.μ.app (𝟙_ RelObj) ≫ Functor.OplaxMonoidal.η D.monad.toFunctor =
      D.monad.map (Functor.OplaxMonoidal.η D.monad.toFunctor) ≫
        Functor.OplaxMonoidal.η D.monad.toFunctor :=
  hom_ext fun ⟨m, n, ⟨⟩⟩ ⟨⟩ =>
    ⟨fun ⟨⟨e, _⟩, ⟨h₁, _⟩, h₂⟩ => by
        have := (h m n).1 ⟨e, h₁, h₂⟩
        exact ⟨(m, PUnit.unit), ⟨rfl, this.2⟩, this.1⟩,
      fun ⟨⟨m', _⟩, ⟨e, hn⟩, hm⟩ => by
        cases e
        have ⟨e, he, he'⟩ := (h m n).2 ⟨hm, hn⟩
        exact ⟨(e, PUnit.unit), ⟨he, rfl⟩, he'⟩⟩

/-- The empty set: its monad sends every set to the empty set. -/
def empty : RelMonoid where
  carrier := Empty
  one := nofun
  mul := nofun
  copy := nofun
  count := nofun
  mul_assoc := nofun
  one_mul := nofun
  mul_one := nofun
  copy_assoc := nofun
  count_copy := nofun
  copy_count := nofun

/-- The two elements `1, z` whose product `z z` is undefined, each its own pair of parts: the unit
is `false`. -/
abbrev partialMul : RelMonoid where
  carrier := Bool
  one a := a = false
  mul a b c := (a && b) = false ∧ c = (a || b)
  copy m a b := a = m ∧ b = m
  count _ := True
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  copy_assoc := by decide
  count_copy := by decide
  copy_count := by decide

/-- The elements `0, 1, 2` under `max`; the parts of `0` are `(0, 0)`, those of `1` are `(1, 1)`
and `(2, 2)`, those of `2` are `(1, 2)` and `(2, 1)`, and `0` and `1` are counted. -/
abbrev maxThree : RelMonoid where
  carrier := Fin 3
  one a := a = 0
  mul a b c := c = max a b
  copy m a b :=
    [(0, 0, 0), (1, 1, 1), (1, 2, 2), (2, 1, 2), (2, 2, 1)].contains (m, a, b) = true
  count m := m ≠ 2
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  copy_assoc := by decide
  count_copy := by decide
  copy_count := by decide

end RelMonoid

end CategoryTheory.Monad.HopfMonadSanity
