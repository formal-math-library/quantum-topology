import Canon.InfinityCat.CoCartesianSections
import Canon.InfinityCat.CorrespondenceFamily
import Canon.Lemmas.InfinityCat.CorrespondenceTransport
import Canon.Lemmas.InfinityCat.SectionKan.ProductFibration
import Canon.Lemmas.LanglandsTheory.LevelFibre.Equivalence
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Functor.Hom
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.FinCases

/-!
# Tests for families on correspondences

The operations are compared with twisted arrows and computed for the divisors of numbers and for a
product of two elements.  The parts and their positions are computed for a product of three
elements in two steps.  Then come the positions of the parts of a chain, the family with the
identity as the coefficients, and the family with no coefficients.  The fibre over a tuple is the
infinity-category of coCartesian sections on the points over its colours.  With an ordered
commutative monoid as the coefficients the objects are tuples of functions on the points over the
colours, and the edges are inequalities between the product of the inputs and the output.  If the
points satisfy base change and the coefficients have joins, the family is a coCartesian fibration,
whose functors pull functions back, multiply them and push them forward; for a commutative monoid
this is the convolution.  With any infinity-category as the coefficients everywhere there are as
many edges over an operator as maps in it.
-/

namespace InfinityCat.CorrespondenceFamily.Sanity

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}

/-! ### Operations -/

section TwistedArrow

variable (C : Type w) [Category.{0} C]

/-- The twisted arrow under an operation. -/
def toTwistedArrow :
    Operation ((Functor.const C).obj (FinPtd.of.{w} 1)) ⥤ (Functor.hom C).Elementsᵒᵖ where
  obj ρ := op ((Functor.hom C).elementsMk (op ρ.src, ρ.tgt) ρ.hom)
  map f := Quiver.Hom.op ⟨(f.pre.op, f.post), f.fac⟩

/-- When every tuple has one position, the operations form the category of twisted arrows: a map
from `f` to `f'` is a pair `g`, `h` with `f = h ∘ f' ∘ g`. -/
theorem operation_twistedArrow :
    ∃ e : Operation ((Functor.const C).obj (FinPtd.of.{w} 1)) ≌ (Functor.hom C).Elementsᵒᵖ,
      ∀ ρ, e.functor.obj ρ = op ((Functor.hom C).elementsMk (op ρ.src, ρ.tgt) ρ.hom) := by
  have : (toTwistedArrow C).Faithful := ⟨fun {_ _ f g} h => Operation.Hom.ext
    (congrArg (fun k => k.unop.1.1.unop) h) (congrArg (fun k => k.unop.1.2) h)⟩
  have : (toTwistedArrow C).Full := ⟨fun {ρ ρ'} k => ⟨⟨k.unop.1.1.unop, k.unop.1.2, k.unop.2,
    congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩, rfl⟩⟩
  have : (toTwistedArrow C).EssSurj := ⟨fun x =>
    ⟨⟨x.unop.1.1.unop, x.unop.1.2, x.unop.2, (0 : Fin 1)⟩, ⟨Iso.refl _⟩⟩⟩
  have : (toTwistedArrow C).IsEquivalence := {}
  exact ⟨(toTwistedArrow C).asEquivalence, fun _ => rfl⟩

end TwistedArrow

/-- For the multiplicative monoid of the natural numbers an operation is a number, and the parts
that it maps to are its divisors. -/
theorem operation_nat_hom_iff
    (ρ ρ' : Operation ((Functor.const (SingleObj ℕ)).obj (FinPtd.of.{0} 1))) (n m : ℕ)
    (hn : ρ.hom = n) (hm : ρ'.hom = m) : Nonempty (ρ ⟶ ρ') ↔ m ∣ n := by
  constructor
  · rintro ⟨f⟩
    have h : Mul.mul (α := ℕ) (Mul.mul (α := ℕ) f.post ρ'.hom) f.pre = ρ.hom := f.fac
    rw [hn, hm] at h
    exact ⟨Mul.mul (α := ℕ) f.post f.pre, h.symm.trans ((mul_right_comm (G := ℕ) _ _ _).trans
      (mul_comm (G := ℕ) _ _))⟩
  · rintro ⟨k, h⟩
    refine ⟨⟨(1 : ℕ), k, ?_, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩⟩
    rw [hn, hm, h]
    exact (mul_one (M := ℕ) _).trans (mul_comm (G := ℕ) _ _)

/-- The product `(a, b) ↦ a b`, as a chain of operators. -/
def product : ComposableArrows FinPtd.{0} 1 :=
  .mk₁ (fun _ => some 0 : FinPtd.of 2 ⟶ FinPtd.of 1)

/-- The operations of a chain of pointed sets. -/
def operationEquiv {n : ℕ} (π : ComposableArrows FinPtd.{0} n) :
    Operation π ≃ Σ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}, Fin (π.obj p.1.2).card where
  toFun ρ := ⟨⟨(ρ.src, ρ.tgt), leOfHom ρ.hom⟩, ρ.root⟩
  invFun x := ⟨x.1.1.1, x.1.1.2, homOfLE x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- With one product of two elements there are four operations: the product and the units of `a`,
`b` and `a b`. -/
theorem card_operation_product : Nat.card (Operation product) = 4 :=
  (Nat.card_congr (operationEquiv product)).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- The parts of the product are itself and the three units, and a unit is its only part. -/
theorem operation_product_hom_iff (ρ ρ' : Operation product) :
    Nonempty (ρ ⟶ ρ') ↔ ρ = ρ' ∨ ρ.src ≠ ρ.tgt := by
  have h : ∀ x y : Σ p : {p : Fin 2 × Fin 2 // p.1 ≤ p.2}, Fin (product.obj p.1.2).card,
      (x.1.1.1 ≤ y.1.1.1 ∧ ∃ h : y.1.1.2 ≤ x.1.1.2,
        positionMap product (homOfLE h) y.2 = some x.2) ↔ x = y ∨ x.1.1.1 ≠ x.1.1.2 := by decide
  rw [← (operationEquiv product).apply_eq_iff_eq]
  exact Iff.trans ⟨fun ⟨f⟩ => ⟨leOfHom f.pre, leOfHom f.post, f.map_root⟩, fun ⟨h, h', e⟩ =>
    ⟨⟨homOfLE h, homOfLE h', Subsingleton.elim _ _, e⟩⟩⟩ (h (operationEquiv product ρ) _)

/-- An operation of the commutative operad is a part of the product of its inputs, the positions
that go to its output, whatever happens to the other positions. -/
theorem exists_hom_of_active (ρ : Operation (𝟭 FinPtd.{w})) :
    ∃ μ : Operation (𝟭 FinPtd.{w}),
      μ.src = FinPtd.of (Finset.card {a | positionMap (𝟭 _) ρ.hom a = some ρ.root}) ∧
        (∀ a, positionMap (𝟭 _) μ.hom a = some μ.root) ∧ Nonempty (μ ⟶ ρ) := by
  let s : Finset (Fin ρ.src.card) := {a | positionMap (𝟭 _) ρ.hom a = some ρ.root}
  refine ⟨⟨FinPtd.of s.card, FinPtd.of 1, fun _ => some (0 : Fin 1), (0 : Fin 1)⟩, rfl,
    fun _ => rfl, ⟨⟨fun i => some (s.orderEmbOfFin rfl i), fun b => if b = ρ.root then
      some (0 : Fin 1) else none, funext fun i => ?_, if_pos rfl⟩⟩⟩
  have h : ρ.hom (s.orderEmbOfFin rfl i) = some ρ.root :=
    (Finset.mem_filter.1 (s.orderEmbOfFin_mem rfl i)).2
  change (ρ.hom (s.orderEmbOfFin rfl i)).bind _ = _
  rw [h]
  exact if_pos rfl

/-- Without positions there are no operations. -/
theorem isEmpty_operation : IsEmpty (Operation ((Functor.const O).obj (FinPtd.of.{w} 0))) :=
  ⟨fun ρ => Fin.elim0 ρ.root⟩

/-! ### Parts of a chain -/

/-- The operations of a free chain of pointed sets are its parts, each with its inputs as the
level. -/
theorem toOperation_bijective {n : ℕ} (π : ComposableArrows FinPtd.{0} n) :
    Function.Bijective fun x : {x : SubOperation π (𝟭 (Fin (n + 1))) // x.level = x.first} =>
      (SubOperation.toOperation (𝟭 (Fin (n + 1)))).obj x.1 := by
  refine ⟨?_, fun ρ => ⟨⟨⟨ρ.src, ρ.src, ρ.tgt, le_rfl, leOfHom ρ.hom, ρ.root⟩, rfl⟩, rfl⟩⟩
  rintro ⟨⟨i, j, k, _, _, r⟩, h⟩ ⟨⟨i', j', k', _, _, r'⟩, h'⟩ e
  obtain rfl : j = i := h
  obtain rfl : j' = i' := h'
  cases e
  rfl

/-- A map of parts is a map of their operations along which the level does not go back. -/
theorem nonempty_hom_iff_toOperation {n : ℕ} (π : ComposableArrows FinPtd.{0} n)
    (x y : SubOperation π (𝟭 (Fin (n + 1)))) :
    Nonempty (x ⟶ y) ↔ x.level ≤ y.level ∧ Nonempty
      ((SubOperation.toOperation (𝟭 (Fin (n + 1)))).obj x ⟶ (SubOperation.toOperation _).obj y) :=
  ⟨fun ⟨f⟩ => ⟨f.level_le, ⟨(SubOperation.toOperation _).map f⟩⟩,
    fun ⟨h, ⟨f⟩⟩ => ⟨⟨leOfHom f.pre, h, leOfHom f.post, f.map_root⟩⟩⟩

/-- The parts of a chain are partially ordered by the maps between them. -/
theorem exists_partialOrder {n : ℕ} (σ : ComposableArrows O n) :
    ∃ o : PartialOrder (SubOperation π σ), ∀ x y, o.le x y ↔ Nonempty (x ⟶ y) := by
  refine ⟨{
    le x y := Nonempty (x ⟶ y)
    le_refl x := ⟨𝟙 x⟩
    le_trans := fun _ _ _ ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩
    le_antisymm := ?_ }, fun _ _ => Iff.rfl⟩
  rintro ⟨i, j, k, _, _, r⟩ ⟨i', j', k', _, _, r'⟩ ⟨f⟩ ⟨g⟩
  obtain rfl : i = i' := le_antisymm f.first_le g.first_le
  obtain rfl : j = j' := le_antisymm f.level_le g.level_le
  obtain rfl : k = k' := le_antisymm g.last_le f.last_le
  have h := f.map_root
  rw [show σ.map (homOfLE f.last_le) = 𝟙 _ from σ.map_id _, positionMap_id] at h
  obtain rfl : r' = r := Option.some_injective _ h
  rfl

/-- A position goes to the one whose place in the chain is the image of its own. -/
theorem leavesMap_eq_some_iff {n : ℕ} {σ : ComposableArrows O n} {x y : SubOperation π σ}
    (f : x ⟶ y) (i : Fin x.leaves.card) (j : Fin y.leaves.card) :
    SubOperation.leavesMap f i = some j ↔
      positionMap π (σ.map (homOfLE f.level_le)) (x.leaves.orderEmbOfFin rfl i) =
        some (y.leaves.orderEmbOfFin rfl j) :=
  SubOperation.leavesMap_eq_some_iff f i j

/-- The products `(a, b, c) ↦ (a, b c) ↦ a (b c)`, as a chain of operators. -/
def triple : ComposableArrows FinPtd.{0} 2 :=
  .mk₂ (![some 0, some 1, some 1] : FinPtd.of 3 ⟶ FinPtd.of 2)
    (fun _ => some 0 : FinPtd.of 2 ⟶ FinPtd.of 1)

/-- The parts of a chain of pointed sets. -/
def partEquiv {n : ℕ} (σ : ComposableArrows FinPtd.{0} n) :
    SubOperation (𝟭 FinPtd.{0}) σ ≃
      Σ t : {t : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) // t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2},
        Fin (σ.obj t.1.2.2).card where
  toFun x := ⟨⟨(x.first, x.level, x.last), x.first_le, x.le_last⟩, x.root⟩
  invFun x := ⟨x.1.1.1, x.1.1.2.1, x.1.1.2.2, x.1.2.1, x.1.2.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A property of the parts of the two products is a finite check. -/
theorem forall_part {P : SubOperation (𝟭 FinPtd.{0}) triple → Prop}
    (h : ∀ t, P ((partEquiv triple).symm t)) (x) : P x :=
  h (partEquiv triple x)

/-- The two products have fifteen parts with a level: three at `(a, b, c)`, six with an output in
`(a, b c)` and six with the output `a (b c)`. -/
theorem card_subOperation_triple : Nat.card (SubOperation (𝟭 FinPtd.{0}) triple) = 15 :=
  (Nat.card_congr (partEquiv triple)).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- Below the output `a (b c)` there are three positions, then two, then one. -/
theorem card_leaves_triple (x : SubOperation (𝟭 FinPtd.{0}) triple) (h : x.last = 2) :
    x.leaves.card = 3 - x.level :=
  forall_part (P := fun x => x.last = 2 → x.leaves.card = 3 - x.level) (by decide) x h

/-- The product of three elements contains the product of the last two. -/
theorem exists_hom_triple : ∃ x y : SubOperation (𝟭 FinPtd.{0}) triple,
    x.leaves.card = 3 ∧ y.leaves.card = 2 ∧ y.last = 1 ∧ Nonempty (x ⟶ y) :=
  ⟨⟨0, 0, 2, le_rfl, Fin.zero_le _, (0 : Fin 1)⟩, ⟨0, 0, 1, le_rfl, Fin.zero_le _, (1 : Fin 2)⟩,
    rfl, rfl, rfl, ⟨⟨le_rfl, le_rfl, by decide, rfl⟩⟩⟩

/-- The members of a final segment of the positions in their order. -/
theorem orderEmbOfFin_of_mem_iff {m k : ℕ} {s : Finset (Fin m)} (hk : k < m)
    (h : ∀ a : Fin m, a ∈ s ↔ k ≤ a) (i : Fin s.card) : s.orderEmbOfFin rfl i = (i + k : ℕ) := by
  obtain rfl : s = Finset.Ici ⟨k, hk⟩ := Finset.ext fun a => by
    rw [h, Finset.mem_Ici, Fin.le_def]
  have hi (i : Fin (Finset.Ici (⟨k, hk⟩ : Fin m)).card) : (i + k : ℕ) < m :=
    Nat.add_lt_of_lt_sub (i.2.trans_eq (Fin.card_Ici _))
  exact congrArg Fin.val (congrFun (Finset.orderEmbOfFin_unique (f := fun i => ⟨i + k, hi i⟩) rfl
    (fun i => Finset.mem_Ici.2 (Nat.le_add_left _ _))
    fun i j hij => Nat.add_lt_add_right hij _) i).symm

/-- From the product `a (b c)` to its part `b c` the positions of `b` and `c` stay and that of `a`
is left out. -/
theorem leavesMap_triple_part {x y : SubOperation (𝟭 FinPtd.{0}) triple} (f : x ⟶ y)
    (hx : x.level = 0 ∧ x.last = 2) (hy : y.level = 0 ∧ y.last = 1 ∧ (y.root : ℕ) = 1) (i j) :
    SubOperation.leavesMap f i = some j ↔ (i : ℕ) = j + 1 := by
  have h₁ := forall_part (P := fun x => x.level = 0 ∧ x.last = 2 →
    0 < ((𝟭 FinPtd).obj (triple.obj x.level)).card ∧ ∀ a, a ∈ x.leaves ↔ 0 ≤ (a : ℕ))
    (by decide) x hx
  have h₂ := forall_part (P := fun y => y.level = 0 ∧ y.last = 1 ∧ (y.root : ℕ) = 1 →
    1 < ((𝟭 FinPtd).obj (triple.obj y.level)).card ∧ ∀ a, a ∈ y.leaves ↔ 1 ≤ (a : ℕ))
    (by decide) y hy
  have h₃ := forall_part (P := fun x => ∀ y : SubOperation (𝟭 FinPtd.{0}) triple,
    ∀ h : x.level ≤ y.level, x.level = 0 → y.level = 0 → ∀ a b,
      positionMap (𝟭 _) (triple.map (homOfLE h)) a = some b ↔ (a : ℕ) = b)
    (fun t => forall_part (by revert t; decide)) x y f.level_le hx.1 hy.1
  rw [leavesMap_eq_some_iff, h₃, orderEmbOfFin_of_mem_iff h₁.1 h₁.2,
    orderEmbOfFin_of_mem_iff h₂.1 h₂.2]
  rfl

/-- When the level moves forward below the output `a (b c)`, the last positions are multiplied. -/
theorem leavesMap_triple {x y : SubOperation (𝟭 FinPtd.{0}) triple} (f : x ⟶ y)
    (hx : x.last = 2) (hy : y.last = 2) (i j) :
    SubOperation.leavesMap f i = some j ↔ (j : ℕ) = min (i : ℕ) (2 - (y.level : ℕ)) := by
  have h₁ := forall_part (P := fun x => x.last = 2 →
    0 < ((𝟭 FinPtd).obj (triple.obj x.level)).card ∧ ∀ a, a ∈ x.leaves ↔ 0 ≤ (a : ℕ))
    (by decide)
  have h₂ := forall_part (P := fun x => ∀ y : SubOperation (𝟭 FinPtd.{0}) triple,
    ∀ h : x.level ≤ y.level, ∀ a b,
      positionMap (𝟭 _) (triple.map (homOfLE h)) a = some b ↔
        (b : ℕ) = min (a : ℕ) (2 - (y.level : ℕ)))
    (fun t => forall_part (by revert t; decide)) x y f.level_le
  rw [leavesMap_eq_some_iff, h₂, orderEmbOfFin_of_mem_iff (h₁ x hx).1 (h₁ x hx).2,
    orderEmbOfFin_of_mem_iff (h₁ y hy).1 (h₁ y hy).2]
  rfl

/-- An object over a tuple has one module for each colour: the part at a vertex has one position. -/
theorem leaves_vertex (σ : ComposableArrows O 0) (x : SubOperation π σ) : x.leaves.card = 1 := by
  have hl : x.level = x.last := Fin.ext (by omega)
  obtain ⟨f, l, t, h₁, h₂, r⟩ := x
  obtain rfl : l = t := hl
  rw [Finset.card_eq_one]
  refine ⟨r, Finset.ext fun a => ?_⟩
  rw [SubOperation.mem_leaves, Finset.mem_singleton,
    show σ.map (homOfLE (le_refl l)) = 𝟙 _ from σ.map_id _, positionMap_id]
  exact Option.some_inj

/-- In an edge over an operation the inputs at level zero are the positions over the output. -/
theorem mem_leaves_edge {X Y : O} (f : X ⟶ Y) (r : Fin (π.obj Y).card)
    (a : Fin (π.obj X).card) :
    a ∈ (⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩ : SubOperation π (ComposableArrows.mk₁ f)).leaves ↔
      positionMap π f a = some r :=
  SubOperation.mem_leaves

/-- A part over positions that do not go to its output leaves them out. -/
theorem not_mem_leaves {X Y : O} (f : X ⟶ Y) (r : Fin (π.obj Y).card)
    (a : Fin (π.obj X).card) (h : positionMap π f a = none) :
    a ∉ (⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩ : SubOperation π (ComposableArrows.mk₁ f)).leaves := by
  rw [mem_leaves_edge, h]
  simp

/-- Moving the level forward follows the map of positions. -/
theorem leavesMap_active {X Y : O} (f : X ⟶ Y) (r : Fin (π.obj Y).card) (i)
    (g : (⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩ : SubOperation π (ComposableArrows.mk₁ f)) ⟶
      ⟨0, 1, 1, Fin.zero_le _, le_rfl, r⟩) :
    (SubOperation.leavesMap g i).isSome := by
  have hi := SubOperation.mem_leaves.1 ((⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩ :
    SubOperation π (ComposableArrows.mk₁ f)).leaves.orderEmbOfFin_mem rfl i)
  rw [SubOperation.leavesMap, show (ComposableArrows.mk₁ f).map (homOfLE g.level_le) =
    (ComposableArrows.mk₁ f).map (homOfLE (Fin.zero_le (1 : Fin 2))) from rfl, hi,
    Option.bind_some, dif_pos]
  · rfl
  · rw [SubOperation.mem_leaves]
    exact (congrFun (congrArg (positionMap π) ((ComposableArrows.mk₁ f).map_id (1 : Fin 2)))
      r).trans (congrFun (positionMap_id π _) r)

/-- A map of parts never makes the interval of levels bigger. -/
theorem subOperation_not_hom {σ : ComposableArrows O 1} (x y : SubOperation π σ)
    (hx : x.last = 0) (hy : y.last = 1) : IsEmpty (SubOperation.Hom x y) :=
  ⟨fun f => absurd (hy ▸ hx ▸ f.last_le) (by decide)⟩

/-- The whole of an operation maps to itself and to no operation with another output. -/
theorem operation_id_post {X : O} (r r' : Fin (π.obj X).card)
    (f : Operation.Hom (⟨X, X, 𝟙 X, r⟩ : Operation π) ⟨X, X, 𝟙 X, r'⟩) (h : f.post = 𝟙 X) :
    r' = r := by
  have := f.map_root
  rw [h, positionMap_id] at this
  exact Option.some_injective _ this

/-- An edge over an operation has a part whose level is that of the output, besides the one at
the inputs. -/
theorem exists_part_at_last {X Y : O} (f : X ⟶ Y) (r : Fin (π.obj Y).card) :
    ∃ x : SubOperation π (ComposableArrows.mk₁ f), x.first = 0 ∧ x.level = 1 :=
  ⟨⟨0, 1, 1, Fin.zero_le _, le_rfl, r⟩, rfl, rfl⟩

/-- There is a map of parts from the level of the inputs to that of the output; along it the
inputs are multiplied. -/
theorem exists_hom_forward {X Y : O} (f : X ⟶ Y) (r : Fin (π.obj Y).card) :
    ∃ x y : SubOperation π (ComposableArrows.mk₁ f),
      x.level = 0 ∧ y.level = 1 ∧ y.root.val = r.val ∧ Nonempty (SubOperation.Hom x y) :=
  ⟨⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩, ⟨0, 1, 1, Fin.zero_le _, le_rfl, r⟩, rfl, rfl, rfl,
    ⟨le_rfl, Fin.zero_le _, le_rfl,
      (congrFun (congrArg (positionMap π) ((ComposableArrows.mk₁ f).map_id (1 : Fin 2))) r).trans
        (congrFun (positionMap_id π _) r)⟩⟩

/-- Moving the level forward is not an edge of constant level, so a section may send it to any
edge over the map of positions. -/
theorem not_isLevelEdge_forward {X Y : O} (f : X ⟶ Y) (r : Fin (π.obj Y).card)
    (g : (⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩ : SubOperation π (ComposableArrows.mk₁ f)) ⟶
      ⟨0, 1, 1, Fin.zero_le _, le_rfl, r⟩) :
    ¬ SubOperation.IsLevelEdge (ComposableArrows.mk₁ g) :=
  fun h => absurd (show (0 : Fin 2) = 1 from h) (by decide)

/-- The points over a part are those of its operation at every level: also when the level is that
of the output, the inputs are those of the operation. -/
theorem toOperation_at_last {X Y : O} (f : X ⟶ Y) (r : Fin (π.obj Y).card) :
    ((SubOperation.toOperation (ComposableArrows.mk₁ f)).obj
      ⟨0, 1, 1, Fin.zero_le _, le_rfl, r⟩ : Operation π).src = X :=
  rfl

variable {B W : SSet.{w}} (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B)

/-- Every edge is coCartesian for the identity. -/
theorem isCoCartesianEdge_id {S : SSet.{w}} (e : S _⦋1⦌) : IsCoCartesianEdge (𝟙 S) e :=
  fun n σ₀ τ h _ => ⟨τ, by simpa using h.symm, Category.comp_id τ⟩

/-- With the base as coefficients a simplex is determined by its chain of operators. -/
theorem proj_injective_of_id {d : SimplexCategoryᵒᵖ}
    (x y : CorrespondenceSimplex ω β (𝟙 (B ⊗ NFin.{w})) d) (h : x.1 = y.1) : x = y := by
  obtain ⟨σ, s, hs, _⟩ := x
  obtain ⟨_, s', hs', _⟩ := y
  obtain rfl : σ = _ := h
  obtain rfl : s = s' :=
    ((Category.comp_id s).symm.trans hs).trans (hs'.symm.trans (Category.comp_id s'))
  rfl

/-- With the base as coefficients there is exactly one simplex over every chain of operators. -/
theorem proj_bijective_of_id (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((correspondenceFamily.proj ω β (𝟙 (B ⊗ NFin.{w}))).app d) :=
  ⟨fun x y => proj_injective_of_id ω β x y,
    fun σ => ⟨⟨σ, partPoints.base ω β σ, Category.comp_id _, fun _ _ => isCoCartesianEdge_id _⟩,
      rfl⟩⟩

/-- With no coefficients there is no object over a tuple whose colours have points. -/
theorem not_simplex_of_empty {E : SSet.{w}} (p : E ⟶ B ⊗ NFin.{w})
    (hE : ∀ d, IsEmpty (E.obj d)) (d : SimplexCategoryᵒᵖ) (x : CorrespondenceSimplex ω β p d)
    (z : (partPoints ω x.1) _⦋0⦌) : False :=
  (hE _).false (x.2.1.app _ z)

/-- Over a single tuple of colours the sections are the coCartesian sections. -/
theorem isCorrespondenceSection_iff_isCoCartesianSection {E : SSet.{w}} (p : E ⟶ B ⊗ NFin.{w})
    (σ : ComposableArrows O 0) (s : partPoints ω σ ⟶ E) :
    IsCorrespondenceSection ω β p σ s ↔ IsCoCartesianSection p (partPoints.base ω β σ) s :=
  and_congr_right fun _ => forall_congr' fun _ =>
    ⟨fun h => h (Subsingleton.elim (α := Fin 1) _ _), fun h _ => h⟩

/-- **The fibre over a tuple is the infinity-category of coCartesian sections** on the points over
its colours: also its edges are the maps of sections, of which there can be several between two
objects. -/
theorem exists_isEquivalence_fibre [SSet.Quasicategory (B ⊗ NFin.{w})] {E : SSet.{w}}
    (p : E ⟶ B ⊗ NFin.{w}) (hp : IsCoCartesianFibration p) (X : O)
    [SSet.Quasicategory (fibre (correspondenceFamily.proj ω β p) (ComposableArrows.mk₀ X) :
      SSet.{w})] :
    ∃ F : (fibre (coCartesianSectionsProj p (fst (partPoints ω (ComposableArrows.mk₀ X)) Δ[0] ≫
        partPoints.base ω β _)) (SSet.stdSimplex.obj₀Equiv.symm 0) : SSet.{w}) ⟶
      fibre (correspondenceFamily.proj ω β p) (ComposableArrows.mk₀ X), IsEquivalence F :=
  ⟨_, LanglandsTheory.LevelFibre.isEquivalence_toFibre ω β p (ComposableArrows.mk₀ X) hp⟩

/-- The level of a point over the parts of a chain. -/
noncomputable def pointLevel {n : ℕ} {σ : ComposableArrows O n} (x : (partPoints ω σ) _⦋0⦌) :
    Fin (n + 1) :=
  SubOperation.level
    (ComposableArrows.obj' ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ x) 0)

/-- For a chain of any length: a map is a section in the sense of `IsCorrespondenceSection` exactly
if it lies over the base and is a coCartesian section on the points of each level. -/
theorem isCorrespondenceSection_iff_forall_level {E : SSet.{w}} (p : E ⟶ B ⊗ NFin.{w}) {n : ℕ}
    (σ : ComposableArrows O n) (s : partPoints ω σ ⟶ E) :
    IsCorrespondenceSection ω β p σ s ↔ s ≫ p = partPoints.base ω β σ ∧ ∀ l,
      IsCoCartesianSection p
        ((fullSubcomplex _ {x | pointLevel ω x = l}).ι ≫ partPoints.base ω β σ)
        ((fullSubcomplex _ {x | pointLevel ω x = l}).ι ≫ s) := by
  have key (e : (partPoints ω σ) _⦋1⦌) (v : ⦋0⦌ ⟶ ⦋1⦌) :
      pointLevel ω ((partPoints ω σ).map v.op e) =
        ((((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e :
          ComposableArrows _ 1)).obj (v.toOrderHom 0)).level := by
    rw [pointLevel, NatTrans.naturality_apply]
    rfl
  refine and_congr_right fun hs => ⟨fun h l => ⟨by rw [Category.assoc, hs], fun e => h e.1 ?_⟩,
    fun h e he => ?_⟩
  · let v := SimplexCategory.const ⦋0⦌ ⦋1⦌
    exact (key e.1 (v 0)).symm.trans ((e.2 (v 0)).trans ((e.2 (v 1)).symm.trans (key e.1 (v 1))))
  · let e' : ComposableArrows (SubOperation π σ) 1 := (pullback.fst _ ω).app _ e
    have h' (i : Fin 2) : (e'.obj i).level = (e'.obj 0).level :=
      (Fin.forall_fin_two (p := fun i => (e'.obj i).level = (e'.obj 0).level)).2 ⟨rfl, he.symm⟩ i
    exact (h (e'.obj 0).level).2 ⟨e, fun v => (key e v).trans (h' _)⟩

/-- An object is a coCartesian section: on the points over one part every edge goes to a
coCartesian edge. -/
theorem isCoCartesianEdge_of_one_part {E : SSet.{w}} (p : E ⟶ B ⊗ NFin.{w}) {n : ℕ}
    (σ : ComposableArrows O n) (s : partPoints ω σ ⟶ E)
    (h : IsCorrespondenceSection ω β p σ s) (e : (partPoints ω σ) _⦋1⦌)
    (z : (nerve (SubOperation π σ)) _⦋0⦌)
    (he : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e =
      (nerve (SubOperation π σ)).σ 0 z) :
    IsCoCartesianEdge p (s.app _ e) :=
  h.2 e (by rw [he]; rfl)

/-! ### Functions with values in an ordered monoid

The coefficients are an ordered commutative monoid `G`, with its product as tensor product and
`x ≤ y` as a map from `x` to `y`, and the points over the operations are sets given by a functor
`F`. -/

section OrderedMonoid

open OrderedCorrespondence

variable {O : Type 1} [Category.{0} O] {π : O ⥤ FinPtd.{1}} {F : Operation π ⥤ Type} {G : Type 1}
  [CommMonoid G] [PartialOrder G] [MulLeftMono G] {B : SSet.{1}} (β : nerve F.Elements ⟶ B)

/-- A section over a chain is a family of functions on the points over its parts, one for each
position at the level, with values in `G`.  Along a map of parts the product of the functions is at
most the function at the new level, and equal to it if the level does not change. -/
theorem isCorrespondenceSection_iff {n : ℕ} (σ : ComposableArrows O n)
    (s : partPoints (spaces F) σ ⟶ _) :
    IsCorrespondenceSection (spaces F) β (coefficients G B) σ s ↔
      ∃ (v : ∀ x, (OrderedMonoidModule.monoidFunctor G).obj ((positions F σ).obj x))
        (hv : IsTuple v), s = toSection β hv :=
  ⟨exists_toSection β, fun ⟨_, hv, h⟩ => h ▸ isCorrespondenceSection_toSection β hv⟩

/-- The objects over a tuple of colours are the functions on the points over the colours. -/
theorem object_bijective (X : O) : Function.Bijective fun a : Functions F G X =>
    (⟨object β a, rfl⟩ : {x : (correspondenceFamily (spaces F) β (coefficients G B)) _⦋0⦌ //
      (correspondenceFamily.proj _ _ _).app _ x = ComposableArrows.mk₀ X}) := by
  refine ⟨fun a b h => object_injective β (congrArg Subtype.val h), fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨Y, a, rfl⟩ := exists_eq_object β x
  obtain rfl : Y = X := congrArg (fun σ : ComposableArrows O 0 => σ.obj 0) hx
  exact ⟨a, rfl⟩

/-- There is an edge over `f` from the functions `a` to the functions `b` just when on the points
over each operation of `f` the product of the pulled back functions of the inputs is at most the
pulled back function of the output. -/
theorem exists_edge_iff {X Y : O} (f : X ⟶ Y) (a : Functions F G X) (b : Functions F G Y) :
    (∃ e : SSet.Edge (object β a) (object β b),
      (correspondenceFamily.proj (spaces F) β (coefficients G B)).app _ e.edge =
        ComposableArrows.mk₁ f) ↔
      ∀ (o : Fin (π.obj Y).card) (w : F.obj ⟨X, Y, f, o⟩),
        ∏ r : {r : Fin (π.obj X).card // positionMap π f r = some o},
          a r.1 (F.map (toInput f r.2) w) ≤ b o (F.map (toOutput f o) w) :=
  OrderedCorrespondence.exists_edge_iff β f a b

/-- With one point over each operation, there is an edge over the product of two colours from
`(x, y)` to `z` just when `x y ≤ z`. -/
theorem exists_edge_product_iff
    (β : nerve ((Functor.const (Operation (𝟭 FinPtd.{1}))).obj PUnit.{1}).Elements ⟶ B)
    (x y z : G) :
    (∃ e : SSet.Edge (object β (X := FinPtd.of 2) fun r _ => ![x, y] r)
        (object β (X := FinPtd.of 1) fun _ _ => z),
      (correspondenceFamily.proj (spaces _) β (coefficients G B)).app _ e.edge =
        ComposableArrows.mk₁ (fun _ => some 0 : FinPtd.of.{1} 2 ⟶ FinPtd.of 1)) ↔ x * y ≤ z := by
  have h (o : Fin 1) : ∏ r : {_r : Fin 2 // some (0 : Fin 1) = some o}, ![x, y] r.1 = x * y := by
    obtain rfl : o = 0 := Subsingleton.elim _ _
    exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun _ => rfl) _ ![x, y] fun _ => rfl).trans
      (Fin.prod_univ_two _)
  exact (exists_edge_iff β _ _ _).trans
    ⟨fun H => (h 0).symm.trans_le (H (0 : Fin 1) ⟨⟩), fun H o _ => (h o).trans_le H⟩

end OrderedMonoid

open OrderedCorrespondence in
/-- A section over an operation may take the product of the inputs to the output by any map: here
`1 * 1` goes to `2`, which is not coCartesian. -/
theorem exists_not_isCoCartesianEdge :
    ∃ (B E W : SSet.{1}) (ω : W ⟶ nerve (Operation (𝟭 FinPtd.{1}))) (β : W ⟶ B)
      (p : E ⟶ B ⊗ NFin.{1}) (σ : ComposableArrows FinPtd.{1} 1) (s : partPoints ω σ ⟶ E)
      (e : (partPoints ω σ) _⦋1⦌), IsCorrespondenceSection ω β p σ s ∧
        ¬ IsCoCartesianEdge p (s.app _ e) := by
  let F := (Functor.const (Operation (𝟭 FinPtd.{1}))).obj PUnit.{1}
  let σ : ComposableArrows FinPtd.{1} 1 := .mk₁ multiply
  let a : ∀ l, Functions F Cardinal.{0} (σ.obj l) := fun l _ _ => if l = 0 then 1 else 2
  have ha : IsTuple (spread (levels a)) := by
    refine isTuple_levels_iff.2 fun {l l'} h o w => ?_
    rcases eq_or_ne l 0 with rfl | hl
    · refine (Finset.prod_const_one (M := Cardinal.{0})).trans_le ?_
      dsimp only [a]
      split_ifs
      exacts [le_rfl, one_le_two]
    · obtain rfl : l = 1 := Fin.eq_one_of_ne_zero l hl
      obtain rfl : l' = 1 := le_antisymm (Fin.le_last l') h
      exact (prod_positionMap_id _).le
  let x : Point F σ := ⟨⟨0, 0, 1, le_rfl, Fin.zero_le _, (0 : Fin 1)⟩, ⟨⟩⟩
  let y : Point F σ := ⟨⟨0, 1, 1, Fin.zero_le _, le_rfl, (0 : Fin 1)⟩, ⟨⟩⟩
  let g : x ⟶ y := ⟨⟨le_rfl, Fin.zero_le _, le_rfl, rfl⟩, rfl⟩
  refine ⟨𝟙_ _, _, _, spaces F, toUnit _, coefficients Cardinal.{0} _, σ, toSection _ ha,
    (pointsIso F σ).hom.app _ (ComposableArrows.mk₁ g : (nerve (Point F σ)) _⦋1⦌),
    isCorrespondenceSection_toSection _ ha, fun h => ?_⟩
  let j : Fin y.1.leaves.card := ⟨0, by decide⟩
  have h₁ := (map_spread_levels g (j := j) rfl a).trans
    ((congrFun ((isCoCartesianEdge_toSection_iff _ ha g).1 h) j).trans (spread_levels g rfl a).symm)
  exact (by norm_num : (1 : Cardinal.{0}) ≠ 2)
    ((Finset.prod_const_one (M := Cardinal.{0})).symm.trans h₁)

/-! ### Push-forward

The push-forward along a correspondence is no datum of the family.  It is determined by the edges:
with an ordered monoid `G` that has joins as the coefficients, and points that satisfy base change,
the family is a coCartesian fibration, and its functors push forward. -/

section PushForward

open OrderedCorrespondence

variable {O : Type 1} [Category.{0} O] {π : O ⥤ FinPtd.{1}} {F : Operation π ⥤ Type} {G : Type 1}
  [CommMonoid G] [CompleteLattice G] [IsQuantale G] {B : SSet.{1}}

/-- If compatible points over the members of a composite come from a point over the composite, the
family is a coCartesian fibration. -/
theorem isCoCartesianFibration_proj (hF : HasBaseChange F) (β : nerve F.Elements ⟶ B) :
    IsCoCartesianFibration (correspondenceFamily.proj (spaces F) β (coefficients G B)) :=
  OrderedCorrespondence.isCoCartesianFibration_proj hF β

/-- The functor of an operator pulls the functions of the inputs back to the points over each
operation, multiplies them and joins them over the fibres of the map to the output. -/
theorem exists_isCoCartesianEdge_iff (hF : HasBaseChange F) (β : nerve F.Elements ⟶ B) {X Y : O}
    (f : X ⟶ Y) (a : Functions F G X) (b : Functions F G Y) :
    (∃ e : SSet.Edge (object β a) (object β b),
      (correspondenceFamily.proj (spaces F) β (coefficients G B)).app _ e.edge =
        ComposableArrows.mk₁ f ∧
      IsCoCartesianEdge (correspondenceFamily.proj (spaces F) β (coefficients G B)) e.edge) ↔
        ∀ (o : Fin (π.obj Y).card) (y : F.obj (unitOperation o)),
          b o y = ⨆ w : {w : F.obj ⟨X, Y, f, o⟩ // F.map (toOutput f o) w = y},
            ∏ r : {r : Fin (π.obj X).card // positionMap π f r = some o},
              a r.1 (F.map (toInput f r.2) w.1) :=
  (OrderedCorrespondence.exists_isCoCartesianEdge_iff hF β f a b).trans
    ⟨fun h _ _ => h ▸ rfl, fun h => funext fun o => funext fun y => (h o y).symm⟩

/-- The push-forward is the least function to which the inputs go.  So it is given by a left adjoint
of the pull-back to the points over the operations. -/
theorem isLeast_of_isCoCartesianEdge (hF : HasBaseChange F) (β : nerve F.Elements ⟶ B) {X Y : O}
    {f : X ⟶ Y} {a : Functions F G X} {b : Functions F G Y}
    {e : SSet.Edge (object β a) (object β b)}
    (he : (correspondenceFamily.proj (spaces F) β (coefficients G B)).app _ e.edge =
      ComposableArrows.mk₁ f)
    (h : IsCoCartesianEdge (correspondenceFamily.proj (spaces F) β (coefficients G B)) e.edge) :
    IsLeast {c | ∃ e : SSet.Edge (object β a) (object β c),
      (correspondenceFamily.proj (spaces F) β (coefficients G B)).app _ e.edge =
        ComposableArrows.mk₁ f} b := by
  obtain rfl := (isCoCartesianEdge_iff hF β e he).1 h
  exact ⟨⟨e, he⟩, fun c hc => (push_le_iff f a c).2 ((exists_edge_iff β f a c).1 hc)⟩

/-- For functions on a commutative monoid the functor of the product is the convolution. -/
theorem exists_isCoCartesianEdge_convolution_iff {M : Type} [CommMonoid M]
    (β : nerve (powers (𝟭 FinPtd.{1}) M).Elements ⟶ B) (a b c : M → G) :
    (∃ e : SSet.Edge (object β (X := FinPtd.of 2) fun r w => ![a, b] r (valueAt r w))
        (object β (X := FinPtd.of 1) fun r w => c (valueAt r w)),
      (correspondenceFamily.proj (spaces _) β (coefficients G B)).app _ e.edge =
        ComposableArrows.mk₁ (fun _ => some 0 : FinPtd.of.{1} 2 ⟶ FinPtd.of 1) ∧
      IsCoCartesianEdge (correspondenceFamily.proj (spaces _) β (coefficients G B)) e.edge) ↔
        ∀ z, c z = ⨆ p : {p : M × M // p.1 * p.2 = z}, a p.1.1 * b p.1.2 := by
  refine (OrderedCorrespondence.exists_isCoCartesianEdge_iff (hasBaseChange_powers M) β multiply _
    _).trans ?_
  rw [push_multiply]
  exact ⟨fun h z => (congrFun (congrFun h (0 : Fin 1)) fun _ => z).symm,
    fun h => funext fun r => funext fun w => (h (valueAt r w)).symm⟩

/-- Functions on a commutative monoid `M`, as functions on the points over a tuple of colours, each
with `M` as its points. -/
def onMonoid {M : Type} [CommMonoid M] {n : ℕ} (a : Fin n → M → G) :
    Functions (powers (𝟭 FinPtd.{1}) M) G (FinPtd.of n) :=
  fun r w => a r (valueAt r w)

/-- In short, the product takes `a` and `b` to `c` just when `c` is their convolution. -/
theorem exists_isCoCartesianEdge_onMonoid_iff {M : Type} [CommMonoid M]
    (β : nerve (powers (𝟭 FinPtd.{1}) M).Elements ⟶ B) (a b c : M → G) :
    (∃ e : SSet.Edge (object β (onMonoid ![a, b])) (object β (onMonoid fun _ : Fin 1 => c)),
      (correspondenceFamily.proj (spaces _) β (coefficients G B)).app _ e.edge =
        ComposableArrows.mk₁ (fun _ => some 0 : FinPtd.of.{1} 2 ⟶ FinPtd.of 1) ∧
      IsCoCartesianEdge (correspondenceFamily.proj (spaces _) β (coefficients G B)) e.edge) ↔
        ∀ z, c z = ⨆ p : {p : M × M // p.1 * p.2 = z}, a p.1.1 * b p.1.2 :=
  exists_isCoCartesianEdge_convolution_iff β a b c

end PushForward

/-! ### Coefficients with many maps -/

section Constant

variable {N : SSet.{w}} [SSet.Quasicategory N]

/-- A simplex of `N` gives a section over a chain: a point over a part goes to the vertex of its
level. -/
theorem isCorrespondenceSection_level {n : ℕ} (σ : ComposableArrows O n) (t : N _⦋n⦌) :
    IsCorrespondenceSection ω β (fst (B ⊗ NFin.{w}) N) σ (lift (partPoints.base ω β σ)
      (pullback.fst _ _ ≫ SubOperation.levelMap σ ≫ SSet.yonedaEquiv.symm t)) := by
  refine ⟨lift_fst _ _, fun e he => (congrArg (IsCoCartesianEdge · _) (Category.comp_id _)).mp
    (SectionKan.isCoCartesianEdge_fst_comp (isCoCartesianEdge_id _) ?_)⟩
  refine (congrArg N.IsInvertibleEdge ((congrArg ((SSet.yonedaEquiv.symm t).app _)
    (SubOperation.levelMap_eq_of_isLevelEdge _ he)).trans
      ((SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).trans (N.map_comp_apply
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ _).op (SimplexCategory.σ 0).op t)))).mpr
    ⟨(SSet.Edge.InvStruct.invStructId _).ofEq rfl⟩

/-- The simplices of `N` over all chains of operators, with `N` as the coefficients everywhere. -/
noncomputable def ofLevels :
    nerve O ⊗ N ⟶ correspondenceFamily ω β (fst (B ⊗ NFin.{w}) N) where
  app _ := ↾fun x => ⟨x.1, _, isCorrespondenceSection_level ω β x.1 x.2⟩
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun x => by
    refine CorrespondenceSimplex.mk_congr (σ := x.1.whiskerLeft θ.unop.toOrderHom.monotone.functor)
      ?_ (isCorrespondenceSection_level ω β _ (N.map θ x.2)) _
    refine Eq.trans ?_ (comp_lift _ _ _).symm
    refine congrArg₂ lift (partPoints.restrict_base ω β x.1 _).symm ?_
    have h : SSet.yonedaEquiv.symm (N.map θ x.2) =
        SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm x.2 :=
      (SSet.yonedaEquiv_symm_naturality_left θ.unop x.2).symm
    rw [h]
    refine Eq.trans ?_ (pullback.lift_fst_assoc _ _ _ _).symm
    rw [Category.assoc]
    rfl

/-- With an infinity-category `N` as the coefficients everywhere, the simplices of `N` give
simplices over every chain of operators, different ones if the last tuple has a position.  So there
can be many edges between two objects over one operator. -/
theorem exists_injective (β : nerve (Operation π) ⟶ B) :
    ∃ c : nerve O ⊗ N ⟶ correspondenceFamily (𝟙 _) β (fst (B ⊗ NFin.{w}) N),
      c ≫ correspondenceFamily.proj _ _ _ = fst _ _ ∧
        ∀ {n : ℕ} (σ : ComposableArrows O n), 0 < (π.obj (σ.obj (Fin.last n))).card →
          Function.Injective fun t : N _⦋n⦌ => c.app (op ⦋n⦌) (σ, t) := by
  refine ⟨ofLevels (𝟙 _) β, rfl, fun {n} σ hσ t t' h => ?_⟩
  let F : Fin (n + 1) ⥤ SubOperation π σ :=
    { obj i := ⟨0, i, Fin.last n, Fin.zero_le _, Fin.le_last _, ⟨0, hσ⟩⟩
      map f := ⟨le_rfl, leOfHom f, le_rfl, by
        rw [show σ.map (homOfLE (le_refl (Fin.last n))) = 𝟙 _ from σ.map_id _, positionMap_id]⟩ }
  obtain ⟨j, hj⟩ : ∃ j : nerve (SubOperation π σ) ⟶ partPoints (𝟙 (nerve (Operation π))) σ,
      j ≫ pullback.fst _ _ = 𝟙 _ := ⟨pullback.lift (𝟙 _) (nerveMap _) rfl, pullback.lift_fst _ _ _⟩
  have key (t : N _⦋n⦌) : (j ≫ pullback.fst _ _ ≫ SubOperation.levelMap σ ≫
      SSet.yonedaEquiv.symm t).app (op ⦋n⦌) F = t := by
    rw [reassoc_of% hj]
    exact SSet.yonedaEquiv_symm_app_id t
  have e := congr(j ≫ $(congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)) ≫ snd _ _)
  rw [lift_snd, lift_snd] at e
  exact (key t).symm.trans ((congrArg (fun φ => φ.app (op ⦋n⦌) F) e).trans (key t'))

end Constant

end InfinityCat.CorrespondenceFamily.Sanity
