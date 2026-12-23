import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.InfinityCat.MarkedFinSet
import Canon.InfinityCat.RestrictedFamily
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Tests for the restriction of families on correspondences

A choice of kept positions is the same as an inert natural transformation that keeps the order, and
every inert natural transformation keeps it after a renumbering of its target.  Forgetting the
module of a commutative algebra with a module is an example; keeping the module alone is none, since
the algebra acts on it.

Keeping every colour gives the identity, keeping none is an example that forgets, and no choice of
kept colours exists when a forgotten colour would go to a kept one.  For a product in an algebra
next to an element of a module the operations of the algebra are kept.
-/

namespace InfinityCat.RestrictedFamily.Sanity

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'}

/-- A pointed map keeps the order of the points that do not go to the base point. -/
def KeepsOrder {m n : FinPtd.{w}} (α : m ⟶ n) : Prop :=
  ∀ p q a b, α p = some a → α q = some b → a < b → p < q

/-- The inert natural transformations to the positions of the value that keep the order. -/
abbrev InertTransformation (Φ : O ⥤ O') (π : O ⥤ FinPtd.{w}) (π' : O' ⥤ FinPtd.{w}) : Type w :=
  {α : π ⟶ Φ ⋙ π' // ∀ X, FinPtd.IsInert (α.app X) ∧ KeepsOrder (α.app X)}

/-- The map onto the kept positions: a kept position goes to its number, any other one to the base
point. -/
def toKept (ι : PositionEmbedding Φ π π') (X : O) : π.obj X ⟶ π'.obj (Φ.obj X) :=
  Function.partialInv (ι.toFun X)

theorem toKept_eq_some (ι : PositionEmbedding Φ π π') (X : O) (p : Fin (π.obj X).card)
    (a : Fin (π'.obj (Φ.obj X)).card) : toKept ι X p = some a ↔ ι.toFun X a = p :=
  (ι.strictMono X).injective.isPartialInv a p

/-- Kept positions as an inert natural transformation. -/
def toInert (ι : PositionEmbedding Φ π π') : InertTransformation Φ π π' where
  val :=
    { app := toKept ι
      naturality X Y f := by
        refine funext fun p => Option.ext fun b => ?_
        change (positionMap π f p).bind (toKept ι Y) = some b ↔
          (toKept ι X p).bind (positionMap π' (Φ.map f)) = some b
        simp only [Option.bind_eq_some_iff, toKept_eq_some]
        rw [← ι.map_eq_some f p b]
        exact ⟨fun ⟨_, hq, h⟩ => h ▸ hq, fun h => ⟨_, h, rfl⟩⟩ }
  property X := ⟨fun a => ⟨ι.toFun X a, (toKept_eq_some ι X _ a).2 rfl,
    fun _ h => ((toKept_eq_some ι X _ a).1 h).symm⟩, fun p q a b hp hq h => by
      rw [← (toKept_eq_some ι X p a).1 hp, ← (toKept_eq_some ι X q b).1 hq]
      exact ι.strictMono X h⟩

/-- An inert natural transformation that keeps the order as a choice of kept positions. -/
def ofInert (α : InertTransformation Φ π π') : PositionEmbedding Φ π π' where
  toFun X a := ((α.2 X).1 a).choose
  strictMono X a b h := (α.2 X).2 _ _ a b ((α.2 X).1 a).choose_spec.1 ((α.2 X).1 b).choose_spec.1 h
  map_eq_some {X Y} f p b := by
    have key := congrFun (α.1.naturality f) p
    change (positionMap π f p).bind (α.1.app Y) =
      (Option.bind (α.1.app X p) (positionMap π' (Φ.map f))) at key
    constructor
    · intro h
      rw [h, Option.bind_some, ((α.2 Y).1 b).choose_spec.1] at key
      obtain ⟨a, ha, hb⟩ := Option.bind_eq_some_iff.1 key.symm
      exact ⟨a, (((α.2 X).1 a).choose_spec.2 p ha).symm, hb⟩
    · rintro ⟨a, rfl, hb⟩
      rw [((α.2 X).1 a).choose_spec.1, Option.bind_some, hb] at key
      obtain ⟨q, hq, hb⟩ := Option.bind_eq_some_iff.1 key
      rw [hq, ((α.2 Y).1 b).choose_spec.2 q hb]

/-- Kept positions are known from the positions alone. -/
theorem ext_toFun {ι ι' : PositionEmbedding Φ π π'} (h : ι.toFun = ι'.toFun) : ι = ι' := by
  cases ι
  cases ι'
  cases h
  rfl

/-- Kept positions are the same as an inert natural transformation that keeps the order. -/
def inertEquiv : PositionEmbedding Φ π π' ≃ InertTransformation Φ π π' where
  toFun := toInert
  invFun := ofInert
  left_inv ι := ext_toFun (funext fun X => funext fun a =>
      ((((toInert ι).2 X).1 a).choose_spec.2 _ ((toKept_eq_some ι X _ a).2 rfl)).symm)
  right_inv α := Subtype.ext (NatTrans.ext (funext fun X => funext fun p => Option.ext fun a =>
    (toKept_eq_some (ofInert α) X p a).trans ⟨fun h => h ▸ ((α.2 X).1 a).choose_spec.1,
      fun h => (((α.2 X).1 a).choose_spec.2 p h).symm⟩))

/-- A renumbering of the points of a pointed set. -/
def renumber {m : FinPtd.{w}} (σ : Equiv.Perm (Fin m.card)) : m ≅ m where
  hom i := some (σ.symm i)
  inv i := some (σ i)
  hom_inv_id := funext fun i => congrArg some (σ.apply_symm_apply i)
  inv_hom_id := funext fun i => congrArg some (σ.symm_apply_apply i)

/-- The order is no restriction: every inert natural transformation keeps it once the positions of
its target are renumbered. -/
theorem exists_renumbering {ρ : O ⥤ FinPtd.{w}} (α : π ⟶ ρ) (h : ∀ X, FinPtd.IsInert (α.app X)) :
    ∃ (ρ' : O ⥤ FinPtd.{w}) (e : ρ ≅ ρ') (ι : PositionEmbedding (𝟭 O) π ρ'),
      (inertEquiv ι).1 = α ≫ e.hom := by
  choose f hf hu using h
  have hinj : ∀ X, Function.Injective (f X) := fun X a b hab =>
    Option.some_injective _ ((hf X a).symm.trans ((congrArg (α.app X) hab).trans (hf X b)))
  let σ : ∀ X, Equiv.Perm (Fin (ρ.obj X).card) := fun X => Tuple.sort (f X)
  let e := ρ.isoCopyObj (fun X => ρ.obj X) fun X => renumber (σ X)
  have he : ∀ X p (a : Fin (ρ.obj X).card), (α ≫ e.hom).app X p = some a ↔ f X (σ X a) = p :=
      fun X p a => by
    refine (Option.bind_eq_some_iff (x := α.app X p) (f := fun i => some ((σ X).symm i))).trans ?_
    constructor
    · rintro ⟨i, hi, ha⟩
      obtain rfl := Option.some_injective _ ha
      rw [Equiv.apply_symm_apply]
      exact (hu X i p hi).symm
    · rintro rfl
      exact ⟨_, hf X _, congrArg some ((σ X).symm_apply_apply a)⟩
  refine ⟨_, e, inertEquiv.symm ⟨α ≫ e.hom, fun X => ⟨fun a => ⟨f X (σ X a), (he X _ a).2 rfl,
    fun p hp => ((he X p a).1 hp).symm⟩, fun p q a b hp hq hab => ?_⟩⟩,
    congrArg Subtype.val (inertEquiv.apply_symm_apply _)⟩
  rw [← (he X p a).1 hp, ← (he X q b).1 hq]
  exact ((Tuple.monotone_sort (f X)).strictMono_of_injective
    ((hinj X).comp (σ X).injective)) hab

/-- For a commutative algebra with a module, the positions of the algebra are kept and that of the
module is forgotten. -/
def algebraOfPair :
    PositionEmbedding MarkedFin.collapse.{w} MarkedFin.withMarked.{w} (𝟭 FinPtd.{w}) where
  toFun X := (Fin.castSucc : Fin X.card → Fin (X.card + 1))
  strictMono _ := Fin.strictMono_castSucc
  map_eq_some {X Y} f p b := by
    change MarkedPos.keepMap f p = some (Fin.castSucc b) ↔
      ∃ a : Fin X.card, a.castSucc = p ∧ (f a).elem? = some b
    induction p using Fin.lastCases with
    | last =>
      rw [MarkedPos.keepMap, Fin.lastCases_last]
      exact ⟨fun h => absurd (Option.some_injective _ h) (Fin.castSucc_lt_last b).ne',
        fun ⟨a, ha, _⟩ => absurd ha (Fin.castSucc_lt_last a).ne⟩
    | cast j =>
      rw [MarkedPos.keepMap, Fin.lastCases_castSucc]
      refine Iff.trans ?_ ⟨fun h => ⟨j, rfl, h⟩,
        fun ⟨a, ha, h⟩ => Fin.castSucc_injective _ ha ▸ h⟩
      rcases f j with _ | ⟨⟩ | l
      · exact ⟨nofun, nofun⟩
      · exact ⟨fun h => absurd (Option.some_injective _ h) (Fin.castSucc_lt_last b).ne', nofun⟩
      · exact ⟨fun h => congrArg some (Fin.castSucc_injective _ (Option.some_injective _ h)),
          fun h => congrArg (fun i => some (Fin.castSucc i)) (Option.some_injective _ h)⟩

/-- The module of a commutative algebra with a module can be forgotten. -/
theorem nonempty_algebraOfPair :
    Nonempty (PositionEmbedding MarkedFin.collapse.{w} MarkedFin.withMarked.{w} (𝟭 FinPtd.{w})) :=
  ⟨algebraOfPair⟩

/-- The inert natural transformation of this example is the one that forgets the marked point. -/
theorem inertEquiv_algebraOfPair :
    (inertEquiv algebraOfPair.{w}).1 = MarkedFin.forgetMarked := by
  refine NatTrans.ext (funext fun X => funext fun (p : Fin (X.card + 1)) => Option.ext fun a => ?_)
  refine (toKept_eq_some algebraOfPair X p a).trans ?_
  change Fin.castSucc a = p ↔ MarkedPos.forgetKept X.card p = some a
  induction p using Fin.lastCases with
  | last =>
    rw [MarkedPos.forgetKept, Fin.lastCases_last]
    exact ⟨fun h => absurd h (Fin.castSucc_lt_last a).ne, nofun⟩
  | cast j =>
    rw [MarkedPos.forgetKept, Fin.lastCases_castSucc]
    exact ⟨fun h => congrArg some (Fin.castSucc_injective _ h).symm,
      fun h => congrArg Fin.castSucc (Option.some_injective _ h).symm⟩

/-- An element of the algebra may act on the module: a kept position then goes to a forgotten one. -/
theorem exists_kept_to_forgotten :
    ∃ (X Y : MarkedFin.{w} Unit) (f : X ⟶ Y) (a : Fin X.card) (q : Fin (Y.card + 1)),
      positionMap MarkedFin.withMarked f (algebraOfPair.toFun X a) = some q ∧
        ∀ b, algebraOfPair.toFun Y b ≠ q :=
  ⟨.of 1, .of 0, fun _ => .marked (), 0, 0, rfl, fun b => Fin.elim0 b⟩

/-- The module is not kept without the algebra, whose elements act on it. -/
theorem isEmpty_moduleAlone :
    IsEmpty (PositionEmbedding ((Functor.const (MarkedFin.{w} Unit)).obj (FinPtd.of.{w} 1))
      MarkedFin.withMarked (𝟭 FinPtd.{w})) := by
  refine ⟨fun ι => ?_⟩
  let f : MarkedFin.of.{w} (ι := Unit) 1 ⟶ .of 0 := fun _ => .marked ()
  have h : ∀ p : Fin 2, positionMap MarkedFin.withMarked f p =
      some (ι.toFun (.of 0) (0 : Fin 1)) := fun p => by
    rw [show ι.toFun (.of 0) (0 : Fin 1) = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]
    fin_cases p <;> rfl
  have key : ∀ p : Fin 2, ι.toFun (.of 1) (0 : Fin 1) = p := fun p => by
    obtain ⟨a, ha, -⟩ := (ι.map_eq_some f p (0 : Fin 1)).1 (h p)
    rw [← ha]
    exact congrArg (ι.toFun _) (Subsingleton.elim (α := Fin 1) _ _)
  exact zero_ne_one (α := Fin 2) ((key 0).symm.trans (key 1))

/-- All the positions are kept by the identity. -/
def allKept (π : O ⥤ FinPtd.{w}) : PositionEmbedding (𝟭 O) π π where
  toFun _ a := a
  strictMono _ _ _ h := h
  map_eq_some _ p _ := ⟨fun h => ⟨p, rfl, h⟩, fun ⟨_, h, hb⟩ => h ▸ hb⟩

/-- The functor to the empty tuple keeps no position. -/
def noneKept (π : O ⥤ FinPtd.{w}) :
    PositionEmbedding ((Functor.const O).obj (FinPtd.of.{w} 0)) π (𝟭 FinPtd.{w}) where
  toFun _ a := Fin.elim0 a
  strictMono _ a := Fin.elim0 a
  map_eq_some _ _ b := Fin.elim0 b

/-- Every category of operators can be made to forget all its colours. -/
theorem nonempty_noneKept :
    Nonempty (PositionEmbedding ((Functor.const O).obj (FinPtd.of.{w} 0)) π (𝟭 FinPtd.{w})) :=
  ⟨noneKept π⟩

/-- A choice of all positions in their order is the identity. -/
theorem toFun_eq_id (ι : PositionEmbedding (𝟭 O) π π) (X : O) : ι.toFun X = id := by
  have h : Function.Bijective (ι.toFun X) :=
    Finite.injective_iff_bijective.1 (ι.strictMono X).injective
  funext a
  exact congrFun (congrArg (fun e : _ ≃o _ => (e : _ → _)) (Subsingleton.elim
    ((ι.strictMono X).orderIsoOfSurjective _ h.2) (OrderIso.refl (Fin (π.obj X).card)))) a

/-- A map keeps a kept position where the map of the values sends it. -/
theorem map_kept (ι : PositionEmbedding Φ π π') {X Y : O} (f : X ⟶ Y) (a b)
    (h : positionMap π' (Φ.map f) a = some b) :
    positionMap π f (ι.toFun X a) = some (ι.toFun Y b) :=
  (ι.map_eq_some f _ b).2 ⟨a, rfl, h⟩

/-- A forgotten position goes to no kept one. -/
theorem forgotten_not_map (ι : PositionEmbedding Φ π π') {X Y : O} (f : X ⟶ Y)
    (p : Fin (π.obj X).card) (hp : ∀ a, ι.toFun X a ≠ p) (b) :
    positionMap π f p ≠ some (ι.toFun Y b) :=
  fun h => let ⟨a, ha, _⟩ := (ι.map_eq_some f p b).1 h; hp a ha

/-- One position that goes to one position: keeping only the target is impossible. -/
theorem isEmpty_of_forgotten_source :
    IsEmpty (PositionEmbedding.{0} (𝟭 (Fin 2))
      (ComposableArrows.mk₁ (𝟙 (FinPtd.of.{0} 1)))
      (ComposableArrows.mk₁ ((fun i => i.elim0) : FinPtd.of.{0} 0 ⟶ FinPtd.of 1))) := by
  refine ⟨fun ι => ?_⟩
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le _)
  obtain ⟨a, -, -⟩ := (ι.map_eq_some f (0 : Fin 1) (0 : Fin 1)).1
    (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  exact Fin.elim0 a

/-- An operation with kept output does not exist when nothing is kept. -/
theorem isEmpty_keptOperation : IsEmpty (KeptOperation (noneKept π)) :=
  ⟨fun ρ => Fin.elim0 ρ.root⟩

/-- An operation with kept output has the kept position as output, and the value has its number. -/
theorem keptOperation_root (ι : PositionEmbedding Φ π π') {X Y : O} (f : X ⟶ Y) (b) :
    ((KeptOperation.toWhole ι).obj ⟨X, Y, f, b⟩).root = ι.toFun Y b ∧
      ((KeptOperation.toKept ι).obj ⟨X, Y, f, b⟩ : Operation π').root = b :=
  ⟨rfl, rfl⟩

/-- The product `(a, b, m) ↦ (a b, m)` of two elements of an algebra next to one of a module. -/
def besideModule : ComposableArrows FinPtd.{0} 1 :=
  .mk₁ (![some 0, some 0, some 1] : FinPtd.of 3 ⟶ FinPtd.of 2)

/-- The product `(a, b) ↦ a b` of the algebra. -/
def inAlgebra : ComposableArrows FinPtd.{0} 1 :=
  .mk₁ (fun _ => some 0 : FinPtd.of 2 ⟶ FinPtd.of 1)

/-- The positions of the algebra are as many or fewer. -/
theorem card_inAlgebra_le : ∀ X : Fin 2, (inAlgebra.obj X).card ≤ (besideModule.obj X).card := by
  decide

/-- The positions of the algebra, without that of the module. -/
def algebraPositions : PositionEmbedding (𝟭 (Fin 2)) besideModule inAlgebra where
  toFun X := Fin.castLE (card_inAlgebra_le X)
  strictMono X := Fin.strictMono_castLE _
  map_eq_some {X Y} f := by
    have key : ∀ X Y : Fin 2, ∀ h : X ≤ Y, ∀ p b, positionMap besideModule (homOfLE h) p =
      some (Fin.castLE (card_inAlgebra_le Y) b) ↔ ∃ a, Fin.castLE (card_inAlgebra_le X) a = p ∧
        positionMap inAlgebra (homOfLE h) a = some b := by decide
    exact key X Y (leOfHom f)

/-- Next to a module, the positions of the algebra are found in one way only. -/
theorem subsingleton_algebraPositions :
    Subsingleton (PositionEmbedding (𝟭 (Fin 2)) besideModule inAlgebra) := by
  have key : ∀ (u : Fin 2 → Fin 3) (v : Fin 1 → Fin 2), (u 0 < u 1 ∧ ∀ p : Fin 3,
      (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) p = some (v 0) ↔
        ∃ a, u a = p ∧ some (0 : Fin 1) = some 0) →
      u = Fin.castSucc ∧ v = Fin.castSucc := by decide
  have h (ι : PositionEmbedding (𝟭 (Fin 2)) besideModule inAlgebra) :
      ι.toFun 0 = (Fin.castSucc : Fin 2 → Fin 3) ∧ ι.toFun 1 = (Fin.castSucc : Fin 1 → Fin 2) :=
    key (ι.toFun 0) (ι.toFun 1) ⟨ι.strictMono 0 (show (0 : Fin 2) < 1 by decide), fun p =>
      ι.map_eq_some (X := 0) (Y := 1) (homOfLE (Fin.zero_le 1)) p (0 : Fin 1)⟩
  refine ⟨fun ι ι' => ext_toFun (funext fun X => ?_)⟩
  fin_cases X
  · exact (h ι).1.trans (h ι').1.symm
  · exact (h ι).2.trans (h ι').2.symm

/-- The operations with kept output of a chain of pointed sets. -/
def keptOperationEquiv {n : ℕ} {π π' : ComposableArrows FinPtd.{0} n}
    (ι : PositionEmbedding (𝟭 (Fin (n + 1))) π π') :
    KeptOperation ι ≃
      Σ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2}, Fin (π'.obj p.1.2).card where
  toFun ρ := ⟨⟨(ρ.src, ρ.tgt), leOfHom ρ.hom⟩, ρ.root⟩
  invFun x := ⟨x.1.1.1, x.1.1.2, homOfLE x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Of the seven operations next to the module four belong to the algebra: the product and the units
of `a`, `b` and `a b`. -/
theorem card_keptOperation : Nat.card (KeptOperation algebraPositions) = 4 :=
  (Nat.card_congr (keptOperationEquiv _)).trans (Nat.card_eq_fintype_card.trans (by decide))

/-- An operation is one with kept output exactly when its output is a kept position. -/
theorem exists_toWhole_iff (ι : PositionEmbedding Φ π π') (ρ : Operation π) :
    (∃ κ, (KeptOperation.toWhole ι).obj κ = ρ) ↔ ∃ b, ι.toFun ρ.tgt b = ρ.root := by
  obtain ⟨X, Y, f, r⟩ := ρ
  constructor
  · rintro ⟨κ, h⟩
    cases h
    exact ⟨_, rfl⟩
  · rintro ⟨b, h⟩
    exact ⟨⟨X, Y, f, b⟩, congrArg (fun r => (⟨X, Y, f, r⟩ : Operation π)) h⟩

/-- When only positions are forgotten, the operations with kept output and the maps between them are
those of the kept positions. -/
theorem isEquivalence_toKept {π' : O ⥤ FinPtd.{w}} (ι : PositionEmbedding (𝟭 O) π π') :
    (KeptOperation.toKept ι).IsEquivalence where
  faithful := ⟨fun {ρ ρ'} f g h =>
    Operation.Hom.ext (ρ := ρ.whole) (ρ' := ρ'.whole) (x := f) (y := g)
      (congrArg (fun k : Operation.Hom _ _ => k.pre) h :)
      (congrArg (fun k : Operation.Hom _ _ => k.post) h :)⟩
  full := ⟨fun {_ _} k =>
    ⟨⟨k.pre, k.post, k.fac, (ι.map_eq_some _ _ _).2 ⟨_, rfl, k.map_root⟩⟩, rfl⟩⟩
  essSurj := ⟨fun ρ => ⟨⟨ρ.src, ρ.tgt, ρ.hom, ρ.root⟩, ⟨Iso.refl _⟩⟩⟩

/-- The parts of the product of the algebra are itself and the three units, and a unit is its only
part. -/
theorem keptOperation_hom_iff (ρ ρ' : KeptOperation algebraPositions) :
    Nonempty (ρ ⟶ ρ') ↔ ρ = ρ' ∨ ρ.src ≠ ρ.tgt := by
  have h : ∀ x y : Σ p : {p : Fin 2 × Fin 2 // p.1 ≤ p.2}, Fin (inAlgebra.obj p.1.2).card,
      (x.1.1.1 ≤ y.1.1.1 ∧ ∃ h : y.1.1.2 ≤ x.1.1.2, positionMap besideModule (homOfLE h)
        (Fin.castLE (card_inAlgebra_le _) y.2) = some (Fin.castLE (card_inAlgebra_le _) x.2)) ↔
      x = y ∨ x.1.1.1 ≠ x.1.1.2 := by decide
  rw [← (keptOperationEquiv algebraPositions).apply_eq_iff_eq]
  exact Iff.trans ⟨fun ⟨f⟩ => ⟨leOfHom f.pre, leOfHom f.post, f.map_root⟩, fun ⟨h, h', e⟩ =>
    ⟨⟨homOfLE h, homOfLE h', Subsingleton.elim _ _, e⟩⟩⟩ (h (keptOperationEquiv _ ρ) _)

/-- Every operation is one with kept output when all positions are kept. -/
theorem toWhole_bijective :
    Function.Bijective (KeptOperation.toWhole (allKept π)).obj :=
  ⟨fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl, fun ⟨X, Y, f, r⟩ => ⟨⟨X, Y, f, r⟩, rfl⟩⟩

/-- The inputs of a part with kept output are all kept. -/
theorem forgotten_not_mem_leaves (ι : PositionEmbedding Φ π π') {n : ℕ}
    (σ : ComposableArrows O n) (x : SubOperation π' (σ ⋙ Φ)) (p)
    (hp : ∀ a, ι.toFun (σ.obj x.level) a ≠ p) :
    p ∉ ((SubOperation.keep ι σ).obj x).leaves := by
  rw [SubOperation.leaves_keep]
  exact fun h => let ⟨a, _, ha⟩ := Finset.mem_map.1 h; hp a ha

variable {B E W : SSet.{w}} (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w})

/-- The spaces over all operations are those over the operations with kept output. -/
def allPoints : pullback (nerveMap (KeptOperation.toKept (allKept π))) ω ⟶ W :=
  pullback.snd _ _

/-- Keeping every colour changes no point over a part. -/
theorem partPoints_keep_all {n : ℕ} (σ : ComposableArrows O n) :
    partPoints.keep (allKept π) (allPoints ω) pullback.condition.symm σ = 𝟙 _ := by
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation σ)) (g := ω) ?_ ?_
  · exact (partPoints.keep_fst _ _ _ σ).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact (partPoints.keep_snd _ _ _ σ).trans
      ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm)

/-- Keeping every colour is the identity on families. -/
theorem keep_all :
    correspondenceFamily.keep (allKept π) p (allPoints ω) pullback.condition.symm
      (rfl : allPoints ω ≫ β = _) = 𝟙 (correspondenceFamily ω β p) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact CorrespondenceSimplex.ext ω β p rfl ((congrArg (· ≫ x.2.1)
    (partPoints_keep_all ω x.1)).trans rfl)

end

end InfinityCat.RestrictedFamily.Sanity
