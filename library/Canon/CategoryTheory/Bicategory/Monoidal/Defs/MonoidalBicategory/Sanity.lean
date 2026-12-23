import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.Lemmas.Bicategory.CatCartesian
import Canon.Lemmas.Bicategory.CatTwoCell
import Canon.Lemmas.Bicategory.DiscDeloop
import Canon.Models.DeloopPermBool
import Canon.Morita.SymmetricMonoidal
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tests of the unit axioms and of monoidal bicategories

The tests evaluate the axioms in the bicategories `DiscDeloop G A` of
`Canon.Lemmas.Bicategory.DiscDeloop`: objects a monoid `G`, 2-cells an abelian group `A`, and
the sum as tensor product. There the pentagonator is a function of four objects, the 2-unitors
are functions of two objects, and the three axioms of a monoidal bicategory are the 4-cocycle
equation and two equations that give `λ⁻¹` and `ρ⁻¹` from `π` and `μ⁻¹`.

The last section but two is the example of the 2-category of categories with the cartesian
product of `Canon.Lemmas.Bicategory.CatCartesian`, and the next one that of the bicategory of
algebras over a commutative ring.  The last one evaluates the axioms in the
delooping of the permutations of `Bool` of `Canon.Models.DeloopPermBool`, where the pentagonator
of a monoidal bicategory is its left and its right 2-unitor, and gives the one-point
bicategory as a monoidal bicategory.
-/

namespace CategoryTheory.Bicategory.MonoidalBicategorySanity

open CategoryTheory Bicategory DiscDeloop
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

variable {G A : Type} [AddMonoid G] [AddCommGroup A]

/-! ### The unit axioms in `DiscDeloop G A` -/

/-- Axiom (SM2.i) for the pentagonator `f` and the 2-unitors `l`, `m`, `r` of `DiscDeloop G A`
is the equation `f(a,0,c,d) + m(a,c+d) = l(c,d) + m(a,c)`: `π` and one `μ⁻¹` on one side, `λ⁻¹`
and the other `μ⁻¹` on the other side, and no `ρ⁻¹`. -/
theorem unitPrism₂_iff (f : G → G → G → G → A) (l m r : G → G → A) :
    (twoUnitors A l m r).UnitPrism₂ (pentagonator A f) ↔
      ∀ a c d : G, f a 0 c d + m a (c + d) = l c d + m a c := by
  constructor
  · intro h a c d
    have h' := congrArg (val A) (h ⟨a⟩ ⟨c⟩ ⟨d⟩)
    simp [bicategoricalComp] at h'
    exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp h'
  · intro h a c d
    apply val_injective
    simp [bicategoricalComp]
    exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp (h a.pt c.pt d.pt)

/-- Axiom (SM2.ii) for the pentagonator `f` and the 2-unitors `l`, `m`, `r` of `DiscDeloop G A`
is the equation `f(a,b,0,d) + m(a+b,d) = m(b,d) + r(a,b)`: `π` and one `μ⁻¹` on one side, `ρ⁻¹`
and the other `μ⁻¹` on the other side, and no `λ⁻¹`. -/
theorem unitPrism₃_iff (f : G → G → G → G → A) (l m r : G → G → A) :
    (twoUnitors A l m r).UnitPrism₃ (pentagonator A f) ↔
      ∀ a b d : G, f a b 0 d + m (a + b) d = m b d + r a b := by
  constructor
  · intro h a b d
    have h' := congrArg (val A) (h ⟨a⟩ ⟨b⟩ ⟨d⟩)
    simp [bicategoricalComp] at h'
    exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp h'
  · intro h a b d
    apply val_injective
    simp [bicategoricalComp]
    exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp (h a.pt b.pt d.pt)

/-- For constant cells `π = p`, `λ⁻¹ = l`, `μ⁻¹ = m`, `ρ⁻¹ = r`, axiom (SM2.i) says `λ⁻¹ = π`; `μ⁻¹` and
`ρ⁻¹` are free. -/
theorem unitPrism₂_const_iff (p l m r : A) :
    (twoUnitors (G := G) A (fun _ _ => l) (fun _ _ => m) fun _ _ => r).UnitPrism₂
        (pentagonator A fun _ _ _ _ => p) ↔ l = p := by
  rw [unitPrism₂_iff]
  exact ⟨fun h => (add_right_cancel (h 0 0 0)).symm, fun h _ _ _ => by rw [h]⟩

/-- For constant cells `π = p`, `λ⁻¹ = l`, `μ⁻¹ = m`, `ρ⁻¹ = r`, axiom (SM2.ii) says `ρ⁻¹ = π`; `λ⁻¹` and
`μ⁻¹` are free. -/
theorem unitPrism₃_const_iff (p l m r : A) :
    (twoUnitors (G := G) A (fun _ _ => l) (fun _ _ => m) fun _ _ => r).UnitPrism₃
        (pentagonator A fun _ _ _ _ => p) ↔ r = p := by
  rw [unitPrism₃_iff]
  exact ⟨fun h => (add_left_cancel ((add_comm _ _).trans (h 0 0 0))).symm,
    fun h _ _ _ => by rw [h, add_comm]⟩

/-- Over `ℤ/4` the constant cells `π = 1`, `λ⁻¹ = 3 = -1` violate (SM2.i): the axiom sees the
direction of `λ⁻¹`. -/
theorem not_unitPrism₂_neg :
    ¬(twoUnitors (G := ZMod 2) (ZMod 4) (fun _ _ => 3) (fun _ _ => 0) fun _ _ => 1).UnitPrism₂
      (pentagonator (ZMod 4) fun _ _ _ _ => 1) := by
  rw [unitPrism₂_const_iff]
  decide

/-- Over `ℤ/4` the constant cells `π = 1`, `ρ⁻¹ = 3 = -1` violate (SM2.ii): the axiom sees the
direction of `ρ⁻¹`. -/
theorem not_unitPrism₃_neg :
    ¬(twoUnitors (G := ZMod 2) (ZMod 4) (fun _ _ => 1) (fun _ _ => 0) fun _ _ => 3).UnitPrism₃
      (pentagonator (ZMod 4) fun _ _ _ _ => 1) := by
  rw [unitPrism₃_const_iff]
  decide

/-- With `π = 0` and `μ⁻¹ = 0`, a left 2-unitor `λ⁻¹_{c,d} = d` that vanishes when `d` is the unit
still violates (SM2.i): the axiom is imposed for all objects `D`. -/
theorem not_unitPrism₂_of_left_snd :
    ¬(twoUnitors (G := ℕ) ℤ (fun _ d => d) (fun _ _ => 0) fun _ _ => 0).UnitPrism₂
      (pentagonator ℤ fun _ _ _ _ => 0) := by
  rw [unitPrism₂_iff]
  intro h
  have := h 0 0 1
  norm_num at this

/-- With `π = 0` and `ρ⁻¹ = 0`, a middle 2-unitor `μ⁻¹_{a,d} = a * d` violates (SM2.ii): the axiom
compares `μ⁻¹_{a+b,d}` with `μ⁻¹_{b,d}` for all `A` and `D`. -/
theorem not_unitPrism₃_of_middle_mul :
    ¬(twoUnitors (G := ℕ) ℤ (fun _ _ => 0) (fun a d => a * d) fun _ _ => 0).UnitPrism₃
      (pentagonator ℤ fun _ _ _ _ => 0) := by
  rw [unitPrism₃_iff]
  intro h
  have := h 1 0 1
  norm_num at this

/-! ### Every monoidal structure over the tensor of `DiscDeloop G A` -/

/-- The unit object of a monoidal structure over the tensor of `DiscDeloop G A` is `0`. -/
theorem unit_eq_zero (M : MonoidalBicategory (DiscDeloop G A))
    (hS : M.toTensorAssociator = tensorAssociator G A) : M.tensorUnit.unit = ⟨0⟩ := by
  obtain ⟨S, P, hP, U, ν, h₂, h₃⟩ := M
  subst hS
  have h := (U.lApp ⟨0⟩).eq
  exact DiscDeloop.ext ((add_zero U.unit.pt).symm.trans (congrArg DiscDeloop.pt h))

/-- The pentagonator of a monoidal structure over the tensor of `DiscDeloop G A` is a 4-cocycle:
the alternating sum of its five faces `π_{B,C,D,E}`, `π_{AB,C,D,E}`, `π_{A,BC,D,E}`,
`π_{A,B,CD,E}`, `π_{A,B,C,DE}` and of `π_{A,B,C,D}` vanishes. -/
theorem pentagonator_cocycle (M : MonoidalBicategory (DiscDeloop G A))
    (hS : M.toTensorAssociator = tensorAssociator G A) (a b c d e : DiscDeloop G A) :
    val A (M.pentagonator.app b c d e).hom + val A (M.pentagonator.app a (M.tensorObj b c) d e).hom +
        val A (M.pentagonator.app a b c (M.tensorObj d e)).hom =
      val A (M.pentagonator.app a b c d).hom + val A (M.pentagonator.app a b (M.tensorObj c d) e).hom +
        val A (M.pentagonator.app (M.tensorObj a b) c d e).hom := by
  obtain ⟨S, P, hP, U, ν, h₂, h₃⟩ := M
  subst hS
  have h := congrArg (val A) (hP a b c d e)
  simp [bicategoricalComp] at h
  exact ((eq_iff_eq_of_sub_eq_sub (by abel)).mp h).symm

/-- Axiom (SM2.i) in a monoidal structure over the tensor of `DiscDeloop G A`:
`π_{A,I,C,D} + μ⁻¹_{A,CD} = λ⁻¹_{C,D} + μ⁻¹_{A,C}`. -/
theorem pentagonator_unit_middle_left (M : MonoidalBicategory (DiscDeloop G A))
    (hS : M.toTensorAssociator = tensorAssociator G A) (a c d : DiscDeloop G A) :
    val A (M.pentagonator.app a M.tensorUnit.unit c d).hom +
        val A (M.twoUnitors.middleApp a (M.tensorObj c d)).hom =
      val A (M.twoUnitors.leftApp c d).hom + val A (M.twoUnitors.middleApp a c).hom := by
  obtain ⟨S, P, hP, U, ν, h₂, h₃⟩ := M
  subst hS
  have h := congrArg (val A) (h₂ a c d)
  simp [bicategoricalComp] at h
  exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp h

/-- Axiom (SM2.ii) in a monoidal structure over the tensor of `DiscDeloop G A`:
`π_{A,B,I,D} + μ⁻¹_{AB,D} = μ⁻¹_{B,D} + ρ⁻¹_{A,B}`. -/
theorem pentagonator_unit_middle_right (M : MonoidalBicategory (DiscDeloop G A))
    (hS : M.toTensorAssociator = tensorAssociator G A) (a b d : DiscDeloop G A) :
    val A (M.pentagonator.app a b M.tensorUnit.unit d).hom +
        val A (M.twoUnitors.middleApp (M.tensorObj a b) d).hom =
      val A (M.twoUnitors.middleApp b d).hom + val A (M.twoUnitors.rightApp a b).hom := by
  obtain ⟨S, P, hP, U, ν, h₂, h₃⟩ := M
  subst hS
  have h := congrArg (val A) (h₃ a b d)
  simp [bicategoricalComp] at h
  exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp h

/-- In a monoidal structure over the tensor of `DiscDeloop G A` the pentagonator with the unit
in the first place is fixed by `λ⁻¹`: `π_{I,C,D,E} + λ⁻¹_{C,DE} = λ⁻¹_{C,D} + λ⁻¹_{CD,E}`. This follows
from the associahedron axiom and (SM2.i). -/
theorem pentagonator_unit_left (M : MonoidalBicategory (DiscDeloop G A))
    (hS : M.toTensorAssociator = tensorAssociator G A) (c d e : DiscDeloop G A) :
    val A (M.pentagonator.app M.tensorUnit.unit c d e).hom +
        val A (M.twoUnitors.leftApp c (M.tensorObj d e)).hom =
      val A (M.twoUnitors.leftApp c d).hom + val A (M.twoUnitors.leftApp (M.tensorObj c d) e).hom := by
  have hu := unit_eq_zero M hS
  obtain ⟨S, P, hP, ⟨⟨u⟩, lU, rU⟩, ν, h₂, h₃⟩ := M
  subst hS
  obtain rfl : u = 0 := congrArg DiscDeloop.pt hu
  obtain ⟨c⟩ := c
  obtain ⟨d⟩ := d
  obtain ⟨e⟩ := e
  have e1 := pentagonator_cocycle ⟨_, P, hP, ⟨⟨0⟩, lU, rU⟩, ν, h₂, h₃⟩ rfl ⟨0⟩ ⟨0⟩ ⟨c⟩ ⟨d⟩ ⟨e⟩
  have e2 := pentagonator_unit_middle_left ⟨_, P, hP, ⟨⟨0⟩, lU, rU⟩, ν, h₂, h₃⟩ rfl ⟨0⟩ ⟨c⟩ ⟨d + e⟩
  have e3 := pentagonator_unit_middle_left ⟨_, P, hP, ⟨⟨0⟩, lU, rU⟩, ν, h₂, h₃⟩ rfl ⟨0⟩ ⟨c⟩ ⟨d⟩
  have e4 := pentagonator_unit_middle_left ⟨_, P, hP, ⟨⟨0⟩, lU, rU⟩, ν, h₂, h₃⟩ rfl ⟨0⟩ ⟨c + d⟩ ⟨e⟩
  set p : G → G → G → G → A := fun a b c d => val A (P.app ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩).hom with hp
  set l : G → G → A := fun a b => val A (ν.leftApp ⟨a⟩ ⟨b⟩).hom with hl
  set m : G → G → A := fun a b => val A (ν.middleApp ⟨a⟩ ⟨b⟩).hom with hm
  change p 0 c d e + p 0 (0 + c) d e + p 0 0 c (d + e) =
    p 0 0 c d + p 0 0 (c + d) e + p (0 + 0) c d e at e1
  change p 0 0 c (d + e) + m 0 (c + (d + e)) = l c (d + e) + m 0 c at e2
  change p 0 0 c d + m 0 (c + d) = l c d + m 0 c at e3
  change p 0 0 (c + d) e + m 0 (c + d + e) = l (c + d) e + m 0 (c + d) at e4
  change p 0 c d e + l c (d + e) = l c d + l (c + d) e
  rw [zero_add, zero_add] at e1
  rw [add_assoc] at e4
  linear_combination (norm := abel) e1 - e2 + e3 + e4

/-- In a monoidal structure over the tensor of `DiscDeloop G A` the pentagonator with the unit
in the last place is fixed by `ρ⁻¹`: `π_{A,B,C,I} + ρ⁻¹_{AB,C} = ρ⁻¹_{B,C} + ρ⁻¹_{A,BC}`. This follows
from the associahedron axiom and (SM2.ii). -/
theorem pentagonator_unit_right (M : MonoidalBicategory (DiscDeloop G A))
    (hS : M.toTensorAssociator = tensorAssociator G A) (a b c : DiscDeloop G A) :
    val A (M.pentagonator.app a b c M.tensorUnit.unit).hom +
        val A (M.twoUnitors.rightApp (M.tensorObj a b) c).hom =
      val A (M.twoUnitors.rightApp b c).hom + val A (M.twoUnitors.rightApp a (M.tensorObj b c)).hom := by
  have hu := unit_eq_zero M hS
  obtain ⟨S, P, hP, ⟨⟨u⟩, lU, rU⟩, ν, h₂, h₃⟩ := M
  subst hS
  obtain rfl : u = 0 := congrArg DiscDeloop.pt hu
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨c⟩ := c
  have e1 := pentagonator_cocycle ⟨_, P, hP, ⟨⟨0⟩, lU, rU⟩, ν, h₂, h₃⟩ rfl ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨0⟩ ⟨0⟩
  have e2 := pentagonator_unit_middle_right ⟨_, P, hP, ⟨⟨0⟩, lU, rU⟩, ν, h₂, h₃⟩ rfl ⟨b⟩ ⟨c⟩ ⟨0⟩
  have e3 := pentagonator_unit_middle_right ⟨_, P, hP, ⟨⟨0⟩, lU, rU⟩, ν, h₂, h₃⟩ rfl ⟨a⟩ ⟨b + c⟩ ⟨0⟩
  have e4 := pentagonator_unit_middle_right ⟨_, P, hP, ⟨⟨0⟩, lU, rU⟩, ν, h₂, h₃⟩ rfl ⟨a + b⟩ ⟨c⟩ ⟨0⟩
  set p : G → G → G → G → A := fun a b c d => val A (P.app ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩).hom with hp
  set r : G → G → A := fun a b => val A (ν.rightApp ⟨a⟩ ⟨b⟩).hom with hr
  set m : G → G → A := fun a b => val A (ν.middleApp ⟨a⟩ ⟨b⟩).hom with hm
  change p b c 0 0 + p a (b + c) 0 0 + p a b c (0 + 0) =
    p a b c 0 + p a b (c + 0) 0 + p (a + b) c 0 0 at e1
  change p b c 0 0 + m (b + c) 0 = m c 0 + r b c at e2
  change p a (b + c) 0 0 + m (a + (b + c)) 0 = m (b + c) 0 + r a (b + c) at e3
  change p (a + b) c 0 0 + m (a + b + c) 0 = m c 0 + r (a + b) c at e4
  change p a b c 0 + r (a + b) c = r b c + r a (b + c)
  rw [add_zero, add_zero] at e1
  rw [add_assoc] at e4
  linear_combination (norm := abel) -e1 + e2 + e3 - e4

/-! ### Which cells give a monoidal structure -/

/-- The monoidal structure on `DiscDeloop G A` with pentagonator `f` and 2-unitors `l`, `m`,
`r`, for a 4-cocycle `f` and functions that satisfy the two unit equations. -/
def monoidalOf (f : G → G → G → G → A) (l m r : G → G → A)
    (hf : ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
      f a b c d + f a b (c + d) e + f (a + b) c d e)
    (h₂ : ∀ a c d : G, f a 0 c d + m a (c + d) = l c d + m a c)
    (h₃ : ∀ a b d : G, f a b 0 d + m (a + b) d = m b d + r a b) :
    MonoidalBicategory (DiscDeloop G A) where
  toTensorAssociator := tensorAssociator G A
  pentagonator := pentagonator A f
  associahedron := (associahedron_iff f).mpr hf
  tensorUnit := tensorUnit G A
  twoUnitors := twoUnitors A l m r
  unitPrism₂ := (unitPrism₂_iff f l m r).mpr h₂
  unitPrism₃ := (unitPrism₃_iff f l m r).mpr h₃

/-- There is a monoidal structure over the tensor of `DiscDeloop G A` with pentagonator `f` and
2-unitors `l`, `m`, `r` exactly when `f` is a 4-cocycle and the two unit equations hold. -/
theorem exists_monoidalBicategory_iff (f : G → G → G → G → A) (l m r : G → G → A) :
    (∃ M : MonoidalBicategory (DiscDeloop G A), M.toTensorAssociator = tensorAssociator G A ∧
        (∀ a b c d, val A (M.pentagonator.app a b c d).hom = f a.pt b.pt c.pt d.pt) ∧
        (∀ a b, val A (M.twoUnitors.leftApp a b).hom = l a.pt b.pt) ∧
        (∀ a b, val A (M.twoUnitors.middleApp a b).hom = m a.pt b.pt) ∧
        ∀ a b, val A (M.twoUnitors.rightApp a b).hom = r a.pt b.pt) ↔
      (∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
        f a b c d + f a b (c + d) e + f (a + b) c d e) ∧
      (∀ a c d : G, f a 0 c d + m a (c + d) = l c d + m a c) ∧
      ∀ a b d : G, f a b 0 d + m (a + b) d = m b d + r a b := by
  constructor
  · rintro ⟨M, hS, hπ, hl, hm, hr⟩
    have hu : M.tensorUnit.unit.pt = 0 := congrArg DiscDeloop.pt (unit_eq_zero M hS)
    have ht : ∀ x y : DiscDeloop G A, (M.tensorObj x y).pt = x.pt + y.pt := by
      intro x y
      rw [show M.tensorObj x y = (tensorAssociator G A).tensorObj x y from
        congrArg (fun S : TensorAssociator (DiscDeloop G A) => S.tensorObj x y) hS]
      rfl
    refine ⟨fun a b c d e => ?_, fun a c d => ?_, fun a b d => ?_⟩
    · have h := pentagonator_cocycle M hS ⟨a⟩ ⟨b⟩ ⟨c⟩ ⟨d⟩ ⟨e⟩
      simpa only [hπ, ht] using h
    · have h := pentagonator_unit_middle_left M hS ⟨a⟩ ⟨c⟩ ⟨d⟩
      simpa only [hπ, hl, hm, ht, hu] using h
    · have h := pentagonator_unit_middle_right M hS ⟨a⟩ ⟨b⟩ ⟨d⟩
      simpa only [hπ, hr, hm, ht, hu] using h
  · rintro ⟨hf, h₂, h₃⟩
    exact ⟨monoidalOf f l m r hf h₂ h₃, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl⟩

/-- The monoidal structure on `DiscDeloop (ZMod 2) (ZMod 2)` with pentagonator
`π_{a,b,c,d} = abcd`, the cup product of four copies of the identity of `ℤ/2`, and identity
2-unitors. -/
def monoidalCup : MonoidalBicategory (DiscDeloop (ZMod 2) (ZMod 2)) :=
  monoidalOf (fun a b c d => a * b * c * d) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (by decide) (by decide) (by decide)

/-- The pentagonator of `monoidalCup` is `1` at `(1,1,1,1)` and `0` at `(1,1,1,0)`: it is not
an identity and it depends on the objects. -/
theorem monoidalCup_pentagonator :
    val (ZMod 2) (monoidalCup.pentagonator.app ⟨1⟩ ⟨1⟩ ⟨1⟩ ⟨1⟩).hom = 1 ∧
      val (ZMod 2) (monoidalCup.pentagonator.app ⟨1⟩ ⟨1⟩ ⟨1⟩ ⟨0⟩).hom = 0 := by
  decide

/-- The monoidal structure on `DiscDeloop ℕ ℤ` with `π_{a,b,c,d} = 5 - a d`, `λ⁻¹ = ρ⁻¹ = 5` and
`μ⁻¹_{a,c} = a c`: the cells `π` and `μ⁻¹` depend on the objects. -/
def monoidalShear : MonoidalBicategory (DiscDeloop ℕ ℤ) :=
  monoidalOf (fun a _ _ d => 5 - a * d) (fun _ _ => 5) (fun a c => a * c) (fun _ _ => 5)
    (fun a b c d e => by push_cast; ring) (fun a c d => by push_cast; ring)
    fun a b d => by push_cast; ring

/-- The cells of `monoidalShear` at the objects `2` and `3`: `π_{2,0,0,3} = -1`, `λ⁻¹_{2,3} = 5`,
`μ⁻¹_{2,3} = 6`, `ρ⁻¹_{2,3} = 5`. -/
theorem monoidalShear_values :
    val ℤ (monoidalShear.pentagonator.app ⟨2⟩ ⟨0⟩ ⟨0⟩ ⟨3⟩).hom = -1 ∧
      val ℤ (monoidalShear.twoUnitors.leftApp ⟨2⟩ ⟨3⟩).hom = 5 ∧
      val ℤ (monoidalShear.twoUnitors.middleApp ⟨2⟩ ⟨3⟩).hom = 6 ∧
      val ℤ (monoidalShear.twoUnitors.rightApp ⟨2⟩ ⟨3⟩).hom = 5 := by
  decide

/-- The cells of `monoidalShear` satisfy (SM2.i). -/
theorem unitPrism₂_shear :
    (twoUnitors (G := ℕ) ℤ (fun _ _ => 5) (fun a c => a * c) fun _ _ => 5).UnitPrism₂
      (pentagonator ℤ fun a _ _ d => 5 - a * d) :=
  monoidalShear.unitPrism₂

/-- The cells of `monoidalShear` satisfy (SM2.ii). -/
theorem unitPrism₃_shear :
    (twoUnitors (G := ℕ) ℤ (fun _ _ => 5) (fun a c => a * c) fun _ _ => 5).UnitPrism₃
      (pentagonator ℤ fun a _ _ d => 5 - a * d) :=
  monoidalShear.unitPrism₃

/-- No monoidal structure over the tensor of `DiscDeloop ℕ ℤ` has the pentagonator
`π_{a,b,c,d} = a b c d²`, whatever its unit and 2-unitors: this function is not a 4-cocycle. -/
theorem not_exists_monoidalBicategory_of_sq :
    ¬∃ M : MonoidalBicategory (DiscDeloop ℕ ℤ), M.toTensorAssociator = tensorAssociator ℕ ℤ ∧
      ∀ a b c d, val ℤ (M.pentagonator.app a b c d).hom = a.pt * b.pt * c.pt * d.pt * d.pt := by
  rintro ⟨M, hS, hπ⟩
  have ht : ∀ x y : DiscDeloop ℕ ℤ, (M.tensorObj x y).pt = x.pt + y.pt := by
    intro x y
    rw [show M.tensorObj x y = (tensorAssociator ℕ ℤ).tensorObj x y from
      congrArg (fun S : TensorAssociator (DiscDeloop ℕ ℤ) => S.tensorObj x y) hS]
    rfl
  have h := pentagonator_cocycle M hS ⟨1⟩ ⟨1⟩ ⟨1⟩ ⟨1⟩ ⟨1⟩
  simp only [hπ, ht] at h
  norm_num at h

/-- No monoidal structure over the tensor of `DiscDeloop ℕ (ZMod 4)` has `π = 1` and `λ⁻¹ = 3`
throughout, whatever its other cells: (SM2.i) forces `λ⁻¹_{I,I} = π_{I,I,I,I}`. -/
theorem not_exists_monoidalBicategory_of_left_neg :
    ¬∃ M : MonoidalBicategory (DiscDeloop ℕ (ZMod 4)),
      M.toTensorAssociator = tensorAssociator ℕ (ZMod 4) ∧
      (∀ a b c d, val (ZMod 4) (M.pentagonator.app a b c d).hom = 1) ∧
      ∀ a b, val (ZMod 4) (M.twoUnitors.leftApp a b).hom = 3 := by
  rintro ⟨M, hS, hπ, hl⟩
  have hu := unit_eq_zero M hS
  have h := pentagonator_unit_middle_left M hS M.tensorUnit.unit M.tensorUnit.unit
    M.tensorUnit.unit
  have ht : M.tensorObj M.tensorUnit.unit M.tensorUnit.unit = M.tensorUnit.unit := by
    rw [show M.tensorObj M.tensorUnit.unit M.tensorUnit.unit =
      (tensorAssociator ℕ (ZMod 4)).tensorObj M.tensorUnit.unit M.tensorUnit.unit from
      congrArg (fun S : TensorAssociator (DiscDeloop ℕ (ZMod 4)) =>
        S.tensorObj M.tensorUnit.unit M.tensorUnit.unit) hS, hu]
    rfl
  have hm : val (ZMod 4) (M.twoUnitors.middleApp M.tensorUnit.unit
      (M.tensorObj M.tensorUnit.unit M.tensorUnit.unit)).hom =
      val (ZMod 4) (M.twoUnitors.middleApp M.tensorUnit.unit M.tensorUnit.unit).hom :=
    congrArg (fun x => val (ZMod 4) (M.twoUnitors.middleApp M.tensorUnit.unit x).hom) ht
  rw [hm, hπ, hl] at h
  exact absurd (add_right_cancel h) (by decide)

/-! ### The 2-category of categories with the cartesian product -/

section CartesianProduct

universe u

/-- Axiom (SM2.i) holds for the cartesian product of categories: both sides are pasted from
natural transformations with identity components. -/
theorem unitPrism₂_cat : Cat.Cartesian.twoUnitors.{u}.UnitPrism₂ Cat.Cartesian.pentagonator :=
  fun _ _ _ => Cat.Hom₂.eq_of_isEqToHom _ _

/-- Axiom (SM2.ii) holds for the cartesian product of categories. -/
theorem unitPrism₃_cat : Cat.Cartesian.twoUnitors.{u}.UnitPrism₃ Cat.Cartesian.pentagonator :=
  fun _ _ _ => Cat.Hom₂.eq_of_isEqToHom _ _

/-- The 2-category of categories, functors and natural transformations is a monoidal bicategory
under the cartesian product, with the discrete category with one object as unit. -/
def monoidalCat : MonoidalBicategory Cat.{u, u} where
  toTensorAssociator := Cat.Cartesian.tensorAssociator
  pentagonator := Cat.Cartesian.pentagonator
  associahedron := Cat.Cartesian.associahedron
  tensorUnit := Cat.Cartesian.tensorUnit
  twoUnitors := Cat.Cartesian.twoUnitors
  unitPrism₂ := unitPrism₂_cat
  unitPrism₃ := unitPrism₃_cat

variable {C C' D D' E : Cat.{u, u}}

/-- The tensor of `monoidalCat` is the product of categories. -/
theorem monoidalCat_tensorObj (C D : Cat.{u, u}) : monoidalCat.tensorObj C D = Cat.of (C × D) :=
  rfl

/-- On 1-cells the tensor of `monoidalCat` is the product of functors. -/
theorem monoidalCat_tensorHom (F : C ⟶ C') (H : D ⟶ D') :
    (monoidalCat.tensorHom F H).toFunctor = F.toFunctor.prod H.toFunctor :=
  rfl

/-- On 2-cells the tensor of `monoidalCat` is the product of natural transformations. -/
theorem monoidalCat_tensor_map₂ {F F' : C ⟶ C'} {H H' : D ⟶ D'} (η : F ⟶ F') (θ : H ⟶ H')
    (x : C) (y : D) :
    (monoidalCat.tensor.map₂ (η ×ₘ θ : F ×ₘ H ⟶ F' ×ₘ H')).toNatTrans.app (x, y) =
      (η.toNatTrans.app x, θ.toNatTrans.app y) :=
  rfl

/-- The associator of `monoidalCat` moves the brackets of a triple of objects. -/
theorem monoidalCat_assocApp_obj (C D E : Cat.{u, u}) (x : C) (y : D) (z : E) :
    (monoidalCat.assocApp C D E).toFunctor.obj ((x, y), z) = (x, (y, z)) :=
  rfl

/-- The associator of `monoidalCat` moves the brackets of a triple of morphisms. -/
theorem monoidalCat_assocApp_map (C D E : Cat.{u, u}) {x x' : C} {y y' : D} {z z' : E}
    (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') :
    (monoidalCat.assocApp C D E).toFunctor.map ((f ×ₘ g) ×ₘ h : ((x, y), z) ⟶ ((x', y'), z')) =
      f ×ₘ (g ×ₘ h) :=
  rfl

/-- The unit of `monoidalCat` is the discrete category with one object. -/
theorem monoidalCat_unit : monoidalCat.{u}.tensorUnit.unit = Cat.of (Discrete PUnit.{u + 1}) :=
  rfl

/-- The left unitor of `monoidalCat` is the projection `I × C ⥤ C`. -/
theorem monoidalCat_lApp_obj (C : Cat.{u, u}) (i : Discrete PUnit.{u + 1}) (x : C) :
    (monoidalCat.tensorUnit.lApp C).toFunctor.obj (i, x) = x :=
  rfl

/-- The right unitor of `monoidalCat` is the projection `C × I ⥤ C`. -/
theorem monoidalCat_rApp_obj (C : Cat.{u, u}) (x : C) (i : Discrete PUnit.{u + 1}) :
    (monoidalCat.tensorUnit.rApp C).toFunctor.obj (x, i) = x :=
  rfl

/-- The components of the pentagonator of `monoidalCat` are identity morphisms. -/
theorem monoidalCat_pentagonator_app (A B C D : Cat.{u, u}) (a : A) (b : B) (c : C) (d : D) :
    (monoidalCat.pentagonator.app A B C D).hom.toNatTrans.app (((a, b), c), d) =
      𝟙 (a, (b, (c, d))) :=
  rfl

/-- The tensor of the natural transformation `i ≤ 1` of the category `0 ≤ 1` with an identity
transformation has the component `(0 ≤ 1, 𝟙 y)` at `(0, y)`. -/
theorem monoidalCat_tensor_map₂_toConstOne (D : Cat.{0, 0}) (y : D) :
    (monoidalCat.tensor.map₂ (Cat.toConstOne ×ₘ 𝟙 (𝟙 D) :
        (𝟙 Cat.two ×ₘ 𝟙 D : ((Cat.two, D) : Cat.{0, 0} × Cat.{0, 0}) ⟶ (Cat.two, D)) ⟶
          Cat.constOne ×ₘ 𝟙 D)).toNatTrans.app ((0 : Fin 2), y) =
      (homOfLE (Fin.zero_le 1), 𝟙 y) :=
  rfl

/-- The tensor of `monoidalCat` takes the natural transformation `i ≤ 1` and an identity to a
2-cell with no inverse, since an inverse would have a component `1 ≤ 0`: unlike in
`DiscDeloop G A`, the 2-cells of this monoidal bicategory are not all invertible. -/
theorem monoidalCat_tensor_map₂_not_isIso :
    ¬ IsIso (monoidalCat.tensor.map₂ (Cat.toConstOne ×ₘ 𝟙 (𝟙 Cat.two) :
      (𝟙 Cat.two ×ₘ 𝟙 Cat.two : ((Cat.two, Cat.two) : Cat.{0, 0} × Cat.{0, 0}) ⟶
        (Cat.two, Cat.two)) ⟶ Cat.constOne ×ₘ 𝟙 Cat.two)) :=
  fun _ => absurd (@leOfHom (Fin 2) _ 1 0
    ((inv (monoidalCat.tensor.map₂ (Cat.toConstOne ×ₘ 𝟙 (𝟙 Cat.two) :
      (𝟙 Cat.two ×ₘ 𝟙 Cat.two : ((Cat.two, Cat.two) : Cat.{0, 0} × Cat.{0, 0}) ⟶
        (Cat.two, Cat.two)) ⟶ Cat.constOne ×ₘ 𝟙 Cat.two))).toNatTrans.app
      ((0 : Fin 2), (0 : Fin 2))).1) (by decide)

end CartesianProduct

/-! ### The bicategory of algebras -/

/-- The 2-unitors of the algebras, bimodules and maps of bimodules over `k`, with the tensor
product over `k`, satisfy both unit axioms. -/
theorem alg_unitPrism (k : Type*) [CommRing k] :
    (Morita.Alg2.twoUnitors k).UnitPrism₂ (Morita.Alg2.pentagonator k) ∧
      (Morita.Alg2.twoUnitors k).UnitPrism₃ (Morita.Alg2.pentagonator k) :=
  ⟨Morita.Alg2.unitPrism₂ k, Morita.Alg2.unitPrism₃ k⟩

end CategoryTheory.Bicategory.MonoidalBicategorySanity

/-! ### The delooping of the permutations of `Bool`, and the one-point bicategory -/

namespace CategoryTheory.Bicategory.DefsSanity

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

def T₀ : Deloop × Deloop ⥤ᵖ Deloop where
  obj _ := pt
  map _ := SingleObj.star _
  map₂ η := (show Equiv.Perm Bool from η.1) * (show Equiv.Perm Bool from η.2)
  map₂_id _ := rfl
  map₂_comp η θ := congrArg
    (fun x => (show Equiv.Perm Bool from θ.1) * x * (show Equiv.Perm Bool from η.2))
    (permBool_mul_comm η.1 θ.2)
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

def trivTrans {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ Deloop)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Pseudofunctor.StrongTrans F G where
  app _ := SingleObj.star _
  naturality _ := Iso.refl _
  naturality_naturality η := h₂ η
  naturality_id a := (hI a).symm
  naturality_comp f g := (hC f g).symm

def trivEquiv {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ Deloop)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Bicategory.Equivalence F G :=
  Equivalence.mkOfAdjointifyCounit (f := trivTrans F G h₂ hI hC)
    (g := trivTrans G F (fun η => (h₂ η).symm) (fun a => (hI a).symm) fun f g => (hC f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)

def S₀ : TensorAssociator Deloop :=
  ⟨T₀, trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

def U₀ : TensorUnit S₀ :=
  ⟨pt, trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl),
    trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

def pent₀ (p : Equiv.Perm Bool) : Pentagonator S₀ := ⟨fun _ _ _ _ => isoOf p, fun _ _ _ _ => rfl⟩

def ν₀ (l m r : Equiv.Perm Bool) : TwoUnitors U₀ :=
  ⟨fun _ _ => isoOf l, fun _ _ => rfl, fun _ _ => isoOf m, fun _ _ => rfl, fun _ _ => isoOf r,
    fun _ _ => rfl⟩

theorem deloop_pentagonator_eq_leftApp (M : MonoidalBicategory Deloop)
    (hS : M.toTensorAssociator = S₀) :
    v (M.pentagonator.app pt pt pt pt).hom = v (M.twoUnitors.leftApp pt pt).hom := by
  revert hS
  obtain ⟨S, P, -, U, ν, h₂, -⟩ := M
  intro hS
  subst hS
  have h : v (ν.middleApp pt pt).hom * v (P.app pt pt pt pt).hom *
      v (ν.leftApp pt pt).inv = v (ν.middleApp pt pt).hom := h₂ pt pt pt
  have hl : v (ν.leftApp pt pt).inv = (v (ν.leftApp pt pt).hom)⁻¹ :=
    eq_inv_of_mul_eq_one_left (ν.leftApp pt pt).hom_inv_id
  rw [hl, mul_assoc] at h
  exact mul_inv_eq_one.mp (mul_left_cancel (h.trans (mul_one _).symm))

theorem deloop_pentagonator_eq_rightApp (M : MonoidalBicategory Deloop)
    (hS : M.toTensorAssociator = S₀) :
    v (M.pentagonator.app pt pt pt pt).hom = v (M.twoUnitors.rightApp pt pt).hom := by
  revert hS
  obtain ⟨S, P, -, U, ν, -, h₃⟩ := M
  intro hS
  subst hS
  have h : (v (P.app pt pt pt pt).hom : Equiv.Perm Bool) * v (ν.middleApp pt pt).inv =
      v (ν.middleApp pt pt).inv * v (ν.rightApp pt pt).hom := h₃ pt pt pt
  exact mul_right_cancel (h.trans (permBool_mul_comm _ _))

def deloopMonoidalBicategory : MonoidalBicategory Deloop where
  toTensorAssociator := S₀
  pentagonator := pent₀ (Equiv.swap false true)
  associahedron _ _ _ _ _ := Equiv.ext fun b => by cases b <;> rfl
  tensorUnit := U₀
  twoUnitors := ν₀ (Equiv.swap false true) 1 (Equiv.swap false true)
  unitPrism₂ _ _ _ := Equiv.ext fun b => by cases b <;> rfl
  unitPrism₃ _ _ _ := Equiv.ext fun b => by cases b <;> rfl

theorem exists_monoidalBicategory_deloop :
    ∃ M : MonoidalBicategory Deloop, M.toTensorAssociator = S₀ ∧
      v (M.pentagonator.app pt pt pt pt).hom = Equiv.swap false true :=
  ⟨deloopMonoidalBicategory, rfl, rfl⟩

section Triv

abbrev Triv := LocallyDiscrete (Discrete PUnit.{1})

instance (x y : Triv) : Subsingleton (x ⟶ y) :=
  show Subsingleton (Discrete (x.as ⟶ y.as)) from inferInstance

def triv1 (x y : Triv) : x ⟶ y := ⟨eqToHom (Subsingleton.elim _ _)⟩

def triv2 {x y : Triv} (f g : x ⟶ y) : f ≅ g := eqToIso (Subsingleton.elim f g)

def toTriv (X : Type*) [Bicategory X] : X ⥤ᵖ Triv where
  obj _ := ⟨⟨PUnit.unit⟩⟩
  map _ := triv1 _ _
  map₂ _ := (triv2 _ _).hom
  mapId _ := triv2 _ _
  mapComp _ _ := triv2 _ _
  map₂_id := by intros; exact Subsingleton.elim _ _
  map₂_comp := by intros; exact Subsingleton.elim _ _
  map₂_whisker_left := by intros; exact Subsingleton.elim _ _
  map₂_whisker_right := by intros; exact Subsingleton.elim _ _
  map₂_associator := by intros; exact Subsingleton.elim _ _
  map₂_left_unitor := by intros; exact Subsingleton.elim _ _
  map₂_right_unitor := by intros; exact Subsingleton.elim _ _

def transTriv {X : Type*} [Bicategory X] (F G : X ⥤ᵖ Triv) : F ⟶ G where
  app _ := triv1 _ _
  naturality _ := triv2 _ _
  naturality_naturality := by intros; exact Subsingleton.elim _ _
  naturality_id := by intros; exact Subsingleton.elim _ _
  naturality_comp := by intros; exact Subsingleton.elim _ _

def equivTriv {X : Type*} [Bicategory X] (F G : X ⥤ᵖ Triv) : F ≌ G where
  hom := transTriv F G
  inv := transTriv G F
  unit := Pseudofunctor.StrongTrans.isoMk (fun _ => triv2 _ _)
    (by intros; exact Subsingleton.elim _ _)
  counit := Pseudofunctor.StrongTrans.isoMk (fun _ => triv2 _ _)
    (by intros; exact Subsingleton.elim _ _)
  left_triangle := by ext; exact Subsingleton.elim _ _

theorem nonempty_monoidalBicategory_triv : Nonempty (MonoidalBicategory Triv) :=
  ⟨{  toTensorAssociator := ⟨toTriv _, equivTriv _ _⟩
      pentagonator := ⟨fun _ _ _ _ => triv2 _ _, by intros; exact Subsingleton.elim _ _⟩
      associahedron := by intros _ _ _ _ _; exact Subsingleton.elim _ _
      tensorUnit := ⟨⟨⟨PUnit.unit⟩⟩, equivTriv _ _, equivTriv _ _⟩
      twoUnitors := ⟨fun _ _ => triv2 _ _, by intros; exact Subsingleton.elim _ _,
        fun _ _ => triv2 _ _, by intros; exact Subsingleton.elim _ _,
        fun _ _ => triv2 _ _, by intros; exact Subsingleton.elim _ _⟩
      unitPrism₂ := by intros _ _ _; exact Subsingleton.elim _ _
      unitPrism₃ := by intros _ _ _; exact Subsingleton.elim _ _ }⟩

end Triv

theorem deloopMonoidalBicategory_pentagonator_ne_one :
    v (deloopMonoidalBicategory.pentagonator.app pt pt pt pt).hom ≠ 1 := by
  show Equiv.swap false true ≠ (1 : Equiv.Perm Bool)
  decide

end CategoryTheory.Bicategory.DefsSanity
