/-
Tests for quandle cocycles.
-/
import Canon.Algebra.Quandle.Cocycle
import Canon.Skein.Quandle.Knot
import Canon.Skein.Quandle.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel

/-!
# Tests for quandle cocycles

* The multiplicative conditions agree with the additive cochain groups and coboundaries.
* A function is a `2`-cocycle exactly when the extension of the quandle by it is a quandle.
* The coboundary of a normalised function of two variables is a `3`-cocycle.
* Cocycles of the trivial quandle, of the quandle of four elements and of the dihedral quandle of
  three elements, with functions that are no cocycles.
-/

namespace Quandle

namespace CocycleSanity

open Quandles

variable {X : Type*} [Quandle X] {G : Type*} [CommGroup G]

/-! ### Relations with the additive cochains and with extensions -/

/-- The `2`-cocycles are the elements of the additive cocycle group. -/
theorem isTwoCocycle_iff_mem_cocycles₂ (φ : X → X → G) :
    IsTwoCocycle φ ↔ (fun x y => Additive.ofMul (φ x y)) ∈ cocycles₂ X (Additive G) := by
  refine and_congr Iff.rfl ?_
  constructor
  · intro h
    refine AddMonoidHom.mem_ker.mpr (funext fun x => funext fun y => funext fun z => ?_)
    show Additive.ofMul (φ x z) - Additive.ofMul (φ x y) - Additive.ofMul (φ (y ◃ x) z) +
      Additive.ofMul (φ (z ◃ x) (z ◃ y)) = 0
    have := congrArg Additive.ofMul (h x y z)
    rw [ofMul_mul, ofMul_mul] at this
    rw [sub_sub, sub_add_eq_add_sub, this, sub_self]
  · intro h x y z
    have := congrFun (congrFun (congrFun (AddMonoidHom.mem_ker.mp h) x) y) z
    change Additive.ofMul (φ x z) - Additive.ofMul (φ x y) - Additive.ofMul (φ (y ◃ x) z) +
      Additive.ofMul (φ (z ◃ x) (z ◃ y)) = 0 at this
    rw [sub_sub, sub_add_eq_add_sub, sub_eq_zero] at this
    exact Additive.ofMul.injective this

/-- Cohomologous functions are those that differ by the coboundary of a function of one
variable. -/
theorem areCohomologous_iff_sub_mem_range (φ φ' : X → X → G) :
    AreCohomologous φ φ' ↔ (fun x y => Additive.ofMul (φ x y) - Additive.ofMul (φ' x y)) ∈
      (coboundary₁ (X := X) (A := Additive G)).range := by
  constructor
  · rintro ⟨ψ, h⟩
    refine ⟨fun x => Additive.ofMul (ψ x), funext fun x => funext fun y => ?_⟩
    show Additive.ofMul (ψ x) - Additive.ofMul (ψ (y ◃ x)) =
      Additive.ofMul (φ x y) - Additive.ofMul (φ' x y)
    rw [h x y, ofMul_mul, ofMul_mul, ofMul_inv]
    abel
  · rintro ⟨f, hf⟩
    refine ⟨fun x => Additive.toMul (f x), fun x y => ?_⟩
    have := congrFun (congrFun hf x) y
    change f x - f (y ◃ x) = Additive.ofMul (φ x y) - Additive.ofMul (φ' x y) at this
    apply Additive.ofMul.injective
    rw [ofMul_mul, ofMul_mul, ofMul_inv, ofMul_toMul, ofMul_toMul, ← sub_eq_add_neg]
    have e : Additive.ofMul (φ' x y) = Additive.ofMul (φ x y) - (f x - f (y ◃ x)) := by
      rw [this]; abel
    rw [e]; abel

/-- The normalised functions of three variables are the additive quandle `3`-cochains. -/
theorem mem_cochains₃_of_isThreeCocycle (θ : X → X → X → G) (h : IsThreeCocycle θ) :
    (fun x y z => Additive.ofMul (θ x y z)) ∈ cochains₃ X (Additive G) :=
  fun a b => ⟨congrArg Additive.ofMul (h.1 a b).1, congrArg Additive.ofMul (h.1 a b).2⟩

/-- The operation `(g, x) * (h, y) = (g φ(x, y), x * y)` on `G × X`. -/
def extendOp (φ : X → X → G) (p q : G × X) : G × X := (p.1 * φ p.2 q.2, q.2 ◃ p.2)

/-- A function is a `2`-cocycle exactly when the extension by it is idempotent and right
self-distributive. -/
theorem isTwoCocycle_iff_extension (φ : X → X → G) :
    IsTwoCocycle φ ↔ (∀ p, extendOp φ p p = p) ∧
      ∀ p q r, extendOp φ (extendOp φ p q) r = extendOp φ (extendOp φ p r) (extendOp φ q r) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p => ?_, fun p q r => Prod.ext ?_ Shelf.self_distrib⟩
    · simp only [extendOp, h1, mul_one, Quandle.fix]
    · show p.1 * φ p.2 q.2 * φ (q.2 ◃ p.2) r.2 = p.1 * φ p.2 r.2 * φ (r.2 ◃ p.2) (r.2 ◃ q.2)
      rw [mul_assoc, mul_assoc, h2]
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => ?_, fun x y z => ?_⟩
    · simpa [extendOp] using congrArg Prod.fst (h1 (1, x))
    · simpa [extendOp] using (congrArg Prod.fst (h2 (1, x) (1, y) (1, z))).symm

/-! ### Coboundaries -/

/-- The constant function `1` is a cocycle of both degrees. -/
theorem one_isCocycle : IsTwoCocycle (fun _ _ : X => (1 : G)) ∧
    IsThreeCocycle (fun _ _ _ : X => (1 : G)) :=
  ⟨⟨fun _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl⟩

/-- A function that is cohomologous to a `2`-cocycle is one. -/
theorem isTwoCocycle_of_areCohomologous {φ φ' : X → X → G} (h : IsTwoCocycle φ)
    (e : AreCohomologous φ φ') : IsTwoCocycle φ' := by
  obtain ⟨ψ, hψ⟩ := e
  refine ⟨fun x => by rw [hψ, h.1, Quandle.fix]; simp, fun x y z => ?_⟩
  apply Additive.ofMul.injective
  simp only [hψ, ofMul_mul, ofMul_inv, Shelf.self_distrib (x := z) (y := y) (z := x)]
  have := congrArg Additive.ofMul (h.2 x y z)
  simp only [ofMul_mul] at this
  rw [← sub_eq_zero] at this ⊢
  rw [← this]
  abel

/-- Being cohomologous is reflexive. -/
theorem areCohomologous_refl (φ : X → X → G) : AreCohomologous φ φ :=
  ⟨fun _ => 1, fun _ _ => by simp⟩

/-- Being cohomologous is symmetric. -/
theorem areCohomologous_symm {φ φ' : X → X → G} (h : AreCohomologous φ φ') :
    AreCohomologous φ' φ := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨fun x => (ψ x)⁻¹, fun x y => ?_⟩
  simp [hψ, mul_assoc, mul_left_comm]

/-- A map cohomologous to the function `1` can be written `ψ(x * y) / ψ(x)`. -/
theorem coboundary_areCohomologous (ψ : X → G) :
    AreCohomologous (fun _ _ => 1) (fun x y => ψ (y ◃ x) * (ψ x)⁻¹) :=
  ⟨ψ, fun _ _ => by rw [one_mul]⟩

/-- The coboundary of a normalised function of two variables is a `3`-cocycle. -/
theorem coboundary_isThreeCocycle (f : X → X → G) (hf : ∀ x, f x x = 1) :
    IsThreeCocycle (fun x y z => f x z / f x y / f (y ◃ x) z * f (z ◃ x) (z ◃ y)) := by
  refine ⟨fun a b => ⟨by simp [hf, Quandle.fix], by simp [Quandle.fix]⟩, fun p q r s => ?_⟩
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ← Shelf.self_distrib]
  abel

/-! ### Examples on small quandles -/

/-- On a trivial quandle every function that is `1` on the diagonal is a `2`-cocycle. -/
theorem trivial_isTwoCocycle {S : Type*} (φ : Quandle.Trivial S → Quandle.Trivial S → G)
    (hφ : ∀ x, φ x x = 1) : IsTwoCocycle φ :=
  ⟨hφ, fun _ _ _ => mul_comm _ _⟩

/-- On a trivial quandle only equal functions are cohomologous. -/
theorem trivial_areCohomologous_iff {S : Type*} (φ φ' : Quandle.Trivial S → Quandle.Trivial S → G) :
    AreCohomologous φ φ' ↔ φ = φ' := by
  refine ⟨fun ⟨ψ, h⟩ => funext fun x => funext fun y => ?_, fun h => h ▸ areCohomologous_refl φ⟩
  rw [h x y, show y ◃ x = x from rfl, mul_inv_cancel_right]

/-- On a trivial quandle with two elements the characteristic function of `(0, 1)` is not
cohomologous to `1`. -/
theorem trivial_not_areCohomologous :
    ¬ AreCohomologous (X := Quandle.Trivial (Fin 2)) (G := Multiplicative (ZMod 3))
      (fun _ _ => 1) (fun (x y : Fin 2) => Multiplicative.ofAdd (if x = 0 ∧ y = 1 then 1 else 0)) := by
  intro h
  have := congrFun (congrFun ((trivial_areCohomologous_iff _ _).1 h) (0 : Fin 2)) (1 : Fin 2)
  revert this
  decide

/-- A function that is not `1` on the diagonal is no `2`-cocycle, although it satisfies the other
condition. -/
theorem not_isTwoCocycle_const (g : G) (hg : g ≠ 1) (x : X) : ¬ IsTwoCocycle (fun _ _ : X => g) :=
  fun h => hg (h.1 x)

/-- The values of the cocycle of Carter, Jelsovsky, Kamada, Langford and Saito on the quandle of
four elements `ℤ/2[T]/(T² + T + 1)`, the element `a + b T` being the pair `(a, b)`. -/
def fourValue (x y : ZMod 2 × ZMod 2) : ZMod 2 :=
  if (x, y) ∈ [((0, 0), (1, 0)), ((1, 0), (0, 0)), ((1, 1), (0, 0)), ((0, 0), (1, 1)),
    ((1, 0), (1, 1)), ((1, 1), (1, 0))] then 1 else 0

/-- The operation `x * y = T x + (1 + T) y` of the quandle of four elements. -/
def fourOp (x y : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (x.2 + (y.1 + y.2), x.1 + x.2 + y.1)

/-- The quandle of four elements: its inverse operation is the operation applied twice, as
`T³ = 1`. -/
@[implicit_reducible]
def fourQuandle : Quandle (ZMod 2 × ZMod 2) where
  act y x := fourOp x y
  self_distrib {x y z} := by revert x y z; decide
  invAct y x := fourOp (fourOp x y) y
  left_inv := by intro y x; revert y x; decide
  right_inv := by intro y x; revert y x; decide
  fix {x} := by revert x; decide

/-- The function of the source is a `2`-cocycle of the quandle of four elements. -/
theorem four_isTwoCocycle :
    letI := fourQuandle
    IsTwoCocycle (fun x y => Multiplicative.ofAdd (fourValue x y)) := by
  let := fourQuandle
  constructor
  · decide
  · show ∀ x y z : ZMod 2 × ZMod 2, Multiplicative.ofAdd (fourValue x z) *
      Multiplicative.ofAdd (fourValue (fourOp x z) (fourOp y z)) =
      Multiplicative.ofAdd (fourValue x y) * Multiplicative.ofAdd (fourValue (fourOp x y) z)
    decide

/-- Kamada's function on triples of elements of `ℤ/3`. -/
def kamadaValue (x y z : ZMod 3) : ZMod 3 :=
  if (x, y, z) ∈ [(0, 1, 2), (0, 2, 1), (1, 0, 1), (2, 0, 1), (2, 0, 2), (1, 0, 2)] then 1 else 0

/-- Kamada's function is a `3`-cocycle of the dihedral quandle of three elements. -/
theorem kamada_isThreeCocycle :
    IsThreeCocycle (X := Quandle.Dihedral 3)
      (fun x y z => Multiplicative.ofAdd (kamadaValue x y z)) := by
  constructor
  · show ∀ a b : ZMod 3, Multiplicative.ofAdd (kamadaValue a a b) = 1 ∧
      Multiplicative.ofAdd (kamadaValue a b b) = 1
    decide
  · show ∀ p q r s : ZMod 3, Multiplicative.ofAdd (kamadaValue p q r) *
      Multiplicative.ofAdd (kamadaValue (2 * r - p) (2 * r - q) s) *
        Multiplicative.ofAdd (kamadaValue p r s) =
      Multiplicative.ofAdd (kamadaValue (2 * q - p) r s) *
        Multiplicative.ofAdd (kamadaValue p q s) *
          Multiplicative.ofAdd (kamadaValue (2 * s - p) (2 * s - q) (2 * s - r))
    decide +kernel

/-- The characteristic function of a single triple is no `3`-cocycle of that quandle. -/
theorem not_isThreeCocycle_single :
    ¬ IsThreeCocycle (X := Quandle.Dihedral 3) (fun (x y z : ZMod 3) =>
      Multiplicative.ofAdd (if (x, y, z) = (0, 1, 2) then (1 : ZMod 3) else 0)) := by
  intro h
  have h' : ∀ p q r s : ZMod 3,
      (if (p, q, r) = (0, 1, 2) then (1 : ZMod 3) else 0) +
        (if ((2 * r - p : ZMod 3), 2 * r - q, s) = (0, 1, 2) then 1 else 0) +
          (if (p, r, s) = (0, 1, 2) then 1 else 0) =
      (if ((2 * q - p : ZMod 3), r, s) = (0, 1, 2) then 1 else 0) +
        (if (p, q, s) = (0, 1, 2) then 1 else 0) +
          (if ((2 * s - p : ZMod 3), 2 * s - q, 2 * s - r) = (0, 1, 2) then 1 else 0) :=
    fun p q r s => Multiplicative.ofAdd.injective (h.2 p q r s)
  revert h'
  decide +kernel

/-! ### Tests that wrong variants fail -/

/-- The coboundary of the characteristic function of `0` is a `2`-cocycle of the dihedral quandle
of five elements. -/
theorem dihedral_coboundary_isTwoCocycle : IsTwoCocycle (fun x y : Quandle.Dihedral 5 => Multiplicative.ofAdd ((if 2 * (show ZMod 5 from y) - (show ZMod 5 from x) = 0 then (1 : ZMod 3) else 0) - if (show ZMod 5 from x) = 0 then 1 else 0)) := by
  constructor
  · show ∀ x : ZMod 5, _ = (1 : Multiplicative (ZMod 3))
    decide
  · show ∀ x y z : ZMod 5, _ = (_ : Multiplicative (ZMod 3))
    decide

/-- That coboundary is cohomologous to `1`. -/
theorem dihedral_coboundary_areCohomologous :
    AreCohomologous (fun _ _ : Quandle.Dihedral 5 => (1 : Multiplicative (ZMod 3))) (fun x y : Quandle.Dihedral 5 => Multiplicative.ofAdd ((if 2 * (show ZMod 5 from y) - (show ZMod 5 from x) = 0 then (1 : ZMod 3) else 0) - if (show ZMod 5 from x) = 0 then 1 else 0)) :=
  ⟨fun x => Multiplicative.ofAdd (if (show ZMod 5 from x) = 0 then 1 else 0),
    show ∀ x y : ZMod 5, _ = (_ : Multiplicative (ZMod 3)) by decide⟩

/-- A constant different from `1` is no `2`-cocycle of the dihedral quandle. -/
theorem dihedral_not_isTwoCocycle : ¬ IsTwoCocycle (fun _ _ : Quandle.Dihedral 3 => Multiplicative.ofAdd (1 : ZMod 3)) := fun h =>
  absurd (h.1 (0 : ZMod 3)) (by decide)

/-- Kamada's function, written out, is a `3`-cocycle. -/
theorem dihedral_isThreeCocycle : IsThreeCocycle (fun x y z : Quandle.Dihedral 3 => Multiplicative.ofAdd (if ((show ZMod 3 from x), (show ZMod 3 from y), (show ZMod 3 from z)) ∈ [(0, 1, 2), (0, 2, 1), (1, 0, 1), (2, 0, 1), (2, 0, 2), (1, 0, 2)] then (1 : ZMod 3) else 0)) :=
  kamada_isThreeCocycle

/-- A function that is not `1` at one triple with equal last arguments is no `3`-cocycle, even
where the other condition holds. -/
theorem dihedral_not_isThreeCocycle : ¬ IsThreeCocycle (fun x y z : Quandle.Dihedral 2 => Multiplicative.ofAdd (if ((show ZMod 2 from x), (show ZMod 2 from y), (show ZMod 2 from z)) = (0, 1, 1) then (1 : ZMod 3) else 0)) := fun h =>
  absurd (h.1 (0 : ZMod 2) (1 : ZMod 2)).2 (by decide)

end CocycleSanity

end Quandle
