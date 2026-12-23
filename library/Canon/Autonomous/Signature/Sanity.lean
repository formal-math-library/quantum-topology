/-
Tests for object terms, their wires, and autonomous signatures.
-/
import Canon.Autonomous.Signature
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.ExistsUnique
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Tests for autonomous signatures

Values of the wires of object terms, the laws of duals and tensor products that the wires
satisfy, the universal property of the object terms, and examples of signatures.
-/

namespace Autonomous.SignatureSanity

universe u v

open ObjTerm

/-! ### Values of the wires -/

/-- The double right dual `A**` of a variable is one wire with winding number `2`. -/
theorem wires_rightDual_rightDual :
    (rightDual (rightDual (var true)) : ObjTerm Bool).wires = [(true, 2)] := by decide

/-- The triple left dual `***B` of a variable is one wire with winding number `-3`. -/
theorem wires_leftDual_leftDual_leftDual :
    (leftDual (leftDual (leftDual (var false))) : ObjTerm Bool).wires = [(false, -3)] := by
  decide

/-- The unit has no wire, also when it is dualised or tensored with itself. -/
theorem wires_unit :
    (unit : ObjTerm Bool).wires = [] ∧ (rightDual unit : ObjTerm Bool).wires = [] ∧
      (tensor unit (leftDual unit) : ObjTerm Bool).wires = [] := by decide

/-- The wires of `A ⊗ B` are those of `A` followed by those of `B`. -/
theorem wires_tensor_var_var :
    (tensor (var true) (var false) : ObjTerm Bool).wires = [(true, 0), (false, 0)] := by decide

/-- The right dual `(A ⊗ B)*` has the wires of `B* ⊗ A*`: the order is reversed. -/
theorem wires_rightDual_tensor_var_var :
    (rightDual (tensor (var true) (var false)) : ObjTerm Bool).wires =
      [(false, 1), (true, 1)] := by decide

/-- The left dual `*(A ⊗ B)` has the wires of `*B ⊗ *A`: the order is reversed. -/
theorem wires_leftDual_tensor_var_var :
    (leftDual (tensor (var true) (var false)) : ObjTerm Bool).wires =
      [(false, -1), (true, -1)] := by decide

/-- A mixed term: `*(A ⊗ B**) ⊗ A*` has the wires `(B, 1)`, `(A, -1)`, `(A, 1)`. -/
theorem wires_mixed :
    (tensor (leftDual (tensor (var true) (rightDual (rightDual (var false)))))
      (rightDual (var true)) : ObjTerm Bool).wires = [(false, 1), (true, -1), (true, 1)] := by
  decide

/-- With duals named as in Mathlib, the unit of the right dual `A*` of a variable `A` ends at
`A ⊗ A*`.  This object has the wires `(A, 0)`, `(A, 1)`: the winding number goes up by one from
the first wire to the second. -/
theorem wires_tensor_self_rightDual :
    (tensor (var true) (rightDual (var true)) : ObjTerm Bool).wires = [(true, 0), (true, 1)] := by
  decide

/-- With duals named as in Mathlib, the counit of the right dual `A*` of a variable `A` starts
at `A* ⊗ A`.  This object has the wires `(A, 1)`, `(A, 0)`: the winding number goes down by
one. -/
theorem wires_rightDual_tensor_self :
    (tensor (rightDual (var true)) (var true) : ObjTerm Bool).wires = [(true, 1), (true, 0)] := by
  decide

/-- With duals named as in Mathlib, the unit of the left dual `*A` of a variable `A` ends at
`*A ⊗ A`, with the wires `(A, -1)`, `(A, 0)`, and its counit starts at `A ⊗ *A`, with the wires
`(A, 0)`, `(A, -1)`. -/
theorem wires_leftDual_tensor_self :
    (tensor (leftDual (var true)) (var true) : ObjTerm Bool).wires = [(true, -1), (true, 0)] ∧
      (tensor (var true) (leftDual (var true)) : ObjTerm Bool).wires =
        [(true, 0), (true, -1)] := by
  decide

/-- The `n`-fold right dual of a variable is one wire with winding number `n`. -/
theorem wires_iterate_rightDual (α : Type u) (a : α) (n : ℕ) :
    (rightDual^[n] (var a)).wires = [(a, (n : ℤ))] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', wires, ih]

/-- The `n`-fold left dual of a variable is one wire with winding number `-n`. -/
theorem wires_iterate_leftDual (α : Type u) (a : α) (n : ℕ) :
    (leftDual^[n] (var a)).wires = [(a, -(n : ℤ))] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', wires, ih, List.reverse_singleton,
      List.map_singleton]
    congr 2
    push_cast
    omega

/-! ### Laws of the wires -/

/-- The left dual of the right dual has the wires of the term itself. -/
theorem wires_leftDual_rightDual (α : Type u) (t : ObjTerm α) :
    (leftDual (rightDual t)).wires = t.wires := by
  simp [wires, List.map_reverse, Function.comp_def]

/-- The right dual of the left dual has the wires of the term itself. -/
theorem wires_rightDual_leftDual (α : Type u) (t : ObjTerm α) :
    (rightDual (leftDual t)).wires = t.wires := by
  simp [wires, List.map_reverse, Function.comp_def]

/-- The right dual of a tensor product has the wires of the tensor product of the right duals
in the opposite order. -/
theorem wires_rightDual_tensor (α : Type u) (s t : ObjTerm α) :
    (rightDual (tensor s t)).wires = (tensor (rightDual t) (rightDual s)).wires := by
  simp [wires]

/-- The left dual of a tensor product has the wires of the tensor product of the left duals
in the opposite order. -/
theorem wires_leftDual_tensor (α : Type u) (s t : ObjTerm α) :
    (leftDual (tensor s t)).wires = (tensor (leftDual t) (leftDual s)).wires := by
  simp [wires]

/-- On wires the tensor product is associative and the unit is neutral on both sides. -/
theorem wires_tensor_assoc_unit (α : Type u) (r s t : ObjTerm α) :
    (tensor (tensor r s) t).wires = (tensor r (tensor s t)).wires ∧
      (tensor unit t).wires = t.wires ∧ (tensor t unit).wires = t.wires := by
  simp [wires]

/-- A dual keeps the number of wires. -/
theorem length_wires_dual (α : Type u) (t : ObjTerm α) :
    (leftDual t).wires.length = t.wires.length ∧
      (rightDual t).wires.length = t.wires.length := by
  simp [wires]

/-- The right dual raises every winding number by one and the left dual lowers it by one:
the sum of the winding numbers changes by the number of wires. -/
theorem sum_wires_dual (α : Type u) (t : ObjTerm α) :
    ((rightDual t).wires.map Prod.snd).sum = (t.wires.map Prod.snd).sum + t.wires.length ∧
      ((leftDual t).wires.map Prod.snd).sum = (t.wires.map Prod.snd).sum - t.wires.length := by
  have key : ∀ (l : List (α × ℤ)) (c : ℤ),
      ((l.map fun w => (w.1, w.2 + c)).map Prod.snd).sum =
        (l.map Prod.snd).sum + l.length * c := by
    intro l c
    induction l with
    | nil => simp
    | cons w l ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
      push_cast
      rw [add_mul, one_mul]
      omega
  constructor
  · have h := key t.wires.reverse 1
    simpa [wires, List.sum_reverse] using h
  · have h := key t.wires.reverse (-1)
    simpa [wires, List.sum_reverse, sub_eq_add_neg] using h

/-- Every sequence of labelled wires is the sequence of wires of an object term. -/
theorem exists_wires_eq (α : Type u) (l : List (α × ℤ)) : ∃ t : ObjTerm α, t.wires = l := by
  induction l with
  | nil => exact ⟨unit, rfl⟩
  | cons w l ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨a, n⟩ := w
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · exact ⟨tensor (rightDual^[m] (var a)) t, by
        simp [wires, wires_iterate_rightDual, ht]⟩
    · exact ⟨tensor (leftDual^[m] (var a)) t, by
        simp [wires, wires_iterate_leftDual, ht]⟩

/-- A sequence with a negative winding number: `(A, -1)`, `(B, 2)` are the wires of
`*A ⊗ B**`. -/
theorem exists_wires_eq_neg : ∃ t : ObjTerm Bool, t.wires = [(true, -1), (false, 2)] :=
  ⟨tensor (leftDual (var true)) (rightDual (rightDual (var false))), by decide⟩

/-- Distinct object terms can have the same wires: `I ⊗ A` and `A`. -/
theorem wires_not_injective (α : Type u) (a : α) :
    ¬ Function.Injective (wires : ObjTerm α → List (α × ℤ)) := by
  intro h
  have h' : tensor unit (var a) = var a := h rfl
  cases h'

/-! ### The object terms are the free algebra -/

/-- The universal property of the object terms: for every type `X` with a point, a binary
operation and two unary operations, every map from the variables to `X` extends to exactly
one map from the object terms to `X` that commutes with the unit, the tensor product and the
two duals. -/
theorem existsUnique_lift (α : Type u) (X : Type v) (f : α → X) (e : X) (m : X → X → X)
    (l r : X → X) :
    ∃! φ : ObjTerm α → X, (∀ a, φ (var a) = f a) ∧ φ unit = e ∧
      (∀ s t, φ (tensor s t) = m (φ s) (φ t)) ∧ (∀ t, φ (leftDual t) = l (φ t)) ∧
      ∀ t, φ (rightDual t) = r (φ t) := by
  refine ⟨fun t => ObjTerm.rec (motive := fun _ => X) f e (fun _ _ x y => m x y)
    (fun _ x => l x) (fun _ x => r x) t, ⟨fun _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl,
    fun _ => rfl⟩, ?_⟩
  rintro ψ ⟨hv, hu, ht, hl, hr⟩
  funext t
  induction t with
  | var a => exact hv a
  | unit => exact hu
  | tensor s t ihs iht => rw [ht, ihs, iht]
  | leftDual t ih => rw [hl, ih]
  | rightDual t ih => rw [hr, ih]

/-- The variables are distinct object terms, and a variable is not the unit. -/
theorem var_injective (α : Type u) :
    Function.Injective (var : α → ObjTerm α) ∧ ∀ a : α, var a ≠ unit :=
  ⟨fun _ _ h => by cases h; rfl, fun _ h => by cases h⟩

/-- The tensor product of object terms is not associative. -/
theorem tensor_tensor_ne (α : Type u) (r s t : ObjTerm α) :
    tensor (tensor r s) t ≠ tensor r (tensor s t) := by
  intro h
  injection h with h _
  have h' := congrArg sizeOf h
  simp only [tensor.sizeOf_spec] at h'
  omega

/-- The unit is not neutral for the tensor product of object terms. -/
theorem tensor_unit_ne (α : Type u) (t : ObjTerm α) :
    tensor unit t ≠ t ∧ tensor t unit ≠ t := by
  constructor <;> intro h <;> have h' := congrArg sizeOf h <;>
    simp only [tensor.sizeOf_spec, unit.sizeOf_spec] at h' <;> omega

/-- The two duals do not cancel on object terms, and they are different operations. -/
theorem leftDual_rightDual_ne (α : Type u) (t : ObjTerm α) :
    leftDual (rightDual t) ≠ t ∧ rightDual (leftDual t) ≠ t ∧ leftDual t ≠ rightDual t := by
  refine ⟨?_, ?_, fun h => by cases h⟩ <;> intro h <;> have h' := congrArg sizeOf h <;>
    simp only [leftDual.sizeOf_spec, rightDual.sizeOf_spec] at h' <;> omega

/-! ### Signatures -/

/-- A signature with one object variable `A` and two morphism variables: a multiplication
`A ⊗ A → A` (`false`) and a pairing `A ⊗ A* → I` (`true`). -/
def pairingSignature : Signature where
  Obj := Unit
  Mor := Bool
  dom := fun f => if f then tensor (var ()) (rightDual (var ())) else tensor (var ()) (var ())
  cod := fun f => if f then unit else var ()

/-- The multiplication of `pairingSignature` has two incoming wires and one outgoing wire,
all with winding number `0`. -/
theorem wires_pairingSignature_false :
    (pairingSignature.dom false).wires = [((), 0), ((), 0)] ∧
      (pairingSignature.cod false).wires = [((), 0)] := ⟨rfl, rfl⟩

/-- The pairing of `pairingSignature` has the incoming wires `(A, 0)` and `(A, 1)` and no
outgoing wire. -/
theorem wires_pairingSignature_true :
    (pairingSignature.dom true).wires = [((), 0), ((), 1)] ∧
      (pairingSignature.cod true).wires = [] := ⟨rfl, rfl⟩

/-- A signature is given by its object variables, its morphism variables, the domains and the
codomains, in this order: here a copairing `I → *B ⊗ B`. -/
theorem wires_dom_cod_mk :
    (((⟨Bool, Unit, fun _ => unit, fun _ => tensor (leftDual (var false)) (var false)⟩ :
        Signature).dom ()).wires = []) ∧
      ((⟨Bool, Unit, fun _ => unit, fun _ => tensor (leftDual (var false)) (var false)⟩ :
        Signature).cod ()).wires = [(false, -1), (false, 0)] := by decide

/-- Over a single object variable, two morphism variables may differ both in their domains and
in their codomains, as the multiplication and the pairing of `pairingSignature` do: domains and
codomains are object terms, not object variables. -/
theorem exists_dom_ne_cod_ne :
    ∃ S : Signature.{0}, Subsingleton S.Obj ∧
      ∃ f g : S.Mor, S.dom f ≠ S.dom g ∧ S.cod f ≠ S.cod g :=
  ⟨pairingSignature, inferInstanceAs (Subsingleton Unit), true, false,
    (fun h => by cases h), (fun h => by cases h)⟩

/-- Morphism variables are not determined by their domains and codomains: a signature may have
two different variables `A → A`. -/
theorem exists_parallel :
    ∃ S : Signature.{0}, ∃ f g : S.Mor, f ≠ g ∧ S.dom f = S.dom g ∧ S.cod f = S.cod g :=
  ⟨⟨Unit, Bool, fun _ => var (), fun _ => var ()⟩, true, false, by decide, rfl, rfl⟩

/-- A morphism variable may be a scalar, from the unit to the unit, with no wire at all; and
a variable `A** → A` does not lead from an object to itself: its incoming wire is `(A, 2)` and
its outgoing wire is `(A, 0)`. -/
theorem exists_scalar_doubleDual :
    ∃ S : Signature.{0}, ∃ f g : S.Mor, S.dom f = unit ∧ S.cod f = unit ∧
      ∃ a : S.Obj, (S.dom g).wires = [(a, 2)] ∧ (S.cod g).wires = [(a, 0)] :=
  ⟨⟨Unit, Bool, fun f => if f then unit else rightDual (rightDual (var ())),
    fun f => if f then unit else var ()⟩, true, false, rfl, rfl, (), rfl, rfl⟩

/-- Any two sequences of wires are the incoming and the outgoing wires of a morphism variable
of some signature over the given object variables. -/
theorem exists_wires_dom_cod (α : Type u) (l l' : List (α × ℤ)) :
    ∃ (S : Signature.{u}) (e : α ≃ S.Obj) (f : S.Mor),
      (S.dom f).wires = l.map (Prod.map e id) ∧ (S.cod f).wires = l'.map (Prod.map e id) := by
  obtain ⟨s, hs⟩ := exists_wires_eq α l
  obtain ⟨t, ht⟩ := exists_wires_eq α l'
  refine ⟨⟨α, PUnit, fun _ => s, fun _ => t⟩, Equiv.refl α, PUnit.unit, ?_, ?_⟩
  · simp [hs]
  · simp [ht]

/-- A signature may have infinitely many object variables and morphism variables, with
different domains for different morphism variables. -/
theorem exists_infinite :
    ∃ S : Signature.{0}, Infinite S.Obj ∧ Infinite S.Mor ∧ Function.Injective S.dom :=
  ⟨⟨ℕ, ℕ, fun n => var n, fun _ => unit⟩, inferInstanceAs (Infinite ℕ),
    inferInstanceAs (Infinite ℕ), fun _ _ h => var.inj h⟩

/-- Over one object variable `A`, a single morphism variable with codomain `I` may be a scalar
`I → I` or a map `A → I`: two signatures with the same variables and the same codomains can
differ, because the domain is an object term of its own. -/
theorem exists_ne_cod_eq_unit :
    ∃ S T : Signature.{0}, S ≠ T ∧ S.Obj = Unit ∧ T.Obj = Unit ∧ S.Mor = Unit ∧ T.Mor = Unit ∧
      (∀ f, S.cod f = unit) ∧ ∀ f, T.cod f = unit := by
  refine ⟨⟨Unit, Unit, fun _ => unit, fun _ => unit⟩,
    ⟨Unit, Unit, fun _ => var (), fun _ => unit⟩, fun h => ?_, rfl, rfl, rfl, rfl,
    fun _ => rfl, fun _ => rfl⟩
  injection h with _ _ hd _
  cases congrFun hd ()

/-- Likewise a single morphism variable with domain `I` may be a scalar `I → I` or a map
`I → A`: two signatures with the same variables and the same domains can differ, because the
codomain is an object term of its own. -/
theorem exists_ne_dom_eq_unit :
    ∃ S T : Signature.{0}, S ≠ T ∧ S.Obj = Unit ∧ T.Obj = Unit ∧ S.Mor = Unit ∧ T.Mor = Unit ∧
      (∀ f, S.dom f = unit) ∧ ∀ f, T.dom f = unit := by
  refine ⟨⟨Unit, Unit, fun _ => unit, fun _ => unit⟩,
    ⟨Unit, Unit, fun _ => unit, fun _ => var ()⟩, fun h => ?_, rfl, rfl, rfl, rfl,
    fun _ => rfl, fun _ => rfl⟩
  injection h with _ _ _ hc
  cases congrFun hc ()

end Autonomous.SignatureSanity
