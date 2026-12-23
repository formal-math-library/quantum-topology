import Canon.AlgebraicTopology.HomotopyColimit.InjectionMonoid
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

namespace InjectiveSubmonoidWidening

/-- The negation map of `Bool` is an injective self-map, so it lies in the submonoid of injective
self-maps of `Bool`, and it is not the identity: the submonoid at `Bool` is not trivial. -/
theorem boolNot_mem_injectiveSubmonoid_and_ne_one :
    ((Bool.not : Bool → Bool) : Function.End Bool) ∈ Function.End.injectiveSubmonoid Bool ∧
      ((Bool.not : Bool → Bool) : Function.End Bool) ≠ (1 : Function.End Bool) :=
  ⟨fun a b h ↦ by cases a <;> cases b <;> simp_all, fun h ↦ Bool.false_ne_true (congrFun h true)⟩

/-- The two-element set `Bool` is not `ω`: there is no bijection between `Bool` and `ℕ`. This
is the source's standing choice `α = ω`, negated at the instance `Bool`. -/
theorem isEmpty_bool_equiv_nat : IsEmpty (Bool ≃ ℕ) :=
  ⟨fun e ↦ not_injective_infinite_finite e.symm e.symm.injective⟩

/-- Over a finite set `α` every element of the submonoid of injective self-maps is invertible
in it: an injective self-map of a finite set is a bijection, and its inverse is injective. -/
theorem isUnit_of_finite (α : Type*) [Finite α] (f : Function.End.injectiveSubmonoid α) :
    IsUnit f := by
  have hf : Function.Injective (f.1 : α → α) := f.2
  let e : α ≃ α := Equiv.ofBijective _ hf.bijective_of_finite
  refine ⟨⟨f, ⟨(e.symm : α → α), e.symm.injective⟩, ?_, ?_⟩, rfl⟩
  · exact Subtype.ext (funext fun a ↦ e.apply_symm_apply a)
  · exact Subtype.ext (funext fun a ↦ e.symm_apply_apply a)

/-- At `Bool` the submonoid of injective self-maps is a group: every element is a unit. -/
theorem isUnit_injectiveSubmonoid_bool (f : Function.End.injectiveSubmonoid Bool) : IsUnit f :=
  isUnit_of_finite Bool f

/-- At `ω = ℕ` it is not: the shift `n ↦ n + 1` is an element of the submonoid that is not a
unit, since nothing sends a number to `0` under it. -/
theorem not_isUnit_succ_injectiveSubmonoid_nat :
    ¬ IsUnit (⟨(Nat.succ : ℕ → ℕ), Nat.succ_injective⟩ : Function.End.injectiveSubmonoid ℕ) := by
  rintro ⟨u, hu⟩
  have h : (u.val * u.inv).1 0 = (1 : Function.End.injectiveSubmonoid ℕ).1 0 :=
    congrArg (fun v : Function.End.injectiveSubmonoid ℕ ↦ v.1 0) u.val_inv
  rw [hu] at h
  exact Nat.succ_ne_zero _ h

/-- The printed case back: the source's monoid `M` is the submonoid of injective self-maps at
`α = ℕ`. -/
theorem injectionMonoid_eq : InjectionMonoid = Function.End.injectiveSubmonoid ℕ :=
  rfl

end InjectiveSubmonoidWidening
