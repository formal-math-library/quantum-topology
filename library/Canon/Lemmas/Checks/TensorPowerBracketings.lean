/-
Any two bracketings of a tensor power are canonically isomorphic.
-/
import Canon.ReshetikhinTuraev.StateSpace
import Mathlib.CategoryTheory.Monoidal.Free.Coherence

/-!
# Bracketings of a tensor power

The tensor power `BraidRep.tensorPow X n` is bracketed to the right.  A bracketing of `n` copies of
`X`, with units in between, is an object of the free monoidal category on one letter.  By coherence
exactly one isomorphism made of the constraints leads from it to the tensor power, so the state
spaces of the Reshetikhin–Turaev theory do not depend on the bracketing.

## Main results

* `Checks.Bracketing.existsUnique_iso`: the isomorphism.
* `Checks.Bracketing.nonempty_linearEquiv_stateSpace`: the state spaces.
-/

open CategoryTheory MonoidalCategory BraidRep FreeMonoidalCategory

universe w v u

namespace Checks.Bracketing

/-- The number of letters of a bracketing. -/
def letters : FreeMonoidalCategory PUnit.{1} → ℕ
  | .of _ => 1
  | .unit => 0
  | .tensor S T => letters T + letters S

/-- In the free monoidal category a bracketing is isomorphic to the tensor power. -/
theorem nonempty_iso : ∀ T, Nonempty (T ≅ tensorPow (.of ⟨⟩) (letters T))
  | .of _ => ⟨(ρ_ _).symm⟩
  | .unit => ⟨Iso.refl _⟩
  | .tensor S T => by
    obtain ⟨e⟩ := nonempty_iso S
    obtain ⟨f⟩ := nonempty_iso T
    have h (a b : ℕ) : Nonempty (tensorPow (.of ⟨⟩ : FreeMonoidalCategory PUnit.{1}) a ⊗
        tensorPow (.of ⟨⟩) b ≅ tensorPow (.of ⟨⟩) (b + a)) := by
      induction a with
      | zero => exact ⟨λ_ _⟩
      | succ a ih => exact ih.map fun g => α_ _ _ _ ≪≫ whiskerLeftIso _ g
    exact (h _ _).map fun g => (e ⊗ᵢ f) ≪≫ g

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The power of `X` with the bracketing `T`. -/
abbrev pow (X : C) (T : FreeMonoidalCategory PUnit.{1}) : C :=
  (project fun _ => X).obj T

/-- The tensor power is the power with the bracketing to the right. -/
theorem pow_tensorPow (X : C) : ∀ n, pow X (tensorPow (.of ⟨⟩) n) = tensorPow X n
  | 0 => rfl
  | n + 1 => congrArg (X ⊗ ·) (pow_tensorPow X n)

/-- **Bracketings are canonically isomorphic**: exactly one isomorphism made of the associativity
and unit constraints leads from a bracketed power to the tensor power. -/
theorem existsUnique_iso (X : C) (T : FreeMonoidalCategory PUnit.{1}) :
    ∃! e : pow X T ≅ tensorPow X (letters T), ∃ f : T ≅ tensorPow (.of ⟨⟩) (letters T),
      e = (project fun _ => X).mapIso f ≪≫ eqToIso (pow_tensorPow X _) := by
  obtain ⟨f⟩ := nonempty_iso T
  refine ⟨_, ⟨f, rfl⟩, ?_⟩
  rintro _ ⟨g, rfl⟩
  rw [show g = f from Iso.ext (Subsingleton.elim _ _)]

/-- **Other bracketings give isomorphic state spaces.** -/
theorem nonempty_linearEquiv_stateSpace (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [RightRigidCategory C] [Limits.HasFiniteBiproducts C] [Finite (TensorCat.SimpleClass C)]
    (T : FreeMonoidalCategory PUnit.{1}) :
    Nonempty ((𝟙_ C ⟶ pow (ReshetikhinTuraev.handleObject C) T) ≃ₗ[k]
      ReshetikhinTuraev.stateSpace k C (letters T)) :=
  (existsUnique_iso _ T).exists.elim fun e _ => ⟨Linear.homCongr k (Iso.refl _) e⟩

end Checks.Bracketing
