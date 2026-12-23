import Canon.AlgebraicTopology.DeltaComplex.Homology
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

namespace DeltaComplexHomology.Widening.ChainGroup

open CategoryTheory Opposite Simplicial SemiSimplicialObject

/-- The source's standing assumption fails at the probe's ring: `ZMod 2` is not ring-isomorphic
to `ℤ` (it is finite, `ℤ` is not). -/
theorem isEmpty_ringEquiv_zmod_two_int : IsEmpty (ZMod 2 ≃+* ℤ) :=
  ⟨fun e ↦ @not_finite ℤ _ (Finite.of_equiv _ e.toEquiv)⟩

/-- Every `1`-chain of the dunce hat with coefficients in `ZMod 2` is its own negative. -/
theorem chainGroup_zmod_two_dunceHat_add_self :
    ∀ c : chainGroup (ZMod 2) dunceHat 1, c + c = 0 :=
  fun (c : dunceHat.obj (op ⦋1⦌ₛ) →₀ ZMod 2) ↦
    Finsupp.ext fun a ↦ CharTwo.add_self_eq_zero (c a)

/-- The chain group `Δ₁` of the dunce hat with coefficients in `ZMod 2` has a nonzero chain `c`
with `c + c = 0`: the edge, with coefficient `1`. -/
theorem exists_chainGroup_zmod_two_dunceHat :
    ∃ c : chainGroup (ZMod 2) dunceHat 1, c ≠ 0 ∧ c + c = 0 :=
  ⟨(Finsupp.single (⟨by decide⟩ : dunceHat.obj (op ⦋1⦌ₛ)) (1 : ZMod 2) : _),
    Finsupp.single_ne_zero.2 one_ne_zero, chainGroup_zmod_two_dunceHat_add_self _⟩

/-- The printed case: with integer coefficients `Δ₁` of the dunce hat is infinite cyclic. -/
theorem chainGroup_int_dunceHat_one : Nonempty (chainGroup ℤ dunceHat 1 ≃ₗ[ℤ] ℤ) := by
  have : Subsingleton (dunceHat.obj (op ⦋1⦌ₛ)) := ⟨fun a b ↦ by cases a; cases b; rfl⟩
  exact ⟨Finsupp.uniqueLinearEquiv ℤ ℤ (⟨by decide⟩ : dunceHat.obj (op ⦋1⦌ₛ))⟩

/-- The chain group with coefficients in `ZMod 2` is not Hatcher's: `Δ₁(dunceHat; ZMod 2)` and
`Δ₁(dunceHat; ℤ)` are not isomorphic as additive groups. -/
theorem isEmpty_chainGroup_zmod_two_addEquiv_int :
    IsEmpty (chainGroup (ZMod 2) dunceHat 1 ≃+ chainGroup ℤ dunceHat 1) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨c, hc, hcc⟩ := exists_chainGroup_zmod_two_dunceHat
  obtain ⟨f⟩ := chainGroup_int_dunceHat_one
  have h : f (e c) + f (e c) = 0 := by rw [← map_add, ← map_add, hcc, map_zero, map_zero]
  rw [add_self_eq_zero, map_eq_zero_iff _ f.injective,
    map_eq_zero_iff _ e.injective] at h
  exact hc h

end DeltaComplexHomology.Widening.ChainGroup
