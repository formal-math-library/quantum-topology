import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Int.Basic

/-!
# Powers of characters of finitely generated abelian groups are exponentials

For a finitely generated abelian group `G` the cokernel of
`exp : Hom (G, ℂ) → Hom (G, ℂˣ)`, which is the group `Ext¹ (G, ℤ(1))`, is a torsion group: some
nonzero power of every character `G → ℂˣ` is the exponential of a homomorphism `G → ℂ`.

## Main results

* `Complex.exists_zpow_eq_exp_comp`: for a character `c` of a finitely generated abelian group
  there is a nonzero integer `N` such that `c ^ N` is `exp ∘ a` for a homomorphism `a` to the
  additive group of `ℂ`.
-/

namespace Complex

/-- A power of a character of a finitely generated abelian group is the exponential of a
homomorphism to the additive group of the complex numbers: a nonzero integer `N` kills the
torsion subgroup, the `N`-th power of the character factors through the quotient by the torsion
subgroup, which is free, and the exponential is onto. -/
theorem exists_zpow_eq_exp_comp {G : Type*} [CommGroup G] [Group.FG G] (c : G →* ℂˣ) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ a : G →* Multiplicative ℂ,
      ∀ b, ((c b ^ N : ℂˣ) : ℂ) = Complex.exp (Multiplicative.toAdd (a b)) := by
  have hfin : Module.Finite ℤ (Additive G) :=
    Module.Finite.iff_addGroup_fg.2 (GroupFG.iff_add_fg.1 inferInstance)
  let T : Submodule ℤ (Additive G) := Submodule.torsion ℤ (Additive G)
  -- a nonzero integer that kills the torsion subgroup
  obtain ⟨N, hN, hN0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors
    (Submodule.torsion_isTorsion (R := ℤ) (M := Additive G))
  have hNT (t : Additive G) (ht : t ∈ T) : N • t = 0 := by
    have h1 := Submodule.mem_annihilator.1 hN ⟨t, ht⟩ Submodule.mem_top
    exact congrArg Subtype.val h1
  -- the `N`-th power of the character, as a linear map that vanishes on the torsion subgroup
  let ℓ : Additive G →ₗ[ℤ] Additive ℂˣ := (N • MonoidHom.toAdditive c).toIntLinearMap
  have hℓ : T ≤ LinearMap.ker ℓ := fun t ht => by
    rw [LinearMap.mem_ker]
    show N • MonoidHom.toAdditive c t = 0
    rw [← map_zsmul, hNT t ht, map_zero]
  -- the exponential, as a surjective linear map
  let E : ℂ →ₗ[ℤ] Additive ℂˣ :=
    (MonoidHom.toAdditiveRight Complex.expMonoidHom.toHomUnits).toIntLinearMap
  have hE : Function.Surjective E := fun u =>
    ⟨Complex.log ((Additive.toMul u : ℂˣ) : ℂ), Additive.toMul.injective (Units.ext
      (Complex.exp_log (Additive.toMul u).ne_zero))⟩
  obtain ⟨h, hh⟩ := Module.projective_lifting_property E (T.liftQ ℓ hℓ) hE
  refine ⟨N, (mem_nonZeroDivisors_iff_ne_zero.1 hN0), AddMonoidHom.toMultiplicativeRight
    (h.comp T.mkQ).toAddMonoidHom, fun b => ?_⟩
  have h1 := congrArg (fun φ : (Additive G ⧸ T) →ₗ[ℤ] Additive ℂˣ =>
    φ (T.mkQ (Additive.ofMul b))) hh
  have h2 : (T.liftQ ℓ hℓ) (T.mkQ (Additive.ofMul b)) = Additive.ofMul (c b ^ N) := rfl
  have h3 := congrArg (fun u : Additive ℂˣ => ((Additive.toMul u : ℂˣ) : ℂ)) (h1.trans h2)
  exact h3.symm

end Complex
