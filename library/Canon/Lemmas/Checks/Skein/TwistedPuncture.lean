/-
The scalars by which small loops around the punctures act, and the twisted classical shadow.
-/
import Canon.Skein.TwistedCharacter
import Canon.Lemmas.Skein.Chebyshev
import Mathlib.RingTheory.Polynomial.Tower

/-!
# Puncture invariants and twisted classical shadows

On an irreducible representation of the skein algebra of a punctured surface a small loop around a
puncture acts by a scalar.  The classical shadow does not give this scalar, but it leaves at most
`N` possibilities for it: the Chebyshev polynomial `T_N` takes it to minus the trace of the shadow.

## Main results

* `Checks.TwistedPuncture.eval_chebyshev_of_smul`: the equation for the scalar.
* `Checks.TwistedPuncture.exists_card_le`: for one twisted character there are at most `N` scalars.
-/

open Manifold Manifold.PuncturedTangentBundle Polynomial Skein
open scoped ContDiff

universe u

namespace Checks.TwistedPuncture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [ConnectedSpace S] {o : Manifold.Orientation I S} {A : ℂˣ} {v₀ : PuncturedTangentBundle I S}
  {r : TwistedCharacter I S v₀} {γ : C(Circle, S)}
  {hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t))}
  {hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0}
  {h : FundamentalGroup (PuncturedTangentBundle I S) v₀}

/-- If the class of a simple closed curve acts by the scalar `p`, as that of a small loop around a
puncture does on an irreducible representation, then `T_N (p)` is minus the trace of the classical
shadow on the curve. -/
theorem eval_chebyshev_of_smul {V : Type u} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    {ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V}
    (hr : TwistedCharacter.IsClassicalShadow o A ρ r) (hinj : Function.Injective γ)
    (hint : ∀ z, I.IsInteriorPoint (γ z))
    (hh : FundamentalGroup.RepresentsLoop h (tangentLift γ hγ hreg)) {p : ℂ}
    (hp : ρ (curveClass o ℂ A (Set.range γ)) = p • 1) :
    (Chebyshev.C ℂ (orderOf ((A : ℂ) ^ 2))).eval p = -r.trace h := by
  have e := hr γ hinj hγ hreg hint h hh
  rw [hp, ← Algebra.algebraMap_eq_smul_one, aeval_algebraMap_apply, coe_aeval_eq_eval,
    ← Algebra.algebraMap_eq_smul_one] at e
  exact FaithfulSMul.algebraMap_injective ℂ (Module.End ℂ V) e

/-- For a given classical shadow, there are at most `N` scalars by which the class of a
simple closed curve acts, whatever the representation. -/
theorem exists_card_le (r : TwistedCharacter I S v₀) (hA : IsOfFinOrder ((A : ℂ) ^ 2))
    (hinj : Function.Injective γ) (hint : ∀ z, I.IsInteriorPoint (γ z))
    (hh : FundamentalGroup.RepresentsLoop h (tangentLift γ hγ hreg)) :
    ∃ s : Finset ℂ, s.card ≤ orderOf ((A : ℂ) ^ 2) ∧
      ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [Nontrivial V]
        (ρ : SkeinModule (thickenedOrientation o) ℂ A →ₐ[ℂ] Module.End ℂ V),
        TwistedCharacter.IsClassicalShadow o A ρ r →
          ∀ p : ℂ, ρ (curveClass o ℂ A (Set.range γ)) = p • 1 → p ∈ s := by
  classical
  have hN := hA.orderOf_pos
  have hdeg := Chebyshev.natDegree_C_natCast ℂ (orderOf ((A : ℂ) ^ 2))
  have hne : Chebyshev.C ℂ (orderOf ((A : ℂ) ^ 2)) ≠ C (-r.trace h) := fun e => by
    rw [e, natDegree_C] at hdeg
    omega
  refine ⟨(Chebyshev.C ℂ (orderOf ((A : ℂ) ^ 2)) - C (-r.trace h)).roots.toFinset,
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_),
    fun V _ _ _ ρ hr p hp => ?_⟩
  · rw [natDegree_sub_C, hdeg]
  · rw [Multiset.mem_toFinset, mem_roots (sub_ne_zero.2 hne), IsRoot.def, eval_sub, eval_C,
      eval_chebyshev_of_smul hr hinj hint hh hp, sub_self]

end Checks.TwistedPuncture
