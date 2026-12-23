/-
A Cartan subalgebra of a Lie algebra with non-degenerate Killing form acts diagonally.
-/
import Canon.Lemmas.Lie.ReductiveDecomposition
import Mathlib.Algebra.Lie.Weights.Killing

/-!
# Cartan subalgebras act diagonally on representations

Let `L` be a finite-dimensional Lie algebra with non-degenerate Killing form over an algebraically
closed field of characteristic zero and `H` a Cartan subalgebra.  Then every finite-dimensional
representation `M` of `L` is the sum of the weight spaces of `H`.

The sum `N` of the weight spaces is stable under `L`, since a root vector carries weight vectors
to weight vectors.  By Weyl's theorem `N` has a complement stable under `L`, and a complement
other than zero would contain a weight vector.

## Main results

* `LieAlgebra.IsKilling.iSup_weightSpace_eq_top`: the weight spaces span.
-/

open LieModule

namespace LieAlgebra.IsKilling

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- A root vector carries weight vectors to weight vectors. -/
theorem lie_mem_weightSpace_of_mem_rootSpace {α : Weight K H L} {χ : Module.Dual K H} {x : L}
    {m : M} (hx : x ∈ rootSpace H α) (hm : m ∈ weightSpace M χ) :
    ⁅x, m⁆ ∈ weightSpace M (α.toLinear + χ : Module.Dual K H) := by
  rw [mem_weightSpace] at hm ⊢
  intro h
  have h1 : ⁅(h : L), x⁆ = α h • x := lie_eq_smul_of_mem_rootSpace hx h
  have h2 : ⁅(h : L), m⁆ = χ h • m := hm h
  change ⁅(h : L), ⁅x, m⁆⁆ = (α h + χ h) • ⁅x, m⁆
  rw [leibniz_lie, h1, h2, smul_lie, lie_smul, add_smul]

/-- **A Cartan subalgebra acts diagonally.** A finite-dimensional representation of a Lie algebra
with non-degenerate Killing form is the sum of the weight spaces of a Cartan subalgebra. -/
theorem iSup_weightSpace_eq_top [FiniteDimensional K M] :
    ⨆ χ : Module.Dual K H, (weightSpace M χ : Submodule K M) = ⊤ := by
  set N : Submodule K M := ⨆ χ : Module.Dual K H, (weightSpace M χ : Submodule K M) with hN
  -- the sum of the weight spaces is stable
  have hroot : ∀ (α : Weight K H L) (x : L), x ∈ rootSpace H α → ∀ m ∈ N, ⁅x, m⁆ ∈ N := by
    intro α x hx m hm
    induction hm using Submodule.iSup_induction' with
    | mem χ m hm =>
      exact Submodule.mem_iSup_of_mem _ (lie_mem_weightSpace_of_mem_rootSpace H M hx hm)
    | zero => rw [lie_zero]; exact N.zero_mem
    | add m₁ m₂ _ _ h₁ h₂ => rw [lie_add]; exact N.add_mem h₁ h₂
  have hstab : ∀ (x : L), ∀ m ∈ N, ⁅x, m⁆ ∈ N := by
    intro x m hm
    have hx : x ∈ ⨆ α : Weight K H L, rootSpace H α := by
      rw [iSup_genWeightSpace_eq_top' K H L]
      exact LieSubmodule.mem_top x
    induction hx using LieSubmodule.iSup_induction' with
    | mem α x hx => exact hroot α x hx m hm
    | zero => rw [zero_lie]; exact N.zero_mem
    | add x₁ x₂ _ _ h₁ h₂ => rw [add_lie]; exact N.add_mem h₁ h₂
  -- so it has a complement
  obtain ⟨P, hP⟩ := exists_isCompl_lieSubmodule K L
    ({ N with lie_mem := fun {x m} hm => hstab x m hm } : LieSubmodule K L M)
  rw [← LieSubmodule.isCompl_toSubmodule] at hP
  -- which contains no weight vector
  have hbot : P = ⊥ := by
    by_contra hne
    have : Nontrivial P := (LieSubmodule.nontrivial_iff_ne_bot K L M).mpr hne
    obtain ⟨χ, hχ⟩ := exists_nontrivial_weightSpace_of_isNilpotent K H P
    obtain ⟨v, hv⟩ := exists_ne (0 : weightSpace P χ)
    have hv1 : ((v : P) : M) ∈ N := by
      refine Submodule.mem_iSup_of_mem χ ?_
      change ((v : P) : M) ∈ weightSpace M χ
      rw [mem_weightSpace]
      intro h
      have h2 := (mem_weightSpace (M := P) χ (v : P)).mp v.2 h
      exact congrArg (Subtype.val : P → M) h2
    have h3 : ((v : P) : M) ∈ (N ⊓ (P : Submodule K M)) := ⟨hv1, (v : P).2⟩
    have h4 : N ⊓ (P : Submodule K M) = ⊥ := hP.inf_eq_bot
    rw [h4, Submodule.mem_bot] at h3
    exact hv (Subtype.ext (Subtype.ext h3))
  have h5 : N ⊔ (P : Submodule K M) = ⊤ := hP.sup_eq_top
  rwa [hbot, LieSubmodule.bot_toSubmodule, sup_bot_eq] at h5

end LieAlgebra.IsKilling
