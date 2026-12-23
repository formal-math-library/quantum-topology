/-
Johnson's theorem that the twists of blocks generate what is trivial modulo the third term.
-/
import Canon.Casson.Morita.Proofs.JohnsonKernel.AbelianKernel
import Canon.Casson.Morita.Proofs.JohnsonKernel.Assembly
import Canon.Casson.Morita.Proofs.JohnsonKernel.CappedValue
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.TorelliTensor

/-!
# The twists of blocks generate the kernel

The quotient by the twists of blocks and the inner elements loses nothing of Johnson's value, and
this value is injective there. So what is trivial modulo the third term dies in the quotient, and
by the inner part of the kernel it is a product of twists of blocks.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.secondTrivial_le_normalClosure`: the generation.
-/

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open MoritaCore (blockTwists secondTrivial)

/-- **The twists of blocks generate the kernel.** From genus two on, the automorphisms trivial
modulo the third term are the products of conjugates of twists of blocks. -/
theorem secondTrivial_le_normalClosure {g : ℕ} (hg : 2 ≤ g) :
    secondTrivial g ≤ Subgroup.normalClosure (blockTwists g) := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 2 := ⟨g - 2, by omega⟩
  intro θ hθ
  refine mem_normalClosure_of_cappedQuotient hθ ?_
  exact map_eq_one_of_johnsonValue (cappedQuotient (n + 2))
    (QuotientGroup.mk'_surjective _) cappedQuotient_blockTwist
    (by rw [QuotientGroup.ker_mk']; exact cappedKernel_le_ker_homologyHom)
    (fun _ _ hw => cappedQuotient_realises hw)
    (fun φ h => johnsonValue_eq_one_of_cappedQuotient h φ.2)
    (mem_ker_of_classMatrix (MoritaCore.crossed_of_mem_secondTrivial hθ).1)
    (johnsonValue_of_secondTrivial hθ)

end FiniteTypeFoundations.JohnsonKernel

end
