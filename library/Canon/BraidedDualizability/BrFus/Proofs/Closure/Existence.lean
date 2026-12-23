import Canon.BraidedDualizability.Base.Proofs.Algebra
import Canon.BraidedDualizability.Base.Proofs.Bimodule
import Canon.BraidedDualizability.Base.Proofs.HComposite
import Canon.Lemmas.PrTensor.CenteredCompositeExistence
import Canon.PrTensor.SubBrTens

/-!
# Composites and products inside a sub-4-category of braided tensor categories

Composites and Deligne–Kelly products of cells of `BrTens` exist; a sub-4-category is closed
under them, so they exist inside it.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Propositions 3.6 and 3.7.
-/

universe u

open PrTensor

namespace BraidedDualizability.Closure

variable {k : Type u} [Field k] (S : SubBrTens k)

/-- Two composable 1-morphisms of a sub-4-category have a composite in it. -/
theorem exists_one_composite {X Y Z : BrTensCat k} (C : CentralAlg X Y) (D : CentralAlg Y Z)
    (hC : S.one C) (hD : S.one D) :
    ∃ E : CentralAlg X Z, S.one E ∧ Nonempty (CentralAlg.Composite C D E) := by
  obtain ⟨E, ⟨c⟩⟩ := exists_algComposite C D
  exact ⟨E, S.one_composite c hC hD, ⟨c⟩⟩

/-- Two 2-morphisms of a sub-4-category that are composable along a 1-morphism have a
composite in it. -/
theorem exists_two_composite {X Y : BrTensCat k} {C D E : CentralAlg X Y}
    (M : CenteredBimod C D) (N : CenteredBimod D E) (hM : S.two M) (hN : S.two N) :
    ∃ Q : CenteredBimod C E, S.two Q ∧ Nonempty (CenteredBimod.Composite M N Q) := by
  obtain ⟨P, ⟨c⟩⟩ := exists_bimodComposite M.toBimodCatB N.toBimodCatB
  exact ⟨_, S.two_composite (CenteredBimod.Composite.ofBimodComposite M N c) hM hN,
    ⟨CenteredBimod.Composite.ofBimodComposite M N c⟩⟩

/-- Two 2-morphisms of a sub-4-category that are composable along an object have a composite in
it, over any composites of their sources and of their targets. -/
theorem exists_two_hcomposite {X Y Z : BrTensCat k} {C₁ D₁ : CentralAlg X Y}
    {C₂ D₂ : CentralAlg Y Z} {CC DD : CentralAlg X Z} (cC : CentralAlg.Composite C₁ C₂ CC)
    (cD : CentralAlg.Composite D₁ D₂ DD) (M : CenteredBimod C₁ D₁) (N : CenteredBimod C₂ D₂)
    (hM : S.two M) (hN : S.two N) :
    ∃ Q : CenteredBimod CC DD, S.two Q ∧ Nonempty (CenteredBimod.HComposite M N cC cD Q) := by
  obtain ⟨Q, ⟨c⟩⟩ := exists_hcomposite cC cD M N
  exact ⟨Q, S.two_hcomposite c hM hN, ⟨c⟩⟩

end BraidedDualizability.Closure
