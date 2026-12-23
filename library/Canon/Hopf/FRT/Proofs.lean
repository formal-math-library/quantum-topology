/-
Proof of the statement on the FRT bialgebra of an endomorphism of V ⊗ V.
-/
import Canon.Hopf.FRT.Statements

/-!
# The FRT bialgebra of an arbitrary endomorphism: proof

`FRTBialgebra M` is universal for the relations, so `Bialgebra.FRT.IsUniversal` gives the two
homomorphisms and their axioms.
-/

open scoped TensorProduct

open Bialgebra.FRT

universe u

namespace FRTBialgebra

variable {k : Type u} [Field k] {n : ℕ} {V : Type u} [AddCommGroup V] [Module k V]

/-- The comultiplication and the counit of the FRT algebra of any endomorphism exist, are unique
and satisfy the bialgebra axioms.

Route: the source states the theorem of Faddeev, Reshetikhin and Takhtajan without proof.  It is the
universal property of the presented algebra: products and the unit matrix satisfy the relations
(`Bialgebra.FRT.IsRTT.mul`, `Bialgebra.FRT.isRTT_one`), which gives the two homomorphisms
(`Bialgebra.FRT.IsUniversal.existsUnique_comul`, `Bialgebra.FRT.IsUniversal.existsUnique_counit`);
their axioms hold on the generators (`Bialgebra.FRT.IsUniversal.coalgebra_axioms`). -/
theorem existsUnique_comul_counit_proved (b : Module.Basis (Fin n) k V)
    (R : Module.End k (V ⊗[k] V)) :
    let M : Matrix (Fin n × Fin n) (Fin n × Fin n) k :=
      LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) R
    let HasComulValues := fun Δ : FRTBialgebra M →ₐ[k] FRTBialgebra M ⊗[k] FRTBialgebra M =>
      ∀ i j, Δ (gen M i j) = ∑ l, gen M i l ⊗ₜ[k] gen M l j
    let HasCounitValues := fun ε : FRTBialgebra M →ₐ[k] k =>
      ∀ i j, ε (gen M i j) = if i = j then 1 else 0
    (∃! Δ, HasComulValues Δ) ∧ (∃! ε, HasCounitValues ε) ∧
      ∀ Δ ε, HasComulValues Δ → HasCounitValues ε →
        ∃ C : Coalgebra k (FRTBialgebra M),
          C.comul = Δ.toLinearMap ∧ C.counit = ε.toLinearMap := by
  intro M HasComulValues HasCounitValues
  refine ⟨isUniversal.existsUnique_comul, isUniversal.existsUnique_counit, fun Δ ε hΔ hε => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := isUniversal.coalgebra_axioms Δ ε hΔ hε
  exact ⟨(Bialgebra.ofAlgHom Δ ε h₁ h₂ h₃).toCoalgebra, rfl, rfl⟩

end FRTBialgebra
