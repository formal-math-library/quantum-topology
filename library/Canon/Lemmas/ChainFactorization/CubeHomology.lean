import Canon.ChainFactorization.CollarAlgebra
import Canon.Lemmas.ChainFactorization.FramedDiskAlgebras

/-!
# Factorization homology by cubes

Algebras over framed disks are algebras over the little cubes.  So factorization homology, the left
adjoint of restriction to framed disks, is the left adjoint of restriction to the unions of cubes.

## Main results

* `RefinedNotions.isFactorizationHomology_iff`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat FactorizationHomology
open ChainFactorization

namespace RefinedNotions

variable {n : ℕ} {V : SSet.{1}}

/-- **Factorization homology is the left adjoint of restriction to the unions of cubes** and their
rectilinear embeddings. -/
theorem isFactorizationHomology_iff {q : V ⟶ NFin.{1}} [InnerFibration q]
    {G : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) q : SSet.{1})} :
    IsFactorizationHomology q G ↔ FurtherTheory.SetHomology.IsFactorizationHomology q G := by
  have hC : Quasicategory (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) := inferInstance
  have hF : Quasicategory (FunTensor (framedDisks.proj n) q : SSet.{1}) := inferInstance
  constructor
  · rintro ⟨E, S, _, hD, hE, hS, adj⟩
    exact ⟨S ≫ E, hC, hD, framedDisks_restriction_comp hE hS, (nonempty_adjunction_comp_iff hF hC hD
      (isEquivalence_framedDisks_restriction hE) G S).1 adj⟩
  · rintro ⟨R, _, hD, hR, adj⟩
    obtain ⟨E, S, hE, hS⟩ := exists_framedDisks_restrictions n q
    have h : S ≫ E = R := (cancel_mono (FunTensor (cubeFamilies.proj.{1} n) q).ι).1
      ((framedDisks_restriction_comp hE hS).trans hR.symm)
    exact ⟨E, S, hF, hD, hE, hS, (nonempty_adjunction_comp_iff hF hC hD
      (isEquivalence_framedDisks_restriction hE) G S).2 (h ▸ adj)⟩

end RefinedNotions
