import Canon.Hopf.FDRep
import Canon.Lemmas.QuantumGroup.HighestWeight.Simple
import Canon.Lemmas.QuantumGroup.HighestWeight.TopWeight

/-!
# Irreducible representations of a quantum group are determined by their highest weight

Let `q` not be a root of unity.  Two irreducible finite-dimensional representations of a quantum
group of finite type with highest weight vectors of the same weight are isomorphic.
-/

open CategoryTheory QuantumGroup

namespace ComplementaryLemmas.QuantumFundamental

variable {I : Type*} [Fintype I] {C : CartanDatum I} {K : Type*} [Field K] {q : Kˣ}

/-- An irreducible representation with a highest weight vector is the simple quotient of the Verma
module of its weight. -/
theorem nonempty_equiv_simpleModule (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hC : C.IsFiniteType)
    (M : Hopf.FDRep K (Uq K q (RootDatum.rootLattice C)))
    (hM : ∀ W : Submodule K M.V, W ≠ ⊥ → (∀ a, ∀ w ∈ W, M.ρ a w ∈ W) → W = ⊤) (x : I → ℤ)
    {v : M.V} (hv : v ≠ 0) (hE : ∀ i, M.ρ (Uq.E K q _ i) v = 0)
    (hK : ∀ i, M.ρ (Uq.K K q _ (Finsupp.single i 1)) v = ((q ^ (C.d i * x i) : Kˣ) : K) • v) :
    Nonempty (RepModule M.ρ ≃ₗ[Uq K q (RootDatum.rootLattice C)]
      SimpleModule q (RootDatum.rootLattice C) (C.weight x)) := by
  have hn : Nontrivial (RepModule M.ρ) := ⟨⟨v, 0, hv⟩⟩
  have hs : IsSimpleModule (Uq K q (RootDatum.rootLattice C)) (RepModule M.ρ) :=
    { eq_bot_or_eq_top := fun N => or_iff_not_imp_left.2 fun h =>
        (Submodule.restrictScalars_eq_top_iff K ..).1 (hM (N.restrictScalars K)
          (fun h0 => h ((Submodule.restrictScalars_eq_bot_iff K ..).1 h0))
          fun a w hw => N.smul_mem a hw) }
  exact QuantumGroup.nonempty_equiv_simpleModule
    (Uq.serreDatum_wt_ne_one hq (LatticeDatum.separates_rootLattice _ hC))
    (v := RepModule.of M.ρ v) ⟨hv, mem_weightSpace_of_single fun i => by
      rw [CartanDatum.weight_single, one_mul]
      exact hK i, hE⟩

end ComplementaryLemmas.QuantumFundamental
