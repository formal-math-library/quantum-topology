/-
Residue ranks under a change of the names of the vertices.
-/
import Canon.Lemmas.Cluster.ResidueRank.Defs
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Residue ranks under an equivalence of the vertices

## Main results

* `Cluster.ResidueRank.rank_reindex`: the rank does not depend on the names of the vertices.
* `Cluster.ResidueRank.graphRank_reindex`: neither does the rank of a graph.
-/

noncomputable section

open MvPolynomial

namespace Cluster.ResidueRank

variable (K : Type*) [CommRing K] {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)

/-- The variables at renamed vertices. -/
def varEquiv (β : κ → ℕ) : Var (β ∘ e) ≃ Var β :=
  Equiv.sigmaCongrLeft (β := fun k => Fin (β k)) e

omit [Fintype ι] [Fintype κ] in
/-- The variables at renamed vertices, on a variable. -/
@[simp]
theorem varEquiv_apply (β : κ → ℕ) (k : ι) (a : Fin (β (e k))) :
    varEquiv e β ⟨k, a⟩ = ⟨e k, a⟩ := rfl

/-- The product of the differences at renamed vertices. -/
theorem rename_blockDiscriminant (β : κ → ℕ) :
    rename (varEquiv e β) (blockDiscriminant K (β ∘ e)) = blockDiscriminant K β := by
  rw [blockDiscriminant, map_prod, blockDiscriminant]
  refine Fintype.prod_equiv e _ _ fun k => ?_
  simp only [map_prod, map_sub, rename_X]
  rfl

omit [Fintype ι] [Fintype κ] in
/-- The symmetric polynomials at renamed vertices. -/
theorem rename_mem_blockSymmetric_iff (β : κ → ℕ) (p : MvPolynomial (Var (β ∘ e)) K) :
    rename (varEquiv e β) p ∈ blockSymmetric K β ↔ p ∈ blockSymmetric K (β ∘ e) := by
  constructor
  · intro h f
    apply rename_injective _ (varEquiv e β).injective
    obtain ⟨g, hg⟩ : ∃ g : ∀ k, Equiv.Perm (Fin (β k)), ∀ i, g (e i) = f i :=
      ⟨(Equiv.piCongrLeft (fun k => Equiv.Perm (Fin (β k))) e) f, fun i =>
        Equiv.piCongrLeft_apply_apply (fun k => Equiv.Perm (Fin (β k))) e f i⟩
    conv_rhs => rw [← h g]
    rw [rename_rename, rename_rename]
    congr 2
    funext ⟨i, a⟩
    simp [hg]
  · intro h g
    conv_rhs => rw [← h fun i => g (e i)]
    rw [rename_rename, rename_rename]
    rfl

/-- The residue at renamed vertices. -/
theorem residue_rename (γ : κ → ℤ) (β : κ → ℕ) (w p : MvPolynomial (Var (β ∘ e)) K) :
    residue K γ β (rename (varEquiv e β) w) (rename (varEquiv e β) p) =
      residue K (γ ∘ e) (β ∘ e) w p := by
  have hiff : (∀ v : Var (β ∘ e), 0 < (γ ∘ e) v.1) ↔ ∀ v : Var β, 0 < γ v.1 := by
    rw [← (varEquiv e β).forall_congr_right (q := fun v => 0 < γ v.1)]
    exact forall_congr' fun ⟨i, a⟩ => by simp
  simp only [residue, hiff]
  split_ifs with h
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, lcoeff_apply]
    rw [← rename_blockDiscriminant K e β, ← map_mul, ← map_mul,
      show (Finsupp.equivFunOnFinite.symm fun v : Var β => (γ v.1 - 1).toNat) =
        Finsupp.mapDomain (varEquiv e β)
          (Finsupp.equivFunOnFinite.symm fun v : Var (β ∘ e) => ((γ ∘ e) v.1 - 1).toNat) from
        Finsupp.ext fun v => by
          obtain ⟨⟨i, a⟩, rfl⟩ := (varEquiv e β).surjective v
          rw [Finsupp.mapDomain_apply (varEquiv e β).injective]
          simp,
      coeff_rename_mapDomain _ (varEquiv e β).injective]
  · rfl

/-- **The rank does not depend on the names of the vertices.** -/
theorem rank_reindex (γ : κ → ℤ) (β : κ → ℕ) (w : MvPolynomial (Var (β ∘ e)) K) :
    rank K γ β (rename (varEquiv e β) w) = rank K (γ ∘ e) (β ∘ e) w := by
  let r := renameEquiv K (varEquiv e β)
  have hmap : (blockSymmetric K (β ∘ e)).map r.toAlgHom = blockSymmetric K β := by
    ext p
    obtain ⟨p, rfl⟩ := r.surjective p
    simp [r, Subalgebra.mem_map, rename_mem_blockSymmetric_iff,
      (rename_injective (varEquiv e β) (varEquiv e β).injective).eq_iff]
  let s : blockSymmetric K (β ∘ e) ≃ₗ[K] blockSymmetric K β :=
    ((r.subalgebraMap (blockSymmetric K (β ∘ e))).trans
      (Subalgebra.equivOfEq _ _ hmap)).toLinearEquiv
  have hs : ∀ p, ((s p : blockSymmetric K β) : MvPolynomial (Var β) K) =
      rename (varEquiv e β) (p : MvPolynomial (Var (β ∘ e)) K) := fun p => rfl
  have hpair : pairing K (γ ∘ e) (β ∘ e) w =
      s.dualMap.toLinearMap ∘ₗ pairing K γ β (rename (varEquiv e β) w) ∘ₗ s.toLinearMap := by
    refine LinearMap.ext fun p => LinearMap.ext fun p' => ?_
    simp [pairing, hs, ← map_mul, residue_rename]
  rw [rank, rank, hpair, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top]
  exact (s.dualMap.finrank_map_eq _).symm

/-- **The rank of a graph does not depend on the names of the vertices.** -/
theorem graphRank_reindex (E : Finset (ι × ι)) (γ : κ → ℤ) (β : κ → ℕ) :
    graphRank K (E.map (e.prodCongr e).toEmbedding) γ β = graphRank K E (γ ∘ e) (β ∘ e) := by
  rw [graphRank, graphRank, ← rank_reindex K e γ β]
  congr 1
  simp [linkWeight, Finset.prod_map]
  rfl

end Cluster.ResidueRank
