/-
Singular chains as chains on maps of the standard simplex, and the front cap product.
-/
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Lemmas.AlgebraicTopology.CapReversal
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TrivialTwist
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TwistedCap

/-!
# Chains on maps of the standard simplex

A singular simplex is a continuous map of the standard simplex, so a finitely supported chain is
a chain on such maps.  This identification commutes with the boundaries and turns capping by front
faces into the cap product of the trivial twist.

## Main results

* `AlgebraicTopology.mapChain`: the identification.
* `AlgebraicTopology.mapChain_boundary`: it commutes with the boundaries.
* `AlgebraicTopology.mapChain_frontCapChain`: capping by front faces becomes the cap product.
-/

open CategoryTheory Simplicial Opposite Finsupp

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- Finitely supported chains as chains on maps of the standard simplex. -/
def mapChain (n : ℕ) : singularChain X n ≃ₗ[ℤ] Canon.TwistedChains X ℤ n :=
  Finsupp.domLCongr (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌))

/-- The chain on maps of a simplex given by a map. -/
theorem mapChain_single (σ : Canon.SingularSimplex X n) (a : ℤ) :
    mapChain n (single (SingularSimplex.ofMap σ) a) = single σ a :=
  (Finsupp.domLCongr_single _ _ _).trans (congrArg (single · a) (Equiv.apply_symm_apply _ _))

/-- Passing to chains on maps commutes with the boundaries. -/
theorem mapChain_boundary (z : singularChain X (n + 1)) :
    mapChain n (singularChainBoundary X (n + 1) z) =
      (Canon.EdgeTwist.trivial X ℤ).boundary n (mapChain (n + 1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s a =>
    obtain ⟨σ, rfl⟩ : ∃ σ, SingularSimplex.ofMap σ = s := ⟨_, SingularSimplex.ofMap_toMap s⟩
    rw [singularChainBoundary_single_succ, mapChain_single, ← Finsupp.smul_single_one σ a,
      map_smul, Canon.EdgeTwist.boundary, linearCombination_single, one_smul, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, SingularSimplex.δ_ofMap, mapChain_single, Canon.trivial_height, Units.val_one,
      mul_one, Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single]
    simp only [smul_eq_mul, mul_one]
    rw [mul_comm a]
    rfl

/-- Chains on maps are the integral chains of the other part of the library with scalars in the integers. -/
theorem mapChain_eq_scalarChain (z : singularChain X n) :
    mapChain n z = Canon.scalarChain ℤ n (otherChainEquiv X n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s a =>
    obtain ⟨σ, rfl⟩ : ∃ σ, SingularSimplex.ofMap σ = s := ⟨_, SingularSimplex.ofMap_toMap s⟩
    rw [mapChain_single, otherChainEquiv_single_ofMap, map_zsmul, Canon.scalarChain_toChain,
      smul_single, smul_eq_mul, mul_one]

/-- Capping by front faces is the cap product on maps of the standard simplex. -/
theorem mapChain_frontCapChain {k p : ℕ} (h : k + p = n) (α : singularCochain X ℤ k)
    (z : singularChain X n) :
    mapChain p (frontCapChain k p n α z) = (Canon.EdgeTwist.trivial X ℤ).cap h
      (fun σ => α (SingularSimplex.ofMap σ)) (mapChain n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s a =>
    obtain ⟨τ, rfl⟩ : ∃ τ, SingularSimplex.ofMap τ = s := ⟨_, SingularSimplex.ofMap_toMap s⟩
    rw [mapChain_single, ← Finsupp.smul_single_one τ a, map_smul, Canon.EdgeTwist.cap_single,
      Canon.EdgeTwist.realize_single, Canon.trivial_height, Units.val_one, frontCapChain,
      linearCombination_single, map_smul]
    simp only [one_smul]
    have key : ∀ {l : ℕ} (f : ⦋l⦌ ⟶ ⦋n⦌) (g : Fin (l + 1) → Fin (n + 1)),
        (∀ i, (f.toOrderHom i : Fin (n + 1)) = g i) →
        (TopCat.toSSet.obj (TopCat.of X)).map f.op (SingularSimplex.ofMap τ) =
          SingularSimplex.ofMap (τ.comp (Canon.affineSimplex (Canon.simplexVertex ∘ g))) :=
      fun f g hfg => SingularSimplex.ext_toMap fun t => by
        rw [SingularSimplex.toMap_ofMap]
        refine congrArg τ ?_
        rw [← funext hfg]
        exact Canon.map_eq_affineSimplex _ t
    have hfront : ∀ i : Fin (k + 1),
        ((frontFace k n).toOrderHom i : Fin (n + 1)) =
          Canon.frontIndex (k := k) (n := n) (by omega) i := fun i =>
      Fin.ext (show min i.val n = i.val from min_eq_left (by have := i.isLt; omega))
    have hback : ∀ i : Fin (p + 1),
        ((backFace p n).toOrderHom i : Fin (n + 1)) = Canon.backIndex (m := p) h i := fun i =>
      Fin.ext (show n - (p - i.val) = k + i.val by have := i.isLt; omega)
    rw [key (frontFace k n) _ hfront, key (backFace p n) _ hback,
      mapChain_single, Finsupp.smul_single_one]

end AlgebraicTopology

end
