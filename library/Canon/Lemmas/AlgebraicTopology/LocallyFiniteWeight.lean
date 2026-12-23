/-
Products of singular chains with locally constant functions.
-/
import Canon.Lemmas.AlgebraicTopology.LocallyFiniteLimit
import Canon.Lemmas.Duality.Support
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Products of chains with locally constant functions

The product of a singular chain with a locally constant integral function: each simplex is
multiplied by the value which the function takes on it.  The product commutes with the boundary.

## Main definitions

* `AlgebraicTopology.locallyFiniteWeight m k`: the product with `m` of locally finite chains.
-/

open CategoryTheory Simplicial Opposite Set

universe u

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] (m : LocallyConstant X ℤ) (k : ℕ)

/-- The value of a locally constant function on a singular simplex. -/
def simplexValue {k : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) : ℤ :=
  m (SingularSimplex.toMap s (stdSimplex.vertex 0))

theorem apply_eq_simplexValue {k : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌)
    (t : stdSimplex ℝ (Fin (k + 1))) : m (SingularSimplex.toMap s t) = simplexValue m s := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (k + 1))).isPreconnected
  exact m.apply_eq_of_isPreconnected (isPreconnected_range (SingularSimplex.toMap s).continuous)
    (mem_range_self _) (mem_range_self _)

theorem simplexValue_δ {k : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌) (i : Fin (k + 2)) :
    simplexValue m ((TopCat.toSSet.obj (TopCat.of X)).δ i s) = simplexValue m s := by
  rw [simplexValue, SingularSimplex.toMap_δ_apply, apply_eq_simplexValue]

/-- The product of a finite chain with a locally constant function. -/
def chainWeight : singularChain X k →ₗ[ℤ] singularChain X k :=
  Finsupp.linearCombination ℤ fun s => Finsupp.single s (simplexValue m s)

theorem chainWeight_apply (z : singularChain X k) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) :
    chainWeight m k z s = simplexValue m s * z s := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => rw [map_add, Finsupp.add_apply, hz, hw, Finsupp.add_apply, mul_add]
  | single t a =>
    rw [chainWeight, Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.single_apply,
      Finsupp.single_apply]
    split_ifs with h
    · rw [h, smul_eq_mul, mul_comm]
    · rw [smul_zero, mul_zero]

theorem chainWeight_mem {S : Set X} {z : singularChain X k} (hz : z ∈ singularChainsIn X S k) :
    chainWeight m k z ∈ singularChainsIn X S k :=
  (mem_singularChainsIn_iff _).2 fun s hs => (mem_singularChainsIn_iff _).1 hz s
    (Finsupp.mem_support_iff.2 fun h => Finsupp.mem_support_iff.1 hs (by
      rw [chainWeight_apply, h, mul_zero]))

/-- The boundary of the product is the product with the boundary. -/
theorem succBoundary_chainWeight (z : singularChain X (k + 1)) :
    succBoundary X k (chainWeight m (k + 1) z) = chainWeight m k (succBoundary X k z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, map_add]
  | single s a =>
    rw [chainWeight, Finsupp.linearCombination_single, Finsupp.smul_single, succBoundary,
      singularChainBoundary_single_eq_sum_single, singularChainBoundary_single_eq_sum_single]
    refine Eq.trans ?_ (map_sum (chainWeight m k) _ _).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [chainWeight, Finsupp.linearCombination_single, Finsupp.smul_single]
    rw [simplexValue_δ, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem isProperChainMap_chainWeight : IsProperChainMap (chainWeight m k) :=
  .of_carrier (fun s => range (SingularSimplex.toMap s))
    (fun s => chainWeight_mem m k
      (single_mem_singularChainsIn_of_forall_mem s (fun t => mem_range_self t) 1))
    fun K hK => ⟨K, hK, fun _ ⟨_, ⟨t, ht⟩, h⟩ => ⟨t, ht.symm ▸ h⟩⟩

/-- The **product** of a locally finite chain with a locally constant function. -/
def locallyFiniteWeight : locallyFiniteChains X k →+ locallyFiniteChains X k :=
  extendChainMap (isProperChainMap_chainWeight m k)

theorem locallyFiniteWeight_apply (c : locallyFiniteChains X k)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) :
    (locallyFiniteWeight m k c).1 s = simplexValue m s * c.1 s := by
  classical
  refine (finsum_eq_single _ s fun t ht => ?_).trans ?_
  · rw [chainWeight_apply, Finsupp.single_eq_of_ne ht.symm, mul_zero, mul_zero]
  · rw [chainWeight_apply, Finsupp.single_eq_same, mul_one, mul_comm]

/-- The boundary of the product is the product with the boundary. -/
theorem locallyFiniteBoundary_weight (c : locallyFiniteChains X (k + 1)) :
    locallyFiniteBoundary k (locallyFiniteWeight m (k + 1) c) =
      locallyFiniteWeight m k (locallyFiniteBoundary k c) := by
  rw [locallyFiniteBoundary, locallyFiniteWeight, locallyFiniteWeight, ← extendChainMap_comp,
    ← extendChainMap_comp]
  exact extendChainMap_congr _ _ (LinearMap.ext fun z => succBoundary_chainWeight m k z) c

theorem locallyFiniteWeight_mem {S : Set X} {c : locallyFiniteChains X k}
    (hc : c ∈ locallyFiniteChainsIn S k) : locallyFiniteWeight m k c ∈ locallyFiniteChainsIn S k :=
  extendChainMap_mem _ (fun _ hz => chainWeight_mem m k hz) hc

/-- The part of the product at a point. -/
theorem HomologousAt.weight {c : locallyFiniteChains X k} {z : singularChain X k} {x : X}
    (h : HomologousAt c z x) : HomologousAt (locallyFiniteWeight m k c) (m x • z) x := by
  obtain ⟨w, hw, hwz⟩ := h
  refine ⟨m x • w, fun s hs => ?_, hwz.zsmul (m x)⟩
  obtain ⟨t, ht⟩ := hs
  rw [locallyFiniteWeight_apply, Finsupp.smul_apply, smul_eq_mul, hw s ⟨t, ht⟩,
    ← apply_eq_simplexValue m s t, mem_singleton_iff.1 ht]

end AlgebraicTopology
