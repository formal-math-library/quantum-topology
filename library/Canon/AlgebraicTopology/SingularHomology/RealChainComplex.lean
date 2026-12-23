import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Canon.AlgebraicTopology.SingularHomology.GromovNorm

/-!
# The real singular chain complex

The real singular chains `C_k(X)` of a topological space `X` and the singular boundary maps
`∂ : C_{k+1}(X) → C_k(X)` satisfy `∂ ∘ ∂ = 0`. This file assembles them into one object, the real
singular chain complex of `X`, a chain complex of real vector spaces in degrees `k ≥ 0`.

## Main definitions

* `TopCat.realSingularChainComplex X`: the real singular chain complex `C_*(X)`.
-/

open CategoryTheory Simplicial AlgebraicTopology

universe u

noncomputable section

namespace TopCat

variable (X : TopCat.{u})

/-- Two successive singular boundary maps of the real singular chains compose to zero,
`∂ ∘ ∂ = 0`: the boundary maps are the differentials of the alternating face map complex of the
simplicial real vector space of singular chains, on which a map of the simplex category acts
through its action on the singular simplices. -/
theorem realSingularBoundary_comp_succ (n : ℕ) :
    X.realSingularBoundary n ∘ₗ X.realSingularBoundary (n + 1) = 0 := by
  let S : SimplicialObject (ModuleCat.{u} ℝ) :=
    { obj := fun k => ModuleCat.of ℝ ((toSSet.obj X).obj k →₀ ℝ)
      map := fun f => ModuleCat.ofHom (Finsupp.lmapDomain ℝ ℝ ((toSSet.obj X).map f))
      map_id := fun k => by
        ext : 1
        exact Finsupp.lhom_ext' fun σ => LinearMap.ext_ring (by simp)
      map_comp := fun f g => by
        ext : 1
        exact Finsupp.lhom_ext' fun σ => LinearMap.ext_ring (by simp) }
  have hd (k : ℕ) : X.realSingularBoundary k = (AlternatingFaceMapComplex.objD S k).hom := by
    have hsum : X.realSingularBoundary k =
        ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.lmapDomain ℝ ℝ ((toSSet.obj X).δ i) := by
      refine Finsupp.lhom_ext fun σ a => ?_
      simp only [realSingularBoundary, Finsupp.linearCombination_single, LinearMap.sum_apply,
        LinearMap.smul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases Nat.even_or_odd (i : ℕ) with hi | hi <;> simp [hi.neg_one_pow]
    rw [hsum]
    simp only [AlternatingFaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul]
    rfl
  refine LinearMap.ext fun c => ?_
  rw [hd, hd]
  exact congrArg (fun f => f.hom c) (AlternatingFaceMapComplex.d_squared S n)

/-- The real singular chain complex `C_*(X)` of a topological space `X`: the singular chain
complex of `X` with coefficients in `ℝ`, a chain complex of real vector spaces in degrees
`k ≥ 0`. Its degree-`k` term is the space `C_k(X)` of real singular `k`-chains, the real vector
space with a basis indexed by the singular `k`-simplices of `X`, the continuous maps from the
standard `k`-simplex `Δ^k` to `X`. Its differential `C_{k+1}(X) → C_k(X)` is the singular
boundary map, which sends a singular simplex to the alternating sum of its faces.

See more: thurston-gt3m-notes p.136
Convention: the complex is indexed by the natural numbers, so it has no chains in negative degrees; its terms are real vector spaces bundled as objects of `ModuleCat ℝ` in the universe of `X`. -/
def realSingularChainComplex : ChainComplex (ModuleCat.{u} ℝ) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℝ (X.RealSingularChain k))
    (fun _ => ModuleCat.ofHom (X.realSingularBoundary _)) fun _ =>
    ModuleCat.hom_ext (by simpa using X.realSingularBoundary_comp_succ _)

end TopCat
