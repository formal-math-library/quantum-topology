/-
Twisted homology of a space made of disjoint copies.
-/
import Canon.Lemmas.CassonGordon.Twisted.Complex
import Canon.Lemmas.CassonGordon.Twisted.Cover
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Twisted homology of a space made of disjoint copies

Maps carry twisted boundaries to twisted boundaries.  A simplex in a compact space made of
finitely many disjoint copies of another lies in one copy, so the twisted homology of the space is
torsion when that of each copy is.

## Main results

* `Knot.CassonGordon.twistedBoundary_mapDomain`: naturality.
* `Knot.CassonGordon.exists_smul_mem_range_of_components`: torsion from the copies.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex

noncomputable section

namespace Knot.CassonGordon

variable {S N : Type} [TopologicalSpace S] [TopologicalSpace N] {R : Type*} [CommRing R]

/-- **Maps carry twisted boundaries to twisted boundaries.** -/
theorem twistedBoundary_mapDomain (f : C(N, S)) (u : singularCochain S R 1) (n : ℕ)
    (c : (TopCat.toSSet.obj (TopCat.of N)) _⦋n⦌ →₀ R) :
    twistedBoundary u n (Finsupp.mapDomain (singularSimplexMap n f) c) =
      Finsupp.mapDomain (singularSimplexMap (n - 1) f)
        (twistedBoundary (fun e => u (singularSimplexMap 1 f e)) n c) := by
  cases n with
  | zero => simp [twistedBoundary]
  | succ n =>
    rw [← Finsupp.lmapDomain_apply R R, ← Finsupp.lmapDomain_apply R R]
    refine LinearMap.congr_fun (Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_)
      (f := twistedBoundary u (n + 1) ∘ₗ Finsupp.lmapDomain R R (singularSimplexMap (n + 1) f))
      (g := Finsupp.lmapDomain R R (singularSimplexMap (n + 1 - 1) f) ∘ₗ
        twistedBoundary (fun e => u (singularSimplexMap 1 f e)) (n + 1)) c
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, twistedBoundary, Finsupp.linearCombination_single, one_smul]
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum]
    simp only [Finsupp.mapDomain_smul, Finsupp.mapDomain_single, δ_singularSimplexMap]
    rfl

/-- **Torsion from the copies.** -/
theorem exists_smul_mem_range_of_components [IsDomain R] [CompactSpace N] [T2Space S]
    {ι : Type*} [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι] (g : ι → C(N, S))
    (hinj : Function.Injective fun x : ι × N => g x.1 x.2)
    (hsurj : Function.Surjective fun x : ι × N => g x.1 x.2) (u : singularCochain S R 1) (n : ℕ)
    (htor : ∀ j, ∀ c ∈ LinearMap.ker
      (twistedBoundary (fun e => u (singularSimplexMap 1 (g j) e)) n),
      ∃ s : R, s ≠ 0 ∧ s • c ∈ LinearMap.range
        (twistedBoundary (fun e => u (singularSimplexMap 1 (g j) e)) (n + 1)))
    {c : (TopCat.toSSet.obj (TopCat.of S)) _⦋n⦌ →₀ R}
    (hc : c ∈ LinearMap.ker (twistedBoundary u n)) :
    ∃ s : R, s ≠ 0 ∧ s • c ∈ LinearMap.range (twistedBoundary u (n + 1)) := by
  classical
  have hcont : Continuous fun x : ι × N => g x.1 x.2 :=
    continuous_prod_of_discrete_left.2 fun j => (g j).continuous
  let Φ : ι × N ≃ₜ S := hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩)
  -- every simplex lies in one copy
  have hfac : ∀ σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋n⦌,
      ∃ (j : ι) (τ : (TopCat.toSSet.obj (TopCat.of N)) _⦋n⦌),
        singularSimplexMap n (g j) τ = σ := by
    intro σ
    have : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
    let pr : C(S, ι × N) := (Φ.symm : C(S, ι × N))
    refine ⟨(pr (toMap σ (stdSimplex.vertex 0))).1,
      singularSimplexMap n ((ContinuousMap.snd).comp pr) σ, ext_toMap fun t => ?_⟩
    have hj : (pr (toMap σ (stdSimplex.vertex 0))).1 = (pr (toMap σ t)).1 :=
      PreconnectedSpace.constant inferInstance
        (continuous_fst.comp (pr.continuous.comp (toMap σ).continuous))
    rw [toMap_singularSimplexMap, toMap_singularSimplexMap, hj]
    exact Φ.apply_symm_apply _
  -- a chain is a sum of chains of the copies
  obtain ⟨d, rfl⟩ : ∃ d : ι → ((TopCat.toSSet.obj (TopCat.of N)) _⦋n⦌ →₀ R),
      ∑ j, Finsupp.mapDomain (singularSimplexMap n (g j)) (d j) = c := by
    clear hc
    induction c using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨⟨d, hd⟩, e, he⟩ := hx, hy
      exact ⟨d + e, by simp [Finsupp.mapDomain_add, Finset.sum_add_distrib, hd, he]⟩
    | single σ r =>
      obtain ⟨j, τ, rfl⟩ := hfac σ
      refine ⟨Pi.single j (Finsupp.single τ r), ?_⟩
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi])
          (fun h => absurd (Finset.mem_univ _) h),
        Pi.single_eq_same, Finsupp.mapDomain_single]
  have hcyc : ∀ j, d j ∈ LinearMap.ker
      (twistedBoundary (fun e => u (singularSimplexMap 1 (g j) e)) n) := fun j => by
    refine LinearMap.mem_ker.2 (Finsupp.ext fun τ => ?_)
    have h := DFunLike.congr_fun (LinearMap.mem_ker.1 hc) (singularSimplexMap (n - 1) (g j) τ)
    simp only [map_sum, twistedBoundary_mapDomain, Finsupp.finsetSum_apply, Finsupp.coe_zero,
      Pi.zero_apply] at h
    rw [Finset.sum_eq_single j (fun i _ hi => Finsupp.mapDomain_of_notMem_range _ _ ?_)
      (fun h => absurd (Finset.mem_univ _) h)] at h
    · rwa [Finsupp.mapDomain_apply (singularSimplexMap_injective (n - 1)
        fun x y hxy => (Prod.ext_iff.1 (hinj (a₁ := (j, x)) (a₂ := (j, y)) hxy)).2)] at h
    · rintro ⟨τ', h'⟩
      refine hi (Prod.ext_iff.1 (hinj (a₁ := (i, toMap τ' (stdSimplex.vertex 0)))
        (a₂ := (j, toMap τ (stdSimplex.vertex 0))) ?_)).1
      have h'' := congrArg (fun σ => toMap σ (stdSimplex.vertex 0)) h'
      simpa only [toMap_singularSimplexMap, ContinuousMap.comp_apply] using h''
  choose s hs hmem using fun j => htor j (d j) (hcyc j)
  refine ⟨∏ j, s j, Finset.prod_ne_zero_iff.2 fun j _ => hs j, ?_⟩
  rw [Finset.smul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨w, hw⟩ := hmem j
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_smul, ← Finsupp.mapDomain_smul (s j)]
  refine Submodule.smul_mem _ _ ⟨Finsupp.mapDomain (singularSimplexMap (n + 1) (g j)) w, ?_⟩
  rw [twistedBoundary_mapDomain]
  exact congrArg (Finsupp.mapDomain _) hw

end Knot.CassonGordon
