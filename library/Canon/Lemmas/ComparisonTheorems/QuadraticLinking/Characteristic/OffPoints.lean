/-
Cup products of cocycles of which one is a coboundary off finitely many points.
-/
import Canon.Lemmas.EulerStructure.Correspondence.Linked
import Canon.Lemmas.Manifold.SpincFour.Existence.SmallTuples
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Cup products with a cocycle that is a coboundary off finitely many points

On a closed manifold let the 2-cocycle `D` be a coboundary on the small simplices off any
neighbourhood of a finite set.  Every 2-cocycle `φ` is cohomologous to one that vanishes near the
finite set, so `φ ⌣ D` vanishes on every 4-cycle.

## Main results

* `ComparisonTheorems.QuadraticLinking.exists_isVanishingOn_sub_coboundary`: vanishing near the points.
* `ComparisonTheorems.QuadraticLinking.linearCombination_cochainCup_eq_zero_of_off_points`: the product.
-/

open Set Metric AlgebraicTopology CechDeRham
open scoped Manifold Topology

noncomputable section

namespace ComparisonTheorems.QuadraticLinking

section Vanishing

variable {X A : Type} [TopologicalSpace X] [AddCommGroup A] {k : ℕ}
  {φ : singularCochain X A (k + 1)}

/-- On a contractible subset a cocycle of positive degree is the coboundary of a cochain that
vanishes on the simplices outside. -/
theorem exists_isVanishingOn_sub_extendByZero {S : Set X} [ContractibleSpace S]
    (hφ : φ ∈ singularCocyclesB ℤ X A (k + 1)) : ∃ χ : singularCochain S A k,
      IsVanishingOn (φ - singularCoboundary ℤ X A k (extendByZero S χ)) S := by
  have := subsingleton_singularCohomology_of_contractibleSpace ℤ S A k.succ_ne_zero
  obtain ⟨χ, hχ⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
    (Subsingleton.elim (α := singularCohomologyB ℤ S A (k + 1)) (Submodule.Quotient.mk
      (singularCocycleMap ℤ A (k + 1) (subsetInclusion S) ⟨φ, hφ⟩)) 0))
  refine ⟨χ, fun σ hσ => ?_⟩
  have e : singularCochainMap ℤ A k (subsetInclusion S) (extendByZero S χ) = χ :=
    funext fun τ => extendByZero_singularSimplexMap χ τ
  have h := congrFun hχ (restrictSimplex σ hσ)
  rw [← e, ← singularCochainMap_singularCoboundary] at h
  rw [← singularSimplexMap_restrictSimplex σ hσ]
  exact sub_eq_zero.2 h.symm

/-- **Vanishing near finitely many points**: a cocycle of positive degree of a manifold is
cohomologous to one that vanishes near the points of a finite set. -/
theorem exists_isVanishingOn_sub_coboundary {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [T2Space X] {P : Set X} (hP : P.Finite) (hφ : φ ∈ singularCocyclesB ℤ X A (k + 1)) :
    ∃ b : singularCochain X A k, ∀ p ∈ P, ∃ B, IsOpen B ∧ p ∈ B ∧
      IsVanishingOn (φ - singularCoboundary ℤ X A k b) B := by
  classical
  obtain ⟨U, hU, hd⟩ := hP.t2_separation
  choose B hB hpB hBU hBc using fun p : X => VectorFieldTrace.exists_isOpen_contractibleSpace
    (I := 𝓡 n) ((hU p).2.mem_nhds (hU p).1)
  choose χ hχ using fun p : X => exists_isVanishingOn_sub_extendByZero (S := B p) hφ
  refine ⟨∑ p ∈ hP.toFinset, extendByZero (B p) (χ p), fun q hq => ⟨B q, hB q, hpB q, ?_⟩⟩
  rw [← Finset.add_sum_erase _ _ (hP.mem_toFinset.2 hq), map_add, ← sub_sub]
  refine (hχ q).sub (IsVanishingOn.singularCoboundary ℤ ?_)
  refine Finset.sum_induction _ (fun ψ => IsVanishingOn ψ (B q)) (fun _ _ h h' => h.add h')
    (isVanishingOn_zero _ _) fun p hp σ hσ => dif_neg fun h => ?_
  obtain ⟨hpq, hpP⟩ := Finset.mem_erase.1 hp
  exact Set.disjoint_left.1 (hd (hP.mem_toFinset.1 hpP) hq hpq)
    (hBU p (h (stdSimplex.vertex 0))) (hBU q (hσ (stdSimplex.vertex 0)))

end Vanishing

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [CompactSpace M] [T2Space M] {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- **The product**: if the cocycle `D` is a coboundary on the small simplices off every
neighbourhood of a finite set, its product with every cocycle vanishes on every cycle. -/
theorem linearCombination_cochainCup_eq_zero_of_off_points (R : Retract n M) {P : Set M}
    (hP : P.Finite) (m : A →ₗ[ℤ] B →ₗ[ℤ] C) {φ : singularCochain M A 2} {D : singularCochain M B 2}
    (hφ : φ ∈ singularCocyclesB ℤ M A 2) (hD : D ∈ singularCocyclesB ℤ M B 2)
    (h : ∀ V : Set M, IsOpen V → P ⊆ V → ∃ δ, 0 < δ ∧ ∃ E : singularCochain M B 1,
      ∀ σ, R.IsSmallSimplex δ σ → (∀ t, SingularSimplex.toMap σ t ∉ V) →
        D σ = singularCoboundary ℤ M B 1 E σ)
    {z : singularChain M (2 + 2)} (hz : singularChainBoundary M (2 + 2) z = 0) :
    Finsupp.linearCombination ℤ (cochainCup m 2 2 φ D) z = 0 := by
  obtain ⟨b, hb⟩ := exists_isVanishingOn_sub_coboundary (n := n) hP hφ
  choose! U hU hpU hvan using hb
  set φ' := φ - singularCoboundary ℤ M A 1 b with hφ'
  have hbc : singularCoboundary ℤ M A 1 b ∈ singularCoboundariesB ℤ M A 2 :=
    mem_singularCoboundaries_succ_iff.2 ⟨b, rfl⟩
  have hφ'c : φ' ∈ singularCocyclesB ℤ M A 2 :=
    Submodule.sub_mem _ hφ (mem_singularCocycles_of_mem_singularCoboundaries ℤ M A _ hbc)
  have hzero : ∀ {ψ : singularCochain M C (2 + 2)},
      ψ ∈ singularCoboundariesB ℤ M C (2 + 2) → Finsupp.linearCombination ℤ ψ z = 0 := by
    rintro _ hψ
    obtain ⟨ζ, rfl⟩ := mem_singularCoboundaries_succ_iff.1 hψ
    rw [linearCombination_singularCoboundary_eq, hz, map_zero]
  obtain ⟨ε, hε, hε0⟩ : ∃ ε, (∀ p ∈ P, R.emb ⁻¹' ball (R.emb p) (2 * ε) ⊆ U p) ∧ 0 < ε := by
    refine (((Filter.eventually_all_finite hP).2 fun p hp => ?_).and
      self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
    obtain ⟨r, hr, hrU⟩ := (nhds_basis_ball.comap R.emb).mem_iff.1
      ((R.smooth_emb.continuous.isClosedEmbedding R.injective).nhds_eq_comap p ▸
        (hU p hp).mem_nhds (hpU p hp))
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with s hs
    exact (preimage_mono (ball_subset_ball (by linarith [hs.2]))).trans hrU
  obtain ⟨δ, hδ, E, hE⟩ := h (⋃ p ∈ P, R.emb ⁻¹' ball (R.emb p) ε)
    (isOpen_biUnion fun p _ => isOpen_ball.preimage R.smooth_emb.continuous)
    fun p hp => mem_biUnion hp (mem_ball_self hε0)
  obtain ⟨z', hs, -, a, ha⟩ := R.exists_small_cycle (k := 3) (lt_min hδ hε0) hz
  have hEc : singularCoboundary ℤ M B 1 E ∈ singularCoboundariesB ℤ M B 2 :=
    mem_singularCoboundaries_succ_iff.2 ⟨E, rfl⟩
  have hψc : cochainCup m 2 2 φ' (D - singularCoboundary ℤ M B 1 E) ∈
      singularCocyclesB ℤ M C (2 + 2) :=
    cochainCup_mem_singularCocycles m hφ'c (Submodule.sub_mem _ hD
      (mem_singularCocycles_of_mem_singularCoboundaries ℤ M B _ hEc))
  have hsmall : Finsupp.linearCombination ℤ
      (cochainCup m 2 2 φ' (D - singularCoboundary ℤ M B 1 E)) z' = 0 := by
    rw [Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun σ hσ => smul_eq_zero_of_right _ ?_
    have hσs := hs σ hσ
    rw [cochainCup_apply]
    by_cases hV : ∀ t, SingularSimplex.toMap
        ((TopCat.toSSet.obj (TopCat.of M)).map (backFace 2 (2 + 2)).op σ) t ∉
          ⋃ p ∈ P, R.emb ⁻¹' ball (R.emb p) ε
    · rw [Pi.sub_apply, ← hE _ ((hσs.map _).mono (min_le_left _ _)) hV, sub_self, map_zero]
    · push Not at hV
      obtain ⟨t, ht⟩ := hV
      obtain ⟨p, hp, hpt⟩ := mem_iUnion₂.1 ht
      rw [hvan p hp _ fun s => hε p hp ?_]
      · simp
      · rw [SingularSimplex.toMap_map_op_apply] at hpt ⊢
        have h1 := hσs (stdSimplex.map (frontFace 2 (2 + 2)).toOrderHom s)
          (stdSimplex.map (backFace 2 (2 + 2)).toOrderHom t)
        have h2 := dist_triangle (R.emb (SingularSimplex.toMap σ
          (stdSimplex.map (frontFace 2 (2 + 2)).toOrderHom s))) (R.emb (SingularSimplex.toMap σ
          (stdSimplex.map (backFace 2 (2 + 2)).toOrderHom t))) (R.emb p)
        refine mem_ball.2 (h2.trans_lt ?_)
        linarith [min_le_right δ ε, mem_ball.1 (mem_preimage.1 hpt)]
  have h1 := hzero (cochainCup_mem_singularCoboundaries_left m hbc hD)
  have h2 := hzero (cochainCup_mem_singularCoboundaries_right m hφ'c hEc)
  have h3 := linearCombination_singularCoboundary_eq (R := ℤ) (2 + 2)
    (cochainCup m 2 2 φ' (D - singularCoboundary ℤ M B 1 E)) a
  rw [mem_singularCocycles_iff.1 hψc, Finsupp.linearCombination_zero, LinearMap.zero_apply, ha,
    map_sub, hsmall, zero_sub, map_sub, linearCombination_sub_fun, h2, sub_zero, hφ', map_sub,
    LinearMap.sub_apply, linearCombination_sub_fun, h1, sub_zero] at h3
  exact neg_eq_zero.1 h3.symm

end ComparisonTheorems.QuadraticLinking

end
