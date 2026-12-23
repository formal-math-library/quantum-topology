import Canon.Lemmas.Bordism.FundamentalCycleRel

/-!
# Points of a discrete space in homology

On a discrete space a multiple of a point is homologous to zero relative to the complement of the
point only when it is zero.

* `DefectTQFT.eq_zero_of_homologousRel_zero_of_discrete`: this fact.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite

noncomputable section

namespace DefectTQFT

/-- On a discrete space a boundary vanishes at every point, so a multiple of a point is homologous
to zero relative to the complement of the point only when it is zero. -/
theorem eq_zero_of_homologousRel_zero_of_discrete {A : Type} [TopologicalSpace A]
    [DiscreteTopology A] {σ : (TopCat.toSSet.obj (TopCat.of A)) _⦋0⦌} {x : A}
    {p : stdSimplex ℝ (Fin 1)} (hσ : SingularSimplex.toMap σ p = x) {N : ℤ}
    (h : HomologousRel {x}ᶜ (Finsupp.single σ N) 0) : N = 0 := by
  classical
  obtain ⟨w, u, hu, hw⟩ := h
  have hu0 : u σ = 0 := by
    by_contra h0
    exact (mem_singularChainsIn_iff u).1 hu σ (Finsupp.mem_support_iff.2 h0) p hσ
  have hw0 : singularChainBoundary A 1 w σ = 0 := by
    clear hw
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb, add_zero]
    | single τ c =>
      have hc : ∀ a b : stdSimplex ℝ (Fin 2),
          SingularSimplex.toMap τ a = SingularSimplex.toMap τ b := fun a b => by
        have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
          Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
        exact PreconnectedSpace.constant inferInstance (SingularSimplex.toMap τ).continuous
      have hδ : (TopCat.toSSet.obj (TopCat.of A)).δ (1 : Fin 2) τ =
          (TopCat.toSSet.obj (TopCat.of A)).δ (0 : Fin 2) τ :=
        SingularSimplex.ext_toMap fun q => hc _ _
      rw [singularChainBoundary_single_succ, Fin.sum_univ_two, hδ]
      simp
  have := congrArg (fun z : singularChain A 0 => z σ) hw
  simpa [hw0, hu0] using this

end DefectTQFT

end
