/-
A smooth triangulation with numbered vertices is an ordered triangulation in exactly one way.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.TriangulationSign
import Canon.Lemmas.FiniteGauge.CylinderEnds
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Triangulation.BoundarySigns

/-!
# Smooth triangulations with a total order of the vertices

A triangulation of a closed oriented manifold with a total order of its vertices has a sign for each
top simplex, which compares the order with the orientation. So the signs of an ordered triangulation
are no further data: a triangulation of class `C¹` with numbered vertices has exactly one family of
them, in every dimension.

* `DefectTQFT.OrderedTriangulation.existsUnique_toTriangulation_eq_iff`: the statement.
-/

open AlgebraicTopology Module
open scoped Manifold

noncomputable section

namespace DefectTQFT

/-- A fundamental cycle of a closed manifold of dimension zero is the signed sum of the vertices of
every triangulation. -/
private theorem exists_signedChain_eq {X : BordismB.ClosedOrientedManifold 0}
    (T : TriangulationB X.carrier) {y : singularChain X.carrier 0}
    (hy : Manifold.IsFundamentalCycle X.orientation y) :
    ∃ ε : T.Simplex 0 → ℤˣ, T.signedChain ε = y := by
  classical
  have he : ∀ (σ τ : (TopCat.toSSet.obj (TopCat.of X.carrier)).obj (.op (.mk 0))) (q q'),
      SingularSimplex.toMap σ q = SingularSimplex.toMap τ q' → σ = τ := fun σ τ q q' h =>
    SingularSimplex.ext_toMap fun p => by rw [Subsingleton.elim p q, h, Subsingleton.elim q' q]
  have hu : ∀ s : T.Simplex 0, IsUnit (y s.toSSet) := fun s => by
    have h := BordismB.linearCombination_ite_of_isFundamentalCycle X hy
      (SingularSimplex.toMap s.toSSet (stdSimplex.vertex 0))
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single s.toSSet
      (fun σ _ hσ => by rw [if_neg fun h => hσ (he _ _ _ _ h), smul_zero])
      (fun hs => by rw [Finsupp.notMem_support_iff.1 hs, zero_smul]), if_pos rfl, smul_eq_mul,
      mul_one] at h
    rw [h]
    split_ifs <;> simp
  choose ε hε using hu
  refine ⟨ε, Finsupp.ext fun σ => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s : T.Simplex 0, s.toSSet = σ := by
    obtain ⟨d, s, q, -, hs⟩ := T.exists_toSingular_eq_pos
      (SingularSimplex.toMap σ (stdSimplex.vertex 0))
    obtain rfl : d = 0 := by
      have := T.card_le_of_chartedSpace (n := 0) s.2.1
      have := s.2.2
      omega
    exact ⟨s, he _ _ q _ (by rw [TriangulationB.Simplex.toMap_toSSet, hs])⟩
  rw [TriangulationB.signedChain, Finsupp.finsetSum_apply, Finset.sum_eq_single s]
  · rw [Finsupp.single_eq_same, hε]
  · refine fun t _ ht => Finsupp.single_eq_of_ne fun h => ht
      (TriangulationB.Simplex.eq_of_toSingular_eq (b := stdSimplex.vertex 0)
        (y := stdSimplex.vertex 0) (fun i => ?_) ?_)
    · obtain rfl := Fin.fin_one_eq_zero i
      simp
    · rw [← TriangulationB.Simplex.toMap_toSSet, ← TriangulationB.Simplex.toMap_toSSet, h]
  · exact fun h => absurd (Finset.mem_univ s) h

variable {m : ℕ} {X : BordismB.ClosedOrientedManifold m}

/-- **A triangulation of a closed oriented manifold with numbered vertices is an ordered
triangulation in exactly one way**, provided it is of class `C¹`. -/
theorem OrderedTriangulation.existsUnique_toTriangulation_eq_iff (T : TriangulationB X.carrier) :
    (∃! τ : OrderedTriangulation X, τ.toTriangulation = T) ↔ T.IsOfClass (𝓡 m) 1 := by
  refine ⟨fun ⟨τ, h, _⟩ => h ▸ τ.isOfClass, fun hT => ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε, Manifold.IsFundamentalCycle X.orientation (T.signedChain (d := m) ε) := by
    cases m with
    | zero =>
      obtain ⟨y, hy⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace X.orientation
        finrank_euclideanSpace_fin
      obtain ⟨ε, rfl⟩ := exists_signedChain_eq T hy
      exact ⟨ε, hy⟩
    | succ d =>
      exact hT.exists_signedChain_isFundamentalCycle X.orientation finrank_euclideanSpace_fin
  refine ⟨⟨T, hT, ε, hε⟩, rfl, ?_⟩
  rintro ⟨T', hT', ε', hε'⟩ rfl
  obtain rfl : ε' = ε := funext fun s => by
    have h := (OrderedTriangulation.sign_eq_one_iff_isPositiveOrdering ⟨T', hT', ε', hε'⟩ s).trans
      (OrderedTriangulation.sign_eq_one_iff_isPositiveOrdering ⟨T', hT', ε, hε⟩ s).symm
    dsimp only at h
    rcases Int.units_eq_one_or (ε s) with h1 | h1
    · rw [h1, h.2 h1]
    · exact ((Int.units_eq_one_or (ε' s)).resolve_left fun h' => by simp [h.1 h'] at h1).trans
        h1.symm
  rfl

end DefectTQFT
