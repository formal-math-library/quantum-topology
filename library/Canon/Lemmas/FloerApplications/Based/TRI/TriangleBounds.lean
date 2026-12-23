/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleSmallEnergy
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBounds

/-!
# Derivative bounds for holomorphic triangles, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TRI.TriangleBounds`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Complex Metric Set HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

namespace MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)

include Δ in
/-- The symmetric product embeds in a Euclidean space as a target for compactness for every pair
of families. -/
theorem exists_isStripTarget :
    ∃ (N : ℕ) (e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)),
      ∀ i j, i ≠ j → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve i)) e := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨N, e, he, hemb, hinj⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, Fin D.d → ℂ))
      (M := SymmetricProductSpace D.Surface D.d)
  refine ⟨N, e, fun i j hij => ?_⟩
  obtain ⟨N', e', t⟩ := (Δ.pairData i j hij).toNearlySymmetricData.exists_isStripTarget
  exact ⟨he, hemb, hinj, t.isClosed_zero, t.isClosed_one, t.finite_inter, t.straight_zero,
    t.straight_one, t.straight_inter⟩

variable {a b c : Fin n} {T : ℝ} {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
  {Jab Jbc Jac : ι → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {K : ι → FamilySpace.Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK : Continuous K)
  (hfam : ∀ o, IsTriangleFamily (range ∘ D.curve a) (range ∘ D.curve b) (range ∘ D.curve c)
    Δ.marked Δ.nearDiagonal Δ.metric (Jab o) (Jbc o) (Jac o) T (K o))

section Families

include hK hfam in
/-- The families in the chart of the strip, away from the boundary of the upper domain. -/
theorem isLocalStructureFamily_upper (i j : Fin n) :
    IsLocalStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) upperDomain
      fun o (p : ℝ × ℝ) => K o (discChart 1 (p.1 + p.2 * I)) := by
  intro δ hδ
  obtain ⟨J, hJ, hJK⟩ := Δ.exists_structureFamily hK hfam hδ
  refine ⟨J, hJ i j, fun o z hz hzD => hJK o z hz (not_le.1 fun h => ?_)⟩
  have h0 := hzD (mem_closedBall.2 ((dist_comm ((0 : ℝ), (0 : ℝ)) z).trans_le h))
  simp [upperDomain] at h0

include hK hfam in
/-- The families in the chart of the strip, away from the boundary of the lower domain. -/
theorem isLocalStructureFamily_lower (i j : Fin n) :
    IsLocalStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) lowerDomain
      fun o (p : ℝ × ℝ) => K o (discChart 1 (p.1 + p.2 * I)) := by
  intro δ hδ
  obtain ⟨J, hJ, hJK⟩ := Δ.exists_structureFamily hK hfam hδ
  refine ⟨J, hJ i j, fun o z hz hzD => hJK o z hz (not_le.1 fun h => ?_)⟩
  have h0 := hzD (mem_closedBall.2 ((dist_comm ((0 : ℝ), (0 : ℝ)) z).trans_le h))
  simp [lowerDomain] at h0

include hK hfam in
/-- The families in the chart at `-1`, away from the boundary of its domain. -/
theorem isLocalStructureFamily_corner (i j : Fin n) :
    IsLocalStructureFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) cornerDomain
      fun o (p : ℝ × ℝ) => K o (discChart (-I) (p.1 + p.2 * I)) := by
  intro δ hδ
  obtain ⟨J, hJ, hJK⟩ := Δ.exists_structureFamily_corner hK hfam hδ
  refine ⟨J, hJ i j, fun o z hz hzD => hJK o z hz
    (not_le.1 fun h => ?_) (not_le.1 fun h => ?_) ?_⟩
  · have h0 := hzD (mem_closedBall.2 ((dist_comm ((0 : ℝ), (0 : ℝ)) z).trans_le h))
    simp [cornerDomain] at h0
  · have h0 := hzD (mem_closedBall.2 ((dist_comm ((1 : ℝ), (0 : ℝ)) z).trans_le h))
    simp [cornerDomain] at h0
  · exact le_of_lt (show z.2 < 0 from hzD (mem_closedBall_self hδ.le))

end Families

end MultiAnalyticData

end FarFloer.Based
