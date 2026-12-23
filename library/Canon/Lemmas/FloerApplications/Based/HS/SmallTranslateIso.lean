/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.HS.PairData
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleEnergy
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso

/-!
# The domain of a holomorphic triangle, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Set Filter HeegaardFloer Manifold3
open scoped Manifold Topology

noncomputable section

namespace FarFloer.Based.HS

open FloerAnalysis FloerAnalysis.HS

/-- A holomorphic triangle of three families of a multi-diagram has a non-negative domain, which
gives all multiplicities of its class. -/
theorem exists_nonneg_domain_of_mem_triangleModuli {n : ℕ} {D : MultiDiagram n}
    (Δ : MultiAnalyticData D)
    {i j l : Fin n}
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {T : ℝ} {K : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
    {x y v : SymmetricProductSpace D.Surface D.d}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ) :
    ∃ f : D.Surface → ℤ, IsTriangleDomain (D.curve i) (D.curve j) (D.curve l) x y v f ∧
      (∀ p ∈ (univ \ (circleSet (D.curve i) ∪ circleSet (D.curve j))) \ circleSet (D.curve l),
        0 ≤ f p) ∧
      ∀ p, p ∉ circleSet (D.curve i) → p ∉ circleSet (D.curve j) → p ∉ circleSet (D.curve l) →
        ∀ m, IsTriangleMultiplicity p ψ m ↔ m = f p := by
  obtain ⟨hV, -, hB, -⟩ := Δ.data_conditions
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hcl : ∀ a, IsClosed (circleSet (D.curve a)) := fun a =>
    isClosed_iUnion_of_finite fun c =>
      (isCompact_range ((D.isCurveFamily_curve a).continuous c)).isClosed
  have hreg : ∀ p ∈ (univ \ (circleSet (D.curve i) ∪ circleSet (D.curve j))) \
      circleSet (D.curve l), (connectedComponentIn ((univ \ (circleSet (D.curve i) ∪
        circleSet (D.curve j))) \ circleSet (D.curve l)) p ∩ Δ.marked).Nonempty := by
    intro p hp
    obtain ⟨q, hqO, hq⟩ := D.dense_compl_curves.inter_open_nonempty _
      ((isOpen_univ.sdiff ((hcl i).union (hcl j))).sdiff (hcl l)).connectedComponentIn
      ⟨p, mem_connectedComponentIn hp⟩
    obtain ⟨m, hm, hmq⟩ := Δ.meetsEveryRegion q hq
    refine ⟨m, ?_, hm⟩
    rw [connectedComponentIn_eq hqO]
    refine connectedComponentIn_mono q (fun z hz => ?_) hmq
    have hoff : ∀ a, z ∉ circleSet (D.curve a) := fun a h => hz (mem_iUnion.2 ⟨a, h⟩)
    exact ⟨⟨trivial, fun h => h.elim (hoff i) (hoff j)⟩, hoff l⟩
  exact exists_nonneg_isTriangleDomain (B := Δ.marked)
    (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) hV hB
    (fun z hz => (hfam.2.1 z ⟨Metric.ball_subset_closedBall hz, fun hzv => by
      simp only [mem_insert_iff, mem_singleton_iff] at hzv
      rcases hzv with rfl | rfl | rfl <;> simp at hz⟩).1.2.2.1 0 (left_mem_Icc.2 zero_le_one))
    hreg hu

/-- A holomorphic triangle of three families of a multi-diagram in a class that avoids the
basepoints has a non-negative domain that vanishes there. -/
theorem exists_nonneg_domain_of_mem_moduli {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)
    {i j l : Fin n}
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {T : ℝ} {K : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
    {x y v : SymmetricProductSpace D.Surface D.d}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v} (hψ : IsWFreeTriangle D.w ψ)
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ) :
    ∃ f : D.Surface → ℤ, IsTriangleDomain (D.curve i) (D.curve j) (D.curve l) x y v f ∧
      (∀ p ∈ range D.w, f p = 0) ∧
      (∀ p ∈ (univ \ (circleSet (D.curve i) ∪ circleSet (D.curve j))) \ circleSet (D.curve l),
        0 ≤ f p) ∧
      ∀ p, p ∉ circleSet (D.curve i) → p ∉ circleSet (D.curve j) → p ∉ circleSet (D.curve l) →
        ∀ m, IsTriangleMultiplicity p ψ m ↔ m = f p := by
  obtain ⟨f, hf, hnn, hmult⟩ := exists_nonneg_domain_of_mem_triangleModuli Δ hfam hu
  refine ⟨f, hf, ?_, hnn, hmult⟩
  rintro _ ⟨m, rfl⟩
  exact (hψ m _).1 ((hmult _ (D.w_notMem m i) (D.w_notMem m j) (D.w_notMem m l) _).2 rfl)

end FarFloer.Based.HS

end
