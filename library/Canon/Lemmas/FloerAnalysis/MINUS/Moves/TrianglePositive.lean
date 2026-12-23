/-
Holomorphic triangles have non-negative multiplicities at every point off the curves.
-/
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity

/-!
# Positivity in all classes of triangles

For a family of structures of the data of a multi-diagram a class with a holomorphic triangle has
non-negative multiplicity at every point off the three families, whether it avoids the basepoints
or not: the minus complex counts all of these classes.

## Main results

* `FloerAnalysis.MultiAnalyticData.nonneg_of_triangleModuli`: the sign.
-/

open Set HeegaardFloer Manifold3
open scoped Manifold

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n}

/-- Every region of three families holds a marked point. -/
theorem connectedComponentIn_inter_marked_nonempty {p : D.Surface}
    (hp : p ∈ (univ \ (circleSet (D.curve i) ∪ circleSet (D.curve j))) \
      circleSet (D.curve l)) :
    (connectedComponentIn ((univ \ (circleSet (D.curve i) ∪ circleSet (D.curve j))) \
      circleSet (D.curve l)) p ∩ Δ.marked).Nonempty := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hcl : ∀ a, IsClosed (circleSet (D.curve a)) := fun a =>
    isClosed_iUnion_of_finite fun c =>
      (isCompact_range ((D.isCurveFamily_curve a).continuous c)).isClosed
  obtain ⟨q, hqO, hq⟩ := D.dense_compl_curves.inter_open_nonempty _
    ((isOpen_univ.sdiff ((hcl i).union (hcl j))).sdiff (hcl l)).connectedComponentIn
    ⟨p, mem_connectedComponentIn hp⟩
  obtain ⟨m, hm, hmq⟩ := Δ.meetsEveryRegion q hq
  refine ⟨m, ?_, hm⟩
  rw [connectedComponentIn_eq hqO]
  refine connectedComponentIn_mono q (fun x hx => ?_) hmq
  have hoff : ∀ a, x ∉ circleSet (D.curve a) := fun a h => hx (mem_iUnion.2 ⟨a, h⟩)
  exact ⟨⟨trivial, fun h => h.elim (hoff i) (hoff j)⟩, hoff l⟩

variable {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {T : ℝ} {K : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

/-- **Positivity.**  A class with a holomorphic triangle for the data has non-negative
multiplicity at every point off the three families. -/
theorem nonneg_of_triangleModuli
    (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
    {x y v : SymmetricProductSpace D.Surface D.d}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    (hne : (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ).Nonempty) {p : D.Surface}
    (hi : ∀ k, p ∉ range (D.curve i k)) (hj : ∀ k, p ∉ range (D.curve j k))
    (hl : ∀ k, p ∉ range (D.curve l k)) {m : ℤ} (hm : IsTriangleMultiplicity p ψ m) :
    0 ≤ m := by
  obtain ⟨hV, -, hB, -⟩ := Δ.data_conditions
  obtain ⟨u, hu⟩ := hne
  obtain ⟨f, -, hnn, hmult⟩ := HS.exists_nonneg_isTriangleDomain (B := Δ.marked)
    (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) hV hB
    (fun z hz => (hfam.2.1 z ⟨Metric.ball_subset_closedBall hz, fun hzv => by
      simp only [mem_insert_iff, mem_singleton_iff] at hzv
      rcases hzv with rfl | rfl | rfl <;> simp at hz⟩).1.2.2.1 0 (left_mem_Icc.2 zero_le_one))
    (fun _ hq => Δ.connectedComponentIn_inter_marked_nonempty hq) hu
  have hoff : ∀ {a : Fin n}, (∀ k, p ∉ range (D.curve a k)) → p ∉ circleSet (D.curve a) :=
    fun h hp => (mem_iUnion.1 hp).elim h
  rw [(hmult p (hoff hi) (hoff hj) (hoff hl) m).1 hm]
  exact hnn p ⟨⟨trivial, fun h => h.elim (hoff hi) (hoff hj)⟩, hoff hl⟩

end FloerAnalysis.MultiAnalyticData
