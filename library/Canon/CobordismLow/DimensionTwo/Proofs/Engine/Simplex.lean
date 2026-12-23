import Canon.CobordismLow.DimensionTwo.Proofs.Engine.Engine
import Canon.Lemmas.CobordismLow.Generic.SimplexBoundary

/-!
# The engine over a simplex

The space of tuples retracts onto the standard simplex, so the engine applies to families over
the parameters of a simplex, with compact sets of these.

## Main results

* `CobordismLow.DimensionTwo.exists_engine_stdSimplex`: the engine over a simplex.
-/

open Set Filter Function Canon.Bordism MeasureTheory Metric
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo

/-- **The engine over a simplex.** Over the parameters of a simplex a family on lines with null
zeros in an interval becomes valid over a compact set by adding the derivative of a small change
of its primitive, keeping a compact set of valid points. -/
theorem exists_engine_stdSimplex {l : ℕ} {f g : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ}
    (hf : IsSmoothAlongFibres f univ) (hg : Continuous g)
    {V : Set ((ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)))} (hV : IsCompact V)
    (hVv : ∀ q ∈ V, IsValidPoint f g q) {O K : Set (ℝ × stdSimplex ℝ (Fin (l + 1)))}
    (hO : IsCompact O) (hK : IsCompact K) (hKO : K ⊆ interior O) {r R : ℝ} (hr : 0 ≤ r)
    (hrR : r < R)
    (hnull : ∀ z ∈ O, volume {s | s ∈ Icc (-R) R ∧ f (linePoint s z) = 0} = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (h g' : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ)
      (Z : Set ((ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)))),
      IsSmoothAlongFibres h univ ∧ Continuous g' ∧ IsCompact Z ∧
      (∀ q ∈ Z, q.1.1 ∈ Ioo (-R) R ∧ lineParam q ∈ interior O) ∧
      (∀ q ∉ Z, h q = 0 ∧ g' q = g q) ∧ (∀ q, |h q| ≤ ε ∧ ‖fibreDeriv h q‖ ≤ ε) ∧
      ∀ q, q ∈ V ∨ (q.1.1 ∈ Icc (-r) r ∧ lineParam q ∈ K) →
        IsValidPoint (fun q ↦ f q + fibreDeriv h q (1, 0)) g' q := by
  obtain ⟨π, hπ⟩ := exists_retraction_stdSimplex l
  let T := stdSimplex ℝ (Fin (l + 1))
  let up : (ℝ × ℝ) × T → (ℝ × ℝ) × (Fin (l + 1) → ℝ) := fun q ↦ (q.1, q.2.1)
  let upz : ℝ × T → ℝ × (Fin (l + 1) → ℝ) := fun z ↦ (z.1, z.2.1)
  let down : ℝ × (Fin (l + 1) → ℝ) → ℝ × T := fun z ↦ (z.1, π z.2)
  have hup : Continuous up := by fun_prop
  have hupz : Continuous upz := by fun_prop
  have hdown : Continuous down := by fun_prop
  have hemb : Topology.IsClosedEmbedding up :=
    .prodMap .id (isClosed_stdSimplex ℝ (Fin (l + 1))).isClosedEmbedding_subtypeVal
  let f₁ : (ℝ × ℝ) × (Fin (l + 1) → ℝ) → ℝ := fun q ↦ f (q.1, π q.2)
  let g₁ : (ℝ × ℝ) × (Fin (l + 1) → ℝ) → ℝ := fun q ↦ g (q.1, π q.2)
  have hf₁ : IsSmoothAlongFibres f₁ univ := hf.pullback π.continuous
  have hg₁ : Continuous g₁ := hg.comp (by fun_prop)
  have hval : ∀ (F G : (ℝ × ℝ) × T → ℝ) q,
      IsValidPoint (fun q ↦ F (q.1, π q.2)) (fun q ↦ G (q.1, π q.2)) (up q) ↔
        IsValidPoint F G q := fun F G q ↦ by
    simp only [IsValidPoint, up, hπ]
  -- the tuples over the parameters, in a bounded set
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hupz.continuousOn
  let O₁ : Set (ℝ × (Fin (l + 1) → ℝ)) := down ⁻¹' O ∩ closedBall 0 (M + 1)
  have hO₁ : IsCompact O₁ := (isCompact_closedBall _ _).inter_left (hO.isClosed.preimage hdown)
  have hKO₁ : upz '' K ⊆ interior O₁ := by
    rintro _ ⟨z, hz, rfl⟩
    refine interior_maximal (s := O₁) (t := down ⁻¹' interior O ∩ ball 0 (M + 1))
      (inter_subset_inter (preimage_mono interior_subset) ball_subset_closedBall)
      ((isOpen_interior.preimage hdown).inter isOpen_ball) ⟨?_, ?_⟩
    · show (z.1, π z.2.1) ∈ interior O
      rw [hπ]
      exact hKO hz
    · exact mem_ball_zero_iff.2 (by linarith [hM z hz])
  obtain ⟨h₁, g'₁, Z₁, hh₁, hg'₁, hZ₁, hZO, hoff, hsmall, hvalid⟩ := exists_engine hf₁ hg₁
    (hV.image hup) (by
      rintro _ ⟨q, hq, rfl⟩
      exact (hval f g q).2 (hVv q hq))
    hO₁ (hK.image hupz) hKO₁ hr hrR (fun z hz ↦ hnull _ hz.1) hε
  refine ⟨fun q ↦ h₁ (up q), fun q ↦ g'₁ (up q), up ⁻¹' Z₁, hh₁.pullback continuous_subtype_val,
    hg'₁.comp hup, hemb.isCompact_preimage hZ₁, fun q hq ↦ ⟨(hZO _ hq).1, ?_⟩,
    fun q hq ↦ ⟨(hoff _ hq).1, (hoff _ hq).2.trans (by simp only [g₁, up, hπ])⟩,
    fun q ↦ hsmall (up q), fun q hq ↦ ?_⟩
  · refine interior_maximal (s := O) (t := upz ⁻¹' interior O₁) (fun z hz ↦ ?_)
      (isOpen_interior.preimage hupz) (hZO _ hq).2
    have := (interior_subset hz).1
    simpa [down, upz, hπ] using this
  · have hq' : up q ∈ up '' V ∨ ((up q).1.1 ∈ Icc (-r) r ∧ lineParam (up q) ∈ upz '' K) :=
      hq.imp (mem_image_of_mem up) fun h ↦ ⟨h.1, lineParam q, h.2, rfl⟩
    have := hvalid _ hq'
    simp only [IsValidPoint, up, f₁, hπ] at this ⊢
    exact this

end CobordismLow.DimensionTwo
