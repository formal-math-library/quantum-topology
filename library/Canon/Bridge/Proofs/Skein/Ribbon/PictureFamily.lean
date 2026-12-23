import Canon.Bridge.Proofs.Skein.Ribbon.PictureUnique
import Canon.RibbonGraph.Family

/-!
# Two pictures in one chart are joined by a family of diagrams

The liftings of one graph to a chart form a convex set, so the diagrams of two of them are the
ends of a smooth family of diagrams inside the chart.

## Main results

* `RibbonSkein.OtherBridge.Lift.exists_family`: the family between two lifts.
* `RibbonSkein.OtherBridge.exists_family_of_pictures`: two pictures of one graph are drawn by
  the ends of a family.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour)
open RibbonGraphB (det3 unitSquare Diagram Boundary)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : SpaceChart o}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}

namespace Lift

variable (L L' : Lift φ T)

/-- The mixture of two lifts with the weights `1 - τ` and `τ`. -/
def mix {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : Lift φ T where
  strand e t := (1 - τ) • L.strand e t + τ • L'.strand e t
  framing e t := (1 - τ) • L.framing e t + τ • L'.framing e t
  plaque c q := (1 - τ) • L.plaque c q + τ • L'.plaque c q
  strand_contDiff e :=
      ((L.strand_contDiff e).const_smul _).add ((L'.strand_contDiff e).const_smul _)
  framing_contDiff e :=
    ((L.framing_contDiff e).const_smul _).add ((L'.framing_contDiff e).const_smul _)
  plaque_contDiff c :=
      ((L.plaque_contDiff c).const_smul _).add ((L'.plaque_contDiff c).const_smul _)
  periodic i :=
    ⟨fun t => by simp only [(L.periodic i).1 t, (L'.periodic i).1 t],
      fun t => by simp only [(L.periodic i).2 t, (L'.periodic i).2 t]⟩
  strand_eq e t ht := by
    rw [L.strand_eq e t ht, L'.strand_eq e t ht, ← add_smul, sub_add_cancel, one_smul]
  positive e t ht := by
    have hd : deriv (fun t => (1 - τ) • L.strand e t + τ • L'.strand e t) t =
        deriv (L.strand e) t ∧ deriv (L'.strand e) t = deriv (L.strand e) t := by
      have hs : ∀ s ∈ T.1.domain e, L'.strand e s = L.strand e s := fun s hs => by
        rw [L'.strand_eq e s hs, L.strand_eq e s hs]
      have hu := uniqueDiffOn_domain e t ht
      have h₂ : deriv (L'.strand e) t = deriv (L.strand e) t := by
        rw [← ((L'.strand_contDiff e).differentiable (by simp) t).derivWithin hu,
          ← ((L.strand_contDiff e).differentiable (by simp) t).derivWithin hu]
        exact derivWithin_congr hs (hs t ht)
      refine ⟨?_, h₂⟩
      have h1 := (((L.strand_contDiff e).differentiable (by simp) t).hasDerivAt.const_smul
        (1 - τ)).add (((L'.strand_contDiff e).differentiable (by simp) t).hasDerivAt.const_smul τ)
      rw [h₂, ← add_smul, sub_add_cancel, one_smul] at h1
      exact h1.deriv
    rw [hd.1, RibbonGraphB.det3_add_right, RibbonGraphB.det3_smul_right,
      RibbonGraphB.det3_smul_right]
    have h1 := L.positive e t ht
    have h2 := L'.positive e t ht
    rw [hd.2] at h2
    rcases hτ.1.eq_or_lt with h | h
    · simp only [← h, sub_zero, one_mul, zero_mul, add_zero]
      exact h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hτ.2]) h1.le) (mul_pos h h2)
  plaque_eq c q hq := by
    rw [L.plaque_eq c q hq, L'.plaque_eq c q hq, ← add_smul, sub_add_cancel, one_smul]

/-- The family of the diagrams of the mixtures of two lifts. -/
def family (hT : IsUprightIn φ T) :
    Diagram.Family (Boundary.empty : Boundary V) Boundary.empty (Icc (0 : ℝ) 1) where
  graph := graphOf T
  colouring := colouringOf T
  strand r p := (1 - p.1) • L.strand ((ribbonIndex T).symm r) p.2 +
    p.1 • L'.strand ((ribbonIndex T).symm r) p.2
  framing r p := (1 - p.1) • L.framing ((ribbonIndex T).symm r) p.2 +
    p.1 • L'.framing ((ribbonIndex T).symm r) p.2
  plaque c p := (1 - p.1) • L.plaque c p.2 + p.1 • L'.plaque c p.2
  strand_contDiffOn _ := (((contDiff_const.sub contDiff_fst).smul
    ((L.strand_contDiff _).comp contDiff_snd)).add
      (contDiff_fst.smul ((L'.strand_contDiff _).comp contDiff_snd))).contDiffOn
  framing_contDiffOn _ := (((contDiff_const.sub contDiff_fst).smul
    ((L.framing_contDiff _).comp contDiff_snd)).add
      (contDiff_fst.smul ((L'.framing_contDiff _).comp contDiff_snd))).contDiffOn
  plaque_contDiffOn c := (((contDiff_const.sub contDiff_fst).smul
    ((L.plaque_contDiff c).comp contDiff_snd)).add
      (contDiff_fst.smul ((L'.plaque_contDiff c).comp contDiff_snd))).contDiffOn
  exists_diagram _ hτ := ⟨(L.mix L' hτ).diagram hT, rfl⟩

/-- **The family between two lifts.** -/
theorem exists_family (hT : IsUprightIn φ T) :
    ∃ F : Diagram.Family (Boundary.empty : Boundary V) Boundary.empty (Icc (0 : ℝ) 1),
      F.diagram 0 (left_mem_Icc.2 zero_le_one) = (L.drawing hT).diagram ∧
      F.diagram 1 (right_mem_Icc.2 zero_le_one) = (L'.drawing hT).diagram ∧
      ∀ t (ht : t ∈ Icc (0 : ℝ) 1), (F.diagram t ht).support ⊆ φ.nhd := by
  refine ⟨L.family L' hT, ((L.family L' hT).eq_diagram _ ?_).symm,
    ((L.family L' hT).eq_diagram _ ?_).symm, fun t ht => ?_⟩
  · show (L.diagram hT).shape = _
    simp [Diagram.shape, Diagram.Family.shapeAt, family, diagram]
  · show (L'.diagram hT).shape = _
    simp [Diagram.shape, Diagram.Family.shapeAt, family, diagram]
  · rw [← (L.family L' hT).eq_diagram ht (D := (L.mix L' ht).diagram hT) rfl]
    exact (L.mix L' ht).support_subset_nhd hT

end Lift

/-- **Two pictures of one graph are drawn by the ends of a family** inside one chart. -/
theorem exists_family_of_pictures (hT : IsUprightIn φ T) {T₁ T₂ : RibbonGraphB.InManifold V o}
    (h₁ : IsPictureOf T T₁) (h₂ : IsPictureOf T T₂) :
    ∃ (P P' : RibbonGraphB.InManifold.Drawing V o)
      (F : Diagram.Family (Boundary.empty : Boundary V) Boundary.empty (Icc (0 : ℝ) 1)),
      P'.nhd = P.nhd ∧ P'.chart = P.chart ∧
        F.diagram 0 (left_mem_Icc.2 zero_le_one) = P.diagram ∧
        F.diagram 1 (right_mem_Icc.2 zero_le_one) = P'.diagram ∧
        (∀ t (ht : t ∈ Icc (0 : ℝ) 1), (F.diagram t ht).support ⊆ P.nhd) ∧
        P.graph = T₁ ∧ P'.graph = T₂ := by
  obtain ⟨L, hL⟩ := exists_lift_graph_eq hT h₁
  obtain ⟨L', hL'⟩ := exists_lift_graph_eq hT h₂
  obtain ⟨F, h0, h1, hF⟩ := L.exists_family L' hT
  exact ⟨L.drawing hT, L'.drawing hT, F, rfl, rfl, h0, h1, hF, hL, hL'⟩

end RibbonSkein.OtherBridge
