/-
Graphs drawn in the ambient space of a bordism.
-/
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.DGGPR.Proofs.Local.ColumnMaps

/-!
# Graphs pulled back to a part

A drawing embedded in a manifold, where a bordism mapped into it has a smooth inverse, is a graph
of the bordism showing the same figure.

## Main results

* `DGGPR.CobordismGraph.exists_pull`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter

noncomputable section

universe v u

namespace DGGPR.CobordismGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) 1 X]

/-- **A drawing in the ambient space is a graph of the part.** Its ends are read through the
collars followed by the inclusion `j`. -/
theorem exists_pull {j : W.carrier → X} {r : X → W.carrier}
    (o : Manifold.Orientation (𝓡∂ (2 + 1)) X)
    (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j) (hrj : ∀ w, r (j w) = w)
    {bottom top : Boundary C}
    (D : Diagram bottom top) (hD : D.figure.2 = ∅) {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N)
    (hsupp : D.support ∩ openCube ⊆ N) (φ : N.Nonempty → ℝ × ℝ × ℝ → X)
    (hφ : ∀ h, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (φ h) N)
    (hinj : ∀ h, InjOn (φ h) N)
    (hor : ∀ h, ∀ p ∈ N, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt o (φ h) p)
    (hr : ∀ h, ∀ p ∈ N, ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ r (φ h p) ∧
      o.PreservesAt W.orientation r (φ h p))
    (hmem : ∀ h, ∀ p ∈ N, j (r (φ h p)) = φ h p)
    (bottom_end : ∀ a ∈ bottom.pts, ∃ p ∈ S.marks, ∃ h,
      IsProductEnd (j ∘ W.inCollar) N (φ h) false a p)
    (marks_bottom : ∀ p ∈ S.marks, ∃ a ∈ bottom.pts, ∃ h,
      IsProductEnd (j ∘ W.inCollar) N (φ h) false a p)
    (top_end : ∀ a ∈ top.pts, ∃ p ∈ S'.marks, ∃ h,
      IsProductEnd (j ∘ W.outCollar) N (φ h) true a p)
    (marks_top : ∀ p ∈ S'.marks, ∃ a ∈ top.pts, ∃ h,
      IsProductEnd (j ∘ W.outCollar) N (φ h) true a p) :
    ∃ T : CobordismGraph (S := S) (S' := S') W,
      T.figure.map j = ({z | ∃ h, ∃ w ∈ D.figure.1, w.1 ∈ openCube ∧ pushPoint (φ h) w = z}, ∅) ∧
        ∀ h, ∀ a ∈ T.nhd, ∃ h', ∃ b ∈ N, j (T.chart h a) = φ h' b := by
  have hd : ∀ h, ∀ p ∈ N, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (φ h) p := fun h p hp =>
    ((hφ h).contMDiffAt (hN.mem_nhds hp)).mdifferentiableAt (by simp)
  have hin : ∀ {F : ClosedOrientedManifold 2} {c : EuclideanHalfSpace 1 × F.carrier → W.carrier}
      {b : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F} {h : N.Nonempty},
      IsProductEnd (j ∘ c) N (φ h) b a p → IsProductEnd c N (r ∘ φ h) b a p := fun h' =>
    h'.comp r one_pos fun q _ => hrj _
  let T : CobordismGraph (S := S) (S' := S') W :=
    { bottom := bottom
      top := top
      diagram := D
      nhd := N
      chart := fun h => r ∘ φ h
      isOpen_nhd := hN
      support_subset_nhd := hsupp
      contMDiffOn_chart := fun h p hp => (hr h p hp).1.comp_contMDiffWithinAt p (hφ h p hp)
      injOn_chart := fun h p hp q hq e => hinj h hp hq
        ((hmem h p hp).symm.trans ((congrArg j e).trans (hmem h q hq)))
      preservesAt_chart := fun h p hp => (hr h p hp).2.comp (hor h p hp)
        ((hr h p hp).1.mdifferentiableAt (by simp)) (hd h p hp)
      bottom_end := fun a ha => by
        obtain ⟨p, hp, h, hprod⟩ := bottom_end a ha
        exact ⟨p, hp, h, hin hprod⟩
      marks_bottom := fun p hp => by
        obtain ⟨a, ha, h, hprod⟩ := marks_bottom p hp
        exact ⟨a, ha, h, hin hprod⟩
      top_end := fun a ha => by
        obtain ⟨p, hp, h, hprod⟩ := top_end a ha
        exact ⟨p, hp, h, hin hprod⟩
      marks_top := fun p hp => by
        obtain ⟨a, ha, h, hprod⟩ := marks_top p hp
        exact ⟨a, ha, h, hin hprod⟩ }
  refine ⟨T, Prod.ext ?_ ?_, fun h a ha => ⟨h, a, ha, hmem h a ha⟩⟩
  · have key : ∀ h, ∀ w ∈ D.figure.1, w.1 ∈ openCube →
        (⟨j (r (φ h w.1)),
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (r (φ h w.1))
            (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (r ∘ φ h) w.1 w.2.1),
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (r (φ h w.1))
            (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (r ∘ φ h) w.1 w.2.2.1), w.2.2.2⟩ :
          Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
        pushPoint (φ h) w := fun h w hw hc => by
      have hm : w.1 ∈ N := hsupp ⟨D.mem_support_of_mem_figure_fst hw, hc⟩
      refine (map_pushPoint w (hj.mdifferentiableAt (by simp))
        (T.mdifferentiableAt_chart h hm)).trans (pushPoint_congr w ?_)
      filter_upwards [hN.mem_nhds hm] with q hq using hmem h q hq
    ext z
    constructor
    · rintro ⟨z₀, hz₀, rfl⟩
      obtain ⟨h, w, hw, hc, rfl⟩ := (T.mem_figure_fst_iff z₀).1 hz₀
      exact ⟨h, w, hw, hc, (key h w hw hc).symm⟩
    · rintro ⟨h, w, hw, hc, rfl⟩
      exact ⟨_, (T.mem_figure_fst_iff _).2 ⟨h, w, hw, hc, rfl⟩, key h w hw hc⟩
  · refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    obtain ⟨-, w, hw, -⟩ := (T.mem_figure_map_snd_iff j z).1 hz
    exact hD.le hw

end DGGPR.CobordismGraph

end
