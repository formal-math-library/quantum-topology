/-
Decorated cobordisms related by a homeomorphism which is smooth near the graph.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Topology.RelativeSmoothing
import Canon.DGGPR.Proofs.LawsHold.Support
import Canon.Lemmas.Bordism.StableInvariance.Puncture

/-!
# Decorated cobordisms related by homeomorphisms

If a homeomorphism of bordisms carries the collars to the collars near the boundary, is a local
diffeomorphism near the graph and there carries it, with tangent vectors and framings, to another
graph, then the decorated cobordisms are diffeomorphic.  So the value of a graph depends only on
the topological type of the bordism with the germ of the graph.

## Main results

* `DefectTQFT.exists_isDiffeomorphic_of_homeomorph`.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open BordismB DGGPR RibbonGraphB

noncomputable section

universe v u

namespace DefectTQFT

/-- A map with the germs of `e` along an end carries the collar to the same collar as `e`. -/
theorem exists_collar_eq {m : ℕ} {P Q : ClosedOrientedManifold m} {W : BordismB P Q}
    {L : ClosedOrientedManifold m} {Y : Type} [TopologicalSpace Y]
    {c : EuclideanHalfSpace 1 × L.carrier → W.carrier} (hc : Continuous c)
    {c' : EuclideanHalfSpace 1 × L.carrier → Y} {d e : W.carrier → Y}
    (he : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε → e (c p) = c' p)
    (hde : ∀ y, d =ᶠ[𝓝 (c (Manifold.halfLineMk 0, y))] e) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < ε → d (c p) = c' p := by
  obtain ⟨ε₁, hε₁, h₁⟩ := he
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_collar_mapsTo W hc (O := interior {x | d x = e x})
    isOpen_interior fun y => mem_interior_iff_mem_nhds.2 (hde y)
  exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp =>
    (interior_subset (h₂ p (hp.trans_le (min_le_right _ _)))).trans
      (h₁ p (hp.trans_le (min_le_left _ _)))⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Maps with equal germs at the points of a figure have the same image of it. -/
theorem figure_map_congr {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] {φ ψ : X → Y} {T : BordismFigure C X}
    (h₁ : ∀ z ∈ T.1, φ =ᶠ[𝓝 z.1] ψ) (h₂ : ∀ w ∈ T.2, ∀ q, φ (w.1 q) = ψ (w.1 q)) :
    T.map φ = T.map ψ := by
  refine Prod.ext (image_congr fun z hz => ?_) (image_congr fun w hw => ?_)
  · rw [(h₁ z hz).mfderiv_eq]
    exact Sigma.ext (h₁ z hz).eq_of_nhds (heq_of_eq rfl)
  · exact Prod.ext (funext (h₂ w hw)) rfl

/-- **Decorated cobordisms up to homeomorphism.**  A homeomorphism that carries the collars to
the collars near the boundary, is a local diffeomorphism at the points of a closed set `A` with
the boundary and the graph inside, preserves orientation at such a point of every component and
carries the figure to the other one gives a diffeomorphism of decorated cobordisms, which is
isotopic to it relative to `A` and agrees with it there. -/
theorem exists_isDiffeomorphic_of_homeomorph {S S' : DecoratedSurface C}
    {M M' : DecoratedCobordism S S'} (e : M.toBordismB.carrier ≃ₜ M'.toBordismB.carrier)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < ε →
      e (M.toBordismB.inCollar p) = M'.toBordismB.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S'.surface.carrier, p.1.1 0 < ε →
      e (M.toBordismB.outCollar p) = M'.toBordismB.outCollar p)
    {A : Set M.toBordismB.carrier} (hA : IsClosed A)
    (hbd : (𝓡∂ (2 + 1)).boundary M.toBordismB.carrier ⊆ A) (hT : M.graph.support ⊆ A)
    (hreg : ∀ x ∈ A, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e x)
    (hmeet : ∀ x, ∃ y ∈ connectedComponent x,
      y ∈ A ∧ M.toBordismB.orientation.PreservesAt M'.toBordismB.orientation e y)
    (hfig : M.graph.figure.map e = M'.graph.figure) (hweight : M.weight = M'.weight) :
    M.IsDiffeomorphic M' ∧
      ∃ (d : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier)
        (T : M.toBordismB.carrier ≃ₜ M.toBordismB.carrier),
        CGP.IsBordismEquiv M.toBordismB M'.toBordismB d ∧
        Canon.IsIsotopicToIdRel A T ∧ ∀ x, d x = e (T x) := by
  obtain ⟨d, T, hTiso, hdT, hde⟩ := exists_diffeomorph_rel e hA hbd hreg
  have hequiv : CGP.IsBordismEquiv M.toBordismB M'.toBordismB d := by
    refine ⟨preserves_of_meets_components d.isLocalDiffeomorph fun x => ?_, ?_, ?_⟩
    · obtain ⟨y, hy, hyA, hye⟩ := hmeet x
      exact ⟨y, hy, hye.congr_of_eventuallyEq (hde y hyA).symm⟩
    · exact exists_collar_eq M.toBordismB.isLocalDiffeomorph_inCollar.contMDiff.continuous hin
        fun y => hde _ (hbd (inEnd_mem_boundary M.toBordismB y))
    · exact exists_collar_eq M.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous hout
        fun y => hde _ (hbd (outEnd_mem_boundary M.toBordismB y))
  refine ⟨⟨d, hequiv, ?_, hweight⟩, d, T, hequiv, hTiso, hdT⟩
  refine (figure_map_congr (fun z hz => ?_) fun w hw q => ?_).trans hfig
  · exact hde _ (hT (M.graph.fst_mem_of_mem_figure hz).1)
  · refine (hde _ (hT (Or.inl (Or.inl ?_)))).eq_of_nhds
    rw [M.graph.iUnion_chart_image_support_eq]
    exact Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩)

end DefectTQFT
