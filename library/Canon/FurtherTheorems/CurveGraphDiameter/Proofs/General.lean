/-
The infinite diameter of the curve graph outside the sporadic surfaces.
-/
import Canon.Bridge.Proofs.Manifold.HomeomorphPreservesOrNeg
import Canon.Bridge.Proofs.Surface.CurveGraph.ForgetPuncture
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Isotopy
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold3.OrientedSurgeryMirror
import Canon.FurtherTheorems.CurveGraphDiameter.Proofs.Existence
import Canon.Surface.CurveGraph.Proofs

/-!
# The infinite diameter of the curve graph outside the sporadic surfaces

The powers of a pseudo-Anosov class move every vertex of the curve graph arbitrarily far.

* `FurtherTheorems.CurveGraphDiameter.exists_lt_dist_curveGraph_of_le`
-/

open Surface
open scoped Manifold

namespace FurtherTheorems.CurveGraphDiameter

/-- The square of a homeomorphism of a connected oriented surface preserves the orientation. -/
theorem homeomorphPreserves_trans_self {M : Type*} [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) 1 M]
    (o : Manifold.Orientation (𝓡 2) M) (h : M ≃ₜ M) : o.HomeomorphPreserves o (h.trans h) := by
  rcases o.homeomorphPreserves_or_neg o h with h1 | h1
  · exact h1.trans_of_isInteriorPoint h1 fun _ _ => BoundarylessManifold.isInteriorPoint
  · have h2 := h1.trans_of_isInteriorPoint h1.neg_neg fun _ _ =>
      BoundarylessManifold.isInteriorPoint
    rwa [Manifold.Orientation.neg_neg] at h2

/-- The curve graph of a surface with `5 ≤ 3 * g + n` is connected and has infinite diameter. -/
theorem exists_lt_dist_curveGraph_of_le {S Sbar : Type} [TopologicalSpace S]
    [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ} (hS : IsPuncturedSurface ι g n)
    (hgn : 5 ≤ 3 * g + n) : (curveGraph S).Connected ∧
      ∀ N : ℕ, ∃ a b : EssentialCurveClass S, N < (curveGraph S).dist a b := by
  refine ⟨(curveGraph_isSlimHyperbolic_proved ι g n hS hgn).1, fun N => ?_⟩
  obtain ⟨U, h, hU, hh⟩ := exists_isPseudoAnosovMap_standard hgn
  have := hU.isOfType.connectedSpace
  let o := (Hyperelliptic.standardClosedOriented g).orientation.restrictOpens U
  let φ : homeoGroup o (∅ : Set U) :=
    ⟨_, mem_homeoGroup_empty (homeomorphPreserves_trans_self o h)⟩
  -- the powers of the pseudo-Anosov class move every vertex arbitrarily far
  obtain ⟨hG, -, -, hlox⟩ :=
    isLoxodromic_curveGraphAction_of_isPseudoAnosovClass_proved o _ g n hU hgn
  obtain ⟨τ, -, hτ⟩ := hlox (QuotientGroup.mk φ)
  obtain ⟨hτ0, hle, -⟩ := hτ ⟨⟨g, n, hU⟩, φ, rfl, hh⟩
  obtain ⟨α⟩ := hG.nonempty
  obtain ⟨k, hk⟩ := exists_nat_gt (N / τ)
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType hU.isOfType hS.isOfType
  refine ⟨curveGraphCongr e α,
    curveGraphCongr e (curveGraphAction o (QuotientGroup.mk φ ^ (k : ℤ)) α), ?_⟩
  rw [SimpleGraph.Iso.dist_apply _ hG, ← Nat.cast_lt (α := ℝ)]
  refine lt_of_lt_of_le ?_ (hle α k)
  rw [Int.cast_natCast, Nat.abs_cast]
  exact (div_lt_iff₀' hτ0).1 hk

end FurtherTheorems.CurveGraphDiameter
