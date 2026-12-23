import Canon.Lemmas.Bordism.Higher.CutPoints.Defs
import Canon.Lemmas.CobordismProgram.LongManifold.Projection
import Canon.Lemmas.Links2.IndexFiltration.Tuple

/-!
# Framed manifolds with boundary near their points

A framed manifold with boundary in the half-space of `ℝ^∞` is described here without a manifold that
continues it as a whole: near each of its points it is the part in the half-space of a framed
manifold that crosses the hyperplane transversally.

## Main definitions

* `HigherBord.GraphInf.IsHalfNear r G x`: near the point `x` the set `G` is the half of a framed
  manifold in `ℝ^(r+1) × ℝ^d`.
* `HigherBord.CutData.IsBoundaryFamily`: disjoint framed manifolds with boundary, cut transversally.

## Main results

* `HigherBord.CutData.HasBoundary.isBoundaryFamily`: the part in the half-space of a closed manifold
  is such a manifold with boundary.
-/

open Bundle CobordismProgram CobordismProgram.Fold Filter
open scoped Topology

namespace HigherBord

variable {n d l m : ℕ} {k : Fin d → ℕ}

/-- Near the point `x` the set `G` of framed vectors is the part in the half-space of a smooth
family of framed manifolds of dimension `n + 1` in `ℝ^(r+1) × ℝ^d`, which may be small. -/
def GraphInf.IsHalfNear (r : ℕ) (G : Set (FrGraph n d l)) (x : TotalInf d l) : Prop :=
  ∃ (M : Set (Total (r + 1) d l)) (f : verticalBundle M →
      TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1))))),
    LongManifold.IsSubmersed (n + 1) M ∧ IsBundleMap (EuclideanSpace ℝ (Fin (n + 1))) M f ∧
    ∀ᶠ y in 𝓝 x, ∀ z : FrGraph n d l, z.1.1 = y → (z ∈ G ↔ z ∈ bundleGraph f ∧ 0 ≤ y.1 0)

namespace CutData

/-- The data are `m` disjoint **framed manifolds with boundary** of dimension `n + 1` in the
half-space of some `ℝ^(r+1)`, times `ℝ^d`, or smooth families of them, proper over `ℝ^d`. The
boundary is their part on the hyperplane. There all but the last vector of the frame are tangent to
the boundary, and the last one points inward. Where the coordinate `i` is a cut point, the
projection to the coordinates `i, …, d` is submersive, also on the boundary. -/
structure IsBoundaryFamily (p : CutData n d m k l) : Prop where
  exists_isHalfNear : ∃ r, ∀ β, ∀ z ∈ p.graph β, GraphInf.IsHalfNear r (p.graph β) z.1.1
  disjoint : Pairwise (Function.onFun Disjoint fun β =>
    GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (p.graph β))
  isCompact : ∀ β (K : Set ((Fin d → ℝ) × ExtSimplex l)), IsCompact K →
    IsCompact (GraphInf.support (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (p.graph β) ∩ Prod.snd ⁻¹' K)
  isInwardFramed : ∀ β, GraphInf.IsInwardFramed (p.graph β)
  isCutAt : ∀ β i, ∀ z ∈ p.graph β, AtCut p.cut i z.1.1.2 → GraphInf.IsCutAt (p.graph β) i z.1.1
  isCrossingAt : ∀ β i, ∀ z ∈ p.graph β, z.1.1.1 0 = 0 → AtCut p.cut i z.1.1.2 →
    GraphInf.IsCrossingAt (p.graph β) i z.1.1

/-- **The part in the half-space of a closed framed manifold is a framed manifold with
boundary.** -/
theorem HasBoundary.isBoundaryFamily {p : CutData n d m k l} (h : p.HasBoundary) :
    p.IsBoundaryFamily := by
  obtain ⟨⟨q, hq⟩, hp⟩ := h
  obtain ⟨r, hr⟩ := hq.isClosed.exists_support
  have hsub : ∀ β, p.graph β ⊆ q.graph β := fun β => hq.graph_eq β ▸ Set.inter_subset_left
  have hmem : ∀ β z, z ∈ p.graph β ↔ z ∈ q.graph β ∧ 0 ≤ z.1.1.1 0 := fun β z => by
    rw [hq.graph_eq β]
    rfl
  refine ⟨⟨r, fun β z hz => ?_⟩, fun β β' hβ =>
    (hq.isClosed.disjoint hβ).mono (Set.image_mono (hsub β)) (Set.image_mono (hsub β')),
      fun β K hK => ?_, hp, fun β i z hz hi u => ?_, fun β i z hz h0 hi => ?_⟩
  · obtain ⟨M, f, hM, hf, hG⟩ :=
      (hq.isClosed.isFamily β).exists_isFamily_of_support_ge isOpen_univ (hr β) r.le_succ
    refine ⟨M, f, hM.submersion, hf, .of_forall fun y z hz => ?_⟩
    rw [hmem, hG, hz]
  · obtain ⟨M, f, hM, -, hG⟩ :=
      (hq.isClosed.isFamily β).exists_isFamily_of_support isOpen_univ (hr β)
    have h0 : _root_.IsClosed {x : TotalInf d l | 0 ≤ x.1 0} :=
      isClosed_le continuous_const ((continuous_apply 0).comp continuous_fst)
    convert ((hM.isCompact_inter K (Set.subset_univ K) hK).image
      Published2.IndexFiltration.continuous_toInf).inter_right h0 using 1
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      obtain ⟨hz, h0⟩ := (hmem β z).1 hz
      obtain ⟨y, rfl⟩ := hG ▸ hz
      exact ⟨⟨y.1.1, ⟨y.2.1, hx⟩, rfl⟩, h0⟩
    · rintro ⟨⟨x, ⟨hx, hxK⟩, rfl⟩, h0⟩
      have hz : ((x.toInf, (extendZero r (0 : Fin r → ℝ), (0 : Fin d → ℝ))),
          f ⟨(x, 0), hx, Submodule.zero_mem _⟩) ∈ q.graph β :=
        hG ▸ ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩
      exact ⟨⟨_, (hmem β _).2 ⟨hz, h0⟩, rfl⟩, hxK⟩
  · obtain ⟨hz, h0⟩ := (hmem β z).1 hz
    obtain ⟨z', hz', hzz, hu⟩ := hq.isClosed.isCutAt β i z hz (hq.cut_eq ▸ hi) u
    exact ⟨z', (hmem β z').2 ⟨hz', hzz ▸ h0⟩, hzz, hu⟩
  · obtain ⟨z', hz', hzz, hu⟩ := hq.isCrossingAt β i z ((hmem β z).1 hz).1 h0 (hq.cut_eq ▸ hi)
    exact ⟨z', (hmem β z').2 ⟨hz', hzz ▸ h0.ge⟩, hzz, hu⟩

end CutData

end HigherBord
