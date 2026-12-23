/-
Points of strands drawn in the figures of graphs of cobordisms.
-/
import Canon.Bridge.Proofs.CGP.State.Reading
import Canon.Bridge.Proofs.CGP.State.Surface
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Meeting
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.IdentityCylinder

/-!
# Points of strands drawn in a figure

A point of a strand in a bordism of the other part of the library, with colour, velocity and band vector, is
drawn in a figure of this library when a point of the figure lies under it with that colour, that
direction and a band vector on the side of the normal.  Two drawn data at one point agree up to a
deformation of the band vectors, and drawn data are carried along maps of figures.

## Main definitions

* `CGP.CobordismGraph.IsDrawnAt T x c v b`.

## Main results

* `CGP.CobordismGraph.IsDrawnAt.compare`: two data at one point.
* `CGP.CobordismGraph.IsDrawnAt.map`: data carried along a map of figures.
* `CGP.CobordismGraph.IsFollowedBy.isDrawnAt`: the points inside of a graph that follows.
* `CGP.exists_band_of_isMarkedEnd`: the band at a marked point.
-/

open scoped Manifold ContDiff
open BordismB QuantumGroup UnrolledSl2 Set

noncomputable section

namespace CGP

private abbrev E₂ := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)
private abbrev E₃ := EuclideanSpace ℝ (Fin (2 + 1))

/-- At a marked point a strand of a graph with marked ends has a positive multiple of the vector
of the point times its sign, pushed along the face, as band vector. -/
theorem exists_band_of_isMarkedEnd {r : ℕ} [r.AtLeastTwo] {S T : Canon.DecoratedSurface r}
    {W : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    [IsManifold (Canon.collarModel 2) ∞ W]
    (G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) W)
    {fin : S.surface.carrier → W} {fout : T.surface.carrier → W}
    (ε : Fin G.numEnds ≃ Fin S.numPoints ⊕ Fin T.numPoints)
    (hm : ∀ i b k, G.endpoint (i, b) = Sum.inr k →
      Sum.elim
        (fun p ↦ Canon.IsMarkedEnd G fin (S.point p) (S.sign p) (S.colour p) i b ∧
          decide (b = 1) = S.sign p)
        (fun p ↦ Canon.IsMarkedEnd G fout (T.point p) (T.sign p) (T.colour p) i b ∧
          decide (b = 0) = T.sign p)
        (ε k))
    {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e) :
    (∀ p, G.curve e t = fin (S.point p).proj → ∃ a : ℝ, 0 < a ∧
      ((G.band e t).2 : E₂) = a • (show E₂ from
        Canon.differential (𝓡 2) (Canon.collarModel 2) fin (S.point p).proj
          (S.strandVector p))) ∧
    ∀ p, G.curve e t = fout (T.point p).proj → ∃ a : ℝ, 0 < a ∧
      ((G.band e t).2 : E₂) = a • (show E₂ from
        Canon.differential (𝓡 2) (Canon.collarModel 2) fout (T.point p).proj
          (T.strandVector p)) := by
  have key : ∀ i b (x : W), (G.edge i ((b : Fin 2) : ℕ)).proj = x → G.curve e t = x →
      ∃ (h : e = Sum.inr i), t = (((b : Fin 2) : ℕ) : ℝ) := by
    intro i b x hx hc
    rcases e with l | j
    · exact absurd (hc.trans hx.symm) (G.loop_ne_edge l i t _ (Canon.arcEnd_mem_Icc b))
    · obtain ⟨hj, htb⟩ := Prod.mk.inj
        (G.injOn_edge (show (j, t).2 ∈ Icc (0 : ℝ) 1 from ht)
          (show (i, (((b : Fin 2) : ℕ) : ℝ)).2 ∈ Icc (0 : ℝ) 1 from Canon.arcEnd_mem_Icc b)
          (hc.trans hx.symm))
      exact ⟨congrArg Sum.inr hj, htb⟩
  constructor <;> intro p hp
  · obtain ⟨k, hk⟩ := ε.surjective (Sum.inl p)
    have h := hm _ _ k (G.endpoint_freeEnd k)
    rw [hk] at h
    obtain ⟨⟨-, hx, -, a, ha, hb⟩, -⟩ := h
    obtain ⟨rfl, rfl⟩ := key _ _ _ hx hp
    exact ⟨a, ha, hb⟩
  · obtain ⟨k, hk⟩ := ε.surjective (Sum.inr p)
    have h := hm _ _ k (G.endpoint_freeEnd k)
    rw [hk] at h
    obtain ⟨⟨-, hx, -, a, ha, hb⟩, -⟩ := h
    obtain ⟨rfl, rfl⟩ := key _ _ _ hx hp
    exact ⟨a, ha, hb⟩

/-- Positive multiples of one vector and an independent segment, pushed along an injective map. -/
theorem exists_smul_and_segment {D : E₃ →L[ℝ] E₂} (hD : Function.Injective D) {a a' α : ℝ}
    (ha : 0 < a) (ha' : 0 < a') (hα : 0 < α) {T₁ T₂ w w' : E₃} (hT : T₂ = α • T₁)
    (hl : ∀ u ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![α • T₁, (1 - u) • w + u • w']) :
    (∃ k : ℝ, 0 < k ∧ a' • D T₂ = k • a • D T₁) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![a' • D T₂, (1 - u) • D w + u • D w'] := by
  subst hT
  refine ⟨⟨a' * α / a, by positivity, ?_⟩, fun u hu => ?_⟩
  · rw [map_smul, smul_smul, smul_smul]
    congr 1
    field_simp
  · refine LinearIndependent.pair_iff.2 fun s t e => ?_
    rw [smul_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_smul, ← map_add] at e
    obtain ⟨h1, h2⟩ :=
      LinearIndependent.pair_iff.1 (hl u hu) (s * a') t (hD (e.trans (map_zero D).symm))
    exact ⟨(mul_eq_zero.1 h1).resolve_right ha'.ne', h2⟩

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {S S' : DecoratedSurface r}
  {W : BordismB S.surface S'.surface}

namespace CobordismGraph

/-- The colour `c`, the velocity `v` and the band vector `b` at the point `x` are drawn in the
figure of `T`. -/
def IsDrawnAt (T : CobordismGraph (S := S) (S' := S') W) (x : W.toOther.carrier)
    (c : Canon.UnrolledWeightModule r) (v b : E₂) : Prop :=
  ∃ z ∈ T.figure.1, ∃ (w : E₃) (a : ℝ), 0 < a ∧
    x = W.toOtherDiffeomorph z.1 ∧ c = Bridge.toOtherObj z.2.2.2 ∧
    v = a • (show E₂ from
      mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) W.toOtherDiffeomorph z.1 z.2.1) ∧
    b = mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) W.toOtherDiffeomorph z.1 w ∧
    BandAt W.orientation z.1 (show E₃ from z.2.1) w (show E₃ from z.2.2.1)

variable {T : CobordismGraph (S := S) (S' := S') W} {x : W.toOther.carrier}
  {c c' : Canon.UnrolledWeightModule r} {v v' b b' : E₂}

/-- **Two data at one point** have one colour and one direction, and the segment between their
band vectors avoids the velocity. -/
theorem IsDrawnAt.compare (h : T.IsDrawnAt x c v b) (h' : T.IsDrawnAt x c' v' b') :
    c' = c ∧ (∃ k : ℝ, 0 < k ∧ v' = k • v) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![v', (1 - u) • b + u • b'] := by
  obtain ⟨z, hz, w, a, ha, hx, rfl, rfl, rfl, hw⟩ := h
  obtain ⟨z', hz', w', a', ha', hx', rfl, rfl, rfl, hw'⟩ := h'
  obtain ⟨p, T₁, ν₁, col₁⟩ := z
  obtain ⟨p', T₂, ν₂, col₂⟩ := z'
  obtain rfl : p = p' := W.toOtherDiffeomorph.injective (hx.symm.trans hx')
  obtain ⟨hcol, α, β, γ, hα, hβ, hT, hν⟩ := T.figure_fst_eq hz hz' rfl
  dsimp only at hT hν hcol hw hw' ⊢
  subst hcol
  have hli := T.linearIndependent_of_mem_figure hz'
  dsimp only at hli
  rw [hT, hν] at hw'
  have hwc : BandAt W.orientation p (α • (show E₃ from T₁)) w
      (β • (show E₃ from ν₁) + γ • (show E₃ from T₁)) := hw.change hα hβ γ
  rw [hT, hν] at hli
  set D : E₃ →L[ℝ] E₂ := mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) W.toOtherDiffeomorph p
  have hD : Function.Injective D :=
    (W.toOtherDiffeomorph.mfderivToContinuousLinearEquiv (by simp) p).injective
  exact ⟨rfl, exists_smul_and_segment hD ha ha' hα hT fun u hu =>
    hwc.linearIndependent_segment hw' hli hu⟩

variable {S₂ S₂' : DecoratedSurface r} {Z : BordismB S₂.surface S₂'.surface}
  {U : CobordismGraph (S := S₂) (S' := S₂') Z}

/-- **Data carried along a map of figures.** -/
theorem IsDrawnAt.map (h : T.IsDrawnAt x c v b) {i : W.toOther.carrier → Z.toOther.carrier}
    {j : W.carrier → Z.carrier} (hi : MDifferentiable (Canon.collarModel 2) (Canon.collarModel 2) i)
    (hij : ∀ p, i (W.toOtherDiffeomorph p) = Z.toOtherDiffeomorph (j p))
    (hfig : (T.figure.map j).1 ⊆ U.figure.1)
    (hj : ∀ z ∈ T.figure.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 ∧
      W.orientation.PreservesAt Z.orientation j z.1) :
    U.IsDrawnAt (i x) c (show E₂ from Canon.differential (Canon.collarModel 2)
      (Canon.collarModel 2) i x v) (show E₂ from Canon.differential (Canon.collarModel 2)
      (Canon.collarModel 2) i x b) := by
  obtain ⟨z, hz, w, a, ha, rfl, rfl, rfl, rfl, hw⟩ := h
  obtain ⟨hjd, hjo⟩ := hj z hz
  have hchain : ∀ u : E₃, (show E₂ from Canon.differential (Canon.collarModel 2)
      (Canon.collarModel 2) i (W.toOtherDiffeomorph z.1)
        (mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) W.toOtherDiffeomorph z.1 u)) =
      mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) Z.toOtherDiffeomorph (j z.1)
        (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 u) := fun u => by
    have e := mfderiv_comp z.1 (hi _) (W.toOtherDiffeomorph.mdifferentiable (by simp) z.1)
    rw [show i ∘ W.toOtherDiffeomorph = Z.toOtherDiffeomorph ∘ j from funext hij,
      mfderiv_comp z.1 (Z.toOtherDiffeomorph.mdifferentiable (by simp) _) hjd] at e
    exact (DFunLike.congr_fun e u).symm
  refine ⟨_, hfig ⟨z, hz, rfl⟩, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 w, a, ha, hij _, rfl,
    ?_, hchain w, hw.image hjd hjo⟩
  exact (map_smul _ _ _).trans (congrArg (a • ·) (hchain _))

attribute [local instance] Bridge.weightRibbon

/-- A point inside the bordism of a strand of a graph with marked ends that follows `T` is drawn
in the figure of `T`. -/
theorem IsFollowedBy.isDrawnAt
    {G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) W.toOther.carrier}
    (hG : T.IsFollowedBy G W.toOtherDiffeomorph)
    (hfree : ∀ i b k, G.endpoint (i, b) = Sum.inr k →
      (∃ y, (G.edge i ((b : ℕ) : ℝ)).proj = W.toOther.inFace y) ∨
        ∃ y, (G.edge i ((b : ℕ) : ℝ)).proj = W.toOther.outFace y)
    {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e) (hin : ∀ y, G.curve e t ≠ W.toOther.inFace y)
    (hout : ∀ y, G.curve e t ≠ W.toOther.outFace y) :
    T.IsDrawnAt (G.curve e t) (G.strandColour e) (G.velocity e t) (G.band e t).2 := by
  rcases hG.strand e t ht with ⟨i, b, k, rfl, rfl, hk⟩ | ⟨z, hz, w, a, ha, h1, h2, h3, h4, h5⟩
  · exact ((hfree i b k hk).elim (fun ⟨y, hy⟩ => (hin y hy).elim)
      fun ⟨y, hy⟩ => (hout y hy).elim)
  · exact ⟨z, hz, w, a, ha, h1, h2, h3, h4, h5⟩

end CobordismGraph

end CGP

end
