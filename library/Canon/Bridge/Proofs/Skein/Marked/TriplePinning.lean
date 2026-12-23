/-
Kauffman triples with their ends moved over the dual points.
-/
import Canon.Bridge.Proofs.Skein.Marked.EdgePush
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Column

/-!
# Triples pinned over the dual points

Links of a marked surface with the same signed ends are moved by one map of the thickened surface,
which keeps heights and is the identity near a given closed set of interior points, to isotopic
links with their ends over the dual points.  In particular a Kauffman triple stays such in the same
column.

## Main results

* `Skein.MarkedBridge.exists_endsOver_family`: the move.
* `Skein.MarkedBridge.exists_endsOver_kauffmanTriple`: pinned triples.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface}

/-- **Links with the same ends are pinned over the dual points by one map**, which keeps heights
and is the identity near a given closed set of interior points. -/
theorem exists_endsOver_family {X : Set S.carrier} (hX : IsDual S X) {Q : Set S.punctured}
    (hQ : IsClosed Q) (hQi : ∀ x ∈ Q, ¬(𝓡∂ 2).IsBoundaryPoint x) {ι : Type*} (i₀ : ι)
    (α : ι → Canon.Skein.StatedTangle S.punctured) (hα : ∀ i, S.IsLink (α i))
    (hE : ∀ i, (α i).statedEnds = (α i₀).statedEnds) :
    ∃ (G : S.punctured × ℝ → S.punctured × ℝ) (β : ι → Canon.Skein.StatedTangle S.punctured),
      Injective G ∧ (∀ z : S.punctured × ℝ, z.1 ∈ Q → G =ᶠ[𝓝 z] id) ∧
      ∀ i, (α i).IsIsotopic (β i) ∧ S.IsLink (β i) ∧ EndsOver S X (β i) ∧
        (β i).support = tangentMap thickeningModel thickeningModel G '' (α i).support ∧
        (β i).statedEnds = Prod.map G id '' (α i).statedEnds := by
  obtain ⟨-, Ψ₀, -, -, -, -, hfix, hmove⟩ := exists_layerMotion_near hX (α i₀) (hα i₀)
    isClosed_empty (fun _ => id) hQ hQi
  choose loop arc hb h1 h2 h4 h5 using fun i => hmove (α i) (hE i)
  refine ⟨layerMap Ψ₀ id, fun i => ⟨⟨(α i).numLoops, (α i).numArcs, loop i, arc i, hb i⟩,
    (α i).state⟩, injective_layerMap, fun z hz => ?_, fun i => ⟨h1 i, (hα i).of_isIsotopic (h1 i),
      h2 i, ?_, ?_⟩⟩
  · filter_upwards [continuous_fst.continuousAt.eventually (hfix z.1 hz)] with v hv
    exact Prod.ext (hv _) rfl
  · have hl : loop i = fun j t =>
        tangentMap thickeningModel thickeningModel (layerMap Ψ₀ id) ((α i).loop j t) :=
      funext fun j => funext (h4 i j)
    simp only [Canon.Skein.Tangle.support, image_union, image_iUnion, ← range_comp, image_image,
      comp_def, hl, h5 i]
  · simp only [StatedTangle.statedEnds, Canon.Skein.Tangle.endPoint, ← range_comp, comp_def, h5 i]
    rfl

/-- The signed ends of the model of an interior column are those outside it. -/
theorem statedEnds_of_agreesInColumn {π : EuclideanSpace ℝ (Fin 3) → S.punctured}
    {box Z : Set (EuclideanSpace ℝ (Fin 3))} {c r : ℝ}
    {K : Set (FramedPoint S.punctured)} {E : Set ((S.punctured × ℝ) × ℤˣ)}
    {α : Canon.Skein.StatedTangle S.punctured} (h : AgreesInColumn π box c r K E Z ∅ α) :
    α.statedEnds = E :=
  h.2.trans (by simp [columnEnds])

/-- A map which is the identity near the column keeps the agreement in the column. -/
theorem agreesInColumn_image {π : EuclideanSpace ℝ (Fin 3) → S.punctured}
    {box Z : Set (EuclideanSpace ℝ (Fin 3))} {c r : ℝ}
    {K : Set (FramedPoint S.punctured)} {E : Set ((S.punctured × ℝ) × ℤˣ)}
    {α β : Canon.Skein.StatedTangle S.punctured} (h : AgreesInColumn π box c r K E Z ∅ α)
    {G : S.punctured × ℝ → S.punctured × ℝ} (hG : ∀ p ∈ box, G =ᶠ[𝓝 (column π c r p)] id)
    (hs : β.support = tangentMap thickeningModel thickeningModel G '' α.support)
    (he : β.statedEnds = Prod.map G id '' α.statedEnds) :
    AgreesInColumn π box c r (tangentMap thickeningModel thickeningModel G '' K)
      (Prod.map G id '' E) Z ∅ β := by
  refine ⟨?_, by rw [he, h.2]; simp [columnEnds]⟩
  rw [hs, h.1, image_union]
  congr 1
  rw [columnPiece, image_image]
  refine image_congr fun p hp => ?_
  have e := hG p hp.2
  refine Bundle.TotalSpace.ext e.self_of_nhds (heq_of_eq ?_)
  show mfderiv thickeningModel thickeningModel G (column π c r p) _ = _
  rw [e.mfderiv_eq, mfderiv_id]
  rfl

/-- An injective map which is the identity near the column keeps it free. -/
theorem isColumn_image {π : EuclideanSpace ℝ (Fin 3) → S.punctured}
    {box : Set (EuclideanSpace ℝ (Fin 3))} {c r : ℝ} {K : Set (FramedPoint S.punctured)}
    (h : IsColumn π box c r K) {G : S.punctured × ℝ → S.punctured × ℝ} (hi : Injective G)
    (hG : ∀ p ∈ box, G =ᶠ[𝓝 (column π c r p)] id) :
    IsColumn π box c r (tangentMap thickeningModel thickeningModel G '' K) := by
  refine ⟨h.1, h.2.1, h.2.2.1, disjoint_left.2 ?_⟩
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ ⟨p, hp, e⟩
  have e' : G (column π c r p) = G v.proj := (hG p hp).self_of_nhds.trans e
  exact disjoint_left.1 h.2.2.2 ⟨v, hv, rfl⟩ ⟨p, hp, hi e'⟩

/-- The closed square of a chart of the plane, over which an interior column lies. -/
theorem exists_columnBase {ψ : EuclideanSpace ℝ (Fin 2) → S.punctured}
    (hψ : IsPositivePlaneChart S.puncturedOrientation ψ) :
    ∃ Q : Set S.punctured, IsClosed Q ∧ (∀ x ∈ Q, ¬(𝓡∂ 2).IsBoundaryPoint x) ∧
      ∀ p ∈ modelBox, ψ (Canon.Skein.planePoint p) ∈ Q := by
  refine ⟨ψ '' Metric.closedBall 0 2, ((isCompact_closedBall _ _).image hψ.1.continuous).isClosed,
    ?_, fun p hp => ⟨_, ?_, rfl⟩⟩
  · rintro _ ⟨w, -, rfl⟩
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hψ.isPlaneChartMap.isInteriorPoint w)
  · have h0 := abs_lt.1 (hp 0)
    have h1 := abs_lt.1 (hp 1)
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨zero_le_two, ?_⟩
    simp only [Canon.Skein.planePoint, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp
    nlinarith

/-- **A Kauffman triple of links is pinned over the dual points** in the same column. -/
theorem exists_endsOver_kauffmanTriple {X : Set S.carrier} (hX : IsDual S X)
    {α αA αB : Canon.Skein.StatedTangle S.punctured} (hα : S.IsLink α) (hA : S.IsLink αA)
    (hB : S.IsLink αB) (h : IsStatedKauffmanTriple S.puncturedOrientation α αA αB) :
    ∃ β βA βB : Canon.Skein.StatedTangle S.punctured,
      (α.IsIsotopic β ∧ S.IsLink β ∧ EndsOver S X β) ∧
      (αA.IsIsotopic βA ∧ S.IsLink βA ∧ EndsOver S X βA) ∧
      (αB.IsIsotopic βB ∧ S.IsLink βB ∧ EndsOver S X βB) ∧
      IsStatedKauffmanTriple S.puncturedOrientation β βA βB := by
  obtain ⟨ψ, c, r, K, E, hψ, hK, h0, h1, h2⟩ := h
  obtain ⟨Q, hQ, hQi, hQb⟩ := exists_columnBase hψ
  obtain ⟨G, β, hG, hGQ, hβ⟩ := exists_endsOver_family hX hQ hQi (0 : Fin 3) ![α, αA, αB]
    (fun i => by fin_cases i <;> assumption) fun i => by
      rw [show (![α, αA, αB] 0).statedEnds = E from statedEnds_of_agreesInColumn h0]
      fin_cases i <;> exact statedEnds_of_agreesInColumn (by assumption)
  obtain ⟨a1, a2, a3, a4, a5⟩ := hβ 0
  obtain ⟨b1, b2, b3, b4, b5⟩ := hβ 1
  obtain ⟨c1, c2, c3, c4, c5⟩ := hβ 2
  have hid : ∀ p ∈ modelBox, G =ᶠ[𝓝 (column (ψ ∘ Canon.Skein.planePoint) c r p)] id :=
    fun p hp => hGQ _ (hQb p hp)
  exact ⟨β 0, β 1, β 2, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ψ, c, r, _, _, hψ,
    isColumn_image hK hG hid, agreesInColumn_image h0 hid a4 a5,
    agreesInColumn_image h1 hid b4 b5, agreesInColumn_image h2 hid c4 c5⟩

end Skein.MarkedBridge
