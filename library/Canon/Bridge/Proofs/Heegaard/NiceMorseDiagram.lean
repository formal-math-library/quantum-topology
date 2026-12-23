/-
Nice Heegaard diagrams of knots read off from Morse functions.
-/
import Canon.Bridge.Proofs.Heegaard.KnotExistence
import Canon.Lemmas.Links3.Proofs.Heegaard.MorseDiagram

/-!
# Nice diagrams of knots by Morse functions

A Heegaard diagram with two kinds of base points is compatible with a knot in the sense of Sarkar
and Wang if it is read off from a self-indexing Morse function and a gradient-like field for which
the knot is a union of flow lines through all minima and maxima.  Every knot in a closed connected
oriented three-manifold has a nice diagram of this kind.

## Main result

* `Bridge.exists_isMorseDiagram_isNiceDiagram`
-/

open Set Manifold
open scoped ContDiff

noncomputable section

namespace Bridge

open Canon.Floer.Heegaard Published3.Links

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- **Nice diagrams of knots by Morse functions** (Sarkar and Wang).  For every knot `K` in a closed
connected oriented three-manifold there is a self-indexing Morse function `f` with a gradient-like
field `X` such that

* `K` is a union of flow lines, and the critical points on `K` are those of index zero and three;
* `K` meets the level `3 / 2` in the points `w`, where it crosses upwards, and in the points `z`,
  where it crosses downwards;
* the diagram `(α, β, w)` read off from `f` and `X` is nice: every region of the level that contains
  no point of `w` and no point of `z` is a bigon or a square.

The circles and both kinds of points are a diagram compatible with `K` in the sense of
`Manifold3.IsKnotDiagram`, on the splitting along the level. -/
theorem exists_isMorseDiagram_isNiceDiagram {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1) :
    ∃ (f : M → ℝ) (X : ∀ q : M, TangentSpace (𝓡 3) q) (g k : ℕ)
      (α β : Fin (g + k - 1) → Circle → M) (w z : Fin k → M),
      Published3.HeegaardDiagram.IsMorseDiagram f X g k α β w ∧
      (∀ p, IsCriticalPoint (𝓡 3) f p → (p ∈ K.carrier ↔ f p = 0 ∨ f p = 3)) ∧
      (∀ γ : ℝ → M, IsMIntegralCurve γ X → γ 0 ∈ K.carrier → range γ ⊆ K.carrier) ∧
      K.carrier ∩ {q | f q = 3 / 2} = range w ∪ range z ∧
      (∀ i θ, K 0 θ = w i → 0 < deriv (fun s => f (K 0 s)) θ) ∧
      (∀ i θ, K 0 θ = z i → deriv (fun s => f (K 0 s)) θ < 0) ∧
      Manifold3.IsKnotDiagram g k {q | f q ≤ 3 / 2} {q | 3 / 2 ≤ f q} α β w z K ∧
      Manifold3.IsNiceDiagram {q | f q = 3 / 2} α β (range w ∪ range z) := by
  let N : Canon.ClosedOrientedManifold 3 := ⟨M, o.toOther⟩
  obtain ⟨H, z, -, hc, hn⟩ := PointedHeegaardDiagram.exists_isNice_isCompatibleWithKnot N
    (K.isSmoothEmbedding_toCircle 0)
  obtain ⟨L, hLK, f, X, ι, α, β, hM, hL, hα, hβ, h⟩ := KnotDiagram.isCompatibleWithKnot_iff.1 hc
  obtain rfl : L = K := Knot.Link.ext fun i t => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [← Knot.Link.toCircle_exp, hLK]
    exact K.toCircle_exp 0 t
  have hα' := h.isPointed.1.lower_isEmbedding
  have hβ' := h.isPointed.1.upper_isEmbedding
  obtain ⟨-, -, hw, hz⟩ := (KnotDiagram.isLinkDiagram_iff hM hL hα' hα hβ' hβ).1 h
  have hX : X = fun x => (2⁻¹ : ℝ) • (2 : ℝ) • X x := funext fun x => by simp
  have hlev : range ι = {q | f q = 3 / 2} := hM.2.2.2.1
  have hlev' : {q : M | f q ≤ 3 / 2} ∩ {q | 3 / 2 ≤ f q} = {q | f q = 3 / 2} := by
    ext q
    exact (le_antisymm_iff (a := f q)).symm
  refine ⟨f, fun x => (2 : ℝ) • X x, H.genus, H.numBasepoints, α, β, ι ∘ H.curves.base, ι ∘ z,
    ((MorseDiagram.isMorseDiagram_iff hα' hβ' hα hβ).1 (hX ▸ hM)).2, hL.1, fun γ hγ h0 => ?_,
    hlev' ▸ h.carrier_inter, hw, hz, ⟨h.isPointed, fun i => ?_, h.disjoint_basepoints,
      h.carrier_inter, h.lower_arcs, h.upper_arcs⟩, ?_⟩
  · rintro _ ⟨t, rfl⟩
    have hδ : IsMIntegralCurve (I := 𝓡 3) (γ ∘ (· * (2⁻¹ : ℝ))) X := by
      rw [hX]
      exact hγ.comp_mul 2⁻¹
    have := hL.2 _ h0 _ hδ (by simp) (mem_range_self (t * 2))
    simpa using this
  · obtain ⟨c, d, s, t, ε, hε, hs, ht, hu⟩ := h.crosses i
    obtain rfl : c = 0 := Subsingleton.elim _ _
    obtain rfl : d = 0 := Subsingleton.elim _ _
    exact ⟨s, t, ε, hε, hs, ht, hu⟩
  · rw [← hlev]
    refine CurveSystem.isNiceDiagram_of_isNice hM.2.2.1.isEmbedding (H := H.curves.addBases z)
      (fun p hp => ⟨{ (H.isTransverse p hp).some with }⟩) H.finite_crossings hn
      (image_iUnion ▸ iUnion_congr hα) (image_iUnion ▸ iUnion_congr hβ) ?_
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    induction j using Fin.addCases with
    | left i => exact Or.inl ⟨i, congrArg ι (Fin.append_left _ _ i).symm⟩
    | right i => exact Or.inr ⟨i, congrArg ι (Fin.append_right _ _ i).symm⟩

end Bridge

end
