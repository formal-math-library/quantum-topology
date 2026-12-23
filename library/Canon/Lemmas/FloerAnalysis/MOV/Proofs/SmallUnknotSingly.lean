/-
Singly pointed diagrams are connected once doubly pointed ones of small unknots are.
-/
import Canon.Bridge.Proofs.Manifold.DiscTheorem
import Canon.FloerAnalysis.MoveSequence
import Canon.Lemmas.FloerAnalysis.Grid.DiagramDiffeomorph
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SmallUnknot
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold3.DiagramTransport
import Canon.Lemmas.Manifold3.SurfaceStructureDiffeomorph

/-!
# Singly pointed diagrams through doubly pointed ones

Two diagrams with one basepoint of a connected oriented three-manifold are diagrams of two small
unknots, and these differ by a diffeomorphism which preserves orientation.  So both are doubly
pointed diagrams of one null-homologous knot; a sequence of moves which joins them as such
becomes, when the second basepoints are forgotten, one of singly pointed diagrams.

## Main results

* `FloerAnalysis.PointedDiagram.IsKnotDiagramOf.map_diffeomorph`: knot diagrams follow
  diffeomorphisms.
* `FloerAnalysis.PointedDiagram.AreJoinedByAdmissibleMoves.forget`: forgetting further points.
* `FloerAnalysis.areJoinedByAdmissibleMoves_of_isDiagramOf`: the reduction.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- A homeomorphism carries Heegaard diagrams compatible with a knot to such diagrams of the
image knot. -/
theorem isKnotDiagram_image {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {g k : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M}
    {w z : Fin k → M} {K : Knot.Link (𝓡 3) M 1}
    {K' : Knot.Link (𝓡 3) N 1} (e : M ≃ₜ N)
    (hK : ∀ t, K' 0 t = e (K 0 t))
    (h : Manifold3.IsKnotDiagram g k H₁ H₂ α β w z K) :
    Manifold3.IsKnotDiagram g k (e '' H₁) (e '' H₂) (fun i => e ∘ α i) (fun j => e ∘ β j)
      (e ∘ w) (e ∘ z) K' := by
  have hmem : ∀ (A : Set M) (x : M), e x ∈ e '' A ↔ x ∈ A := fun A x => e.injective.mem_set_image
  have hcar : K'.carrier = e '' K.carrier := by
    ext y
    simp only [Knot.Link.carrier, mem_iUnion, mem_range, mem_image]
    constructor
    · rintro ⟨i, t, rfl⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨K 0 t, ⟨0, t, rfl⟩, (hK t).symm⟩
    · rintro ⟨x, ⟨i, t, rfl⟩, rfl⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ⟨0, t, hK t⟩
  have hinter : e '' H₁ ∩ e '' H₂ = e '' (H₁ ∩ H₂) := (image_inter e.injective).symm
  refine ⟨⟨h.isPointed.1.map_homeomorph e, h.isPointed.2.map_homeomorph e⟩, fun i => ?_, ?_,
    ?_, ?_, ?_⟩
  · obtain ⟨s, t, ε, hε, hs, ht, hu⟩ := h.crosses i
    refine ⟨s, t, ε, hε, by rw [hK, hs, Function.comp_apply],
      by rw [hK, ht, Function.comp_apply], fun u hu' => ?_⟩
    simpa [hK, hmem] using hu u hu'
  · rw [range_comp, range_comp]
    exact (disjoint_image_iff e.injective).2 h.disjoint_basepoints
  · rw [hcar, hinter, ← image_inter e.injective, h.carrier_inter, image_union, range_comp,
      range_comp]
  · obtain ⟨D, hD, hdis, hH, hk, hsub⟩ := h.lower_arcs
    refine ⟨fun i => e ∘ D i, fun i => ⟨e.isEmbedding.comp (hD i).1, ?_⟩, fun i j hij => ?_,
      fun i x => ?_, fun i x => ?_, ?_⟩
    · rw [range_comp, Manifold3.circleSet_comp e, ← image_sdiff e.injective]
      exact image_mono (hD i).2
    · simp only [range_comp]
      exact (disjoint_image_iff e.injective).2 (hdis hij)
    · show e (D i x) ∈ _ ↔ _
      rw [hmem]
      exact hH i x
    · show e (D i x) ∈ _ ↔ _
      rw [hcar, hmem]
      exact hk i x
    · rw [hcar, ← image_inter e.injective]
      simp only [range_comp, ← image_iUnion]
      exact image_mono hsub
  · obtain ⟨D, hD, hdis, hH, hk, hsub⟩ := h.upper_arcs
    refine ⟨fun i => e ∘ D i, fun i => ⟨e.isEmbedding.comp (hD i).1, ?_⟩, fun i j hij => ?_,
      fun i x => ?_, fun i x => ?_, ?_⟩
    · rw [range_comp, Manifold3.circleSet_comp e, ← image_sdiff e.injective]
      exact image_mono (hD i).2
    · simp only [range_comp]
      exact (disjoint_image_iff e.injective).2 (hdis hij)
    · show e (D i x) ∈ _ ↔ _
      rw [hmem]
      exact hH i x
    · show e (D i x) ∈ _ ↔ _
      rw [hcar, hmem]
      exact hk i x
    · rw [hcar, ← image_inter e.injective]
      simp only [range_comp, ← image_iUnion]
      exact image_mono hsub

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N]

/-- A diffeomorphism which preserves orientation carries the diagrams of a knot to diagrams of
the image knot. -/
theorem PointedDiagram.IsKnotDiagramOf.map_diffeomorph {o : Manifold.Orientation (𝓡 3) M}
    {o' : Manifold.Orientation (𝓡 3) N} {D : PointedDiagram} {z : Fin D.k → D.Surface}
    {K : Knot.Link (𝓡 3) M 1} {K' : Knot.Link (𝓡 3) N 1}
    (h : D.IsKnotDiagramOf o z K) (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hφ : o.Preserves o' φ)
    (hK : ∀ t, K' 0 t = φ (K 0 t)) : D.IsKnotDiagramOf o' z K' := by
  obtain ⟨H₁, H₂, ι, hc, hd⟩ := h
  have hd' := isKnotDiagram_image φ.toHomeomorph hK hd
  refine ⟨φ '' H₁, φ '' H₂, φ ∘ ι, ⟨?_, isSurfaceComplexStructure_map hc.complexStructure φ hφ,
    fun i => (hc.lower_isSmoothEmbedding i).diffeomorph_comp φ,
    fun j => (hc.upper_isSmoothEmbedding j).diffeomorph_comp φ, fun i j s t hst => ?_⟩, hd'⟩
  · exact hd'.isPointed.1
  · obtain ⟨ε, hε⟩ := hc.exists_crossing i j s t (φ.injective hst)
    exact ⟨ε, hε.map_diffeomorph φ hφ⟩

/-- Two small unknots of a connected manifold differ by a diffeomorphism which preserves every
orientation. -/
theorem exists_diffeomorph_smallUnknot [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M)
    {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ)
      (hinj : Injective ψ)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o ψ)
    (hψ' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ') (hinj' : Injective ψ')
    (ho' : (Manifold.Orientation.euclidean 3).Preserves o ψ') :
    ∃ φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, o.Preserves o φ ∧
      ∀ t, smallUnknot ψ' hψ' hinj' 0 t = φ (smallUnknot ψ hψ hinj 0 t) := by
  obtain ⟨φ, hφ, -, heq⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected o isOpen_univ
    isPreconnected_univ (fun x _ => BoundarylessManifold.isInteriorPoint) hψ hinj ho
    (fun v => mem_univ _) hψ' hinj' ho' (fun v => mem_univ _)
  refine ⟨φ, hφ o, fun t => ?_⟩
  rw [smallUnknot_apply, smallUnknot_apply,
    heq _ (mem_closedBall_zero_iff.2 (norm_unknotCurve_le t))]

namespace PointedDiagram

/-- A move which respects some further points is a move. -/
theorem IsMove.forget {D D' : PointedDiagram} {z : Set D.Surface} {z' : Set D'.Surface}
    (h : IsMove D z D' z') : IsMove D ∅ D' ∅ := by
  have hsub : range D'.w ∪ ∅ ⊆ range D'.w ∪ z' := union_subset_union_right _ (empty_subset _)
  have hiso : ∀ {n m : ℕ} {γ : Fin n → Circle → D'.Surface} {γ' : Fin m → Circle → D'.Surface},
      IsSmoothCircleIsotopy (range D'.w ∪ z') γ γ' →
        IsSmoothCircleIsotopy (range D'.w ∪ ∅) γ γ' :=
    fun ⟨F, h₁, h₂, h₃, h₄⟩ => ⟨F, h₁, h₂, h₃, fun t ht =>
      ⟨fun i => ⟨((h₄ t ht).1 i).1, ((h₄ t ht).1 i).2.mono_right hsub⟩, (h₄ t ht).2⟩⟩
  have hslide : ∀ {n m : ℕ} {γ : Fin n → Circle → D'.Surface} {γ' : Fin m → Circle → D'.Surface},
      IsSmoothHandleslide (range D'.w ∪ z') γ γ' →
        IsSmoothHandleslide (range D'.w ∪ ∅) γ γ' :=
    fun ⟨σ, i, j, hij, hl, U, P, hU, hUs, hP, hPs, hPd, hav, hrest⟩ =>
      ⟨σ, i, j, hij, hl, U, P, hU, hUs, hP, hPs, hPd, hav.mono_right hsub, hrest⟩
  rcases h with ⟨e, he, _⟩ | ⟨e, hw, _, hl, hu⟩ | ⟨e, hw, _, hc⟩ | hs | hs
  · exact Or.inl ⟨e, he, image_empty _⟩
  · exact Or.inr (Or.inl ⟨e, hw, image_empty _, hiso hl, hiso hu⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨e, hw, image_empty _, ?_⟩))
    exact hc.imp (fun h => ⟨h.1, hslide h.2⟩) fun h => ⟨h.1, hslide h.2⟩
  · obtain ⟨p, a, b, c, f, hp, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := hs
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, a, b, c, f,
      fun hp' => hp (union_subset_union_right _ (empty_subset _) hp'),
      h1, h2, h3, h4, h5, h6, h7, h8, h9, image_empty _⟩)))
  · obtain ⟨p, a, b, c, f, hp, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := hs
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, a, b, c, f,
      fun hp' => hp (union_subset_union_right _ (empty_subset _) hp'),
      h1, h2, h3, h4, h5, h6, h7, h8, h9, image_empty _⟩)))

/-- Diagrams joined with further points are joined without them. -/
theorem AreJoinedByAdmissibleMoves.forget {D D' : PointedDiagram} {z : Set D.Surface}
    {z' : Set D'.Surface} (h : D.AreJoinedByAdmissibleMoves z D' z') :
    D.AreJoinedByAdmissibleMoves ∅ D' ∅ :=
  ⟨h.1, Relation.ReflTransGen.lift
    (r := fun P Q : Σ E : PointedDiagram, Set E.Surface =>
      IsMove P.1 P.2 Q.1 Q.2 ∧ Q.1.IsAdmissible)
    (p := fun P Q : Σ E : PointedDiagram, Set E.Surface =>
      IsMove P.1 P.2 Q.1 Q.2 ∧ Q.1.IsAdmissible)
    (fun P => ⟨P.1, ∅⟩) (fun _ _ hPQ => ⟨hPQ.1.forget, hPQ.2⟩) _ _ h.2⟩

end PointedDiagram

/-- If any two admissible doubly pointed diagrams of each null-homologous knot of a connected
oriented three-manifold are joined by admissible moves, then any two admissible singly pointed
diagrams of the manifold are joined by admissible moves avoiding the basepoint.

Route: departs from the relative Morse theory without a knot: both diagrams are doubly pointed
diagrams of one small unknot by `exists_isKnotDiagramOf_smallUnknot` and
`Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected`, and
`PointedDiagram.AreJoinedByAdmissibleMoves.forget` drops the second basepoints. -/
theorem areJoinedByAdmissibleMoves_of_isDiagramOf [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M)
    (hknot : ∀ K : Knot.Link (𝓡 3) M 1, K.IsNullHomologous →
      ∀ (D D' : PointedDiagram) (z : Fin D.k → D.Surface) (z' : Fin D'.k → D'.Surface),
        D.k = 1 → D'.k = 1 → D.IsKnotDiagramOf o z K → D'.IsKnotDiagramOf o z' K →
          D.IsAdmissible → D'.IsAdmissible →
            D.AreJoinedByAdmissibleMoves (range z) D' (range z'))
    (D D' : PointedDiagram) (hk : D.k = 1) (hk' : D'.k = 1) (hD : D.IsDiagramOf o)
    (hD' : D'.IsDiagramOf o) (hA : D.IsAdmissible) (hA' : D'.IsAdmissible) :
    D.AreJoinedByAdmissibleMoves ∅ D' ∅ := by
  obtain ⟨ψ, hψ, hinj, z, ho, hz⟩ := exists_isKnotDiagramOf_smallUnknot hk hD
  obtain ⟨ψ', hψ', hinj', z', ho', hz'⟩ := exists_isKnotDiagramOf_smallUnknot hk' hD'
  obtain ⟨φ, hφ, heq⟩ := exists_diffeomorph_smallUnknot o hψ' hinj' ho' hψ hinj ho
  exact (hknot _ isNullHomologous_smallUnknot D D' z z' hk hk' hz
    (hz'.map_diffeomorph φ hφ heq) hA hA').forget

end FloerAnalysis

end
