/-
Doubly pointed diagrams of knots which are nice with respect to the first basepoint.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.NiceSmoothKnotDiagram
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.DiagramExistence
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.NiceKnot
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.PositiveGenusKnotFlow

/-!
# Nice doubly pointed diagrams of knots

A knot carried by a flow with at least one saddle of index one has an admissible doubly pointed
diagram in which every region without the first basepoint is a bigon or a square, the second
basepoint lying off the circles.  This is where the induction on the pairs of basepoints starts.

## Main results

* `FloerAnalysis.exists_niceKnotDiagramOf_of_carriesKnot`.
* `FloerAnalysis.exists_niceKnotDiagramOf`: every knot has such a diagram.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FloerAnalysis

open Canon Canon.Floer.Heegaard
open FloerAnalysis.Diag (IsSmoothDiagram level exists_generic_complexStructure)

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A smooth diagram of a knot of positive genus, nice and admissible for the first basepoint,
gives such a doubly pointed diagram of the knot on a Riemann surface. -/
theorem exists_niceKnotDiagramOf_of_smooth {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {X : Type}
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → M} {H₁ H₂ : Set M}
    {a b : Fin (g + 1 - 1) → Circle → X} {w z : Fin 1 → X}
    (h : IsSmoothDiagram o g 1 oX C H₁ H₂ a b w) (h' : IsSmoothDiagram o g 1 oX C H₁ H₂ a b z)
    (hg : 0 < g) {K : Knot.Link (𝓡 3) M 1}
    (hK : Manifold3.IsKnotDiagram g 1 H₁ H₂ (fun i => level C ∘ a i) (fun j => level C ∘ b j)
      (level C ∘ w) (level C ∘ z) K)
    (hn : Manifold3.IsNiceDiagram univ a b (range w))
    (hA : Manifold3.IsAdmissibleDiagram univ a b (range w)) :
    ∃ (D : PointedDiagram) (z' : Fin D.k → D.Surface),
      D.k = 1 ∧ D.genus = g ∧ D.IsKnotDiagramOf o z' K ∧ D.IsAdmissible ∧
      (∀ i, z' i ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) ∧
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) := by
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, -, hΦ, -⟩ :=
    exists_generic_complexStructure h.isOfType oX (finite_empty (α := X))
  have hd : 0 < g + 1 - 1 := by omega
  have hι : IsEmbedding ⇑Φ.symm := Φ.symm.toHomeomorph.isEmbedding
  refine ⟨h.toPointedDiagram hoS hΦ hd, Φ.symm ∘ z, rfl, rfl, h.isKnotDiagramOf hoS hΦ hd hK,
    ?_, fun i hi => ?_, ?_⟩
  · have e := hA.image hι
    rw [image_univ, (show Surjective ⇑Φ.symm from Φ.symm.surjective).range_eq, ← range_comp] at e
    exact e
  · refine h'.basepoint_notMem i ?_
    change Φ.symm (z i) ∈ Manifold3.circleSet (fun j => Φ.symm ∘ a j) ∪
      Manifold3.circleSet (fun j => Φ.symm ∘ b j) at hi
    rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← image_union,
      (show Injective ⇑Φ.symm from Φ.symm.injective).mem_set_image] at hi
    exact hi
  · have e := hn.image hι
    rw [image_univ, (show Surjective ⇑Φ.symm from Φ.symm.surjective).range_eq, ← range_comp] at e
    exact e

/-- A knot in a three-manifold, carried in a diffeomorphic one by a flow with a saddle of index
one, has an admissible doubly pointed diagram, nice with respect to the first basepoint, whose
genus is the number of these saddles. -/
theorem exists_niceKnotDiagramOf_of_carriesKnot [CompactSpace M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) {N : ClosedOrientedManifold 3}
    (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (K : Knot.Link (𝓡 3) M 1) {K' : Circle → N.carrier}
    (hK : ∀ θ, K 0 θ = Φ (K' (Circle.exp θ))) {G : HeegaardFlow N}
    (hG : G.toLinearZeroFlow.CarriesKnot K') (hpos : 0 < (G.zeros 1).card) :
    ∃ (D : PointedDiagram) (z : Fin D.k → D.Surface),
      D.k = 1 ∧ D.genus = (G.zeros 1).card ∧ D.IsKnotDiagramOf o z K ∧ D.IsAdmissible ∧
      (∀ i, z i ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) ∧
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) := by
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨P, z, hk, hg, hz, hr, -⟩ :=
    Diag.exists_isNice_isReadFromKnotFlow_of_carriesKnot hG
  obtain ⟨X, _, _, _, _, _, _, oX, C, H₁, H₂, a, b, w, z', h, h', hd, hn, hA⟩ :=
    exists_smooth_niceKnotDiagram_of_isReadFromKnotFlow o Φ K hK hk hz hr
  obtain ⟨D, z'', hDk, hDg, h⟩ :=
    exists_niceKnotDiagramOf_of_smooth h h' (hg ▸ hpos) hd hn hA
  exact ⟨D, z'', hDk, hDg.trans hg, h⟩

/-- Every knot in a connected closed oriented three-manifold has an admissible doubly pointed
diagram of genus at least two which is nice with respect to the first basepoint, the second lying
off the circles. -/
theorem exists_niceKnotDiagramOf [CompactSpace M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1) :
    ∃ (D : PointedDiagram) (z : Fin D.k → D.Surface),
      D.k = 1 ∧ 2 ≤ D.genus ∧ D.IsKnotDiagramOf o z K ∧ D.IsAdmissible ∧
      (∀ i, z i ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) ∧
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) := by
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace N.carrier := Φ.symm.surjective.connectedSpace Φ.symm.continuous
  let L : Knot.Link (𝓡 3) N.carrier 1 := K.mapDiffeo Φ.symm
  have hL := L.isSmoothEmbedding_toCircle 0
  obtain ⟨f, ψ₀, ψ₁, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_isMorseFunction_adapted hL
  have hA : Diag.IsAdaptedHeight (L.toCircle 0) f ψ₀ ψ₁ := ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  -- two cancelling pairs make the genus at least two
  obtain ⟨f₁, φ₀, φ₁, hB, hgenus⟩ := hA.exists_genus_succ hL
  obtain ⟨f₂, χ₀, χ₁, hC, hgenus'⟩ := hB.exists_genus_succ hL
  obtain ⟨G₀, -, e₀⟩ := hA.exists_heegaardFlow hL
  obtain ⟨G, hG, e⟩ := hC.exists_heegaardFlow hL
  obtain ⟨D, z, hk, hg, h⟩ := exists_niceKnotDiagramOf_of_carriesKnot o Φ K
    (fun θ => by rw [Knot.Link.toCircle_exp]; exact (Φ.apply_symm_apply _).symm) hG (by omega)
  exact ⟨D, z, hk, by omega, h⟩

end FloerAnalysis

end
