/-
Smooth admissible diagrams of knots.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.KnotExistence
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.NiceKnot
import Canon.Lemmas.Surface.TypeCompact

/-!
# Smooth admissible diagrams of knots

A flow which carries a knot, improved until its diagram with the two feet of the knot is nice,
gives a smooth diagram of the knot which is admissible for the two basepoints together.  Its
genus is the number of saddles of index one of the flow.

## Main results

* `FloerAnalysis.Diag.exists_smoothKnotDiagram_of_carriesKnot`;
* `FloerAnalysis.Diag.exists_smoothKnotDiagram`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

open Canon Canon.Floer.Heegaard

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A flow which carries a knot gives a smooth diagram with one basepoint of each kind which is
compatible with the knot and admissible for the two basepoints together, of genus the number of
saddles of index one of the flow. -/
theorem exists_smoothKnotDiagram_of_carriesKnot (o : Manifold.Orientation (𝓡 3) M)
    {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier] (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (K : Knot.Link (𝓡 3) M 1) {F : HeegaardFlow N}
    (hF : F.toLinearZeroFlow.CarriesKnot ((K.mapDiffeo Φ.symm).toCircle 0)) :
    ∃ (g : ℕ) (X : Type) (_ : TopologicalSpace X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X) (_ : IsManifold (𝓡 2) ∞ X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : ConnectedSpace X)
      (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → M) (H₁ H₂ : Set M)
      (a b : Fin (g + 1 - 1) → Circle → X) (w z : X),
      g = (F.zeros 1).card ∧
      IsSmoothDiagram o g 1 oX C H₁ H₂ a b ![w] ∧ IsSmoothDiagram o g 1 oX C H₁ H₂ a b ![z] ∧
      Manifold3.IsKnotDiagram g 1 H₁ H₂ (fun i => level C ∘ a i) (fun j => level C ∘ b j)
        (level C ∘ ![w]) (level C ∘ ![z]) K ∧
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) (fun i => level C ∘ a i) (fun j => level C ∘ b j)
        (range (level C ∘ ![w]) ∪ range (level C ∘ ![z])) := by
  obtain ⟨P, z, hk, hg, hz, hr, hn⟩ := exists_isNice_isReadFromKnotFlow_of_carriesKnot hF
  set i₀ : Fin P.numBasepoints := ⟨0, P.numBasepoints_pos⟩
  obtain ⟨oX, C, H₁, H₂, a, b, h, h', hd, ha, hb⟩ :=
    exists_isSmoothDiagram_isKnotDiagram o Φ K (fun θ => by
      rw [Knot.Link.toCircle_exp, Knot.Link.mapDiffeo_apply]
      exact (Φ.apply_symm_apply _).symm) P z hk hz hr i₀
  refine ⟨P.genus, P.surface, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, h.isOfType.connectedSpace, oX, C, H₁, H₂, a, b, P.curves.base i₀, z i₀, hg, h,
    h', hd, ?_⟩
  have hidx : P.genus + 1 - 1 = P.genus + P.numBasepoints - 1 := by rw [hk]
  have hsub : Subsingleton (Fin P.numBasepoints) := hk ▸ inferInstance
  rw [← h.range_eq]
  have ht : (P.curves.addBases z).IsTransverse P.orientation := fun p hp =>
    ⟨{ (P.isTransverse p hp).some with }⟩
  refine CurveSystem.isAdmissibleDiagram_of_isAdmissible h.isEmbedding_level ht
    (CurveSystem.isAdmissible_of_isNice ht P.alpha_circle P.beta_circle P.alpha_disjoint
      P.beta_disjoint (fun i => ?_) (fun x hx => ?_) (fun x hx => ?_) hn) ?_ ?_ ?_
  · induction i using Fin.addCases with
    | left i =>
      show Fin.append P.curves.base z (Fin.castAdd _ i) ∈ P.curves.complement
      rw [Fin.append_left]
      exact P.base_mem_complement i
    | right i =>
      show Fin.append P.curves.base z (Fin.natAdd _ i) ∈ P.curves.complement
      rw [Fin.append_right]
      exact hz i
  · obtain ⟨i, hi, -⟩ := P.existsUnique_base_alpha x hx
    exact ⟨Fin.castAdd _ i, by simpa [CurveSystem.addBases, CurveSystem.alphaUnion] using hi⟩
  · obtain ⟨i, hi, -⟩ := P.existsUnique_base_beta x hx
    exact ⟨Fin.castAdd _ i, by simpa [CurveSystem.addBases, CurveSystem.betaUnion] using hi⟩
  · show _ = level C '' ⋃ i, P.curves.alpha i
    rw [← (finCongr hidx).surjective.iUnion_comp P.curves.alpha]
    simp only [Manifold3.circleSet, range_comp, ← image_iUnion, ha, finCongr_apply]
  · show _ = level C '' ⋃ i, P.curves.beta i
    rw [← (finCongr hidx).surjective.iUnion_comp P.curves.beta]
    simp only [Manifold3.circleSet, range_comp, ← image_iUnion, hb, finCongr_apply]
  · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    induction j using Fin.addCases with
    | left i =>
      exact Or.inl ⟨0, congrArg (level C) ((congrArg P.curves.base (Subsingleton.elim i₀ i)).trans
        (Fin.append_left P.curves.base z i).symm)⟩
    | right i =>
      exact Or.inr ⟨0, congrArg (level C) ((congrArg z (Subsingleton.elim i₀ i)).trans
        (Fin.append_right P.curves.base z i).symm)⟩

/-- Every knot in a closed connected oriented three-manifold has a smooth diagram with one
basepoint of each kind which is compatible with it and admissible for the two basepoints
together. -/
theorem exists_smoothKnotDiagram [CompactSpace M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1) :
    ∃ (g : ℕ) (X : Type) (_ : TopologicalSpace X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X) (_ : IsManifold (𝓡 2) ∞ X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : ConnectedSpace X)
      (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → M) (H₁ H₂ : Set M)
      (a b : Fin (g + 1 - 1) → Circle → X) (w z : X),
      IsSmoothDiagram o g 1 oX C H₁ H₂ a b ![w] ∧ IsSmoothDiagram o g 1 oX C H₁ H₂ a b ![z] ∧
      Manifold3.IsKnotDiagram g 1 H₁ H₂ (fun i => level C ∘ a i) (fun j => level C ∘ b j)
        (level C ∘ ![w]) (level C ∘ ![z]) K ∧
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) (fun i => level C ∘ a i) (fun j => level C ∘ b j)
        (range (level C ∘ ![w]) ∪ range (level C ∘ ![z])) := by
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨F, hF⟩ := exists_heegaardFlow_carriesKnot N
    ((K.mapDiffeo Φ.symm).isSmoothEmbedding_toCircle 0)
  obtain ⟨g, X, i1, i2, i3, i4, i5, i6, oX, C, H₁, H₂, a, b, w, z, -, h⟩ :=
    exists_smoothKnotDiagram_of_carriesKnot o Φ K hF
  exact ⟨g, X, i1, i2, i3, i4, i5, i6, oX, C, H₁, H₂, a, b, w, z, h⟩

end FloerAnalysis.Diag

end
