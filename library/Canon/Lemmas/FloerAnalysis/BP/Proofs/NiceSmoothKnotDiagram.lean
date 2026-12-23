/-
Smooth doubly pointed diagrams of knots which are nice with respect to the first basepoint.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.NiceKnotFlow
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.KnotExistence

/-!
# Smooth nice diagrams of knots

Every knot has a smooth collared diagram with one basepoint of each kind in which every region
without the first basepoint is a bigon or a square; such a diagram is admissible for the first
basepoint alone.  Unlike a diagram which is nice for the two basepoints together, it can be
enlarged by a finger without losing these properties.

## Main results

* `FloerAnalysis.exists_smooth_niceKnotDiagram_of_isReadFromKnotFlow`: from any diagram read off
  from a flow which carries the knot, with the same genus.
* `FloerAnalysis.exists_smooth_niceKnotDiagram`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FloerAnalysis

open Canon Canon.Floer.Heegaard
open FloerAnalysis.Diag (IsSmoothDiagram level)

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A diagram read off from a flow which carries a knot gives, in every manifold diffeomorphic to
that of the flow, a smooth doubly pointed diagram of the same genus compatible with the knot in
which every region without the first basepoint is a bigon or a square, and which is admissible
for that basepoint. -/
theorem exists_smooth_niceKnotDiagram_of_isReadFromKnotFlow (o : Manifold.Orientation (𝓡 3) M)
    {N : ClosedOrientedManifold 3} (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (K : Knot.Link (𝓡 3) M 1)
    {K' : Circle → N.carrier} (hK : ∀ θ, K 0 θ = Φ (K' (Circle.exp θ)))
    {D : PointedHeegaardDiagram} {z : Fin D.numBasepoints → D.surface}
    (hk : D.numBasepoints = 1) (hz : ∀ i, z i ∈ D.curves.complement)
    (hr : ∀ i, IsReadFromKnotFlow D.orientation N K' D.curves.alpha D.curves.beta
      (D.curves.base i) (z i)) :
    ∃ (X : Type) (_ : TopologicalSpace X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X) (_ : IsManifold (𝓡 2) ∞ X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : ConnectedSpace X)
      (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → M) (H₁ H₂ : Set M)
      (a b : Fin (D.genus + 1 - 1) → Circle → X) (w z : X),
      IsSmoothDiagram o D.genus 1 oX C H₁ H₂ a b ![w] ∧
      IsSmoothDiagram o D.genus 1 oX C H₁ H₂ a b ![z] ∧
      Manifold3.IsKnotDiagram D.genus 1 H₁ H₂ (fun i => level C ∘ a i) (fun j => level C ∘ b j)
        (level C ∘ ![w]) (level C ∘ ![z]) K ∧
      Manifold3.IsNiceDiagram univ a b (range ![w]) ∧
      Manifold3.IsAdmissibleDiagram univ a b (range ![w]) := by
  obtain ⟨P, z, hg, hk, hz, hr, hn⟩ := exists_isNice_singleBase_of_isReadFromKnotFlow hk hz hr
  have hsub : Subsingleton (Fin P.numBasepoints) := hk ▸ inferInstance
  set i₀ : Fin P.numBasepoints := ⟨0, P.numBasepoints_pos⟩
  obtain ⟨oX, C, H₁, H₂, a, b, h, h', hd, ha, hb⟩ :=
    Diag.exists_isSmoothDiagram_isKnotDiagram o Φ K hK P z hk hz hr i₀
  obtain ⟨H, m, φ, -⟩ :=
    PointedHeegaardDiagram.exists_middleSurface_of_isReadFromKnotFlow (hr i₀)
  have := m.connectedSpace
  have : ConnectedSpace P.surface :=
    φ.toHomeomorph.symm.surjective.connectedSpace φ.toHomeomorph.symm.continuous
  have hidx : P.genus + 1 - 1 = P.genus + P.numBasepoints - 1 := by rw [hk]
  have hA : Manifold3.circleSet a = id '' P.curves.alphaUnion := by
    simp only [Manifold3.circleSet, image_id, ha, CurveSystem.alphaUnion,
      (finCongr hidx).surjective.iUnion_comp P.curves.alpha, ← finCongr_apply]
  have hB : Manifold3.circleSet b = id '' P.curves.betaUnion := by
    simp only [Manifold3.circleSet, image_id, hb, CurveSystem.betaUnion,
      (finCongr hidx).surjective.iUnion_comp P.curves.beta, ← finCongr_apply]
  have hw : id '' range P.curves.base ⊆ range ![P.curves.base i₀] := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨0, congrArg P.curves.base (Subsingleton.elim i₀ i)⟩
  rw [← hg]
  refine ⟨P.surface, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oX, C, H₁, H₂, a, b, P.curves.base i₀, z i₀, h, h', hd, ?_, ?_⟩ <;>
    rw [← range_id]
  · exact CurveSystem.isNiceDiagram_of_isNice IsEmbedding.id P.isTransverse
      P.finite_crossings hn hA hB hw
  · exact CurveSystem.isAdmissibleDiagram_of_isAdmissible IsEmbedding.id P.isTransverse
      (CurveSystem.isAdmissible_of_isNice P.isTransverse P.alpha_circle P.beta_circle
        P.alpha_disjoint P.beta_disjoint P.base_mem_complement
        (fun x hx => (P.existsUnique_base_alpha x hx).exists)
        (fun x hx => (P.existsUnique_base_beta x hx).exists) hn) hA hB hw

/-- Every knot in a closed connected oriented three-manifold has a smooth doubly pointed diagram
in which every region without the first basepoint is a bigon or a square, admissible for that
basepoint. -/
theorem exists_smooth_niceKnotDiagram [CompactSpace M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1) :
    ∃ (g : ℕ) (X : Type) (_ : TopologicalSpace X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X) (_ : IsManifold (𝓡 2) ∞ X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : ConnectedSpace X)
      (oX : Manifold.Orientation (𝓡 2) X) (C : X × ℝ → M) (H₁ H₂ : Set M)
      (a b : Fin (g + 1 - 1) → Circle → X) (w z : X),
      IsSmoothDiagram o g 1 oX C H₁ H₂ a b ![w] ∧ IsSmoothDiagram o g 1 oX C H₁ H₂ a b ![z] ∧
      Manifold3.IsKnotDiagram g 1 H₁ H₂ (fun i => level C ∘ a i) (fun j => level C ∘ b j)
        (level C ∘ ![w]) (level C ∘ ![z]) K ∧
      Manifold3.IsNiceDiagram univ a b (range ![w]) ∧
      Manifold3.IsAdmissibleDiagram univ a b (range ![w]) := by
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨D, z, hk, hz, hr, -⟩ := PointedHeegaardDiagram.exists_isNice_isReadFromKnotFlow N
    ((K.mapDiffeo Φ.symm).isSmoothEmbedding_toCircle 0)
  exact ⟨D.genus, exists_smooth_niceKnotDiagram_of_isReadFromKnotFlow o Φ K (fun θ => by
    rw [Knot.Link.toCircle_exp, Knot.Link.mapDiffeo_apply]
    exact (Φ.apply_symm_apply _).symm) hk hz hr⟩

end FloerAnalysis

end
