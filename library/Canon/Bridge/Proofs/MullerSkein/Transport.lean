/-
The seed and the bounds for a surface of any universe, along a copy as a marked surface of the
other part of the library.
-/
import Canon.Bridge.Proofs.MullerSkein.Assembly
import Canon.Bridge.Proofs.MullerSkein.EdgeClassIff
import Canon.Bridge.Proofs.MullerSkein.Model
import Canon.Lemmas.Skein.MullerTransport.BraceletClass

/-!
# The seed and the bounds along a copy of the surface

Let a marked surface of the other part of the library, with a triangulation, be diffeomorphic to a surface of
any universe, and let an isomorphism of its Muller algebra with the skein algebra of the copy
send some link of an edge to each class of that edge. Then the classes of an edge are exactly the
image of its links, and the skein algebra of the surface has a skew field of fractions with the
seed of the triangulation and the bounds in it.

## Main results

* `Canon.IdealTriangulation.isEdgeClass_iff_of_forall_exists`;
* `Canon.IdealTriangulation.exists_isSkewFieldOfFractions_and_seed_of_diffeomorph`.
-/

noncomputable section

open scoped Manifold ContDiff

universe w w' z

namespace Canon.IdealTriangulation

open _root_.Canon.MarkedSurface _root_.Skein _root_.Skein.MullerSkein

variable {M : MarkedSurface} (T₂ : IdealTriangulation M) {S₀ : Type*} [TopologicalSpace S₀]
  [ChartedSpace (EuclideanHalfSpace 2) S₀] [IsManifold (𝓡∂ 2) ∞ S₀]
  {o₀ : _root_.Manifold.Orientation (𝓡∂ 2) S₀} {V : TopologicalSpace.Opens S₀}
  {F E : Type*} (T₀ : Surface.IdealTriangulation V F E) (eE : Fin T₂.numEdges ≃ E)
  {R : Type w} [CommRing R] {v : Rˣ}

/-- All links of one edge have one class, so where every class of an edge is the image of a link
of it, and there is a class, the classes of the edge are exactly the images of its links. -/
theorem isEdgeClass_iff_of_forall_exists (hb : M.BoundaryMarked) (hT : IsTriangulation o₀ T₀)
    (ψ : MullerAlgebra M R v →ₐ[R] MullerSkein o₀ ((V : Set S₀)ᶜ) R (v ^ 2))
    (hcls : ∀ i x, IsEdgeClass o₀ v T₀ (eE i) x →
      ∃ L, T₂.IsEdgeLink i L ∧ x = ψ (MullerAlgebra.mk R v L))
    {i : Fin T₂.numEdges} {L : MarkedSurface.Link M} (hL : T₂.IsEdgeLink i L)
    (x : MullerSkein o₀ ((V : Set S₀)ᶜ) R (v ^ 2)) :
    IsEdgeClass o₀ v T₀ (eE i) x ↔ x = ψ (MullerAlgebra.mk R v L) := by
  obtain ⟨μ, hμ, hbal, hval⟩ := hb.hasBalancedTraces_any v T₂
  obtain ⟨φ, hφ, hφv, -⟩ := T₂.exists_torusEmbedding hb μ hμ hbal hval
  have key : ∀ x, IsEdgeClass o₀ v T₀ (eE i) x → x = ψ (MullerAlgebra.mk R v L) := fun x hx => by
    obtain ⟨L', hL', rfl⟩ := hcls i x hx
    exact congrArg ψ (hφ ((hφv i L' hL').trans (hφv i L hL).symm))
  refine ⟨key x, ?_⟩
  rintro rfl
  obtain ⟨x₀, hx₀⟩ := Surface.IdealTriangulation.exists_isEdgeClass T₀ v hT (eE i)
  exact key x₀ hx₀ ▸ hx₀

variable {S : Type w'} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : _root_.Manifold.Orientation (𝓡∂ 2) S}
  {U : TopologicalSpace.Opens S} (T : Surface.IdealTriangulation U F E)
  (Φ : S₀ ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S)

/-- **The seed and the bounds in every skew field of fractions** of the skein algebra of a
surface, along an isomorphism of a Muller algebra with the skein algebra of its copy that sends
some link of an edge to each class of the edge. -/
theorem exists_isSkewFieldOfFractions_and_seed_of_diffeomorph [Fintype F] [Fintype E]
    [DecidableEq E] [IsDomain R] (hb : M.BoundaryMarked)
    (hj : IsMarkedInclusion o₀ o (V : Set S₀)ᶜ (U : Set S)ᶜ Φ)
    (hinv : IsMarkedInclusion o o₀ (U : Set S)ᶜ (V : Set S₀)ᶜ Φ.symm)
    (ho : o₀.Preserves o Φ) (himg : Φ '' V = U) (hside₀ : T₀.side = T.side)
    (hface : ∀ f x, Φ (T₀.faceMap f x) = T.faceMap f x) (hT : IsTriangulation o T)
    (eF : Fin T₂.numFaces ≃ F) (hside : ∀ f k, eE (T₂.side f k) = T₀.side (eF f) k)
    (ψ : MullerAlgebra M R v →ₐ[R] MullerSkein o₀ ((V : Set S₀)ᶜ) R (v ^ 2))
    (hψ : Function.Bijective ψ)
    (hcls : ∀ i x, IsEdgeClass o₀ v T₀ (eE i) x →
      ∃ L, T₂.IsEdgeLink i L ∧ x = ψ (MullerAlgebra.mk R v L)) :
    (∃ (K : Type (max w w')) (_ : DivisionRing K) (_ : Algebra R K)
        (φ : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K),
        IsSkewFieldOfFractions φ.toRingHom) ∧
      ∀ {K : Type z} [DivisionRing K] [Algebra R K]
        (φ : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K),
        IsSkewFieldOfFractions φ.toRingHom →
        ∃ (ex : Finset E) (Sd : Cluster.QuantumSeed v K ex) (L : Subalgebra R K),
          _root_.Skein.MullerSkein.IsTriangulationSeed o v T φ Sd ∧ IsLocalizedAlgebra o v T φ L ∧
          Sd.clusterAlgebra ≤ L ∧ L ≤ Sd.upperClusterAlgebra ∧
          ((∀ x : M.carrier, ∃ p ∈ M.marked, ∃ p' ∈ M.marked,
              p ≠ p' ∧ p ∈ connectedComponent x ∧ p' ∈ connectedComponent x) →
            Sd.clusterAlgebra = L ∧ L = Sd.upperClusterAlgebra) := by
  have hT₀ : IsTriangulation o₀ T₀ :=
    (isTriangulation_iff_of_diffeomorph Φ hj hinv ho himg hside₀ hface).2 hT
  set μ := _root_.Skein.MullerSkein.map hj R (v ^ 2)
  have hμ : Function.Bijective μ :=
    ⟨Function.LeftInverse.injective
      (g := _root_.Skein.MullerSkein.map hinv R (v ^ 2))
      (map_leftInverse hj hinv Φ.symm_apply_apply (v ^ 2)),
      fun y => ⟨_, map_leftInverse hinv hj Φ.apply_symm_apply (v ^ 2) y⟩⟩
  refine T₂.exists_isSkewFieldOfFractions_and_seed T hb hT eE eF
    (fun f k => (hside f k).trans (congrFun (congrFun hside₀ _) _))
    (μ.comp ψ) (hμ.comp hψ) fun i L y hL => ?_
  obtain ⟨x, rfl⟩ := hμ.2 y
  rw [isEdgeClass_map_iff Φ hj hinv ho himg hside₀ hface,
    T₂.isEdgeClass_iff_of_forall_exists T₀ eE hb hT₀ ψ hcls hL x]
  exact hμ.1.eq_iff.symm

end Canon.IdealTriangulation

end
