/-
Closed oriented zero-manifolds as signed point sets in the Hilbert space.
-/
import Canon.Bordism.Basic
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.EmbeddingExtension
import Canon.Other.Proofs.Lemmas.TQFT.Extended.EmbeddedManifold
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Spread
import Canon.Other.Proofs.TQFT.Extended.MooreBordism

/-!
# Embedded objects

Every closed oriented manifold of dimension zero is, by an orientation-preserving diffeomorphism,
a set of signed points of `ℓ²`.

## Main results

* `Bridge.Bord2.not_finiteDimensional_bordismAmbient`.
* `Bridge.Bord2.exists_points`: the objects are reached.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon

/-- The ambient Hilbert space has infinite dimension. -/
theorem not_finiteDimensional_bordismAmbient : ¬FiniteDimensional ℝ BordismAmbient := fun _ => by
  have h := (orthonormal_single_comp (σ := id) injective_id).linearIndependent
  have : Finite ℕ := h.finite
  exact _root_.not_finite ℕ

/-- A compact zero-manifold embeds in `ℓ²`. -/
theorem exists_embedding_bordismAmbient (X : Type) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) X] [IsManifold (𝓡 0) ∞ X] :
    ∃ F : X → BordismAmbient, ContMDiff (𝓡 0) 𝓘(ℝ, BordismAmbient) ∞ F ∧ IsEmbedding F := by
  obtain ⟨n, w, hw, hwemb, hwd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 0) (M := X)
  obtain ⟨L, hL⟩ := Manifold.exists_linear_disjoint not_finiteDimensional_bordismAmbient
    (isCompact_singleton (x := (0 : BordismAmbient))).isSigmaCompact (EuclideanSpace ℝ (Fin n))
  have hLi : Injective L := (injective_iff_map_eq_zero L).2 hL
  have hF : ContMDiff (𝓡 0) 𝓘(ℝ, BordismAmbient) ∞ fun x => L (w x) := L.contMDiff.comp hw
  exact ⟨_, hF, (hF.continuous.isClosedEmbedding fun x y h =>
    hwemb.injective (hLi h)).isEmbedding⟩

/-- Every closed oriented zero-manifold is a set of signed points of `ℓ²`. -/
theorem exists_points (M : BordismB.ClosedOrientedManifold 0) :
    ∃ (P : BordismPoints ℤˣ) (e : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ P.toSubmanifold.Space),
      M.orientation.Preserves (Manifold.Orientation.ofOther P.toSubmanifold.orientation) e := by
  obtain ⟨F, hF, hemb⟩ := exists_embedding_bordismAmbient M.carrier
  obtain ⟨P, hP, e, -, he⟩ := SignedSubmanifold.exists_of_isEmbedding
    finrank_euclideanSpace_fin M.orientation.toOther hF hemb
    (fun x => Function.injective_of_subsingleton _) (fun x => BoundarylessManifold.isInteriorPoint)
  refine ⟨⟨P, hP ▸ isCompact_range hF.continuous⟩, e, ?_⟩
  have := (Manifold.Orientation.preserves_ofOther_iff _ _ _).2 he
  rwa [Manifold.Orientation.ofOther_toOther] at this

end Bridge.Bord2
