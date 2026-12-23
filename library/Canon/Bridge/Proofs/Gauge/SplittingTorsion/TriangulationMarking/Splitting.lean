/-
The two bodies of a triangulation are the handlebodies of a splitting.
-/
import Canon.Bridge.Proofs.Gauge.SplittingTorsion.TriangulationMarking.Data
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Reglue.Node
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram

/-!
# The splitting of a triangulation

The bodies of a triangulation are cut into balls along the circles left out by two trees, so the
manifold is that of a node and the bodies are the handlebodies of a splitting of the genus of the
trees.

* `Gauge.SplittingTorsion.isHeegaardSplitting_of_cuttingMaps`.
* `Gauge.SplittingTorsion.exists_cutSystems`: trees, with the cut systems left out by them.
-/

noncomputable section

open Set Function Topology
open Canon Canon.Kuperberg Canon.Kuperberg.TriangulationDiagram
open scoped Manifold ContDiff

namespace Gauge.SplittingTorsion

/-- Two closed pieces cut into balls along maximal cut systems of their common surface are the
handlebodies of a splitting. -/
theorem isHeegaardSplitting_of_cuttingMaps {g : ℕ} {F : ClosedOrientedManifold 2}
    [ConnectedSpace F.carrier] (a b : CutVertex g F.carrier) {X : Type*} [TopologicalSpace X]
    [T2Space X] {ι : F.carrier → X} (hι : IsEmbedding ι) {U V : Set X}
    (hU : IsClosed U) (hV : IsClosed V) (hUV : U ∪ V = univ) (hr : range ι = U ∩ V)
    (PU : CuttingMap U (U ∩ V) fun i => ι '' (a.curve i).range)
    (PV : CuttingMap V (U ∩ V) fun i => ι '' (b.curve i).range) :
    IsHeegaardSplitting g U V := by
  obtain ⟨M, N, φ, Ψ, -, rfl, -, -, -, rfl, rfl⟩ :=
    a.exists_node_homeomorph b hι hU hV hUV hr PU PV
  exact N.isHeegaardSplitting_lowSide.image Ψ

variable {n : ℕ} {T : OrientedSingularManifold (Fin n)} {M : ClosedOrientedManifold 3}
  [ConnectedSpace M.carrier] (f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M.carrier)

/-- Trees of the edges and of the triangles, with the circles left out by them as maximal cut
systems of the middle level, along which the bodies are the handlebodies of a splitting. -/
theorem exists_cutSystems :
    ∃ (g : ℕ) (σ : Fin g → T.Simplex 1) (τ : Fin g → T.Simplex 2)
      (a b : CutVertex g (surfaceManifold T).carrier),
      Injective σ ∧ Injective τ ∧
      (∀ x y, Relation.ReflTransGen (fun a b => ∃ e, e ∉ range σ ∧
        s((edgeEnds T e).1, (edgeEnds T e).2) = s(a, b)) x y) ∧
      (∀ e, e ∉ range σ → ¬Relation.ReflTransGen (fun a b => ∃ e', e' ∉ range σ ∧ e' ≠ e ∧
        s((edgeEnds T e').1, (edgeEnds T e').2) = s(a, b)) (edgeEnds T e).1 (edgeEnds T e).2) ∧
      (∀ x y, Relation.ReflTransGen (fun a b => ∃ s, s ∉ range τ ∧
        s((triangleEnds T s).1, (triangleEnds T s).2) = s(a, b)) x y) ∧
      (∀ s, s ∉ range τ → ¬Relation.ReflTransGen (fun a b => ∃ s', s' ∉ range τ ∧ s' ≠ s ∧
        s((triangleEnds T s').1, (triangleEnds T s').2) = s(a, b))
          (triangleEnds T s).1 (triangleEnds T s).2) ∧
      (∀ i, a.curve i = (lowerLoop (τ i)).curve) ∧ (∀ i, b.curve i = (upperLoop (σ i)).curve) ∧
      IsHeegaardSplitting g (lowerPiece f) (upperPiece f) := by
  have hint : manifoldInterior 3 M.carrier = univ := manifoldInterior_eq_univ_of_chartedSpace
  have hM : IsTopologicalManifoldWithBoundary 3 M.carrier :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hint
  have hb : manifoldBoundary 3 M.carrier = ∅ := manifoldBoundary_eq_empty_iff.2 hint
  obtain ⟨g, σ, τ, hσ, hτ, -, -, hσc, hσb, hτc, hτb⟩ := exists_tree_cotree T f hM hb
  let A : T.Simplex 2 → SimpleClosedCurve (𝓡 2) (Surface T) := fun s => (lowerLoop s).curve
  let B : T.Simplex 1 → SimpleClosedCurve (𝓡 2) (Surface T) := fun e => (upperLoop e).curve
  obtain ⟨hA, ⟨P⟩, -⟩ :=
    exists_cuttingMap_lower f hM hb A range_curve_lowerLoop hτ hτc hτb
  obtain ⟨hB, ⟨Q⟩, -⟩ :=
    exists_cuttingMap_upper f hM hb B range_curve_upperLoop hσ hσc hσb
  have : ConnectedSpace (surfaceManifold T).carrier := connectedSpace_surface f hM
  have hemb : IsEmbedding fun x : Surface T => collar T (x, 0) :=
    isOpenEmbedding_collar.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  let a : CutVertex g (surfaceManifold T).carrier := ⟨A ∘ τ, hA, fun γ hγ =>
    CuttingMap.not_isPreconnected_compl_sdiff (S := surfaceManifold T) hemb range_collar_zero hA P
      γ hγ⟩
  let b : CutVertex g (surfaceManifold T).carrier := ⟨B ∘ σ, hB, fun γ hγ =>
    CuttingMap.not_isPreconnected_compl_sdiff (S := surfaceManifold T) hemb range_collar_zero hB Q
      γ hγ⟩
  refine ⟨g, σ, τ, a, b, hσ, hτ, hσc, hσb, hτc, hτb, fun i => rfl, fun i => rfl, ?_⟩
  obtain ⟨hUc, hVc, huv⟩ := isClosed_image_bodies_and_union (T := T) f
  have he : ∀ c : Fin g → Set (Surface T),
      (fun i => f '' ((fun x => collar T (x, 0)) '' c i)) =
        fun i => (fun x => f (collar T (x, 0))) '' c i := fun c => funext fun i => image_image _ _ _
  have hi : f '' lowerBody T ∩ f '' upperBody T = f '' (lowerBody T ∩ upperBody T) :=
    (image_inter f.injective).symm
  have PU : CuttingMap (f '' lowerBody T) (f '' lowerBody T ∩ f '' upperBody T)
      fun i => (fun x => f (collar T (x, 0))) '' (a.curve i).range := by
    rw [hi]
    exact he (fun i => (a.curve i).range) ▸
      P.transport f.continuous.continuousOn f.injective.injOn
  have PV : CuttingMap (f '' upperBody T) (f '' lowerBody T ∩ f '' upperBody T)
      fun i => (fun x => f (collar T (x, 0))) '' (b.curve i).range := by
    rw [hi]
    exact he (fun i => (b.curve i).range) ▸
      Q.transport f.continuous.continuousOn f.injective.injOn
  exact isHeegaardSplitting_of_cuttingMaps a b (isEmbedding_comp_collar_zero f) hUc hVc huv
    (range_comp_collar_zero f) PU PV

end Gauge.SplittingTorsion
