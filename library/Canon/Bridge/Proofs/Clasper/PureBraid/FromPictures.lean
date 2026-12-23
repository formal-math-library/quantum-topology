/-
Habiro's Theorem 5.12 from pictures of the branches of trees.
-/
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Bridge.Proofs.Clasper.PureBraid.Assembly
import Canon.Bridge.Proofs.Clasper.RootedSlab.Normalise

/-!
# `C_k`-equivalence and pure braid commutators, from pictures of branches

With the maps between the two models of claspers in place, Habiro's Theorem 5.12 follows once
every branch at a free place of a tree of places has a picture in the chart of its root.

## Main results

* `Clasper.Link.cEquivalent_iff_pEquivalent_of_branchPictures`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Clasper.Link

open TreeSurgery

/-- Three-space. -/
private abbrev ℰ := EuclideanSpace ℝ (Fin 3)

/-- **Habiro, Theorem 5.12**, given a picture of the branch at every free place of a tree. -/
theorem cEquivalent_iff_pEquivalent_of_branchPictures {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Nonempty M] [ConnectedSpace M]
    (T : Manifold3.Oriented I M) {a c : ℕ} {P : Fin a × Bool → M} (γ γ' : Link I M P c) {k : ℕ}
    (hk : 1 ≤ k)
    (hR : ∀ (J : ModelWithCorners ℝ ℰ H) [IsManifold J ∞ M] [T2Space M]
      (o : Manifold.Orientation J M) (ι V : Type) [Finite ι] (S : PlaceSystem o ι V) (L : Set M)
      (F : ι → Finset ℂ),
      S.IsTreeSet Set.univ k → (∀ x, ∀ ζ ∈ F x, ‖ζ‖ < 1 / 2) →
      (∀ x, S.IsFree Set.univ x ∨ F x = ∅) →
      (∀ x, ∀ q ∈ diskLeafDomain, S.chart x q ∈ L ↔ q.2 ∈ F x) →
      ∀ x, S.IsFree Set.univ x → S.HasBranchPicture L F x k) :
    γ.CEquivalent T.orientation k γ' ↔ γ.PEquivalentUpToIsotopy k γ' := by
  obtain ⟨ψ, hψ⟩ := ModelBridge.exists_backModel_isCarrying
  exact cEquivalent_iff_pEquivalent_of_moves T γ γ' hk _ hψ ModelBridge.backModel_axis
    ModelBridge.forthModel fun J _ _ o δ δ' h =>
      h.isCkEquivalent_toProperLink_of_branchPictures fun ι V _ S L F =>
        hR J o ι V S L F

end Clasper.Link
