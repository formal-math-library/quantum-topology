/-
Root storeys with null caps over a covering.
-/
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Transfer
import Canon.Lemmas.DiscEmbedding.Grope.NegligibleUnion
import Canon.Lemmas.DiscEmbedding.Grope.StoreyNegligible
import Canon.Lemmas.DiscEmbedding.Grope.StoreySurfaces
import Canon.Lemmas.DiscEmbedding.Tower.SurfaceSheets

/-!
# Two families of storeys with null caps

Let two families of storeys of height four be built, the second off the first, negligible
together, where the rest of the interior has simply connected preimage. The second is rebuilt
with caps whose double point loops die in the manifold, then the first off the new second. The
new families are negligible together and so are their bodies, so the double point loops of all
caps die off both bodies.

## Main results

* `DiscEmbedding.exists_sheetStoreys`: the storeys.
-/

open Set Function Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold J ∞ M]

omit [FiniteDimensional ℝ EM] [T2Space M] [IsManifold J ∞ M] in
/-- A storey over a set stays one over it and any set meeting the storey only there. -/
theorem IsStorey.union_of_inter_subset {κ : Type} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type, PlumbedDiscs J M ι)} {S X Z : Set M} (h : IsStorey J X C n P S)
    (hsub : S ∩ Z ⊆ X) : IsStorey J (X ∪ Z) C n P S := by
  have h' := h.union_base (Z := Z \ X) (disjoint_left.2 fun y hy hy' => hy'.2 (hsub ⟨hy, hy'.1⟩))
  rwa [union_sdiff_self] at h'

variable [LocallyPathConnectedSpace M] {E : Type*} [TopologicalSpace E] {p : E → M}

/-- **Two families with null caps.** -/
theorem exists_sheetStoreys (hp : IsCoveringMap p) (hsurj : Surjective p)
    (hdim : 3 < finrank ℝ EM) {X : Set M} (hX : IsClosed X)
    (hs : IsSimplyConnected (p ⁻¹' (J.interior M \ X))) {κ : Type} [Finite κ]
    {C : Bool → κ → ℂ × ℂ → M} (hC : ∀ s k, IsTube J circlePeriods (C s k))
    (hcore : ∀ s k (t : ℝ), C s k ((t : ℂ), 0) ∈ X)
    {PA PB : Set (Σ ι : Type, PlumbedDiscs J M ι)} {A B : Set M}
    (hA : IsStorey J X (C true) 4 PA A) (hB : IsStorey J (X ∪ A) (C false) 4 PB B)
    (hnA : IsNegligible (J.interior M \ X) A)
    (hnB : IsNegligible (J.interior M \ (X ∪ A)) B) {n : ℕ}
    (build : ∀ (s : Bool) {Z : Set M} {P : Set (Σ ι : Type, PlumbedDiscs J M ι)} {S : Set M},
      IsClosed Z → IsSimplyConnected (p ⁻¹' (J.interior M \ Z)) →
      IsStorey J Z (C s) 4 P S → IsNegligible (J.interior M \ Z) S →
      ∃ P' S', IsStorey J Z (C s) n P' S' ∧ IsNegligible (J.interior M \ Z) S' ∧
        ∀ d ∈ P', d.2.HasNullDoubleLoops univ) :
    ∃ (PA' : Set (Σ ι : Type, PlumbedDiscs J M ι)) (A' : Set M)
      (PB' : Set (Σ ι : Type, PlumbedDiscs J M ι)) (B' : Set M),
      IsStorey J X (C true) n PA' A' ∧ IsStorey J (X ∪ A') (C false) n PB' B' ∧
      IsNegligible (J.interior M \ X) (A' ∪ B') ∧
      IsSimplyConnected (p ⁻¹' (J.interior M \ (X ∪ A' ∪ B'))) ∧
      IsPathConnected (J.interior M \ (X ∪ A' ∪ B')) ∧
      ∀ d ∈ PA' ∪ PB', d.2.HasNullDoubleLoops
        ((J.interior M \ X) \ (storeyBody PA' A' ∪ storeyBody PB' B')) := by
  set W := J.interior M \ X with hW
  have hWo : IsOpen W := (J.isOpen_interior (n := ∞) (by simp)).sdiff hX
  have hdiff : ∀ S : Set M, J.interior M \ (X ∪ S) = W \ S := fun S => sdiff_sdiff.symm
  have hsc : ∀ {S : Set M}, IsCompact S → IsSurfaceCovered J S → IsNegligible W S →
      IsSimplyConnected (p ⁻¹' (W \ S)) := fun hS hSs hn =>
    isSimplyConnected_preimage_diff_of_isSurfaceCovered hp hdim hWo sdiff_subset hs hS.isClosed hSs hn
  -- the second family first
  have hsA := hsc hA.isCompact hA.isSurfaceCovered hnA
  obtain ⟨PB', B', hB', hnB', hcB⟩ := build false (hX.union hA.isCompact.isClosed)
    (by rwa [hdiff]) hB hnB
  rw [hdiff] at hnB'
  have hAB' := hnA.union hnB'
  have hB'W : IsNegligible W B' := hAB'.of_union hdim hWo sdiff_subset hA.isCompact.isClosed
    hA.isSurfaceCovered hB'.isCompact.isClosed
  -- the first family off the new second
  have hcoreB : B' ∩ A ⊆ X := fun y hy => by
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 (hB'.inter_eq_cores.subset ⟨hy.1, Or.inr hy.2⟩)
    exact hcore _ k t
  obtain ⟨PA', A', hA', hnA', hcA⟩ := build true (Z := X ∪ B')
    (hX.union hB'.isCompact.isClosed)
    (by rw [hdiff]; exact hsc hB'.isCompact hB'.isSurfaceCovered hB'W)
    (hA.union_of_inter_subset (inter_comm A B' ▸ hcoreB)) (by rw [hdiff]; exact hAB'.diff_of_union)
  rw [hdiff] at hnA'
  have hcoreA : A' ∩ B' ⊆ X := fun y hy => by
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 (hA'.inter_eq_cores.subset ⟨hy.1, Or.inr hy.2⟩)
    exact hcore _ k t
  have hA'X : IsStorey J X (C true) n PA' A' := hA'.of_base subset_union_left (hcore true)
  have hB'X : IsStorey J X (C false) n PB' B' := hB'.of_base subset_union_left (hcore false)
  have hall : IsNegligible W (A' ∪ B') := union_comm B' A' ▸ hB'W.union hnA'
  have hscAB : IsSimplyConnected (p ⁻¹' (J.interior M \ (X ∪ A' ∪ B'))) := by
    rw [union_assoc, hdiff]
    exact hsc (hA'.isCompact.union hB'.isCompact)
      (hA'.isSurfaceCovered.union hB'.isSurfaceCovered) hall
  refine ⟨PA', A', PB', B', hA'X, ?_, hall, hscAB, ?_, fun d hd => ?_⟩
  · exact hB'X.union_of_inter_subset (inter_comm A' B' ▸ hcoreA)
  · have h := hscAB.isPathConnected.image hp.continuous
    rwa [image_preimage_eq _ hsurj] at h
  · -- the bodies are negligible together
    obtain ⟨hbA, -⟩ := hA'X.storeyBody_spec (hC true)
    obtain ⟨hbB, -⟩ := hB'X.storeyBody_spec (hC false)
    have h1 : IsNegligible W (storeyBody PB' B') :=
      hB'X.isNegligible_storeyBody (hC false) hX hB'W
    have h2 : IsNegligible (J.interior M \ (X ∪ B')) (storeyBody PA' A') :=
      hA'.isNegligible_storeyBody (hC true) (hX.union hB'.isCompact.isClosed)
        (by rwa [hdiff])
    have h3 := hA'.isNegligible_storeyBody_of_base (hC true) (hX.union hB'.isCompact.isClosed)
      (hX.union hbB) (union_subset_union_right X sdiff_subset)
      (fun k t => Or.inl (hcore true k t)) h2
    rw [hdiff] at h3
    refine (show d.2.HasNullDoubleLoops univ from hd.elim (hcA d) (hcB d)).diff_of_isNegligible hp hsurj hs ?_
    exact union_comm (storeyBody PB' B') _ ▸ h1.union h3

end DiscEmbedding
