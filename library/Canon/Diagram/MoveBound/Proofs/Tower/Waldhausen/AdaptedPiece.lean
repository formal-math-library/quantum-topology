/-
A piece of space triangulated so that a map keeps to given cells.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Pieces
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Triangulated

/-!
# Pieces adapted to cells of the target

A polyhedron of space with a continuous map with pieces and finitely many functions on the target
is the space of a list of tetrahedra on each of which the map is affine and goes into every closed
union of cells of the functions that holds the image of one point of the tetrahedron.

## Main results

* `LowDimensionalTopology.Tower.exists_adapted_piece`.
-/

open Set Function NormalSurfaces NormalSurfaces.Conjugacy Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

open scoped Classical in
/-- **A piece adapted to cells.** -/
theorem exists_adapted_piece {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {t K N : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 3) → W} (hX : IsPolyhedronWith t X) (hf : HasPiecesOn K f X)
    (hc : ContinuousOn f X) (hreg : X ⊆ closure (interior X)) (ψ : Fin N → W →ᵃ[ℝ] ℝ) :
    let B := 2 * ((128 * t + 2 * (Module.finrank ℝ W * K ^ 2) + 2) ^ 12 * (64 + N)) + 2
    ∃ (d : ℕ × List (List ℕ)) (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)),
      IsTetrahedronList d ∧ d.2.length ≤ B ^ 12 ∧ d.1 ≤ 4 * B ^ 12 ∧
      InjOn P (tetrahedraSpace d) ∧ P '' tetrahedraSpace d = X ∧
      (∀ u ∈ tetrahedraSpace d, ∀ v ∈ tetrahedraSpace d,
        (∀ i, u i = 0 → v i = 0) → P u ∈ frontier X → P v ∈ frontier X) ∧
      ∀ m ∈ d.2, ∃ A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] W, ∃ a ∈ X,
        EqOn f A (P '' faceSet d.1 m) ∧
        ∀ Z : Set W, IsSignClosed ψ Z → f a ∈ Z → MapsTo f (P '' faceSet d.1 m) Z := by
  intro B
  obtain ⟨T₁, hT₁, hTs, -, hU₁, -⟩ := hX.exists_complex_affine hf hc
  choose A hA using fun s : T₁ => (hTs s.1 s.2).2.2.2.2
  obtain ⟨T, hcard, hT, hglue, hun, hsub, hfr⟩ := exists_complex_of_hulls (d := 4)
    (fun j : T₁ => (j : Finset (EuclideanSpace ℝ (Fin 3)))) (fun j => (hTs j.1 j.2).2.1)
    (fun q : T₁ × Fin N => (ψ q.2).comp (A q.1))
  have hun' : (⋃ j : T₁, convexHull ℝ ((j : Finset (EuclideanSpace ℝ (Fin 3))) :
      Set (EuclideanSpace ℝ (Fin 3)))) = X := by
    rw [hU₁]
    simp [iUnion_subtype]
  rw [hun'] at hun hfr
  set G := T.filter fun s : Finset (EuclideanSpace ℝ (Fin 3)) => s.card = 4 ∧
    ∃ j : T₁, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      convexHull ℝ ((j : Finset (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))
  set T' := T.filter fun s : Finset (EuclideanSpace ℝ (Fin 3)) => s.card ≤ 3
  have hcl : ∀ s : Finset (EuclideanSpace ℝ (Fin 3)),
      IsClosed (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) := fun s =>
    (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hG : X = ⋃ s ∈ G, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine subset_antisymm (hreg.trans (closure_minimal (fun z hz => by_contra fun hzG => ?_)
      (G.finite_toSet.isClosed_biUnion fun s _ => hcl s)))
      (iUnion₂_subset fun s hs => hun.symm ▸ subset_iUnion₂_of_subset s (Finset.mem_filter.1 hs).1
        subset_rfl)
    have hbad : interior (⋃ s ∈ T', convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) = ∅ :=
      interior_biUnion_eq_empty _ fun s hs =>
        ⟨hcl s, interior_convexHull_eq_empty (Finset.mem_filter.1 hs).2⟩
    have hopen : IsOpen (interior X \ ⋃ s ∈ G, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) :=
      isOpen_interior.sdiff (G.finite_toSet.isClosed_biUnion fun s _ => hcl s)
    refine notMem_empty z (hbad ▸ hopen.subset_interior_iff.2 (fun w hw => ?_) ⟨hz, hzG⟩)
    obtain ⟨j, hwj⟩ := mem_iUnion.1 (hun'.symm.subset (interior_subset hw.1))
    obtain ⟨s, hs, hsj, hws⟩ := hsub j w hwj
    have h4 := (hT s hs).2.1
    rw [finrank_euclideanSpace_fin] at h4
    by_cases hs4 : s.card = 4
    · exact absurd (mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, hs4, j, hsj⟩, hws⟩) hw.2
    · exact mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, by omega⟩, hws⟩
  obtain ⟨d, P, hlist, hd1, hd2, hinj, himg, hface, hkeep⟩ := exists_tetrahedronList G
    (fun s hs => (Finset.mem_filter.1 hs).2.1) (fun s hs => (hT s (Finset.mem_filter.1 hs).1).2.2.1)
    fun s hs u hu => hglue s (Finset.mem_filter.1 hs).1 u (Finset.mem_filter.1 hu).1
  have hB : G.card ≤ B ^ 12 := by
    refine ((Finset.card_filter_le _ _).trans hcard).trans ?_
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, finrank_euclideanSpace_fin]
    rw [show (12 : ℕ) = 3 * 4 from rfl, pow_mul]
    refine Nat.pow_le_pow_left ((Nat.add_le_add_right (Nat.pow_le_pow_left
      (?_ : _ ≤ B - 1) 3) 1).trans (Nat.pow_lt_pow_left (Nat.sub_lt (by omega) one_pos)
        three_ne_zero)) 4
    simp only [B]
    rw [show 2 ^ 4 * (3 + 1) = 64 from rfl, ← mul_add]
    have := Nat.mul_le_mul_right (64 + N) hT₁
    omega
  refine ⟨d, P, hlist, hd2.le.trans hB, hd1.trans (Nat.mul_le_mul_left 4 hB), hinj,
    himg.trans hG.symm, fun u hu v hv huv hufr => ?_, fun m hm => ?_⟩
  · obtain ⟨r, hr, hrX, hur⟩ := hfr _ hufr
    exact hrX (hkeep r (fun s hs => hglue s (Finset.mem_filter.1 hs).1 r hr) u hu v hv huv hur)
  · obtain ⟨σ, hσ, hin, -⟩ := hface m hm
    obtain ⟨hσT, -, j, hσj⟩ := Finset.mem_filter.1 hσ
    obtain ⟨-, -, -, -, a, ha, hsign⟩ := hT σ hσT
    have hmaps : MapsTo P (faceSet d.1 m) (convexHull ℝ (σ : Set _)) := hin
    have haσ := subset_convexHull ℝ _ ha
    have haX : a ∈ X := hun'.subset (mem_iUnion.2 ⟨j, hσj haσ⟩)
    refine ⟨A j, a, haX, (hA j).mono (image_subset_iff.2 fun u hu => hσj (hmaps hu)),
      fun Z hZ hfa => ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    refine hZ _ hfa _ fun q => ?_
    have h := (hsign _ (hmaps hu)).1 (j, q)
    simp only [signsAt, AffineMap.coe_comp, comp_apply] at h ⊢
    rwa [hA j (hσj (hmaps hu)), hA j (hσj haσ)]

end LowDimensionalTopology.Tower
