import Canon.DefectTQFT.Orbifold.OrbifoldDatum
import Canon.Lemmas.DefectTQFT.Orbifold.DualParts
import Canon.Lemmas.DefectTQFT.Orbifold.DualSplit
import Canon.Lemmas.FurtherTheory.DualStrata.Spheres
import Canon.Lemmas.Manifold.FundamentalCycleNeg

/-!
# Duals of triangulated spheres

The boundary of a simplex triangulates the sphere, and reversing the sphere reverses the signs. So
the decorated dual of this boundary, with either sign, is that of a triangulated closed manifold.

## Main results

* `DefectTQFT.OrbifoldLabels.dualComplex_congr_sign`: only the signs of top simplices matter.
* `DefectTQFT.OrbifoldLabels.exists_dualBordismComplex_eq_sphereComplex`: the triangulated spheres.
-/

noncomputable section

open Finset TriangulationB.simplexBoundaryB

namespace DefectTQFT.OrbifoldLabels

universe u

/-- The decorated dual depends on the signs of the simplices of full dimension alone. -/
theorem dualComplex_congr_sign {n : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D) {c N : ℕ}
    (hc : c ≤ n) {K : PreAbstractSimplicialComplex (Fin N)} {σ σ' : Finset (Fin N) → ℤˣ}
    (h : ∀ s ∈ K.faces, s.card + c = n + 1 → σ s = σ' s) :
    A.dualComplex c K σ = A.dualComplex c K σ' := by
  classical
  rw [A.dualComplex_eq_natDual_finListing, A.dualComplex_eq_natDual_finListing]
  refine A.natDual_congr _ fun l hl hK hlen => ?_
  rw [natFaces_eq, Set.mem_insert_iff] at hK
  rcases hK with hK | ⟨s, hs, hsl⟩
  · rw [List.toFinset_eq_empty_iff] at hK
    subst hK
    rw [List.length_nil] at hlen
    omega
  have hlt : ∀ x ∈ l, x < N := fun x hx => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hsl.symm ▸ List.mem_toFinset.2 hx : x ∈ natFace s)
    exact i.isLt
  have hf : (finListing N l).toFinset = s := by
    ext i
    simp only [List.mem_toFinset, finListing, List.mem_filterMap]
    constructor
    · rintro ⟨x, hx, he⟩
      rw [dif_pos (hlt x hx)] at he
      obtain rfl := Option.some.inj he
      obtain ⟨j, hj, hjx⟩ := mem_image.1 (hsl.symm ▸ List.mem_toFinset.2 hx : x ∈ natFace s)
      exact (Fin.ext hjx : j = ⟨x, hlt x hx⟩) ▸ hj
    · intro hi
      exact ⟨i, List.mem_toFinset.1 (hsl ▸ mem_image_of_mem _ hi), dif_pos i.isLt⟩
  have hcard : s.card + c = n + 1 := by
    rw [← hlen, ← List.toFinset_card_of_nodup hl, ← hsl, natFace,
      card_image_of_injective _ Fin.val_injective]
  rw [listingSign, listingSign, hf, h s hs hcard]

variable {m : ℕ} {D : DefectData.{u} (m + 1)} (A : OrbifoldLabels D)

/-- The dual of the triangulated sphere, with its signs multiplied by `ε`, is that of the boundary
of the simplex with the sign `ε`. -/
theorem dualComplex_sphereBordism {ε : ℤˣ}
    {σ : (FurtherTheory.sphereBordism m).toTriangulation.Simplex (m + 1) → ℤˣ}
    (hσ : ∀ s, σ s = ε * (FurtherTheory.sphereBordism m).sign s) :
    A.dualComplex 0
        (FurtherTheory.sphereBordism m).toTriangulation.complex.toPreAbstractSimplicialComplex
        (extendSign σ) =
      A.sphereComplex ε := by
  have hK : (FurtherTheory.sphereBordism m).toTriangulation.complex.toPreAbstractSimplicialComplex =
      simplexBoundaryBall (m + 1) univ := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)
    show s.Nonempty ∧ s ≠ univ ↔ s.Nonempty ∧ ∃ i ∈ (univ : Finset (Fin (m + 1 + 2))), i ∉ s
    simp [eq_univ_iff_forall]
    exact fun _ => Iff.rfl
  rw [hK]
  refine A.dualComplex_congr_sign (Nat.zero_le _) fun s hs hc => ?_
  obtain ⟨-, a, -, ha⟩ := hs
  have hsa : s = (facet (n := m + 1) a).1 :=
    eq_of_subset_of_card_le (fun i hi => mem_erase.2 ⟨fun e => ha (e ▸ hi), mem_univ i⟩)
      ((facet (n := m + 1) a).2.2.trans hc.symm).le
  subst hsa
  refine (dif_pos ⟨(facet (n := m + 1) a).2.1, (facet (n := m + 1) a).2.2⟩).trans ?_
  refine (hσ _).trans ((congrArg (ε * ·) (orientation_sign_facet (n := m + 1) a)).trans ?_)
  show _ = simplexBoundaryOrientation (m + 1) ε
    (((univ : Finset (Fin (m + 1 + 2))).erase a).sort (· ≤ ·))
  rw [simplexBoundaryOrientation, inversions_eq_zero (pairwise_sort _ _), sort_toFinset,
    sdiff_erase_self (mem_univ a), sum_singleton, add_zero]

/-- The dual of the triangulated sphere is that of the boundary of the positive simplex. -/
theorem dualBordismComplex_sphereBordism :
    A.dualBordismComplex (FurtherTheory.sphereBordism m) = A.sphereComplex 1 :=
  A.dualComplex_sphereBordism fun _ => (one_mul _).symm

/-- The dual of the boundary of the simplex, of either sign, is that of a triangulated sphere. -/
theorem exists_dualBordismComplex_eq_sphereComplex (ε : ℤˣ) :
    ∃ (W : BordismB (.empty m) (.empty m))
      (t : BordismTriangulation W (EmptyModel.triangulation _) (EmptyModel.triangulation _)),
      A.dualBordismComplex t = A.sphereComplex ε := by
  let t := FurtherTheory.sphereBordism m
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨_, t, A.dualBordismComplex_sphereBordism⟩
  · have h : t.toTriangulation.signedChain (fun s => -t.sign s) =
        -t.toTriangulation.signedChain t.sign := by
      simp [TriangulationB.signedChain]
    exact ⟨(BordismB.sphere m).reverse,
      { t with
        sign := fun s => -t.sign s
        isFundamentalCycle := h ▸ t.isFundamentalCycle.neg_orientation
        inVertex_apply := t.outVertex_apply
        outVertex_apply := t.inVertex_apply },
      A.dualComplex_sphereBordism fun s => (neg_one_mul _).symm⟩

end DefectTQFT.OrbifoldLabels

end
