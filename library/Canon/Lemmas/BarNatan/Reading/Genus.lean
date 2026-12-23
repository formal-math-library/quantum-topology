/-
The abstract cobordism that describes a surface, by the components of the surface.
-/
import Canon.Lemmas.BarNatan.MarkedComponent.Components
import Canon.Lemmas.BarNatan.Reading.Boundary

/-!
# The components of a surface and their genera

## Main definitions and results

* `BarNatan.Reading.genusOf P`: the genus of a component of a surface in the cylinder.
* `BarNatan.Reading.IsUnderlying.eq_ofComponents`: the abstract cobordism that describes a surface
  in the cylinder is given by the components of the surface and their genera.
-/

open Set Metric Topology Function FurtherNotions AlgebraicTopology

noncomputable section

namespace BarNatan.Reading

open Underlying (component closedPieces)

/-- The pieces of the part of a set `B` in a piece `P` of a larger set are the pieces of `B` that
lie in `P`. -/
private theorem pieces_inter_of_mem_pieces {A B P : Set (ℂ × ℝ)} (hB : B ⊆ A)
    (hP : P ∈ pieces A) : pieces (P ∩ B) = {K ∈ pieces B | K ⊆ P} := by
  have hsub : ∀ p ∈ P, connectedComponentIn B p ⊆ P := by
    obtain ⟨a, -, rfl⟩ := hP
    intro p hp q hq
    exact (connectedComponentIn_eq hp).symm.subset (connectedComponentIn_mono p hB hq)
  have hcc : ∀ p ∈ P ∩ B, connectedComponentIn (P ∩ B) p = connectedComponentIn B p :=
    fun p hp => Set.Subset.antisymm (connectedComponentIn_mono p inter_subset_right)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hp.2)
        (subset_inter (hsub p hp.1) (connectedComponentIn_subset B p)))
  ext K
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp.2, (hcc p hp).symm⟩, fun q hq => hsub p hp.1 ((hcc p hp).subset hq)⟩
  · rintro ⟨⟨p, hp, rfl⟩, hK⟩
    have hp' : p ∈ P ∩ B := ⟨hK (mem_connectedComponentIn hp), hp⟩
    exact ⟨p, hp', hcc p hp'⟩

/-- **The genus** of a compact connected surface `P` in the cylinder with its boundary on the
boundary of the cylinder, by its Euler characteristic. -/
def genusOf (P : Set (ℂ × ℝ)) : ℕ :=
  ((2 - eulerCharacteristic P - (pieces (border P)).ncard) / 2).toNat

variable {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ} {C K : Set (ℂ × ℝ)} {O O' : BarNatan.Smoothing k}
  {l : O.Loop → Set ℂ} {l' : O'.Loop → Set ℂ} {X : Cobordism O O'}

/-- The Euler characteristic of a component of a surface. -/
theorem eulerCharacteristic_eq_genusOf (hC : IsSurface b S S' C) (hK : K ∈ pieces C) :
    eulerCharacteristic K = 2 - 2 * genusOf K - (pieces (border K)).ncard := by
  obtain ⟨g, hg⟩ := hC.exists_genus K hK
  have : genusOf K = g := by
    rw [genusOf, hg]
    omega
  rw [this, hg]

/-- A component of a surface has finitely many boundary circles. -/
theorem finite_pieces_border (hS : IsReading b S O l) (hS' : IsReading b S' O' l')
    (hC : IsSurface b S S' C) (hK : K ∈ pieces C) : (pieces (border K)).Finite := by
  have h1 : border K = K ∩ border C := by
    rw [border, border, ← inter_sdiff_assoc, inter_eq_left.2 (subset_of_mem_pieces hK)]
  rw [h1, pieces_inter_of_mem_pieces (B := border C) sdiff_subset hK,
    (isCellUnion_border hS hS' hC).pieces_eq]
  refine Finite.subset ((finite_range _).union ?_) (sep_subset _ _)
  rw [pieces, image_empty]
  exact finite_empty

open Classical in
/-- **The abstract cobordism that describes a surface** is given by the components of the surface
and by their genera. -/
theorem IsUnderlying.eq_ofComponents (hX : IsUnderlying b l l' C X) (hS : IsReading b S O l)
    (hS' : IsReading b S' O' l') (hC : IsSurface b S S' C) {P : Finset (Set (ℂ × ℝ))}
    (hP : (P : Set (Set (ℂ × ℝ))) = pieces C) :
    X = Cobordism.ofComponents genusOf P (fun x => component C (edge b l l' x))
      (fun i => (hX.rel_iff _ _).1 (X.rel_pair i)) fun i => (hX.rel_iff _ _).1 (X.rel_pair' i) := by
  have hmem := component_edge_mem_pieces hS hS' hC
  refine Cobordism.ext' hX.rel_iff (fun x => ?_) (Multiset.ext.2 fun n => ?_)
  · have h1 := hX.euler_eq x
    rw [eulerCharacteristic_eq_genusOf hC (hmem x), ncard_pieces_border hS hS' hC x
      (T := X.cls x) fun y => X.mem_cls.trans (hX.rel_iff x y)] at h1
    change X.genus x = genusOf (component C (edge b l l' x))
    omega
  · have h : {K ∈ closedPieces C | eulerCharacteristic K = 2 - 2 * (n : ℤ)} =
        ↑((P.filter fun K => ∀ x, component C (edge b l l' x) ≠ K).filter fun K =>
          n = genusOf K) := by
      ext K
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, ← Finset.mem_coe, hP, and_assoc]
      change (K ∈ pieces C ∧ _) ∧ _ ↔ _
      rw [and_assoc]
      refine and_congr_right fun hK => ?_
      have h1 : K ⊆ ball 0 1 ×ˢ Ioo 0 1 ↔ ∀ x, component C (edge b l l' x) ≠ K :=
        ⟨fun h x hx => not_component_edge_subset hS hS' hC x (hx ▸ h), fun h =>
          (exists_eq_component_edge_or hS hS' hC hK).resolve_left fun ⟨x, hx⟩ => h x hx.symm⟩
      rw [← h1]
      refine and_congr_right fun hK' => ?_
      have h0 : pieces (border K) = ∅ := by rw [border, sdiff_eq_empty.2 hK', pieces, image_empty]
      rw [eulerCharacteristic_eq_genusOf hC hK, h0, ncard_empty]
      omega
    rw [hX.count_closed, h, ncard_coe_finset]
    exact (Multiset.count_map ..).symm

end BarNatan.Reading

end
