/-
The homology of parts of a complex over the integers fixes that over every ring.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.FilteredMatching
import Canon.Lemmas.Grid.TileSurface.TildeTop
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.SupportedExtension

/-!
# Parts of a complex over another ring

Parts of two finite complexes over the integers have the same homology in every degree.  Then so
have the complexes over any ring whose entries on the two parts are those of the complexes over the
integers.

## Main results

* `ComparisonTheorems.HatHomology.nonempty_supportedHomology_equiv_of_partHomology`: over every ring.
-/

open Finsupp Function FurtherNotions.SignedKnotFloer
open FarFloer.Sutured (restrictMap restrictMap_single)

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {X X' G G' R : Type*} [CommRing R] {d : (X →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ)} {S : Set X} {M : X → ℤ}
  {d' : (X' →₀ ℤ) →ₗ[ℤ] (X' →₀ ℤ)} {S' : Set X'} {M' : X' → ℤ}

/-- An endomorphism whose entries leave a set of basis vectors nowhere has on it the homology of its
part. -/
private theorem nonempty_equiv_image {T : Type*} {δ : (G →₀ R) →ₗ[R] (G →₀ R)} {v : T → G}
    (hv : Injective v) (h0 : ∀ x, ∀ y ∉ Set.range v, δ (single (v x) 1) y = 0) (A B : Set T) :
    Nonempty (supportedHomology (lcomapDomain v hv ∘ₗ δ ∘ₗ lmapDomain R R v) A B ≃ₗ[R]
      supportedHomology δ (v '' A) (v '' B)) := by
  have hcomm : δ ∘ₗ lmapDomain R R v =
      lmapDomain R R v ∘ₗ (lcomapDomain v hv ∘ₗ δ ∘ₗ lmapDomain R R v) := by
    refine lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
    change δ (mapDomain v (single x 1)) y =
      mapDomain v (comapDomain v (δ (mapDomain v (single x 1))) hv.injOn) y
    rw [mapDomain_single]
    by_cases hy : y ∈ Set.range v
    · obtain ⟨y, rfl⟩ := hy
      rw [mapDomain_apply hv, comapDomain_apply]
    · rw [mapDomain_of_notMem_range _ _ hy, h0 x y hy]
  have key := Grid.nonempty_cyclesModBoundaries_map_equiv
    (lcomapDomain v hv ∘ₗ δ ∘ₗ lmapDomain R R v) δ (lmapDomain R R v) (mapDomain_injective hv)
    (LinearMap.congr_fun hcomm) (supported R R A) (supported R R B)
  rwa [lmapDomain_supported, lmapDomain_supported] at key

/-- **Parts over another ring.**  When two parts have the same homology over the integers in every
degree, so have the complexes over any ring with the same entries. -/
theorem nonempty_supportedHomology_equiv_of_partHomology [Finite X] [Finite X']
    (hd : IsComplex (restrictMap S S d) (fun m => supported ℤ ℤ {x : ↥S | M x = m}) 1)
    (hd' : IsComplex (restrictMap S' S' d') (fun m => supported ℤ ℤ {x : ↥S' | M' x = m}) 1)
    (h : ∀ m, Nonempty (partHomology d S M m ≃ₗ[ℤ] partHomology d' S' M' m))
    {δ : (G →₀ R) →ₗ[R] (G →₀ R)} {v : ↥S → G} (hv : Injective v)
    (hδ : ∀ x y : ↥S, δ (single (v x) 1) (v y) = (d (single x.1 1) y.1 : R))
    (h0 : ∀ x, ∀ y ∉ Set.range v, δ (single (v x) 1) y = 0)
    {δ' : (G' →₀ R) →ₗ[R] (G' →₀ R)} {v' : ↥S' → G'} (hv' : Injective v')
    (hδ' : ∀ x y : ↥S', δ' (single (v' x) 1) (v' y) = (d' (single x.1 1) y.1 : R))
    (h0' : ∀ x, ∀ y ∉ Set.range v', δ' (single (v' x) 1) y = 0) (m : ℤ) :
    Nonempty (supportedHomology δ (v '' {x | M x = m}) (v '' {x | M x = m + 1}) ≃ₗ[R]
      supportedHomology δ' (v' '' {x | M' x = m}) (v' '' {x | M' x = m + 1})) := by
  obtain ⟨e⟩ := nonempty_equiv_image hv h0 {x | M x = m} {x | M x = m + 1}
  obtain ⟨e'⟩ := nonempty_equiv_image hv' h0' {x | M' x = m} {x | M' x = m + 1}
  have key := nonempty_supportedHomology_linearEquiv (R := R)
    (T := fun m => {x : ↥S | M x = m}) (T' := fun m => {x : ↥S' | M' x = m})
    (δ := lcomapDomain v hv ∘ₗ δ ∘ₗ lmapDomain R R v)
    (δ' := lcomapDomain v' hv' ∘ₗ δ' ∘ₗ lmapDomain R R v') (fun _ => Set.toFinite _)
    (fun _ => Set.toFinite _) hd hd' (fun x y => ?_) (fun x y => ?_) h m
  · exact ⟨e.symm.trans (key.some.trans e')⟩
  · change comapDomain v (δ (mapDomain v (single x 1))) hv.injOn y = _
    rw [mapDomain_single, comapDomain_apply, hδ, restrictMap_single]
    rfl
  · change comapDomain v' (δ' (mapDomain v' (single x 1))) hv'.injOn y = _
    rw [mapDomain_single, comapDomain_apply, hδ', restrictMap_single]
    rfl

end ComparisonTheorems.HatHomology

end
