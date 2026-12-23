/-
Tetrahedral triangulations of the round sphere by a complex in one region.
-/
import Canon.DefectTQFT.RTDefect.SimplexSign
import Canon.EulerStructure.Canonical
import Canon.Lemmas.DefectTQFT.RTDefect.SphereModel
import Canon.Lemmas.Manifold.SphereTriangulationClass

/-!
# The tetrahedral sphere and the names of its vertices

The radial tetrahedral triangulation of the round sphere is one by the complex of the tetrahedron
in a region, whenever the names `0, 2, 4, 6` are given to its vertices by an even permutation.

## Main results

* `DefectTQFT.RTDefect.tetrahedron_triangulates_sphere`: this statement.
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

universe u

namespace DefectTQFT.RTDefect

open StratifiedComplex

/-- An even permutation of the vertices keeps the sign of a face. -/
theorem facetDet_even : ∀ π : Equiv.Perm (Fin 4), Equiv.Perm.sign π = 1 →
    ∀ i j k : Fin 4, i < j → j < k →
      (0 < Manifold.facetDet ![i, j, k] ↔ 0 < Manifold.facetDet (π.symm ∘ ![i, j, k])) ∧
      (Manifold.facetDet ![i, j, k] < 0 ↔ Manifold.facetDet (π.symm ∘ ![i, j, k]) < 0) := by
  simp only [Manifold.facetDet]
  decide +kernel

variable {D : DefectData.{u} 3} (r : D.Label 3)

/-- The tetrahedron in one region triangulates the oriented round sphere, for every even numbering
of its vertices. -/
theorem tetrahedron_triangulates_sphere (π : Equiv.Perm (Fin 4))
    (hπ : Equiv.Perm.sign π = 1) :
    TriangulationB.IsOfClass (𝓡 2) 1 (Manifold.sphereTriangulation 2) ∧
      Function.Injective (fun a : Fin 4 => 2 * (π a : ℕ)) ∧
      (∀ s : Finset (Fin 4), s ∈ (Manifold.sphereTriangulation 2).faces ↔
        s.image (fun a => 2 * (π a : ℕ)) ∈ (tetrahedronComplex r).faces) ∧
      (∀ t ∈ (tetrahedronComplex r).faces,
        (t : Set ℕ) ⊆ Set.range (fun a : Fin 4 => 2 * (π a : ℕ))) ∧
      ∀ a : Fin (2 + 1) → Fin 4, StrictMono ((fun a => 2 * (π a : ℕ)) ∘ a) →
        Finset.univ.image a ∈ (Manifold.sphereTriangulation 2).faces →
          HasSimplexSign (Manifold.sphereTriangulation 2) (Manifold.sphereOrientation 2) a
            ((tetrahedronComplex r).orient
              (Finset.univ.image ((fun a : Fin 4 => 2 * (π a : ℕ)) ∘ a))) := by
  refine ⟨⟨le_rfl, fun s hs => ?_⟩, fun a b h => π.injective (Fin.ext (by simpa using h)),
    fun s => ?_, fun t ht => ?_, fun a ha hs => ?_⟩
  · exact ⟨Manifold.sphereTriangulationMap 2,
      fun y _ => Manifold.sphereTriangulationMap_eq y,
      (Manifold.contMDiffOn_sphereTriangulationMap.mono fun _ hw =>
        Manifold.simplexPoint_ne_zero
          (Manifold.closedFace_subset_simplexBoundary hs hw)).of_le (mod_cast le_top),
      fun _ hy _ hL _ hv hsum hLv => Manifold.eq_zero_of_hasMFDerivWithinAt_sphereTriangulation hs
        (fun w _ => Manifold.sphereTriangulationMap_eq w) hy hL hv hsum hLv⟩
  · rw [mem_faces, label_tetrahedron, isSome_ite_none,
      show s.image (fun a => 2 * (π a : ℕ)) = (s.image π).image fun a : Fin 4 => 2 * (a : ℕ) by
        rw [Finset.image_image]; rfl, ← sphere_faces]
    refine Iff.trans ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
      (and_congr Finset.image_nonempty.symm (not_congr ?_))
    constructor
    · rintro rfl
      simp
    · intro h
      exact Finset.image_injective π.injective (h.trans (by simp))
  · have ht' := mem_faces.1 ht
    rw [label_tetrahedron] at ht'
    split_ifs at ht' with h
    · intro w hw
      have := h.2.1 (mem_coe.1 hw)
      simp only [mem_insert, mem_singleton] at this
      refine ⟨π.symm ⟨w / 2, show w / 2 < 4 by omega⟩, ?_⟩
      show 2 * ((π (π.symm ⟨w / 2, _⟩) : Fin 4) : ℕ) = w
      rw [π.apply_symm_apply]
      show 2 * (w / 2) = w
      omega
    · simp at ht'
  · have h01 : 2 * (π (a 0) : ℕ) < 2 * (π (a 1) : ℕ) := ha (by decide : (0 : Fin 3) < 1)
    have h12 : 2 * (π (a 1) : ℕ) < 2 * (π (a 2) : ℕ) := ha (by decide : (1 : Fin 3) < 2)
    obtain ⟨hne, hss, hcard, hsign⟩ := sphere_signs (π ∘ a) h01 h12
    simp only [Function.comp_apply] at hne hss hcard hsign
    have hinj : Function.Injective a := fun i j h =>
      ha.injective (congrArg (fun z : Fin 4 => 2 * (π z : ℕ)) h)
    have he : (![π (a 0), π (a 1), π (a 2)] : Fin 3 → Fin 4) = π ∘ a :=
      funext fun i => by fin_cases i <;> rfl
    have hkeep := facetDet_even π hπ (π (a 0)) (π (a 1)) (π (a 2))
      (show (π (a 0) : ℕ) < π (a 1) by omega) (show (π (a 1) : ℕ) < π (a 2) by omega)
    rw [he, show π.symm ∘ π ∘ a = a from funext fun i => π.symm_apply_apply _] at hkeep
    change HasSimplexSign (Manifold.sphereTriangulation 2) (Manifold.sphereOrientation 2) a
      ((tetrahedronComplex r).orient (univ.image fun j => 2 * (π (a j) : ℕ)))
    rw [show (tetrahedronComplex r).orient _ = _ from
      orient_joinSphere_empty r (c := 1) (by norm_num) ⟨hne, hss⟩ (show _ + 1 = 4 by rw [hcard])]
    rcases hsign with ⟨hd, he⟩ | ⟨hd, he⟩
    · unfold HasSimplexSign
      rw [show ((-1 : ℤˣ) ^ _) = (1 : ℤˣ) from he, if_pos rfl]
      exact ((Set.ext_iff.1 (Manifold.setOf_isPositiveOrdering_sphereTriangulation
        (Manifold.sphereOrientation 2) (π := id) Function.injective_id (Φ := id)
        (fun _ _ => Iff.rfl) (Homeomorph.refl _) fun _ => rfl)) a).2 ⟨hinj, hkeep.1.1 hd⟩
    · unfold HasSimplexSign
      rw [show ((-1 : ℤˣ) ^ _) = (-1 : ℤˣ) from he, if_neg (by decide)]
      exact isPositiveOrdering_neg_sphere hinj (hkeep.2.1 hd)

end DefectTQFT.RTDefect

end
