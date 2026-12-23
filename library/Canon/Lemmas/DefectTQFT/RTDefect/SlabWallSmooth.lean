/-
The smooth 3-sphere with two parallel spherical walls as defect cobordisms.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.SlabWall
import Canon.Lemmas.DefectTQFT.RTDefect.SlabSphere
import Canon.Lemmas.DefectTQFT.RTDefect.SphereWallSmooth

/-!
# The smooth sphere with two parallel walls

The round 3-sphere, triangulated by the radial image of the boundary of a tetrahedron times an
interval, realises the sphere with two parallel walls and the one with the lower wall alone.

## Main definitions

* `DefectTQFT.RTDefect.slabCobordism double hx n`.
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

universe u

namespace DefectTQFT.RTDefect

open StratifiedComplex

/-- The simplices of the prism, by their names. -/
theorem slab_faces : ∀ s : Finset (Fin 8),
    (s.Nonempty ∧ SlabSphere.IsSupported (· ∈ s)) ↔ IsSlabSimplex (s.image Fin.val) := by
  unfold SlabSphere.IsSupported
  decide +kernel

/-- The signs of its tetrahedra. -/
theorem slab_signs : ∀ i j : Fin 8, i < j → ∀ k, j < k → ∀ l, k < l →
    IsSlabSimplex (({i, j, k, l} : Finset (Fin 8)).image Fin.val) →
      (0 < SlabSphere.coordDet ![i, j, k, l] ∧
          slabSign (({i, j, k, l} : Finset (Fin 8)).image Fin.val) = 1) ∨
        (0 < SlabSphere.coordDet (![i, j, k, l] ∘ Equiv.swap 2 3) ∧
          slabSign (({i, j, k, l} : Finset (Fin 8)).image Fin.val) = -1) := by
  simp only [SlabSphere.coordDet]
  decide +kernel

/-- The signs of its tetrahedra, listed in increasing order. -/
theorem slab_signs_of_strictMono (a : Fin 4 → Fin 8) (ha : StrictMono a)
    (h : IsSlabSimplex (univ.image fun j => (a j : ℕ))) :
    (0 < SlabSphere.coordDet a ∧ slabSign (univ.image fun j => (a j : ℕ)) = 1) ∨
      (0 < SlabSphere.coordDet (a ∘ Equiv.swap 2 3) ∧
        slabSign (univ.image fun j => (a j : ℕ)) = -1) := by
  have e : (univ.image fun j => (a j : ℕ)) =
      ({a 0, a 1, a 2, a 3} : Finset (Fin 8)).image Fin.val := by
    simp [Fin.univ_succ, image_insert]
  have e' : a = ![a 0, a 1, a 2, a 3] := funext fun i => by fin_cases i <;> rfl
  rw [e] at h ⊢
  rw [e']
  exact slab_signs _ _ (ha (by decide)) _ (ha (by decide)) _ (ha (by decide)) h

/-- The simplices of the shaded sphere. -/
theorem mem_faces_shadedSlab {double : Bool} {s : Finset ℕ} :
    s ∈ (shadedSlab double).faces ↔ IsSlabSimplex s := by
  rw [mem_faces]
  change (slabShade double s).isSome = true ↔ _
  unfold slabShade
  split_ifs with h h' <;> simp [h]

/-- The radial triangulation, on the carrier of the sphere as a bordism. -/
abbrev slabTriangulationB : TriangulationB (BordismB.sphere 2).carrier :=
  SlabSphere.triangulation

variable {D : DefectData.{u} 3}

/-- The radial triangulation of the sphere realises the shaded sphere. -/
theorem isRealisation_shadedSlab (double : Bool) (f : ∀ i, Shade i → D.Label i) :
    IsRealisation ((shadedSlab double).mapLabel f) slabTriangulationB Fin.val
      (BordismB.sphere 2).orientation 3 := by
  refine ⟨SlabSphere.isRadial.isOfClass_triangulation, Fin.val_injective, fun s => ?_,
    fun t ht => ?_, fun a ha hs => ?_⟩
  · rw [faces_mapLabel, mem_faces_shadedSlab]
    exact slab_faces s
  · rw [faces_mapLabel, mem_faces_shadedSlab] at ht
    intro w hw
    exact ⟨⟨w, mem_range.1 (ht.2.1 (mem_coe.1 hw))⟩, rfl⟩
  · have ha' : StrictMono a := fun i j h => ha h
    have hslab : IsSlabSimplex ((univ.image a).image Fin.val) := (slab_faces _).1 hs
    have hsign := slab_signs_of_strictMono a ha' (by rw [image_image] at hslab; exact hslab)
    rw [image_image] at hslab
    have hf : (univ.image fun j => (a j : ℕ)) ∈ (shadedSlab double).faces :=
      mem_faces_shadedSlab.2 hslab
    have hcard' : (univ.image fun j => (a j : ℕ)).card = 4 := by
      rw [card_image_of_injective _ fun i j h => ha'.injective (Fin.ext h)]; simp
    have htop : (shadedSlab double).IsTop (univ.image fun j => (a j : ℕ)) := by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hf)
      exact ⟨x, hx, le_antisymm ((shadedSlab double).card_le hx)
        ((Nat.succ_le_of_lt x.1.isLt).trans (Nat.le_of_eq hcard'.symm))⟩
    have horient : ((shadedSlab double).mapLabel f).orient (univ.image fun j => (a j : ℕ)) =
        slabSign (univ.image fun j => (a j : ℕ)) :=
      ((hasSigns_shadedSlab double).mapLabel f) _ ((isTop_mapLabel f).2 htop)
    have hpos : ∀ {s : Fin 4 → Fin 8}, Function.Injective s →
        univ.image s ∈ SlabSphere.complex.faces → 0 < SlabSphere.coordDet s →
        slabTriangulationB.IsPositiveOrdering (BordismB.sphere 2).orientation s :=
      fun hs hf hd => SlabSphere.isRadial.isPositiveOrdering hs hf
        (by rw [SlabSphere.det_vertex_comp]; exact_mod_cast hd)
    change HasSimplexSign _ _ a (((shadedSlab double).mapLabel f).orient
      (univ.image fun j => (a j : ℕ)))
    rw [horient]
    unfold HasSimplexSign
    rcases hsign with ⟨hd, he⟩ | ⟨hd, he⟩
    · rw [show slabSign _ = (1 : ℤˣ) from he, if_pos rfl]
      exact hpos ha'.injective hs hd
    · rw [show slabSign _ = (-1 : ℤˣ) from he, if_neg (by decide)]
      refine isPositiveOrdering_neg_of_comp_swap (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)
        (hpos (ha'.injective.comp (Equiv.injective _)) ?_ hd)
      have e : univ.image (a ∘ Equiv.swap 2 3) = univ.image a := by
        rw [← image_image, image_univ_equiv]
      exact e ▸ hs

/-- The 3-sphere with the wall `x` on one or both of the parallel spheres, as a defect cobordism
of weight `n`. -/
def slabCobordism {x : D.Label 2} {r : D.Label 3} (double : Bool)
    (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere r r)) (n : ℤ) :
    DefectCobordism (emptyDefectSurface D) (emptyDefectSurface D) where
  toExtendedBordismB := ⟨BordismB.sphere 2, n⟩
  shape := slabShadedBordism double hx
  triangulation := slabTriangulationB
  vertex := Fin.val
  isRealisation := isRealisation_shadedSlab double _
  in_compat y := (BordismB.ExtendedSurface.isEmpty_surface_empty.false
    ((emptyDefectSurface D).triangulation.toHomeomorph y)).elim
  out_compat y := (BordismB.ExtendedSurface.isEmpty_surface_empty.false
    ((emptyDefectSurface D).triangulation.toHomeomorph y)).elim

end DefectTQFT.RTDefect

end
