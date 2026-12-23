/-
The simplices of the two parallel spherical walls and of the slab between them.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.SlabWallSmooth
import Canon.Lemmas.DefectTQFT.RTDefect.SphereWallSimplices

/-!
# The simplices of the slab

## Main definitions

* `DefectTQFT.RTDefect.upperWall`: the copy of the wall at the odd numbers.
* `DefectTQFT.RTDefect.slabInside`: the simplices joining the two.
-/

noncomputable section

open Finset

universe u

namespace DefectTQFT.RTDefect

open StratifiedComplex

/-- The boundary of the tetrahedron on `1, 3, 5, 7`. -/
def upperWall : Finset (Finset ℕ) :=
  wallSimplices.image (Finset.image (· + 1))

/-- The simplices of the sides of the prism outside its ends. -/
def slabInside : Finset (Finset ℕ) :=
  (range 8).powerset.filter fun s => IsSlabSimplex s ∧ evenPart s ≠ ∅ ∧ oddPart s ≠ ∅

/-- The simplices at the walls and between them lie in the eight vertices. -/
theorem subset_range_eight {s : Finset ℕ} (h : s ∈ slabInside ∪ (wallSimplices ∪ upperWall)) :
    s ∈ (range 8).powerset := by
  have key : ∀ s ∈ slabInside ∪ (wallSimplices ∪ upperWall), s ∈ (range 8).powerset := by
    decide +kernel
  exact key s h

/-- The walls are the shaded ones; the inside and the rest are the region. -/
theorem slab_shades : ∀ s ∈ (range 8).powerset,
    (slabShade true s = some wallShade ↔ s ∈ wallSimplices ∪ upperWall) ∧
    (slabShade false s = some wallShade ↔ s ∈ wallSimplices) ∧
    (s ∈ slabInside → slabShade true s = some (regionShade true)) ∧
    ((slabShade true s).isSome = true → s ∉ wallSimplices ∪ upperWall →
      slabShade true s = some (regionShade true)) ∧
    slabShade false s = (if s ∈ wallSimplices then some wallShade
      else if s ∈ slabInside ∪ upperWall then some (regionShade true) else slabShade true s) ∧
    ((s ∉ upperWall ∪ slabInside ∨ s.card = 4) →
      (slabShade false s).map (·.1) = (slabShade true s).map (·.1)) := by
  decide +kernel

/-- The walls are closed under connected unions. -/
theorem slab_walls_apart : ∀ s ∈ wallSimplices, ∀ t ∈ upperWall, ¬ (s ∩ t).Nonempty := by
  decide +kernel

variable {D : DefectData.{u} 3} {x : D.Label 2} {r : D.Label 3}
  (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere r r))

/-- A simplex has the label of a wall exactly when its shade is the wall. -/
theorem label_slabShadedBordism_eq_iff {double : Bool} {s : Finset ℕ} :
    (slabShadedBordism double hx).complex.label s = some ⟨2, x⟩ ↔
      slabShade double s = some wallShade := by
  change (slabShade double s).map
    (fun z => (⟨z.1, shadeMap x r r z.1 z.2⟩ : Σ i, D.Label i)) = _ ↔ _
  unfold slabShade
  split_ifs with h h'
  · exact iff_of_true rfl rfl
  · refine iff_of_false (fun e => ?_) fun e => ?_
    · exact absurd (congrArg Sigma.fst (Option.some.inj e)) (show (3 : Fin 4) ≠ 2 by decide)
    · exact absurd (congrArg Sigma.fst (Option.some.inj e)) (show (3 : Fin 4) ≠ 2 by decide)
  · simp

/-- The walls of the slab. -/
theorem label_slab_eq_iff {s : Finset ℕ} :
    (slabShadedBordism true hx).complex.label s = some ⟨2, x⟩ ↔ s ∈ wallSimplices ∪ upperWall := by
  rw [label_slabShadedBordism_eq_iff]
  by_cases hs : s ∈ (range 8).powerset
  · exact (slab_shades s hs).1
  · exact iff_of_false (fun e => hs (mem_powerset.2 (subset_of_slabShade (by rw [e]; rfl))))
      fun e => hs (subset_range_eight (mem_union_right _ e))

/-- A simplex off the walls has the label of the region. -/
theorem label_slab_of_notMem {s : Finset ℕ} (h : s ∉ wallSimplices ∪ upperWall)
    (hf : s ∈ (slabShadedBordism true hx).complex.faces) :
    (slabShadedBordism true hx).complex.label s = some ⟨3, r⟩ := by
  have hf' : (slabShade true s).isSome = true := by
    have := mem_faces.1 hf
    simpa [slabShadedBordism, StratifiedComplex.mapLabel, shadedSlab] using this
  change (slabShade true s).map _ = _
  rw [(slab_shades s (mem_powerset.2 (subset_of_slabShade hf'))).2.2.2.1 hf' h]
  simp [shadeMap]

/-- The inside of the slab has the label of the region. -/
theorem label_slabInside {s : Finset ℕ} (h : s ∈ slabInside) :
    (slabShadedBordism true hx).complex.label s = some ⟨3, r⟩ := by
  change (slabShade true s).map _ = _
  rw [(slab_shades s (mem_filter.1 h).1).2.2.1 h]
  simp [shadeMap]

/-- The sphere with one wall arises from that with two. -/
theorem label_merged (s : Finset ℕ) :
    (slabShadedBordism false hx).complex.label s =
      if s ∈ wallSimplices then some ⟨2, x⟩ else if s ∈ slabInside ∪ upperWall then some ⟨3, r⟩
        else (slabShadedBordism true hx).complex.label s := by
  change (slabShade false s).map _ = _
  by_cases hs : s ∈ (range 8).powerset
  · rw [(slab_shades s hs).2.2.2.2.1]
    split_ifs <;> rfl
  · have hn : ∀ double, slabShade double s = none := fun double => by
      by_contra h
      exact hs (mem_powerset.2 (subset_of_slabShade (Option.isSome_iff_ne_none.2 h)))
    rw [if_neg fun h => hs (subset_range_eight (mem_union_right _ (mem_union_left _ h))),
      if_neg fun h => hs (subset_range_eight (by simp only [mem_union] at h ⊢; tauto))]
    change _ = (slabShade true s).map _
    rw [hn, hn]

/-- The signs off the slab and of the tetrahedra agree. -/
theorem orient_merged {s : Finset ℕ} (h : s ∉ upperWall ∪ slabInside ∨ s.card = 4) :
    (slabShadedBordism false hx).complex.orient s =
      (slabShadedBordism true hx).complex.orient s := by
  change topOrient (slabShade false) 0 slabSign s = topOrient (slabShade true) 0 slabSign s
  by_cases hp : s ∈ (range 8).powerset
  · have he := (slab_shades s hp).2.2.2.2.2 h
    refine if_congr ⟨?_, ?_⟩ rfl rfl <;> rintro ⟨y, hy, hc⟩ <;> rw [hy] at he
    · obtain ⟨z, hz, hzy⟩ := Option.map_eq_some_iff.1 he.symm
      exact ⟨z, hz, by rw [hc, hzy]⟩
    · obtain ⟨z, hz, hzy⟩ := Option.map_eq_some_iff.1 he
      exact ⟨z, hz, by rw [hc, hzy]⟩
  · have hn : ∀ d, slabShade d s = none := fun d => if_neg fun h => hp (mem_powerset.2 h.2.1)
    simp [topOrient, hn]

end DefectTQFT.RTDefect

end
