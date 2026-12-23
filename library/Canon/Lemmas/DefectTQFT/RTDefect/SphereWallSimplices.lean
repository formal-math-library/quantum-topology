/-
The simplices of the spherical wall.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.SphereWall

/-!
# The simplices of the spherical wall

## Main definitions

* `DefectTQFT.RTDefect.wallSimplices`: the boundary of the tetrahedron on `0, 2, 4, 6`.
* `DefectTQFT.RTDefect.torusSimplices`: the torus with seven vertices.
-/

noncomputable section

open Finset

universe u

namespace DefectTQFT.RTDefect

open StratifiedComplex

/-- The boundary of the tetrahedron on `0, 2, 4, 6`. -/
def wallSimplices : Finset (Finset ℕ) :=
  ({0, 2, 4, 6} : Finset ℕ).powerset.filter fun s => s.Nonempty ∧ s ⊂ ({0, 2, 4, 6} : Finset ℕ)

/-- The simplices of the torus with seven vertices. -/
def torusSimplices : Finset (Finset ℕ) :=
  ((range 7).biUnion fun i => ({i, (i + 1) % 7, (i + 3) % 7} : Finset ℕ).powerset ∪
    ({i, (i + 2) % 7, (i + 3) % 7} : Finset ℕ).powerset).filter (·.Nonempty)

/-- The wall consists of these simplices. -/
theorem shadeOf_eq_wallShade_iff {s : Finset ℕ} :
    shadeOf true s = some wallShade ↔ s ∈ wallSimplices := by
  constructor
  · intro h
    simp only [shadeOf] at h
    split_ifs at h with h1 h2
    · exact mem_filter.2 ⟨mem_powerset.2 h2.2, h1.1, h2.2, h1.2.2.1⟩
    · exact absurd (congrArg Sigma.fst (Option.some.inj h))
        (show (3 : Fin 4) ≠ 2 by decide)
  · exact fun h => by
      have key : ∀ s ∈ wallSimplices, shadeOf true s = some wallShade := by decide +kernel
      exact key s h

/-- Off the wall the shades differ at most in the region. -/
theorem shadeOf_off_wall : ∀ s ∈ ({0, 2, 4, 6, 8, 10} : Finset ℕ).powerset, s ∉ wallSimplices →
    (shadeOf true s).map (·.1) = (shadeOf false s).map (·.1) := by
  decide +kernel

/-- On the wall the sphere in one region is that region. -/
theorem shadeOf_on_wall : ∀ s ∈ wallSimplices,
    shadeOf false s = some (regionShade true) := by
  decide +kernel

variable {D : DefectData.{u} 3} {x : D.Label 2} {a b r : D.Label 3}

/-- A simplex has the label of the wall exactly when it is one of the wall. -/
theorem label_wallBordism_eq_iff (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b))
    {s : Finset ℕ} {y : D.Label 2} :
    (wallBordism hx).complex.label s = some ⟨2, y⟩ ↔ s ∈ wallSimplices ∧ y = x := by
  change (shadeOf true s).map (fun z => (⟨z.1, shadeMap x a b z.1 z.2⟩ : Σ i, D.Label i)) = _ ↔ _
  constructor
  · intro h
    obtain ⟨⟨i, z⟩, hz, hzy⟩ := Option.map_eq_some_iff.1 h
    obtain rfl : i = 2 := congrArg Sigma.fst hzy
    have hw : (⟨2, z⟩ : Σ i, Shade i) = wallShade := by
      obtain ⟨w, hw⟩ := z
      obtain rfl := hw.2 rfl
      rfl
    rw [hw] at hz
    exact ⟨shadeOf_eq_wallShade_iff.1 hz, (eq_of_heq (Sigma.mk.inj_iff.1 hzy).2).symm⟩
  · rintro ⟨h, rfl⟩
    rw [shadeOf_eq_wallShade_iff.2 h]
    rfl

/-- A simplex off the wall has the label of a region. -/
theorem label_wallBordism_of_notMem (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere r r))
    {s : Finset ℕ} (hs : s ∉ wallSimplices) (hf : s ∈ (wallBordism hx).complex.faces) :
    (wallBordism hx).complex.label s = some ⟨3, r⟩ := by
  obtain ⟨⟨i, z⟩, hz⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hf)
  obtain ⟨⟨j, w⟩, hw, hwz⟩ := Option.map_eq_some_iff.1 hz
  rcases eq_or_ne j 2 with rfl | hj
  · obtain ⟨v, hv⟩ := w
    obtain rfl := hv.2 rfl
    exact absurd (shadeOf_eq_wallShade_iff.1 hw) hs
  · obtain rfl : j = 3 := by
      have h2 := w.2.1
      revert h2 hj
      clear hw hwz w
      revert j
      decide
    change ((shadedSphere true).label s).map _ = _
    rw [hw]
    show some (⟨3, if w.1 then r else r⟩ : Σ i, D.Label i) = _
    simp

/-- The sphere in one region has no surface label. -/
theorem label_plainBordism_ne (y : D.Label 2) (s : Finset ℕ) :
    (plainBordism x r).complex.label s ≠ some ⟨2, y⟩ := fun h => by
  obtain ⟨⟨i, z⟩, hz, hzy⟩ := Option.map_eq_some_iff.1 h
  obtain rfl : i = 2 := congrArg Sigma.fst hzy
  have hz' : shadeOf false s = some ⟨2, z⟩ := hz
  simp only [shadeOf, Bool.false_eq_true, false_and, if_false] at hz'
  split_ifs at hz'
  exact absurd (congrArg Sigma.fst (Option.some.inj hz')) (show (3 : Fin 4) ≠ 2 by decide)

/-- The sphere in one region is the one with the wall, off the wall. -/
theorem label_plainBordism (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere r r))
    (s : Finset ℕ) :
    (plainBordism x r).complex.label s =
      if s ∈ wallSimplices then some ⟨3, r⟩ else (wallBordism hx).complex.label s := by
  split_ifs with hs
  · change (shadeOf false s).map _ = _
    rw [shadeOf_on_wall s hs]
    rfl
  · change (shadeOf false s).map _ = (shadeOf true s).map _
    simp only [shadeOf, Bool.false_eq_true, false_and, true_and, if_false]
    split_ifs with h1 h2
    · exact absurd (mem_filter.2 ⟨mem_powerset.2 h2, h1.1, h2, h1.2.2.1⟩) hs
    · simp only [Option.map_some, shadeMap]
      simp
    · rfl

/-- The signs off the wall agree. -/
theorem orient_plainBordism (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere r r))
    {s : Finset ℕ} (hs : s ∉ wallSimplices) :
    (plainBordism x r).complex.orient s = (wallBordism hx).complex.orient s := by
  change topOrient (shadeOf false) 0 shadeSign s = topOrient (shadeOf true) 0 shadeSign s
  by_cases hp : s ∈ ({0, 2, 4, 6, 8, 10} : Finset ℕ).powerset
  · have he := shadeOf_off_wall s hp hs
    refine if_congr ⟨?_, ?_⟩ rfl rfl <;> rintro ⟨y, hy, hc⟩ <;> rw [hy] at he
    · obtain ⟨z, hz, hzy⟩ := Option.map_eq_some_iff.1 he
      exact ⟨z, hz, by rw [hc, hzy]⟩
    · obtain ⟨z, hz, hzy⟩ := Option.map_eq_some_iff.1 he.symm
      exact ⟨z, hz, by rw [hc, hzy]⟩
  · have hn : ∀ d, shadeOf d s = none := fun d => if_neg fun h => hp (mem_powerset.2 h.2.1)
    simp [topOrient, hn]

end DefectTQFT.RTDefect

end
