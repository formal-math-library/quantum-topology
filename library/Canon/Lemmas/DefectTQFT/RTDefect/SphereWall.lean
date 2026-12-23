/-
The 3-sphere with a spherical wall as a decorated bordism.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.EmptyModels
import Canon.DefectTQFT.Bord.Spheres
import Canon.Lemmas.DefectTQFT.RTDefect.TabledComplex

/-!
# A spherical wall in the 3-sphere

The suspension from `8` and `10` of the boundary of the tetrahedron on `0, 2, 4, 6` is a
3-sphere, in which that boundary is the equator.  With a surface label there, the first region on
the side of `10` and the second on that of `8` is a decorated bordism from the empty object to
itself, and so is the sphere with one region everywhere.

## Main definitions

* `DefectTQFT.RTDefect.wallBordism hx`: the sphere with the wall.
* `DefectTQFT.RTDefect.plainBordism r`: the sphere in one region.
-/

noncomputable section

open Finset

universe u

namespace DefectTQFT.RTDefect

open StratifiedComplex

/-- A finite stand-in for the labels: one wall and two regions. -/
abbrev Shade : Fin 4 → Type :=
  fun i => {b : Bool // 2 ≤ i ∧ (i = 2 → b = false)}

/-- The wall. -/
abbrev wallShade : Σ i, Shade i :=
  ⟨2, ⟨false, by decide⟩⟩

/-- The two regions. -/
abbrev regionShade (b : Bool) : Σ i, Shade i :=
  ⟨3, ⟨b, by decide +revert⟩⟩

/-- The shade of a simplex: the wall is divided from the rest, or everything is one region. -/
def shadeOf (divided : Bool) (s : Finset ℕ) : Option (Σ i, Shade i) :=
  if s.Nonempty ∧ s ⊆ ({0, 2, 4, 6, 8, 10} : Finset ℕ) ∧ ¬ ({0, 2, 4, 6} : Finset ℕ) ⊆ s ∧
      ¬ ({8, 10} : Finset ℕ) ⊆ s then
    if divided ∧ s ⊆ ({0, 2, 4, 6} : Finset ℕ) then some wallShade
    else some (regionShade (!divided || decide (8 ∈ s)))
  else none

/-- The sign of a simplex top in its stratum: that of the vertex of the equator it omits, reversed
on the side of `10`. -/
def shadeSign (s : Finset ℕ) : ℤˣ :=
  (if 10 ∈ s then -1 else 1) * (-1) ^ ((range 4 \ evenPart s).sum id)

/-- The shaded sphere. -/
def shadedSphere (divided : Bool) : StratifiedComplex Shade 0 where
  label := shadeOf divided
  label_empty := by simp [shadeOf]
  finite_faces := by
    refine (({0, 2, 4, 6, 8, 10} : Finset ℕ).powerset.finite_toSet).subset fun s hs => ?_
    simp only [Set.mem_ofPred_eq, shadeOf] at hs
    split_ifs at hs with h
    · exact mem_powerset.2 h.2.1
    · exact mem_powerset.2 h.2.1
    · simp at hs
  isSome_of_subset s t hs hts ht := by
    have hc : t.Nonempty ∧ t ⊆ ({0, 2, 4, 6, 8, 10} : Finset ℕ) ∧
        ¬ ({0, 2, 4, 6} : Finset ℕ) ⊆ t ∧ ¬ ({8, 10} : Finset ℕ) ⊆ t := by
      simp only [shadeOf] at hs
      split_ifs at hs with h
      · exact ⟨ht, hts.trans h.2.1, fun h' => h.2.2.1 (h'.trans hts),
          fun h' => h.2.2.2 (h'.trans hts)⟩
      · exact ⟨ht, hts.trans h.2.1, fun h' => h.2.2.1 (h'.trans hts),
          fun h' => h.2.2.2 (h'.trans hts)⟩
      · simp at hs
    simp only [shadeOf, if_pos hc]
    split_ifs <;> rfl
  card_le s x hx := by
    have key : ∀ s ∈ ({0, 2, 4, 6, 8, 10} : Finset ℕ).powerset,
        ((shadeOf divided s).all fun x => decide (s.card ≤ (x.1 : ℕ) + 1)) = true := by
      clear hx
      revert divided
      decide +kernel
    have hs : s ∈ ({0, 2, 4, 6, 8, 10} : Finset ℕ).powerset := by
      have h : (shadeOf divided s).isSome := by rw [hx]; rfl
      simp only [shadeOf] at h
      split_ifs at h with h'
      · exact mem_powerset.2 h'.2.1
      · exact mem_powerset.2 h'.2.1
      · simp at h
    have h := key s hs
    rw [hx] at h
    simpa using h
  orient := topOrient (shadeOf divided) 0 shadeSign
  orient_eq_one := topOrient_eq_one _ _ _

/-- Its signs. -/
theorem hasSigns_shadedSphere (divided : Bool) : HasSigns (shadedSphere divided) shadeSign :=
  fun _ ⟨x, hx, hc⟩ => if_pos ⟨x, hx, hc⟩

/-- Its vertices. -/
theorem liesIn_shadedSphere (divided : Bool) :
    LiesIn (shadedSphere divided) {0, 2, 4, 6, 8, 10} := fun s hs => by
  have h : (shadeOf divided s).isSome := hs
  simp only [shadeOf] at h
  split_ifs at h with h'
  · exact h'.2.1
  · exact h'.2.1
  · simp at h

/-- The sphere around the wall: the inner region negative, the outer one positive. -/
abbrev shadePair : StratifiedComplex Shade 3 :=
  twoPointSphere (regionShade false).2 (regionShade true).2

/-- The join at a point of the wall. -/
abbrev wallModel (o : ℤˣ) : StratifiedComplex Shade 1 :=
  joinSphere 1 wallShade o shadePair

/-- The join at a point of a region. -/
abbrev regionModel (b : Bool) (o : ℤˣ) : StratifiedComplex Shade 1 :=
  joinSphere 1 (regionShade b) o (StratifiedComplex.empty Shade 4)

/-- The signs of the join at a point of the wall. -/
theorem hasSigns_wallModel (o : ℤˣ) : HasSigns (wallModel o) fun u =>
    o * (-1) ^ ((range 3 \ evenPart u).sum id) *
      (if oddPart u = ∅ then 1 else -(if oddPart u = {0} then (-1 : ℤˣ) else 1)) *
      shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·)) :=
  HasSigns.joinSphere (c := 1) (x := wallShade) (gS := fun s => if s = {0} then -1 else 1)
    (fun _ => rfl) o

/-- Its vertices. -/
theorem liesIn_wallModel (o : ℤˣ) : LiesIn (wallModel o) {0, 2, 4, 1, 3} := fun u hu => by
  refine (LiesIn.joinSphere (c := 1) (x := wallShade) (S := shadePair) (V := {0, 1})
    (fun s hs => ?_) o u hu).trans (by decide)
  have h : (shadePair.label s).isSome := hs
  simp only [shadePair, twoPointSphere] at h
  split_ifs at h with h0 h1
  · simp [h0]
  · simp [h1]
  · simp at h

/-- The signs of the join at a point of a region. -/
theorem hasSigns_regionModel (b : Bool) (o : ℤˣ) : HasSigns (regionModel b o) fun u =>
    o * (-1) ^ ((range 4 \ evenPart u).sum id) * (if oddPart u = ∅ then 1 else -1) *
      shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·)) :=
  HasSigns.joinSphere (c := 1) (x := regionShade b) (gS := fun _ => 1) (fun _ => rfl) o

/-- Its vertices. -/
theorem liesIn_regionModel (b : Bool) (o : ℤˣ) : LiesIn (regionModel b o) {0, 2, 4, 6} :=
    fun u hu =>
  (LiesIn.joinSphere (c := 1) (x := regionShade b) (S := StratifiedComplex.empty Shade 4)
    (V := ∅) (fun s hs => by simp [mem_faces, StratifiedComplex.empty] at hs) o u hu).trans
    (by cases b <;> decide)

/-- The renaming of the link of an equator vertex `2 * a` onto the join of a circle with two
points. -/
def linkNames (a v : ℕ) : ℕ :=
  if v = 8 then 3 else if v = 10 then 1 else if v / 2 < a then v else v - 2

/-- The renaming of the link of an equator vertex `2 * a` onto a subdivided tetrahedron. -/
def mergedNames (a v : ℕ) : ℕ :=
  if v = 8 then 0 else if v = 10 then 2 else
    ([4, 6, 10] : List ℕ).getD (if v / 2 < a then v / 2 else v / 2 - 1) 0

/-- The link of a pole is the boundary of a tetrahedron in one region. -/
theorem exists_link_pole : ∀ divided : Bool, ∀ v ∈ ({8, 10} : Finset ℕ), ∃ o : ℤˣ,
    Equivalent ((shadedSphere divided).link v) (regionModel (!divided || decide (v = 8)) o) := by
  intro divided v hv
  refine ⟨if v = 8 then 1 else -1, equivalent_of_table ((hasSigns_shadedSphere divided).link v)
    (hasSigns_regionModel _ _) ((liesIn_shadedSphere divided).link v) (liesIn_regionModel _ _)
    (f := fun w => if w = 8 ∨ w = 10 then 20 else w) ?_ ?_ ?_⟩
  all_goals revert v; revert divided; decide +kernel

/-- The link at a vertex of the equator, when that is no wall, is a subdivided tetrahedron. -/
theorem exists_link_merged : ∀ a < 4, ∃ o : ℤˣ,
    Equivalent ((shadedSphere false).link (2 * a)) (regionModel true o) := by
  intro a ha
  refine ⟨(-1) ^ (a + 1), equivalence_equivalent.trans
    (equivalent_of_table ((hasSigns_shadedSphere false).link (2 * a))
      ((hasSigns_regionModel true _).starEdge 0 2 10)
      ((liesIn_shadedSphere false).link (2 * a)) ((liesIn_regionModel true _).starEdge 0 2 10)
      (f := mergedNames a) ?_ ?_ ?_)
    (equivalence_equivalent.symm (equivalent_starEdge (by interval_cases a <;> decide +kernel)))⟩
  all_goals interval_cases a <;> decide +kernel

/-- The link at a vertex of the wall is the join of a circle with two points. -/
theorem exists_link_wall : ∀ a < 4, ∃ o : ℤˣ,
    Equivalent ((shadedSphere true).link (2 * a)) (wallModel o) := by
  intro a ha
  refine ⟨(-1) ^ (a + 1), equivalent_of_table ((hasSigns_shadedSphere true).link (2 * a))
    (hasSigns_wallModel _) ((liesIn_shadedSphere true).link (2 * a)) (liesIn_wallModel _)
    (f := linkNames a) ?_ ?_ ?_⟩
  all_goals interval_cases a <;> decide +kernel

variable {D : DefectData.{u} 3}

/-- The labels of the shades: the wall `x`, the inner region `a` and the outer one `b`. -/
def shadeMap (x : D.Label 2) (a b : D.Label 3) : ∀ i, Shade i → D.Label i
  | 0, y => absurd y.2.1 (by decide)
  | 1, y => absurd y.2.1 (by decide)
  | 2, _ => x
  | 3, y => if y.1 then b else a

/-- A vertex of the sphere in a region is modelled on the data. -/
theorem isModelledAt_region {f : ∀ i, Shade i → D.Label i} {r : D.Label 3} {b : Bool}
    (hf : f 3 (regionShade b).2 = r) {divided : Bool} {v : ℕ}
    (hv : (shadedSphere divided).label {v} = some (regionShade b))
    (h : ∃ o : ℤˣ, Equivalent ((shadedSphere divided).link v) (regionModel b o)) :
    IsModelledAt D.adjacency ((shadedSphere divided).mapLabel f) v := by
  obtain ⟨o, h⟩ := h
  refine ⟨⟨3, r⟩, o, by simp [StratifiedComplex.mapLabel, hv, ← hf], Nat.zero_le _,
    Or.inl ⟨rfl, fun h' => absurd (show (3 : ℕ) = 0 from h') (by norm_num), ?_⟩⟩
  subst hf
  rw [link_mapLabel]
  exact (congrArg (Equivalent _)
    (joinSphere_mapLabel f 1 (regionShade b) o (StratifiedComplex.empty Shade 4))).mp
      (h.mapLabel f)

/-- The sphere with the wall `x`, the region `a` inside and `b` outside. -/
def wallBordism {x : D.Label 2} {a b : D.Label 3}
    (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) :
    DefectBordism (emptyDefectObj D) (emptyDefectObj D) where
  complex := (shadedSphere true).mapLabel (shadeMap x a b)
  inMap := id
  outMap := id
  injOn_in := Function.injective_id.injOn
  injOn_out := Function.injective_id.injOn
  label_in s hs := by simp [emptyDefectObj, mem_faces, StratifiedComplex.empty] at hs
  label_out s hs := by simp [emptyDefectObj, mem_faces, StratifiedComplex.empty] at hs
  disjoint_ends := by simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty]
  isModelled v hv _ _ := by
    rw [show ((shadedSphere true).mapLabel (shadeMap x a b)).vertices =
      (shadedSphere true).vertices by simp [vertices, faces_mapLabel]] at hv
    have hv5 := liesIn_shadedSphere true {v} hv (mem_singleton_self v)
    simp only [mem_insert, mem_singleton] at hv5
    by_cases h8 : v = 8
    · subst h8
      exact isModelledAt_region (r := b) (b := true) rfl (by decide +kernel)
        (exists_link_pole true 8 (by decide))
    by_cases h10 : v = 10
    · subst h10
      exact isModelledAt_region (r := a) (b := false) rfl (by decide +kernel)
        (exists_link_pole true 10 (by decide))
    · obtain ⟨i, hi, rfl⟩ : ∃ i < 4, v = 2 * i := ⟨v / 2, by omega, by omega⟩
      obtain ⟨o, h⟩ := exists_link_wall i hi
      have hl : (shadedSphere true).label {2 * i} = some wallShade := by
        interval_cases i <;> decide +kernel
      refine ⟨⟨2, x⟩, o, ?_, Nat.zero_le _, Or.inr ⟨2, x, 1, twoPointSphere a b, rfl, hx.symm,
        fun h' => absurd h' (by decide), fun _ => rfl, fun h' => absurd h' (by decide), ?_⟩⟩
      · simp only [StratifiedComplex.mapLabel, hl, Option.map_some]
        rfl
      · have h' := h.mapLabel (shadeMap x a b)
        rw [joinSphere_mapLabel, ← link_mapLabel] at h'
        have e : shadePair.mapLabel (shadeMap x a b) = twoPointSphere a b := by
          simp only [StratifiedComplex.mapLabel, twoPointSphere, StratifiedComplex.mk.injEq,
            and_true]
          funext s
          split_ifs <;> rfl
        exact (congrArg (fun S : StratifiedComplex D.Label 3 =>
          Equivalent _ (joinSphere 1 (⟨2, x⟩ : Σ i, D.Label i) o S)) e).mp h'
  cone_in v hv := by simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty] at hv
  cone_out v hv := by simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty] at hv

/-- The sphere in the region `r`. -/
def plainBordism (x : D.Label 2) (r : D.Label 3) :
    DefectBordism (emptyDefectObj D) (emptyDefectObj D) where
  complex := (shadedSphere false).mapLabel (shadeMap x r r)
  inMap := id
  outMap := id
  injOn_in := Function.injective_id.injOn
  injOn_out := Function.injective_id.injOn
  label_in s hs := by simp [emptyDefectObj, mem_faces, StratifiedComplex.empty] at hs
  label_out s hs := by simp [emptyDefectObj, mem_faces, StratifiedComplex.empty] at hs
  disjoint_ends := by simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty]
  isModelled v hv _ _ := by
    rw [show ((shadedSphere false).mapLabel (shadeMap x r r)).vertices =
      (shadedSphere false).vertices by simp [vertices, faces_mapLabel]] at hv
    have hv5 := liesIn_shadedSphere false {v} hv (mem_singleton_self v)
    simp only [mem_insert, mem_singleton] at hv5
    by_cases h4 : v < 8
    · obtain ⟨i, hi, rfl⟩ : ∃ i < 4, v = 2 * i := ⟨v / 2, by omega, by omega⟩
      exact isModelledAt_region (r := r) (b := true) rfl (by interval_cases i <;> decide +kernel)
        (exists_link_merged i hi)
    · have hv' : v ∈ ({8, 10} : Finset ℕ) := by
        simp only [mem_insert, mem_singleton]; omega
      exact isModelledAt_region (r := r) (b := true) rfl
        (by rcases (show v = 8 ∨ v = 10 by omega) with rfl | rfl <;> decide +kernel)
        (exists_link_pole false v hv')
  cone_in v hv := by simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty] at hv
  cone_out v hv := by simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty] at hv

end DefectTQFT.RTDefect

end
