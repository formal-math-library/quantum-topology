/-
The 3-sphere with two parallel spherical walls as decorated bordisms.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.SphereWall

/-!
# Two parallel walls in the 3-sphere

The boundary of a tetrahedron times an interval, its sides cut by the staircase, is a 3-sphere in
which the boundaries of the two ends are parallel 2-spheres.  With a surface label on both or on
the lower one alone and one region label on the rest, it is a decorated bordism from the empty
object to itself.

## Main definitions

* `DefectTQFT.RTDefect.slabBordism hx`: the sphere with both walls.
* `DefectTQFT.RTDefect.mergedBordism hx`: the sphere with the lower wall alone.
-/

noncomputable section

open Finset

universe u u'

namespace DefectTQFT.RTDefect

open StratifiedComplex

section Cuts

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- The complex after cutting the edges of a list, each by its new vertex. -/
def cutEdges (P : StratifiedComplex L c) : List (ℕ × ℕ × ℕ) → StratifiedComplex L c
  | [] => P
  | e :: l => cutEdges (P.starEdge e.1 e.2.1 e.2.2) l

/-- Each listed edge is one of the complex when it is cut and its new vertex is new. -/
def canCut (P : StratifiedComplex L c) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | e :: l => (e.1 != e.2.1 && (P.label {e.2.2}).isNone && (P.label {e.1, e.2.1}).isSome) &&
      canCut (P.starEdge e.1 e.2.1 e.2.2) l

/-- The signs after cutting. -/
def cutSigns (g : Finset ℕ → ℤˣ) : List (ℕ × ℕ × ℕ) → Finset ℕ → ℤˣ
  | [] => g
  | e :: l => cutSigns (fun s => if e.2.2 ∈ s then g (starParent e.1 e.2.1 e.2.2 s) *
      relabelSign (starRenaming e.1 e.2.1 e.2.2 s) s else g s) l

/-- The vertices after cutting. -/
def cutVertices (V : Finset ℕ) : List (ℕ × ℕ × ℕ) → Finset ℕ
  | [] => V
  | e :: l => cutVertices (insert e.2.2 V) l

/-- Cutting does not change the isomorphism class. -/
theorem equivalent_cutEdges : ∀ {P : StratifiedComplex L c} {l : List (ℕ × ℕ × ℕ)},
    canCut P l = true → Equivalent P (cutEdges P l)
  | _, [], _ => equivalence_equivalent.refl _
  | P, e :: l, h => by
    simp only [canCut, Bool.and_eq_true, bne_iff_ne, Option.isNone_iff_eq_none] at h
    exact equivalence_equivalent.trans (equivalent_starEdge ⟨h.1.1.1, h.1.1.2, h.1.2⟩)
      (equivalent_cutEdges h.2)

/-- The signs of the cut complex. -/
theorem HasSigns.cutEdges : ∀ {P : StratifiedComplex L c} {g : Finset ℕ → ℤˣ},
    HasSigns P g → ∀ l, HasSigns (RTDefect.cutEdges P l) (cutSigns g l)
  | _, _, h, [] => h
  | _, _, h, e :: l => HasSigns.cutEdges (h.starEdge e.1 e.2.1 e.2.2) l

/-- The vertices of the cut complex. -/
theorem LiesIn.cutEdges : ∀ {P : StratifiedComplex L c} {V : Finset ℕ},
    LiesIn P V → ∀ l, LiesIn (RTDefect.cutEdges P l) (cutVertices V l)
  | _, _, h, [] => h
  | _, _, h, e :: l => LiesIn.cutEdges (h.starEdge e.1 e.2.1 e.2.2) l

/-- The renaming given by a table. -/
def tableNames (t : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (t.lookup v).getD (100 + v)

/-- Two complexes are isomorphic when, some edges of each cut, a table renames one to the
other. -/
theorem equivalent_of_cuts {P Q : StratifiedComplex L c} {V W : Finset ℕ}
    {gP gQ : Finset ℕ → ℤˣ} (hgP : HasSigns P gP) (hgQ : HasSigns Q gQ) (hP : LiesIn P V)
    (hQ : LiesIn Q W) {l l' : List (ℕ × ℕ × ℕ)} (hl : canCut P l = true)
    (hl' : canCut Q l' = true) (t : List (ℕ × ℕ))
    (hf : ∀ a ∈ cutVertices V l, ∀ b ∈ cutVertices V l, tableNames t a = tableNames t b → a = b)
    (hW : cutVertices W l' ⊆ (cutVertices V l).image (tableNames t))
    (h : ∀ s ∈ (cutVertices V l).powerset,
      (cutEdges Q l').label (s.image (tableNames t)) = (cutEdges P l).label s ∧
      ((((cutEdges P l).label s).map fun x => (x.1 : ℕ) + 1) = some (s.card + c) →
        cutSigns gQ l' (s.image (tableNames t)) = cutSigns gP l s * relabelSign (tableNames t) s)) :
    Equivalent P Q :=
  equivalence_equivalent.trans (equivalent_cutEdges hl) (equivalence_equivalent.trans
    (equivalent_of_table (hgP.cutEdges l) (hgQ.cutEdges l') (hP.cutEdges l) (hQ.cutEdges l')
      hf hW h) (equivalence_equivalent.symm (equivalent_cutEdges hl')))

end Cuts

/-- The simplices of the staircase triangulation of the boundary of the tetrahedron times an
interval, the vertex `a` named `2a` below and `2a + 1` above. -/
def IsSlabSimplex (s : Finset ℕ) : Prop :=
  s.Nonempty ∧ s ⊆ range 8 ∧ (evenPart s = ∅ ∨ oddPart s = ∅ ∨
    ((∀ a ∈ evenPart s, ∀ b ∈ oddPart s, a ≤ b) ∧ evenPart s ∪ oddPart s ≠ range 4))

instance : DecidablePred IsSlabSimplex :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The simplices with the wall: the boundary of the lower end and, with two walls, of the upper
one. -/
def IsSlabWall (double : Bool) (s : Finset ℕ) : Prop :=
  oddPart s = ∅ ∧ evenPart s ≠ range 4 ∨ double ∧ evenPart s = ∅ ∧ oddPart s ≠ range 4

instance (double : Bool) : DecidablePred (IsSlabWall double) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The shade of a simplex. -/
def slabShade (double : Bool) (s : Finset ℕ) : Option (Σ i, Shade i) :=
  if IsSlabSimplex s then if IsSlabWall double s then some wallShade else some (regionShade true)
  else none

/-- The sign of a simplex: that of the vertex of the tetrahedron it omits, alternating with the
number of its lower vertices when it is a tetrahedron in the sides or above. -/
def slabSign (s : Finset ℕ) : ℤˣ :=
  (-1) ^ ((range 4 \ (evenPart s ∪ oddPart s)).sum id) *
    if s.card = 4 ∧ (evenPart s).card < 4 then (-1) ^ ((evenPart s).card + 1) else 1

/-- Its simplices are downward closed and of a size below that of their strata. -/
theorem slabShade_table : ∀ double : Bool, ∀ s ∈ (range 8).powerset,
    (slabShade double s).isSome = true →
      (∀ t ∈ s.powerset, t.Nonempty → (slabShade double t).isSome = true) ∧
      ((slabShade double s).all fun x => decide (s.card ≤ (x.1 : ℕ) + 1)) = true := by
  decide +kernel

/-- A shaded simplex lies in the eight vertices. -/
theorem subset_of_slabShade {double : Bool} {s : Finset ℕ}
    (h : (slabShade double s).isSome = true) : s ⊆ range 8 := by
  unfold slabShade at h
  split_ifs at h with h' h''
  · exact h'.2.1
  · exact h'.2.1
  · simp at h

/-- The shaded sphere. -/
def shadedSlab (double : Bool) : StratifiedComplex Shade 0 where
  label := slabShade double
  label_empty := by simp [slabShade, IsSlabSimplex]
  finite_faces := (range 8).powerset.finite_toSet.subset fun _ hs =>
    mem_powerset.2 (subset_of_slabShade hs)
  isSome_of_subset s t hs hts ht := (slabShade_table double s
    (mem_powerset.2 (subset_of_slabShade hs)) hs).1 t (mem_powerset.2 hts) ht
  card_le s x hx := by
    have hs : (slabShade double s).isSome = true := by rw [hx]; rfl
    have h := (slabShade_table double s (mem_powerset.2 (subset_of_slabShade hs)) hs).2
    rw [hx] at h
    simpa using h
  orient := topOrient (slabShade double) 0 slabSign
  orient_eq_one := topOrient_eq_one _ _ _

/-- Its signs. -/
theorem hasSigns_shadedSlab (double : Bool) : HasSigns (shadedSlab double) slabSign :=
  fun _ ⟨x, hx, hc⟩ => if_pos ⟨x, hx, hc⟩

/-- Its vertices. -/
theorem liesIn_shadedSlab (double : Bool) : LiesIn (shadedSlab double) (range 8) :=
  fun _ hs => subset_of_slabShade hs

/-- The join at a point of a wall with one region on both sides. -/
abbrev sameSidesModel : StratifiedComplex Shade 1 :=
  joinSphere 1 wallShade 1 (twoPointSphere (regionShade true).2 (regionShade true).2)

/-- Its signs. -/
theorem hasSigns_sameSidesModel : HasSigns sameSidesModel fun u =>
    1 * (-1) ^ ((range 3 \ evenPart u).sum id) *
      (if oddPart u = ∅ then 1 else -(if oddPart u = {0} then (-1 : ℤˣ) else 1)) *
      shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·)) :=
  HasSigns.joinSphere (c := 1) (x := wallShade) (gS := fun s => if s = {0} then -1 else 1)
    (fun _ => rfl) 1

/-- Its vertices. -/
theorem liesIn_sameSidesModel : LiesIn sameSidesModel {0, 2, 4, 1, 3} := fun u hu => by
  refine (LiesIn.joinSphere (c := 1) (x := wallShade)
    (S := twoPointSphere (regionShade true).2 (regionShade true).2) (V := {0, 1})
    (fun s hs => ?_) 1 u hu).trans (by decide)
  have h : ((twoPointSphere (regionShade true).2 (regionShade true).2).label s).isSome := hs
  simp only [twoPointSphere] at h
  split_ifs at h with h0 h1
  · simp [h0]
  · simp [h1]
  · simp at h

/-- The edges to cut in the link of a vertex of a wall. -/
def slabCuts : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => [(2, 4, 20), (6, 20, 22)]
  | 1 => [(3, 5, 20), (7, 20, 22)]
  | 2 => [(0, 6, 20), (4, 20, 22)]
  | 3 => [(1, 5, 20), (7, 20, 22)]
  | 4 => [(0, 2, 20), (6, 20, 22)]
  | 5 => [(1, 3, 20), (7, 20, 22)]
  | 6 => [(0, 2, 20), (4, 20, 22)]
  | _ => [(1, 3, 20), (5, 20, 22)]

/-- The edges to cut in the join at a point of a wall. -/
def modelCuts : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => [(0, 3, 22), (2, 3, 24), (2, 4, 26), (3, 4, 28)]
  | 1 => [(0, 2, 22)]
  | 2 => [(0, 3, 22), (0, 2, 24), (3, 4, 26)]
  | 3 => [(0, 1, 22), (0, 2, 24)]
  | 4 => [(0, 2, 22), (0, 3, 24)]
  | 5 => [(0, 1, 22), (0, 2, 24), (1, 4, 26)]
  | 6 => [(0, 2, 22)]
  | _ => [(0, 1, 22), (0, 2, 24), (1, 2, 26), (1, 4, 28)]

/-- The names in the join of the vertices around a vertex of a wall. -/
def slabNames : ℕ → List (ℕ × ℕ)
  | 0 => [(2, 4), (4, 2), (6, 0), (20, 26), (5, 24), (7, 22), (3, 28), (22, 1), (1, 3)]
  | 1 => [(3, 0), (5, 2), (7, 22), (20, 4), (0, 1), (22, 3)]
  | 2 => [(0, 2), (4, 4), (6, 0), (20, 24), (7, 22), (5, 26), (22, 1), (3, 3)]
  | 3 => [(5, 2), (7, 4), (1, 0), (20, 24), (0, 22), (22, 3), (2, 1)]
  | 4 => [(0, 4), (2, 22), (6, 0), (20, 2), (5, 3), (7, 24), (22, 1)]
  | 5 => [(7, 2), (3, 4), (1, 24), (20, 0), (0, 22), (2, 26), (22, 3), (4, 1)]
  | 6 => [(0, 0), (2, 2), (4, 4), (20, 22), (7, 3), (22, 1)]
  | _ => [(5, 4), (3, 2), (1, 0), (20, 24), (0, 22), (2, 26), (4, 28), (22, 3), (6, 1)]

/-- The link at a vertex of a wall is the join of a circle with two points. -/
theorem equivalent_link_slab : ∀ double : Bool, ∀ v < 8, IsSlabWall double {v} →
    Equivalent ((shadedSlab double).link v) sameSidesModel := by
  intro double v hv hw
  refine equivalent_of_cuts ((hasSigns_shadedSlab double).link v) hasSigns_sameSidesModel
    ((liesIn_shadedSlab double).link v) liesIn_sameSidesModel (l := slabCuts v)
    (l' := modelCuts v) ?_ ?_ (slabNames v) ?_ ?_ ?_
  all_goals revert hw; revert hv; revert v; revert double; decide +kernel

/-- The edges to cut in the boundary of a tetrahedron. -/
def regionCuts : ℕ → List (ℕ × ℕ × ℕ)
  | 1 => []
  | 3 => [(0, 2, 22)]
  | 5 => [(0, 2, 22), (0, 4, 24)]
  | _ => [(0, 2, 22), (0, 4, 24), (0, 22, 26)]

/-- The names in it of the vertices around an upper vertex. -/
def regionNames : ℕ → List (ℕ × ℕ)
  | 1 => [(0, 0), (3, 2), (5, 4), (7, 6)]
  | 3 => [(0, 4), (5, 6), (7, 22), (1, 0), (2, 2)]
  | 5 => [(0, 6), (7, 22), (2, 4), (3, 24), (1, 0), (4, 2)]
  | _ => [(0, 6), (2, 22), (5, 24), (3, 26), (4, 4), (1, 0), (6, 2)]

/-- With one wall the link at an upper vertex is a subdivided tetrahedron. -/
theorem equivalent_link_upper : ∀ a < 4,
    Equivalent ((shadedSlab false).link (2 * a + 1)) (regionModel true 1) := by
  intro a ha
  refine equivalent_of_cuts ((hasSigns_shadedSlab false).link (2 * a + 1))
    (hasSigns_regionModel true 1) ((liesIn_shadedSlab false).link (2 * a + 1))
    (liesIn_regionModel true 1) (l := []) (l' := regionCuts (2 * a + 1)) ?_ ?_
    (regionNames (2 * a + 1)) ?_ ?_ ?_
  all_goals interval_cases a <;> decide +kernel

variable {D : DefectData.{u} 3} {x : D.Label 2} {r : D.Label 3}

/-- The sphere with the wall `x` on one or both of the spheres. -/
def slabShadedBordism (double : Bool) (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere r r)) :
    DefectBordism (emptyDefectObj D) (emptyDefectObj D) where
  complex := (shadedSlab double).mapLabel (shadeMap x r r)
  inMap := id
  outMap := id
  injOn_in := Function.injective_id.injOn
  injOn_out := Function.injective_id.injOn
  label_in s hs := by simp [emptyDefectObj, mem_faces, StratifiedComplex.empty] at hs
  label_out s hs := by simp [emptyDefectObj, mem_faces, StratifiedComplex.empty] at hs
  disjoint_ends := by simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty]
  isModelled v hv _ _ := by
    rw [show ((shadedSlab double).mapLabel (shadeMap x r r)).vertices =
      (shadedSlab double).vertices by simp [vertices, faces_mapLabel]] at hv
    have hv8 : v < 8 := mem_range.1 (liesIn_shadedSlab double {v} hv (mem_singleton_self v))
    have hs : IsSlabSimplex {v} := by interval_cases v <;> decide +kernel
    by_cases hw : IsSlabWall double {v}
    · have hl : (shadedSlab double).label {v} = some wallShade := by
        change slabShade double {v} = _
        rw [slabShade, if_pos hs, if_pos hw]
      refine ⟨⟨2, x⟩, 1, ?_, Nat.zero_le _, Or.inr ⟨2, x, 1, twoPointSphere r r, rfl, hx.symm,
        fun h' => absurd h' (by decide), fun _ => rfl, fun h' => absurd h' (by decide), ?_⟩⟩
      · simp only [StratifiedComplex.mapLabel, hl, Option.map_some]
        rfl
      · have h' := (equivalent_link_slab double v hv8 hw).mapLabel (shadeMap x r r)
        rw [joinSphere_mapLabel, ← link_mapLabel] at h'
        have e : (twoPointSphere (regionShade true).2 (regionShade true).2).mapLabel
            (shadeMap x r r) = twoPointSphere r r := by
          simp only [StratifiedComplex.mapLabel, twoPointSphere, StratifiedComplex.mk.injEq,
            and_true]
          funext s
          split_ifs <;> rfl
        exact (congrArg (fun S : StratifiedComplex D.Label 3 =>
          Equivalent _ (joinSphere 1 (⟨2, x⟩ : Σ i, D.Label i) 1 S)) e).mp h'
    · obtain ⟨a, ha, rfl, rfl⟩ : ∃ a < 4, v = 2 * a + 1 ∧ double = false := by
        cases double <;> interval_cases v <;>
          first
            | exact absurd (by decide +kernel) hw
            | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
            | exact ⟨3, by decide⟩
      have h' := (equivalent_link_upper a ha).mapLabel (shadeMap x r r)
      rw [joinSphere_mapLabel, ← link_mapLabel] at h'
      have hl : (shadedSlab false).label {2 * a + 1} = some (regionShade true) := by
        change slabShade false {2 * a + 1} = _
        rw [slabShade, if_pos hs, if_neg hw]
      refine ⟨⟨3, r⟩, 1, by simp [StratifiedComplex.mapLabel, hl, shadeMap], Nat.zero_le _,
        Or.inl ⟨rfl, fun h'' => absurd (show (3 : ℕ) = 0 from h'') (by norm_num), ?_⟩⟩
      exact h'
  cone_in v hv := by simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty] at hv
  cone_out v hv := by simp [emptyDefectObj, vertices, mem_faces, StratifiedComplex.empty] at hv

end DefectTQFT.RTDefect

end
