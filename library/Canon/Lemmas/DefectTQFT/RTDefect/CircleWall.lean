/-
The round sphere divided by a circle of wall as a defect surface.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.SphereSurface
import Canon.Lemmas.DefectTQFT.RTDefect.SphereWall

/-!
# A sphere divided by a circle

In the boundary of the tetrahedron on `0, 2, 4, 6` the boundary of the triangle on `0, 2, 4` is a
circle.  With a surface label there, its first region on that triangle and the second on the three
others, the round sphere is a defect surface that is crossed by a wall.

## Main definitions

* `DefectTQFT.RTDefect.dividedSphereSurface hx`: that defect surface.
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

universe u

namespace DefectTQFT.RTDefect

open StratifiedComplex

/-- The shade of a simplex of the divided tetrahedron. -/
def circleShade (s : Finset ℕ) : Option (Σ i, Shade i) :=
  if s.Nonempty ∧ s ⊂ ({0, 2, 4, 6} : Finset ℕ) then
    if s ⊂ ({0, 2, 4} : Finset ℕ) then some wallShade
    else some (regionShade (!decide (s = ({0, 2, 4} : Finset ℕ))))
  else none

/-- The sign of a simplex top in its stratum: a triangle has that of the vertex it omits, an edge
of the circle the opposite. -/
def circleSign (s : Finset ℕ) : ℤˣ :=
  (if s.card = 2 then -1 else 1) * (-1) ^ ((range (s.card + 1) \ evenPart s).sum id)

/-- The shaded tetrahedron. -/
def dividedTetrahedron : StratifiedComplex Shade 1 where
  label := circleShade
  label_empty := by simp [circleShade]
  finite_faces := by
    refine (({0, 2, 4, 6} : Finset ℕ).powerset.finite_toSet).subset fun s hs => ?_
    simp only [Set.mem_ofPred_eq, circleShade] at hs
    split_ifs at hs with h
    · exact mem_powerset.2 h.2.1
    · exact mem_powerset.2 h.2.1
    · simp at hs
  isSome_of_subset s t hs hts ht := by
    simp only [circleShade] at hs ⊢
    split_ifs at hs with h
    · rw [if_pos ⟨ht, lt_of_le_of_lt hts h.2⟩]
      split_ifs <;> rfl
    · rw [if_pos ⟨ht, lt_of_le_of_lt hts h.2⟩]
      split_ifs <;> rfl
    · simp at hs
  card_le s x hx := by
    simp only [circleShade] at hx
    split_ifs at hx with h h'
    · obtain rfl := Option.some.inj hx
      have := card_lt_card h'
      simp at this ⊢
      omega
    · obtain rfl := Option.some.inj hx
      have := card_lt_card h.2
      simp at this ⊢
      omega
  orient := topOrient circleShade 1 circleSign
  orient_eq_one := topOrient_eq_one _ _ _

/-- Its signs. -/
theorem hasSigns_dividedTetrahedron : HasSigns dividedTetrahedron circleSign :=
  fun _ ⟨x, hx, hc⟩ => if_pos ⟨x, hx, hc⟩

/-- Its simplices. -/
theorem mem_faces_dividedTetrahedron {s : Finset ℕ} :
    s ∈ dividedTetrahedron.faces ↔ s.Nonempty ∧ s ⊂ ({0, 2, 4, 6} : Finset ℕ) := by
  change (circleShade s).isSome = true ↔ _
  unfold circleShade
  split_ifs with h <;> simp [h]

/-- Its vertices. -/
theorem liesIn_dividedTetrahedron : LiesIn dividedTetrahedron {0, 2, 4, 6} :=
  fun _ hs => (mem_faces_dividedTetrahedron.1 hs).2.1

/-- The circle around a point of the wall of a surface: two points of the wall and the two
sides. -/
abbrev circleModel (o : ℤˣ) : StratifiedComplex Shade 2 :=
  joinSphere 2 wallShade o shadePair

/-- The circle around a point of a region of a surface. -/
abbrev discModel (o : ℤˣ) : StratifiedComplex Shade 2 :=
  joinSphere 2 (regionShade true) o (StratifiedComplex.empty Shade 4)

/-- The signs of the circle at a point of the wall. -/
theorem hasSigns_circleModel (o : ℤˣ) : HasSigns (circleModel o) fun u =>
    o * (-1) ^ ((range 2 \ evenPart u).sum id) *
      (if oddPart u = ∅ then 1 else -(if oddPart u = {0} then (-1 : ℤˣ) else 1)) *
      shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·)) :=
  HasSigns.joinSphere (c := 2) (x := wallShade) (gS := fun s => if s = {0} then -1 else 1)
    (fun _ => rfl) o

/-- Its vertices. -/
theorem liesIn_circleModel (o : ℤˣ) : LiesIn (circleModel o) {0, 2, 1, 3} := fun u hu => by
  refine (LiesIn.joinSphere (c := 2) (x := wallShade) (S := shadePair) (V := {0, 1})
    (fun s hs => ?_) o u hu).trans (by decide)
  have h : (shadePair.label s).isSome := hs
  simp only [shadePair, twoPointSphere] at h
  split_ifs at h with h0 h1
  · simp [h0]
  · simp [h1]
  · simp at h

/-- The signs of the circle at a point of a region. -/
theorem hasSigns_discModel (o : ℤˣ) : HasSigns (discModel o) fun u =>
    o * (-1) ^ ((range 3 \ evenPart u).sum id) * (if oddPart u = ∅ then 1 else -1) *
      shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·)) :=
  HasSigns.joinSphere (c := 2) (x := regionShade true) (gS := fun _ => 1) (fun _ => rfl) o

/-- Its vertices. -/
theorem liesIn_discModel (o : ℤˣ) : LiesIn (discModel o) {0, 2, 4} := fun u hu =>
  (LiesIn.joinSphere (c := 2) (x := regionShade true) (S := StratifiedComplex.empty Shade 4)
    (V := ∅) (fun s hs => by simp [mem_faces, StratifiedComplex.empty] at hs) o u hu).trans
    (by decide)

/-- The link of the vertex off the circle. -/
theorem exists_link_off_circle :
    ∃ o : ℤˣ, Equivalent (dividedTetrahedron.link 6) (discModel o) := by
  refine ⟨1, equivalent_of_table (hasSigns_dividedTetrahedron.link 6) (hasSigns_discModel _)
    (liesIn_dividedTetrahedron.link 6) (liesIn_discModel _) (f := id) ?_ ?_ ?_⟩
  all_goals decide +kernel

/-- The other vertices of the circle, in increasing order. -/
def circleOthers (a i : ℕ) : ℕ :=
  2 * if i < a then i else i + 1

/-- The renaming of the subdivided link onto the square. -/
def squareNames (a v : ℕ) : ℕ :=
  if v = circleOthers a 0 then 0 else if v = circleOthers a 1 then 2 else if v = 8 then 1
  else if v = 6 then 3 else v + 10

/-- The link of a vertex of the circle is the square of the wall and its two sides. -/
theorem exists_link_on_circle : ∀ a < 3, ∃ o : ℤˣ,
    Equivalent (dividedTetrahedron.link (2 * a)) (circleModel o) := by
  intro a ha
  refine ⟨(-1) ^ (a + 1), ?_⟩
  refine equivalence_equivalent.trans (equivalent_starEdge (p := circleOthers a 0)
    (q := circleOthers a 1) (w := 8) (by interval_cases a <;> decide +kernel))
    (equivalent_of_table
      ((hasSigns_dividedTetrahedron.link (2 * a)).starEdge (circleOthers a 0) (circleOthers a 1) 8)
      (hasSigns_circleModel _)
      ((liesIn_dividedTetrahedron.link (2 * a)).starEdge (circleOthers a 0) (circleOthers a 1) 8)
      (liesIn_circleModel _) (f := squareNames a) ?_ ?_ ?_)
  all_goals interval_cases a <;> decide +kernel

variable {D : DefectData.{u} 3} {x : D.Label 2} {a b : D.Label 3}

/-- The sphere divided by the wall `x`, as a decorated surface. -/
def dividedSphereObj (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) : DefectObj D where
  complex := dividedTetrahedron.mapLabel (shadeMap x a b)
  isModelled v hv := by
    rw [show (dividedTetrahedron.mapLabel (shadeMap x a b)).vertices =
      dividedTetrahedron.vertices by simp [vertices, faces_mapLabel]] at hv
    have hv4 := liesIn_dividedTetrahedron {v} hv (mem_singleton_self v)
    simp only [mem_insert, mem_singleton] at hv4
    by_cases h6 : v = 6
    · subst h6
      obtain ⟨o, h⟩ := exists_link_off_circle
      have hl : dividedTetrahedron.label {6} = some (regionShade true) := by decide +kernel
      refine ⟨⟨3, b⟩, o, by simp [StratifiedComplex.mapLabel, hl, shadeMap], by norm_num,
        Or.inl ⟨rfl, fun h' => absurd (show (3 : ℕ) = 1 from h') (by norm_num), ?_⟩⟩
      rw [link_mapLabel]
      exact (congrArg (Equivalent _) (joinSphere_mapLabel (shadeMap x a b) 2 (regionShade true) o
        (StratifiedComplex.empty Shade 4))).mp (h.mapLabel (shadeMap x a b))
    · obtain ⟨i, hi, rfl⟩ : ∃ i < 3, v = 2 * i := ⟨v / 2, by omega, by omega⟩
      obtain ⟨o, h⟩ := exists_link_on_circle i hi
      have hl : dividedTetrahedron.label {2 * i} = some wallShade := by
        interval_cases i <;> decide +kernel
      refine ⟨⟨2, x⟩, o, ?_, by norm_num, Or.inr ⟨2, x, 1, twoPointSphere a b, rfl, hx.symm,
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
          Equivalent _ (joinSphere 2 (⟨2, x⟩ : Σ i, D.Label i) o S)) e).mp h'

/-- The round sphere with a circle of the wall `x`, its first region on one triangle. -/
def dividedSphereSurface (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) :
    DefectSurface D where
  toExtendedSurface := (sphereDefectSurface a).toExtendedSurface
  shape := dividedSphereObj hx
  triangulation := (sphereDefectSurface a).triangulation
  vertex := (sphereDefectSurface a).vertex
  isRealisation := by
    obtain ⟨hclass, hv, hf, hr, hs⟩ := (sphereDefectSurface a).isRealisation
    have hfaces : ∀ t, t ∈ (dividedTetrahedron.mapLabel (shadeMap x a b)).faces ↔
        t ∈ (tetrahedronComplex a).faces := fun t => by
      rw [faces_mapLabel, mem_faces_dividedTetrahedron, mem_faces, label_tetrahedron,
        isSome_ite_none]
    refine ⟨hclass, hv, fun s => (hf s).trans (hfaces _).symm, fun t ht => hr t ((hfaces t).1 ht),
      fun c hc hcf => ?_⟩
    have h := hs c hc hcf
    have h01 : 2 * (c 0 : ℕ) < 2 * (c 1 : ℕ) := hc (by decide : (0 : Fin 3) < 1)
    have h12 : 2 * (c 1 : ℕ) < 2 * (c 2 : ℕ) := hc (by decide : (1 : Fin 3) < 2)
    obtain ⟨hne, hss, hcard, -⟩ := sphere_signs c h01 h12
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1
      (mem_faces.1 (mem_faces_dividedTetrahedron.2 ⟨hne, hss⟩))
    have htop : dividedTetrahedron.IsTop (univ.image fun j => 2 * (c j : ℕ)) :=
      ⟨y, hy, le_antisymm (dividedTetrahedron.card_le hy)
        ((Nat.succ_le_of_lt y.1.isLt).trans (Nat.le_of_eq (by rw [hcard])))⟩
    have e : ((dividedTetrahedron.mapLabel (shadeMap x a b)).orient
        (univ.image fun j => 2 * (c j : ℕ))) =
        (tetrahedronComplex a).orient (univ.image fun j => 2 * (c j : ℕ)) := by
      rw [(hasSigns_dividedTetrahedron.mapLabel _) _ ((isTop_mapLabel _).2 htop)]
      rw [show (tetrahedronComplex a).orient _ = _ from
        orient_joinSphere_empty a (c := 1) (by norm_num) ⟨hne, hss⟩ (by rw [hcard])]
      simp [circleSign, hcard]
    change HasSimplexSign _ _ c ((dividedTetrahedron.mapLabel (shadeMap x a b)).orient
      (univ.image fun j => 2 * (c j : ℕ)))
    rw [e]
    exact h

end DefectTQFT.RTDefect

end
