/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Bord.Spheres
import Canon.DefectTQFT.TrivialRT.SphericalPoint
import Canon.Lemmas.DefectTQFT.Bord.MapLabel
import Canon.Lemmas.DefectTQFT.TrivialRT.FlagMembers
import Canon.Lemmas.DefectTQFT.TrivialRT.Tables

/-!
# The dual of the boundary of a tetrahedron is a decorated sphere

The sphere around a point dual to a tetrahedron is modelled at each of its fourteen vertices on
a surface between two copies of one region and a line with one positive and two negative sheets;
its underlying surface is the boundary of a tetrahedron with its six edges and four faces starred.

Everything here is a helper for the examples of labels of points.

## Main results

* `DefectTQFT.isDefectSphere_tetrahedronSphere`: the statement for such labels in any theory.
-/

noncomputable section

open Finset

namespace DefectTQFT

universe u

open StratifiedComplex DatumSphere

/-- One kind of line, of surface and of region. -/
def TetrahedronLabel : Fin 4 → Type (u + 1)
  | 0 => PEmpty.{u + 2}
  | 1 => PUnit.{u + 2}
  | 2 => PUnit.{u + 2}
  | 3 => PUnit.{u + 2}

instance decEqTetrahedronLabel (i : Fin 4) : DecidableEq (TetrahedronLabel.{u} i) :=
  match i with
  | 0 => inferInstanceAs (DecidableEq PEmpty.{u + 2})
  | 1 => inferInstanceAs (DecidableEq PUnit.{u + 2})
  | 2 => inferInstanceAs (DecidableEq PUnit.{u + 2})
  | 3 => inferInstanceAs (DecidableEq PUnit.{u + 2})

local instance decEqBulkLabels (i : Fin 4) : DecidableEq (bulkLabels.{u + 1} 3 i) :=
  fun _ _ => isTrue (Subtype.ext (Subsingleton.elim _ _))

namespace TetrahedronModel

/-- The two sides of the surface. -/
abbrev sides : StratifiedComplex TetrahedronLabel.{u} 3 :=
  twoPointSphere (L := TetrahedronLabel.{u}) PUnit.unit PUnit.unit

/-- The sheets around the line. -/
abbrev sheets (i : Fin 3) : TetrahedronLabel.{u} 2 × ℤˣ := (PUnit.unit, if i = 0 then 1 else -1)

/-- The circle around the line. -/
abbrev circle : StratifiedComplex TetrahedronLabel.{u} 2 :=
  circleSphere (L := TetrahedronLabel.{u}) sheets.{u} fun _ => PUnit.unit

/-- The spheres around the surface and the line. -/
def adjacency : ∀ i : Fin 3,
    TetrahedronLabel.{u} i.castSucc → ℤˣ → Class TetrahedronLabel.{u} (i + 1)
  | 0, x, _ => x.elim
  | 1, _, ε => if ε = 1 then .mk circle.{u} else .mk (circle.{u}).reverse
  | 2, _, ε => if ε = 1 then .mk sides.{u} else .mk (sides.{u}).reverse

/-- The sphere. -/
abbrev sphere : StratifiedComplex TetrahedronLabel.{u} 1 :=
  tetrahedronSphere (L := TetrahedronLabel.{u}) PUnit.unit PUnit.unit PUnit.unit

theorem isTabulated_sphere : (sphere.{u}).IsTabulated (Ico 1 15) topValue := by
  have hsub : ∀ u, (tetrahedronLabel (L := TetrahedronLabel.{u}) PUnit.unit PUnit.unit PUnit.unit
      u).isSome → u ⊆ Ico 1 15 := fun u h => by
    by_cases hu : IsFaceChain u
    · exact fun m hm => mem_Ico.2 ⟨(hu.2 m hm).1, by have := (hu.2 m hm).2.1; omega⟩
    · simp [tetrahedronLabel, dif_neg hu] at h
  refine ⟨fun v hv => hsub {v} hv (mem_singleton_self v), fun u hu => (if_pos hu).trans ?_⟩
  obtain ⟨x, hx, -⟩ := id hu
  have h15 : u ⊆ range 16 := (hsub u (Option.isSome_of_eq_some hx)).trans fun m hm => by
    simp only [mem_Ico] at hm
    simp only [mem_range]
    omega
  exact topValue_eq h15

/-- The signs of a link. -/
def linkSign (v : ℕ) (u : Finset ℕ) : ℤˣ :=
  topValue (insert v u) * shuffleSign u {v}

theorem isTabulated_link (v : ℕ) :
    ((sphere.{u}).link v).IsTabulated (Ico 1 15) (linkSign v) := by
  refine ⟨fun w hw => ?_, fun u hu => (if_pos hu).trans ?_⟩
  · have h : (((sphere.{u}).link v).label {w}).isSome := hw
    simp only [link] at h
    split_ifs at h
    · simp at h
    · exact isTabulated_sphere.1 (mem_vertices_of_mem (mem_faces.2 h) (by simp))
  · obtain ⟨x, hx, hc⟩ := hu
    simp only [link] at hx
    split_ifs at hx with h
    rw [isTabulated_sphere.2 _ ⟨x, hx, by
      rw [card_insert_of_notMem fun hv => h (.inl hv)]; omega⟩, linkSign]

/-- The signs of a join, given those of its transverse part. -/
def joinSign (m : ℕ) (o : ℤˣ) (g : Finset ℕ → ℤˣ) (u : Finset ℕ) : ℤˣ :=
  o * (-1) ^ ((range m \ evenPart u).sum id) * (if oddPart u = ∅ then 1 else -(g (oddPart u))) *
    shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·))

/-- A join with a tabulated transverse part is tabulated. -/
theorem isTabulated_joinSphere {n : ℕ} {L : Fin (n + 1) → Type u} {c : ℕ} {x : Σ i, L i}
    (o : ℤˣ) {S : StratifiedComplex L (x.1 + 1)} {U : Finset ℕ} {g : Finset ℕ → ℤˣ}
    (hS : S.IsTabulated U g) :
    (joinSphere c x o S).IsTabulated
      ((range (x.1 + 1 - c + 1)).image (2 * ·) ∪ U.image (2 * · + 1))
      (joinSign (x.1 + 1 - c + 1) o g) := by
  refine ⟨fun v hv => ?_, fun u hu => (if_pos hu).trans ?_⟩
  · have h : (joinLabel c x S {v}).isSome := hv
    simp only [joinLabel] at h
    split_ifs at h with h₁ h₂
    · simp at h
    all_goals simp only [not_or, not_not] at h₁
    all_goals rcases Nat.mod_two_eq_zero_or_one v with hm | hm
    all_goals simp [oddPart, evenPart, filter_singleton, hm] at h h₁ h₂
    all_goals simp only [coe_union, coe_image, Set.mem_union, Set.mem_image, mem_coe]
    all_goals first
      | exact Or.inl ⟨v / 2, h₁.1.1 (mem_singleton_self _), by omega⟩
      | exact Or.inr ⟨v / 2, hS.1 h, by omega⟩
  · by_cases hodd : oddPart u = ∅
    · simp [joinSign, hodd]
    · obtain ⟨y, hy, hc⟩ := hu
      have hlab : joinLabel c x S u = some y := hy
      simp only [joinLabel] at hlab
      split_ifs at hlab with h₁
      have htop : S.IsTop (oddPart u) := by
        refine ⟨y, hlab, ?_⟩
        have hle := S.card_le hlab
        simp only [not_or, not_not] at h₁
        have he := card_lt_card h₁.2.1
        rw [card_range] at he
        have h2 : u.card ≤ (evenPart u).card + (oddPart u).card :=
          (card_le_card (subset_of_parts subset_rfl subset_rfl)).trans
            ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
        have := h₁.2.2
        omega
      rw [hS.2 _ htop, joinSign]

theorem isTabulated_empty {n : ℕ} {L : Fin (n + 1) → Type u} (c : ℕ) :
    (StratifiedComplex.empty L c).IsTabulated ∅ fun _ => 1 :=
  ⟨fun v hv => by simp [vertices, mem_faces, StratifiedComplex.empty] at hv, fun _ _ => rfl⟩

/-- The signs of the two sides. -/
def sideSign (u : Finset ℕ) : ℤˣ := if u = {0} then -1 else 1

theorem isTabulated_sides : (sides.{u}).IsTabulated {0, 1} sideSign := by
  refine ⟨fun v hv => ?_, fun u _ => rfl⟩
  have h : ((sides.{u}).label {v}).isSome := hv
  simp only [sides, twoPointSphere, Finset.singleton_inj] at h
  split_ifs at h
  all_goals first
    | simp at h; done
    | simp_all

/-- The signs of the circle. -/
def circleSign (u : Finset ℕ) : ℤˣ :=
  if u = {0, circleSize 3 - 1} then -1
  else if u.card = 1 then circleVertexSign (L := TetrahedronLabel.{u}) sheets.{u} (u.sup id) else 1

theorem isTabulated_circle : (circle.{u}).IsTabulated (range 9) circleSign.{u} := by
  refine ⟨fun v hv => ?_, fun u hu => if_pos hu⟩
  have h : (circleLabel (L := TetrahedronLabel.{u}) sheets.{u} (fun _ => PUnit.unit)
      {v}).isSome := hv
  simp only [circleLabel] at h
  split_ifs at h with h₁ h₂ h₃
  · have := congrArg Finset.card h₁
    rw [card_singleton, card_pair (by decide)] at this
    omega
  · simpa [circleSize] using h₂.2
  · simp at h₃
  · simp at h

/-- The sign of the join at an edge. -/
def edgeJoinSign (e : ℕ) : ℤˣ := if 3 ∣ e then -1 else 1

/-- The sign of the join at a vertex. -/
def cornerJoinSign (a : ℕ) : ℤˣ := if a = 1 ∨ a = 4 then -1 else 1

/-- The sign of the tetrahedron under the sphere. -/
def tetrahedronOrientation : ℤˣ := 1

/-- The edges to star at the link of a triangle, and the renaming of a circle onto it. -/
def faceData : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | 7 => (5, 4, 6, 2, 3, 1)
  | 11 => (9, 8, 10, 2, 3, 1)
  | 13 => (9, 8, 12, 4, 5, 1)
  | _ => (10, 8, 12, 4, 6, 2)

/-- The edges to star at the link of a triangle. -/
def faceStars (f : ℕ) : List (ℕ × ℕ × ℕ) :=
  let (ac, c, bc, b, ab, a) := faceData f
  [(ac, c, 16), (bc, b, 17), (ab, a, 18)]

/-- The renaming of the join with a circle onto the link of a triangle. -/
def faceRenaming (f v : ℕ) : ℕ :=
  let (ac, c, bc, b, ab, a) := faceData f
  [0, ac, 0, 16, 0, c, 0, bc, 0, 17, 0, b, 0, ab, 0, 18, 0, a].getD v v

/-- The edges to star at the boundary of a triangle. -/
def cornerStars : List (ℕ × ℕ × ℕ) := [(0, 2, 6), (2, 4, 8), (4, 0, 10)]

/-- The renaming of the starred triangle onto the link of a vertex. -/
def cornerRenaming (a v : ℕ) : ℕ :=
  let l := [1, 2, 4, 8].filter (· != a)
  let e := fun i => a + l.getD i 0
  [e 0, 0, e 1, 0, e 2, 0, e 0 + e 1 - a, 0, e 1 + e 2 - a, 0, e 2 + e 0 - a].getD v v

/-- The renaming of the join with two points onto the link of an edge. -/
def sideRenaming (e v : ℕ) : ℕ :=
  let ends := [1, 2, 4, 8].filter fun i => decide (faceVertices i ⊆ faceVertices e)
  let faces := [7, 11, 13, 14].filter fun f => decide (faceVertices e ⊆ faceVertices f)
  [faces.getD 0 0, ends.getD 0 0, faces.getD 1 0, ends.getD 1 0].getD v v

set_option maxHeartbeats 1000000 in
theorem isModelledAt_triangle {f : ℕ} (hf : f ∈ ({7, 11, 13, 14} : Finset ℕ)) :
    IsModelledAt adjacency.{u} sphere.{u} f := by
  have hlab : tetrahedronLabel (L := TetrahedronLabel.{u}) PUnit.unit PUnit.unit PUnit.unit {f} =
      some ⟨1, PUnit.unit⟩ := by fin_cases hf <;> decide +kernel
  have htop : (sphere.{u}).IsTop {f} := ⟨⟨1, PUnit.unit⟩, hlab, by simp⟩
  refine ⟨⟨1, PUnit.unit⟩, topValue {f}, hlab, by decide, Or.inr ⟨1, PUnit.unit, 1,
    circle.{u}, rfl,
    rfl, fun _ => by rw [mul_one, isTabulated_sphere.2 _ htop], fun _ => rfl,
    fun h => absurd h (by decide), ?_⟩⟩
  obtain ⟨Q, hQ, hlabQ, htabQ⟩ := exists_equivalent_starList (isTabulated_link.{u} f) (faceStars f)
    (by fin_cases hf <;> decide +kernel)
  refine equivalence_equivalent.trans hQ (equivalence_equivalent.symm
    ((isTabulated_joinSphere (c := 2) (x := (⟨1, PUnit.unit⟩ : Σ i, TetrahedronLabel.{u} i))
      (topValue {f})
      isTabulated_circle.{u}).equivalent htabQ (faceRenaming f) ?_ ?_ ?_ ?_))
  all_goals rw [hlabQ] at *
  all_goals fin_cases hf <;> decide +kernel

theorem isModelledAt_edge {e : ℕ} (he : e ∈ ({3, 5, 6, 9, 10, 12} : Finset ℕ)) :
    IsModelledAt adjacency.{u} sphere.{u} e := by
  have hlab : tetrahedronLabel (L := TetrahedronLabel.{u}) PUnit.unit PUnit.unit PUnit.unit {e} =
      some ⟨2, PUnit.unit⟩ := by fin_cases he <;> decide +kernel
  refine ⟨⟨2, PUnit.unit⟩, edgeJoinSign e, hlab, by decide, Or.inr ⟨2, PUnit.unit, 1,
    sides.{u}, rfl,
    rfl, fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide), ?_⟩⟩
  refine equivalence_equivalent.symm
    ((isTabulated_joinSphere (c := 2) (x := (⟨2, PUnit.unit⟩ : Σ i, TetrahedronLabel.{u} i))
      (edgeJoinSign e)
      isTabulated_sides).equivalent (isTabulated_link e) (sideRenaming e) ?_ ?_ ?_ ?_)
  all_goals fin_cases he <;> decide +kernel

theorem isModelledAt_corner {a : ℕ} (ha : a ∈ ({1, 2, 4, 8} : Finset ℕ)) :
    IsModelledAt adjacency.{u} sphere.{u} a := by
  have hlab : tetrahedronLabel (L := TetrahedronLabel.{u}) PUnit.unit PUnit.unit PUnit.unit {a} =
      some ⟨3, PUnit.unit⟩ := by fin_cases ha <;> decide +kernel
  refine ⟨⟨3, PUnit.unit⟩, cornerJoinSign a, hlab, by decide,
    Or.inl ⟨rfl, fun h => absurd h (by decide), ?_⟩⟩
  obtain ⟨Q, hQ, hlabQ, htabQ⟩ := exists_equivalent_starList
    (isTabulated_joinSphere (c := 2) (x := (⟨3, PUnit.unit⟩ : Σ i, TetrahedronLabel.{u} i))
      (cornerJoinSign a) (isTabulated_empty 4)) cornerStars (by fin_cases ha <;> decide +kernel)
  refine equivalence_equivalent.symm (equivalence_equivalent.trans hQ
    (htabQ.equivalent (isTabulated_link.{u} a) (cornerRenaming a) ?_ ?_ ?_ ?_))
  all_goals rw [hlabQ] at *
  all_goals fin_cases ha <;> decide +kernel

/-- The edges to star at the boundary of a tetrahedron, the last first. -/
def tetrahedronStars : List (ℕ × ℕ × ℕ) :=
  [(2, 6, 26), (2, 4, 22), (0, 6, 25), (0, 4, 21), (28, 2, 30), (28, 0, 29), (19, 6, 27),
    (19, 4, 23), (4, 6, 28), (0, 2, 19)]

/-- The renaming of the starred tetrahedron onto the sphere. -/
def tetrahedronRenaming (v : ℕ) : ℕ :=
  if v = 0 then 1 else if v = 2 then 2 else if v = 4 then 4 else if v = 6 then 8 else v - 16

set_option maxHeartbeats 1000000 in
theorem underlying_sphere : Equivalent (sphere.{u}).underlying
    (joinSphere 1 ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ tetrahedronOrientation
      (StratifiedComplex.empty (bulkLabels.{u + 1} 3) 4)) := by
  have htab : (sphere.{u}).underlying.IsTabulated (Ico 1 15) topValue := by
    refine ⟨fun v hv => isTabulated_sphere.1 ?_, fun u hu => (if_pos hu).trans ?_⟩
    · have h : ((sphere.{u}).underlying.label {v}).isSome := hv
      simpa [underlying, vertices, mem_faces] using h
    · obtain ⟨x, hx, hc⟩ := hu
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
      refine isTabulated_sphere.2 u ⟨y, hy, ?_⟩
      have := (sphere.{u}).card_le hy
      have := y.1.is_le
      simp only [Fin.val_last] at hc
      omega
  obtain ⟨Q, hQ, hlabQ, htabQ⟩ := exists_equivalent_starList
    (isTabulated_joinSphere (c := 1) (x := (⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ : Σ i, bulkLabels.{u + 1} 3 i))
      tetrahedronOrientation (isTabulated_empty 4)) tetrahedronStars (by decide +kernel)
  refine equivalence_equivalent.symm (equivalence_equivalent.trans hQ
    (htabQ.equivalent htab tetrahedronRenaming ?_ ?_ ?_ ?_))
  all_goals rw [hlabQ] at *
  all_goals decide +kernel

theorem isDefectSphere_sphere : IsDefectSphere adjacency.{u} (i := 0) sphere := by
  refine ⟨fun v hv => ?_, _, underlying_sphere⟩
  have h := mem_Ico.1 (isTabulated_sphere.1 hv)
  obtain ⟨h1, h2⟩ := h
  interval_cases v
  all_goals first
    | exact isModelledAt_triangle (by decide)
    | exact isModelledAt_edge (by decide)
    | exact isModelledAt_corner (by decide)

/-- The labels `r`, `σ`, `l` for the plain ones. -/
def realise {L : Fin 4 → Type (u + 1)} (r : L 3) (σ : L 2) (l : L 1) :
    ∀ i, TetrahedronLabel.{u} i → L i
  | 0, x => x.elim
  | 1, _ => l
  | 2, _ => σ
  | 3, _ => r

variable {L : Fin 4 → Type (u + 1)} (r : L 3) (σ : L 2) (l : L 1)

theorem mapLabel_sides : (sides.{u}).mapLabel (realise r σ l) = twoPointSphere r r := by
  refine StratifiedComplex.ext (funext fun s => ?_) rfl
  simp only [StratifiedComplex.mapLabel, sides, twoPointSphere]
  split_ifs <;> rfl

theorem mapLabel_circle : (circle.{u}).mapLabel (realise r σ l) =
    circleSphere (L := L) (fun i : Fin 3 => (σ, if i = 0 then 1 else -1)) fun _ => r := by
  have hl : ∀ s, ((circle.{u}).mapLabel (realise r σ l)).label s =
      (circleSphere (L := L) (fun i : Fin 3 => (σ, if i = 0 then 1 else -1)) fun _ => r).label s :=
    fun s => by
      simp only [StratifiedComplex.mapLabel, circle, circleSphere, circleLabel, circleVertexLabel]
      split_ifs <;> rfl
  refine ext_of_isTop hl fun s hs => ?_
  obtain ⟨x, hx, hc⟩ := hs
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
  refine (if_pos ⟨y, hy, hc⟩).trans ((if_pos ⟨_, (hl s).symm.trans hx, hc⟩).trans ?_).symm
  simp only [circleVertexSign]

/-- The sheets around the line along the other loop. -/
abbrev turnedSheets (i : Fin 3) : TetrahedronLabel.{u} 2 × ℤˣ :=
  (PUnit.unit, if i = 0 then -1 else 1)

/-- The circle around the line along the other loop. -/
abbrev turnedCircle : StratifiedComplex TetrahedronLabel.{u} 2 :=
  circleSphere (L := TetrahedronLabel.{u}) turnedSheets.{u} fun _ => PUnit.unit

/-- The signs of the reversed circle. -/
def turnedSign (u : Finset ℕ) : ℤˣ :=
  -(if u = {0, circleSize 3 - 1} then -1
    else if u.card = 1 then circleVertexSign (L := TetrahedronLabel.{u}) turnedSheets.{u} (u.sup id)
    else 1)

theorem isTabulated_turnedCircle :
    (turnedCircle.{u}).reverse.IsTabulated (range 9) turnedSign.{u} := by
  refine ⟨fun v hv => isTabulated_circle.{u}.1 ?_, fun u hu => ?_⟩
  · have h : (circleLabel (L := TetrahedronLabel.{u}) turnedSheets.{u} (fun _ => PUnit.unit)
        {v}).isSome := hv
    exact h
  · rw [orient_reverse (isTop_reverse.1 hu)]
    exact congrArg Neg.neg (if_pos (isTop_reverse.1 hu))

/-- The reversed circle of the other loop is the circle. -/
theorem equivalent_turnedCircle : Equivalent (turnedCircle.{u}).reverse circle.{u} := by
  refine isTabulated_turnedCircle.{u}.equivalent isTabulated_circle.{u} (fun v => (9 - v) % 9)
    ?_ ?_ ?_ ?_
  all_goals decide +kernel

theorem mapLabel_turnedCircle : (turnedCircle.{u}).mapLabel (realise r σ l) =
    circleSphere (L := L) (fun i : Fin 3 => (σ, if i = 0 then -1 else 1)) fun _ => r := by
  have hl : ∀ s, ((turnedCircle.{u}).mapLabel (realise r σ l)).label s =
      (circleSphere (L := L) (fun i : Fin 3 => (σ, if i = 0 then -1 else 1)) fun _ => r).label s :=
    fun s => by
      simp only [StratifiedComplex.mapLabel, turnedCircle, circleSphere, circleLabel,
        circleVertexLabel]
      split_ifs <;> rfl
  refine ext_of_isTop hl fun s hs => ?_
  obtain ⟨x, hx, hc⟩ := hs
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
  refine (if_pos ⟨y, hy, hc⟩).trans ((if_pos ⟨_, (hl s).symm.trans hx, hc⟩).trans ?_).symm
  simp only [circleVertexSign]

include l in
/-- The reversed circle of one negative and two positive sheets is that of one positive and two
negative ones. -/
theorem class_turnedCircle : Class.mk (circleSphere (L := L)
      (fun i : Fin 3 => (σ, if i = 0 then -1 else 1)) fun _ => r).reverse =
    .mk (circleSphere (L := L) (fun i : Fin 3 => (σ, if i = 0 then 1 else -1)) fun _ => r) := by
  rw [← mapLabel_turnedCircle r σ l, ← mapLabel_reverse, ← mapLabel_circle r σ l]
  exact class_mk_eq_mk_iff.2 (equivalent_turnedCircle.{u}.mapLabel _)

theorem mapLabel_sphere : (sphere.{u}).mapLabel (realise r σ l) = tetrahedronSphere r σ l := by
  have hl : ∀ s, ((sphere.{u}).mapLabel (realise r σ l)).label s =
      (tetrahedronSphere r σ l).label s :=
    fun s => by
      simp only [StratifiedComplex.mapLabel, sphere, tetrahedronSphere, tetrahedronLabel]
      split_ifs <;> rfl
  refine ext_of_isTop hl fun s hs => ?_
  obtain ⟨x, hx, hc⟩ := hs
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact (if_pos ⟨y, hy, hc⟩).trans (if_pos ⟨_, (hl s).symm.trans hx, hc⟩).symm

end TetrahedronModel

open TetrahedronModel in
/-- The dual of the boundary of a tetrahedron is a decorated sphere wherever the sphere of the
surface is two points in the one region and that of the line the circle of one positive and two
negative sheets. -/
theorem isDefectSphere_tetrahedronSphere {L : Fin 4 → Type (u + 1)}
    (adj : ∀ i : Fin 3, L i.castSucc → ℤˣ → Class L (i + 1)) (r : L 3) (σ : L 2) (l : L 1)
    (hσ : adj 2 σ 1 = .mk (twoPointSphere r r))
    (hσ' : adj 2 σ (-1) = .mk (twoPointSphere r r).reverse)
    (hl : adj 1 l 1 =
      .mk (circleSphere (L := L) (fun i : Fin 3 => (σ, if i = 0 then 1 else -1)) fun _ => r))
    (hl' : adj 1 l (-1) =
      .mk (circleSphere (L := L) (fun i : Fin 3 => (σ, if i = 0 then 1 else -1))
        fun _ => r).reverse) :
    IsDefectSphere adj (i := 0) (tetrahedronSphere r σ l) := by
  rw [← mapLabel_sphere]
  refine isDefectSphere_sphere.mapLabel (realise r σ l) fun i y ε S h => ?_
  match i, y, S, h with
  | 0, y, _, _ => exact y.elim
  | 1, y, S, h =>
    refine (class_mk_eq_mk_iff.2 ((class_mk_eq_mk_iff.1 ((h.trans ?_ :
      Class.mk S = Class.mk (if ε = 1 then circle.{u}
        else (circle.{u}).reverse)))).mapLabel _)).trans ?_
    · exact (apply_ite Class.mk _ _ _).symm
    · rcases Int.units_eq_one_or ε with rfl | rfl
      · rw [if_pos rfl, mapLabel_circle]; exact hl.symm
      · rw [if_neg (by decide), mapLabel_reverse, mapLabel_circle]; exact hl'.symm
  | 2, y, S, h =>
    refine (class_mk_eq_mk_iff.2 ((class_mk_eq_mk_iff.1 ((h.trans ?_ :
      Class.mk S = Class.mk (if ε = 1 then sides.{u}
        else (sides.{u}).reverse)))).mapLabel _)).trans ?_
    · exact (apply_ite Class.mk _ _ _).symm
    · rcases Int.units_eq_one_or ε with rfl | rfl
      · rw [if_pos rfl, mapLabel_sides]; exact hσ.symm
      · rw [if_neg (by decide), mapLabel_reverse, mapLabel_sides]; exact hσ'.symm

end DefectTQFT

end
