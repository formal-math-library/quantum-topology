import Canon.Lemmas.DefectTQFT.Bord.Examples.LowDimensions
import Canon.Lemmas.DefectTQFT.Orbifold.LowerSphereModels
import Canon.Lemmas.DefectTQFT.TrivialRT.DA.LowerSphere

/-!
# Plane data of one kind of line with trivalent points

Defect data of dimension two with one region, one line and two kinds of trivalent points: around
a line are two sides, around a point the dual of the boundary of a triangle, a circle that meets
three lines and has the orientations that a decorated dual gives them.  For the tuple that takes
the first kind at positive points and either kind at negative ones these are the transverse
spheres of duals.

## Main definitions

* `DefectTQFT.PlaneModel.hexagon`: the circle around a point.
* `DefectTQFT.PlaneModel.triangleData`: the defect data.
* `DefectTQFT.PlaneModel.planeTuple q`: the tuple with the point `q` at negative points.

## Main results

* `DefectTQFT.PlaneModel.planeTuple_hasLowerSpheres`: the data put the transverse spheres there.
-/

noncomputable section

open Finset

namespace DefectTQFT

universe u

open StratifiedComplex

/-- The link of a vertex in a tabulated complex is tabulated. -/
theorem StratifiedComplex.IsTabulated.link {n c : ℕ} {L : Fin (n + 1) → Type u}
    {P : StratifiedComplex L c} {U : Finset ℕ} {g : Finset ℕ → ℤˣ} (h : P.IsTabulated U g)
    (v : ℕ) :
    (P.link v).IsTabulated U fun u => g (insert v u) * shuffleSign u {v} := by
  refine ⟨fun w hw => ?_, fun u hu => (if_pos hu).trans ?_⟩
  · have h' : ((P.link v).label {w}).isSome := hw
    simp only [StratifiedComplex.link] at h'
    split_ifs at h'
    · simp at h'
    · exact h.1 (mem_vertices_of_mem (mem_faces.2 h') (by simp))
  · obtain ⟨x, hx, hc⟩ := hu
    simp only [StratifiedComplex.link] at hx
    split_ifs at hx with h'
    rw [h.2 _ ⟨x, hx, by
      rw [card_insert_of_notMem fun hv => h' (.inl hv)]; omega⟩]

namespace PlaneModel

open TetrahedronModel DatumSphere

/-- Two kinds of points, one of lines and one of regions. -/
def planeLabels : Fin 3 → Type
  | 0 => Bool
  | 1 => Unit
  | 2 => Unit

instance decEqPlaneLabels (i : Fin 3) : DecidableEq (planeLabels i) :=
  match i with
  | 0 => inferInstanceAs (DecidableEq Bool)
  | 1 => inferInstanceAs (DecidableEq Unit)
  | 2 => inferInstanceAs (DecidableEq Unit)

local instance decEqPlainLabels (i : Fin 3) : DecidableEq (bulkLabels.{0} 2 i) :=
  fun _ _ => isTrue (Subtype.ext (Subsingleton.elim _ _))

/-- The simplices of the circle around a point that lie in the region. -/
def regionFaces : Finset (Finset ℕ) :=
  {{1}, {2}, {4}, {1, 3}, {1, 5}, {2, 3}, {2, 6}, {4, 5}, {4, 6}}

/-- The labels of the circle around a point: its lines are at the edges of the triangle. -/
def hexagonLabel (u : Finset ℕ) : Option (Σ i, planeLabels i) :=
  if u ∈ regionFaces then some ⟨2, ()⟩
  else if u ∈ ({{3}, {5}, {6}} : Finset (Finset ℕ)) then some ⟨1, ()⟩ else none

/-- The signs of the circle around a point. -/
def hexagonSign (u : Finset ℕ) : ℤˣ :=
  if u ∈ ({{5}, {1, 3}, {2, 6}, {4, 5}} : Finset (Finset ℕ)) then -1 else 1

theorem mem_of_isSome_hexagonLabel {u : Finset ℕ} (h : (hexagonLabel u).isSome) :
    u ∈ regionFaces ∪ {{3}, {5}, {6}} := by
  simp only [hexagonLabel] at h
  split_ifs at h with h₁ h₂
  · exact mem_union_left _ h₁
  · exact mem_union_right _ h₂
  · simp at h

theorem hexagonLabel_table : ∀ u ∈ regionFaces ∪ {{3}, {5}, {6}},
    ((hexagonLabel u).any fun x => u.card + 1 ≤ x.1.val + 1) ∧
      ∀ t ∈ u.powerset, t.Nonempty → (hexagonLabel t).isSome := by
  decide +kernel

/-- The circle around a point: the dual of the boundary of a triangle. -/
def hexagon : StratifiedComplex planeLabels 1 where
  label := hexagonLabel
  label_empty := by decide +kernel
  finite_faces := (regionFaces ∪ {{3}, {5}, {6}}).finite_toSet.subset fun _ hu =>
    mem_of_isSome_hexagonLabel hu
  isSome_of_subset u t hu htu ht :=
    (hexagonLabel_table u (mem_of_isSome_hexagonLabel hu)).2 t (mem_powerset.2 htu) ht
  card_le u x hx := by
    have h := (hexagonLabel_table u (mem_of_isSome_hexagonLabel (Option.isSome_of_eq_some hx))).1
    rw [hx] at h
    simpa using h
  orient := topOrient hexagonLabel 1 hexagonSign
  orient_eq_one := topOrient_eq_one _ _ _

theorem isTabulated_hexagon : hexagon.IsTabulated (Ico 1 7) hexagonSign := by
  refine ⟨fun v hv => ?_, fun u hu => if_pos hu⟩
  have key : ∀ u ∈ regionFaces ∪ {{3}, {5}, {6}}, u ⊆ Ico 1 7 := by decide +kernel
  exact key _ (mem_of_isSome_hexagonLabel (show (hexagonLabel {v}).isSome from hv))
    (mem_singleton_self v)

/-- The two sides of a line. -/
abbrev sides : StratifiedComplex planeLabels 2 := Witness.sidePair (m := 1) () ()

/-- The signs of the two sides. -/
def sidesSign (u : Finset ℕ) : ℤˣ := if u = {1} then 1 else -1

theorem isTabulated_sides : sides.IsTabulated {0, 1} sidesSign := by
  refine ⟨fun v hv => by simpa using Witness.mem_vertices_sidePair.1 hv, fun u hu => ?_⟩
  obtain ⟨x, hx, -⟩ := id hu
  have h : u.card = 1 ∧ u ⊆ {0, 1} := by
    by_contra h
    rw [show sides.label u = none from if_neg h] at hx
    simp at hx
  obtain ⟨v, rfl⟩ := card_eq_one.1 h.1
  rcases (show v = 0 ∨ v = 1 by simpa using h.2) with rfl | rfl
  · exact (Witness.orient_sidePair (m := 1) (L := planeLabels) () ()).1
  · exact (Witness.orient_sidePair (m := 1) (L := planeLabels) () ()).2

/-- The spheres around lines and points. -/
def adjacency : ∀ i : Fin 2, planeLabels i.castSucc → ℤˣ → Class planeLabels (i + 1)
  | 0, _, ε => if ε = 1 then .mk hexagon else .mk hexagon.reverse
  | 1, _, ε => if ε = 1 then .mk sides else .mk sides.reverse

/-- The renaming of the join onto the link of a vertex in the region. -/
def regionRenaming (v w : ℕ) : ℕ :=
  let ws : List ℕ := [3, 5, 6].filter fun f => decide (faceVertices v ⊆ faceVertices f)
  let a := ws.getD 0 0
  let b := ws.getD 1 0
  if v = 2 then [a, 0, b].getD w w else [b, 0, a].getD w w

/-- The renaming of the join onto the link of a vertex on a line. -/
def lineRenaming (v w : ℕ) : ℕ :=
  let ends := [1, 2, 4].filter fun i => decide (faceVertices i ⊆ faceVertices v)
  [0, ends.getD 1 0, 0, ends.getD 0 0].getD w w

theorem isModelledAt_region {v : ℕ} (hv : v ∈ ({1, 2, 4} : Finset ℕ)) :
    IsModelledAt adjacency hexagon v := by
  have hlab : hexagonLabel {v} = some ⟨2, ()⟩ := by fin_cases hv <;> decide +kernel
  refine ⟨⟨2, ()⟩, 1, hlab, by decide, Or.inl ⟨rfl, fun h => absurd h (by decide), ?_⟩⟩
  refine equivalence_equivalent.symm
    ((isTabulated_joinSphere (c := 2) (x := (⟨2, ()⟩ : Σ i, planeLabels i)) 1
      (isTabulated_empty 3)).equivalent (isTabulated_hexagon.link v) (regionRenaming v)
      ?_ ?_ ?_ ?_)
  all_goals fin_cases hv <;> decide +kernel

theorem isModelledAt_line {v : ℕ} (hv : v ∈ ({3, 5, 6} : Finset ℕ)) :
    IsModelledAt adjacency hexagon v := by
  have hlab : hexagonLabel {v} = some ⟨1, ()⟩ := by fin_cases hv <;> decide +kernel
  have htop : hexagon.IsTop {v} := ⟨⟨1, ()⟩, hlab, by simp⟩
  refine ⟨⟨1, ()⟩, hexagonSign {v}, hlab, by decide, Or.inr ⟨1, (), 1, sides, rfl, rfl,
    fun _ => by rw [mul_one, isTabulated_hexagon.2 _ htop], fun _ => rfl,
    fun h => absurd h (by decide), ?_⟩⟩
  refine equivalence_equivalent.symm
    ((isTabulated_joinSphere (c := 2) (x := (⟨1, ()⟩ : Σ i, planeLabels i)) (hexagonSign {v})
      isTabulated_sides).equivalent (isTabulated_hexagon.link v) (lineRenaming v) ?_ ?_ ?_ ?_)
  all_goals fin_cases hv <;> decide +kernel

/-- The renaming of the starred triangle onto the circle around a point. -/
def triangleRenaming (w : ℕ) : ℕ :=
  [1, 0, 2, 0, 4, 0, 3, 0, 6, 0, 5].getD w w

theorem underlying_hexagon : Equivalent hexagon.underlying
    (joinSphere 1 ⟨Fin.last 2, ⟨⟨⟩, rfl⟩⟩ (-1) (StratifiedComplex.empty (bulkLabels.{0} 2) 3)) := by
  have htab : hexagon.underlying.IsTabulated (Ico 1 7) hexagonSign := by
    refine ⟨fun v hv => isTabulated_hexagon.1 ?_, fun u hu => (if_pos hu).trans ?_⟩
    · have h : (hexagon.underlying.label {v}).isSome := hv
      simpa [underlying, vertices, mem_faces] using h
    · obtain ⟨x, hx, hc⟩ := hu
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
      refine isTabulated_hexagon.2 u ⟨y, hy, ?_⟩
      have := hexagon.card_le hy
      have := y.1.is_le
      simp only [Fin.val_last] at hc
      omega
  obtain ⟨Q, hQ, hlabQ, htabQ⟩ := exists_equivalent_starList
    (isTabulated_joinSphere (c := 1) (x := (⟨Fin.last 2, ⟨⟨⟩, rfl⟩⟩ : Σ i, bulkLabels.{0} 2 i))
      (-1) (isTabulated_empty 3)) cornerStars (by decide +kernel)
  refine equivalence_equivalent.symm (equivalence_equivalent.trans hQ
    (htabQ.equivalent htab triangleRenaming ?_ ?_ ?_ ?_))
  all_goals rw [hlabQ] at *
  all_goals decide +kernel

theorem isDefectSphere_hexagon : IsDefectSphere adjacency (i := 0) hexagon := by
  refine ⟨fun v hv => ?_, _, underlying_hexagon⟩
  obtain ⟨h1, h2⟩ := mem_Ico.1 (isTabulated_hexagon.1 hv)
  interval_cases v
  all_goals first
    | exact isModelledAt_region (by decide)
    | exact isModelledAt_line (by decide)

/-- The data with one region, one line with it on both sides and trivalent points. -/
def triangleData : DefectData.{0} 2 where
  Label := planeLabels
  adjacency := adjacency
  adjacency_neg i x := by
    match i with
    | 0 => exact rfl
    | 1 => exact rfl
  exists_isDefectSphere i x ε := by
    match i with
    | 0 =>
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, rfl, isDefectSphere_hexagon⟩
      · exact ⟨_, rfl, isDefectSphere_hexagon.reverse⟩
    | 1 =>
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨_, rfl, Witness.isDefectSphere_sidePair (m := 1) _ _ _⟩
      · exact ⟨_, rfl, (Witness.isDefectSphere_sidePair (m := 1) _ _ _).reverse⟩

/-- The tuple with the first kind of point at positive points and `q` at negative ones. -/
def planeTuple (q : Bool) : OrbifoldLabels triangleData :=
  OrbifoldLabels.mk (fun j => match j with | 0 => () | 1 => ()) true q

variable (q : Bool)

theorem dualCell_table : ∀ u ∈ (Ico 1 7).powerset, ∀ h : u.Nonempty, IsFaceChain u →
    hexagonLabel u = some (if (faceVertices (u.min' h)).card = 1 then ⟨2, ()⟩ else ⟨1, ()⟩) ∧
      ((hexagonLabel u).any (fun x => u.card + 1 == x.1 + 1) →
        hexagonSign u = -((-1) ^ ((3 + (faceVertices (u.min' h)).card) * 3) *
          (-1) ^ inversions (flagMembers ∅ ((members u).map faceVertices ++ [range 3])))) ∧
      (faceVertices (u.min' h)).card ∈ ({1, 2} : Finset ℕ) := by
  decide +kernel

theorem isFaceChain_table : ∀ u ∈ regionFaces ∪ {{3}, {5}, {6}},
    IsFaceChain u ∧ ∀ m ∈ u, m + 1 < 2 ^ 3 := by
  decide +kernel

theorem stratum_eq {p : ℕ} (hp : p = 1 ∨ p = 2) :
    (planeTuple q).stratum p 1 = if p = 1 then ⟨2, ()⟩ else ⟨1, ()⟩ := by
  rcases hp with rfl | rfl <;> rfl

/-- Around a point is the sphere transverse to the dual of a triangle. -/
theorem lowerSphere_hexagon : (planeTuple q).lowerSphere 3 0 = hexagon := by
  have hiff : ∀ u, IsNatChain (properFaces 3) u ↔ u ∈ regionFaces ∪ {{3}, {5}, {6}} := fun u => by
    rw [isNatChain_properFaces_iff (by norm_num)]
    refine ⟨fun h => ?_, isFaceChain_table u⟩
    have hu : u ∈ (Ico 1 7).powerset := mem_powerset.2 fun m hm =>
      mem_Ico.2 ⟨(h.1.2 m hm).1, by have := h.2 m hm; omega⟩
    exact mem_of_isSome_hexagonLabel (by rw [(dualCell_table u hu h.1.1 h.1).1]; rfl)
  have hl : ∀ u, (planeTuple q).lowerLabel 3 0 u = hexagonLabel u := fun u => by
    simp only [OrbifoldLabels.lowerLabel]
    by_cases hu : IsNatChain (properFaces 3) u
    · obtain ⟨hc, hb⟩ := (isNatChain_properFaces_iff (by norm_num)).1 hu
      obtain ⟨hlab, -, hcard⟩ := dualCell_table u (mem_powerset.2 fun m hm =>
        mem_Ico.2 ⟨(hc.2 m hm).1, by have := hb m hm; omega⟩) hc.1 hc
      rw [if_pos ⟨hu, by norm_num⟩, dualCell_natChainOf hu hc, hlab,
        stratum_eq q (by simpa using hcard)]
      split_ifs <;> rfl
    · rw [if_neg fun h => hu h.1]
      by_contra h
      exact hu ((hiff u).2 (mem_of_isSome_hexagonLabel (Option.isSome_iff_ne_none.2 (Ne.symm h))))
  refine ext_of_isTop hl fun u hu => ?_
  obtain ⟨x, hx, hc⟩ := id hu
  have hx' : hexagonLabel u = some x := (hl u).symm.trans hx
  have hn := (hiff u).2 (mem_of_isSome_hexagonLabel (Option.isSome_of_eq_some hx'))
  obtain ⟨hf, hb⟩ := (isNatChain_properFaces_iff (by norm_num)).1 hn
  obtain ⟨-, hsign, -⟩ := dualCell_table u (mem_powerset.2 fun m hm =>
    mem_Ico.2 ⟨(hf.2 m hm).1, by have := hb m hm; omega⟩) hf.1 hf
  have h16 : u ⊆ range 16 := fun m hm => mem_range.2 (by have := (hf.2 m hm).2.1; omega)
  have hsub : ∀ s ∈ (members u).map faceVertices ++ [range 3], s ⊆ range 16 := by
    intro s hs j hj
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hs
      exact mem_range.2 ((mem_range.1 (mem_filter.1 hj).1).trans (by norm_num))
    · rw [List.mem_singleton.1 hs, mem_range] at hj
      exact mem_range.2 (by omega)
  refine ((if_pos hu).trans ?_).trans (isTabulated_hexagon.2 u ⟨x, hx', hc⟩).symm
  rw [hsign (by rw [hx']; exact beq_iff_eq.2 hc), sort_eq_members h16, dualCell_natChainOf hn hf,
    ← flagList_eq_flagMembers _ _ hsub,
    List.map_congr_left fun m hm => equivBitIndices_eq_faceVertices (by
      have := List.mem_range.1 (List.mem_filter.1 hm).1
      omega)]

/-- Around a line are the sides transverse to the dual of an edge. -/
theorem equivalent_lowerSphere_sides : Equivalent ((planeTuple q).lowerSphere 2 1) sides := by
  have key : ∀ u ∈ (Ico 1 3).powerset, ∀ h : u.Nonempty, IsFaceChain u →
      (u = {1} ∨ u = {2}) ∧ (faceVertices (u.min' h)).card = 1 ∧
      -((-1 : ℤˣ) ^ ((2 + 1) * 3) *
        (-1) ^ inversions (flagMembers ∅ ((members u).map faceVertices ++ [range 2]))) =
          if u = {1} then 1 else -1 := by
    decide +kernel
  have htable : ∀ m ∈ ({1, 2} : Finset ℕ), IsFaceChain {m} := by decide +kernel
  have hchain : ∀ m, m = 1 ∨ m = 2 → IsNatChain (properFaces 2) {m} := fun m hm => by
    refine (isNatChain_properFaces_iff (by norm_num)).2 ⟨htable m (by simpa using hm), ?_⟩
    rcases hm with rfl | rfl <;> simp
  have hval : ∀ u, IsNatChain (properFaces 2) u → (u = {1} ∨ u = {2}) ∧
      (planeTuple q).lowerLabel 2 1 u = some ⟨2, ()⟩ ∧
      ((planeTuple q).lowerSphere 2 1).orient u = if u = {1} then 1 else -1 := fun u hu => by
    obtain ⟨hf, hb⟩ := (isNatChain_properFaces_iff (by norm_num)).1 hu
    obtain ⟨hu2, hcard, hsign⟩ := key u (mem_powerset.2 fun m hm =>
      mem_Ico.2 ⟨(hf.2 m hm).1, by have := hb m hm; omega⟩) hf.1 hf
    have hl : (planeTuple q).lowerLabel 2 1 u = some ⟨2, ()⟩ := by
      rw [OrbifoldLabels.lowerLabel, if_pos ⟨hu, by norm_num⟩, dualCell_natChainOf hu hf, hcard]
      rfl
    have hcu : u.card + (1 + 1) = 2 + 1 := by rcases hu2 with rfl | rfl <;> rfl
    refine ⟨hu2, hl, (if_pos ⟨_, hl, hcu⟩).trans ?_⟩
    have h16 : u ⊆ range 16 := fun m hm => mem_range.2 (by have := (hf.2 m hm).2.1; omega)
    have hsub : ∀ s ∈ (members u).map faceVertices ++ [range 2], s ⊆ range 16 := by
      intro s hs j hj
      rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hs
        exact mem_range.2 ((mem_range.1 (mem_filter.1 hj).1).trans (by norm_num))
      · rw [List.mem_singleton.1 hs, mem_range] at hj
        exact mem_range.2 (by omega)
    rw [dualCell_natChainOf hu hf, hcard, sort_eq_members h16, ← hsign,
      ← flagList_eq_flagMembers _ _ hsub,
      List.map_congr_left fun m hm => equivBitIndices_eq_faceVertices (by
        have := List.mem_range.1 (List.mem_filter.1 hm).1
        omega)]
  refine Witness.equivalent_sidePair (m := 1) (p := 2) (q := 1) (fun v hv => ?_)
    (hval _ (hchain 2 (Or.inr rfl))).2.1 (hval _ (hchain 1 (Or.inl rfl))).2.1
    ((hval _ (hchain 2 (Or.inr rfl))).2.2.trans (if_neg (by decide)))
    ((hval _ (hchain 1 (Or.inl rfl))).2.2.trans (if_pos rfl))
  have h : ((planeTuple q).lowerLabel 2 1 {v}).isSome := hv
  rw [OrbifoldLabels.lowerLabel] at h
  split_ifs at h with h'
  · rcases (hval _ h'.1).1 with e | e
    · exact Or.inr (singleton_injective e)
    · exact Or.inl (singleton_injective e)
  · simp at h

/-- The data put around the labels of the tuple the spheres transverse to them in duals. -/
theorem planeTuple_hasLowerSpheres : (planeTuple q).HasLowerSpheres where
  adjacency_label j h := by
    obtain rfl : j = 0 := by ext; omega
    exact (class_mk_eq_mk_iff.2 (equivalent_lowerSphere_sides q)).symm
  adjacency_pos _ := by rw [lowerSphere_hexagon]; rfl
  adjacency_neg _ := by rw [lowerSphere_hexagon]; rfl

end PlaneModel

end DefectTQFT

end
