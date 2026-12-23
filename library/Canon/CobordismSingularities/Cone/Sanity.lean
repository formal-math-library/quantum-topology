import Canon.CobordismSingularities.Cone
import Canon.CobordismSingularities.Datum.Sanity
import Canon.CobordismSingularities.Evaluation

/-!
# Tests for the cone on a link

* The box of the cone is the unit box, cut at `1/4` and `3/4` in the directions up to its own.
* The vertex is there, whatever the link is: the points over the times `1/2` of the directions up
  to the cone's, labelled `x`, framed by the later directions.  So a cone is no bordism of the
  shorter datum, and cones at two labels differ.
* The cone lies at the time `1/2` of the looped directions, and at no smaller time in its own: its
  looped faces and its start go to the unit.
* Its target is the link, among the bordisms with empty last stratum.
* Near the vertex the times stand still, the radial coordinate is not negative, and the frame of
  the radial component is the one that the link gives to its direction `k`.
* Along the segment the frame and the other coordinates are those of a point of the link, and the
  whole link is at every small radial coordinate, as on the cone on a framed circle, and it
  moves on to later times, not earlier ones.
* With an empty link the cone is the vertex alone; with a framed point it is a half interval whose
  first frame vector points away from the vertex and on towards later times.
* The cone on the link of a domain wall has regular points of both sides at the wall.
-/

namespace CobordismSingularities.ConeSanity

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat DatumSanity

variable {n k : ℕ} (X : SingularityDatum n (k + 1)) (x : X.Label (Fin.last (k + 1)))

/-- The box of the cone is the unit box. -/
theorem cone_box (d : Fin n) (s : ExtSimplex 0) :
    ((X.cone x).1.1 d).a 0 s = 0 ∧
      ((X.cone x).1.1 d).b (Fin.last (morphismIndex n (k + 1) d).len) s = 1 :=
  SingularityDatum.coneIntervals_span d s

/-- In the directions up to its own the cone is cut at `1/4` and `3/4`. -/
theorem cone_cuts (d : Fin n) (hd : (d : ℕ) ≤ k) (s : ExtSimplex 0) :
    ((X.cone x).1.1 d).b 0 s = 1 / 4 ∧
      ((X.cone x).1.1 d).a (Fin.last (morphismIndex n (k + 1) d).len) s = 3 / 4 := by
  have hl : (morphismIndex n (k + 1) d).len = 1 := by
    rw [morphismIndex_of_lt (Nat.lt_succ_of_le hd)]
  show (coneIntervals n k d).b 0 s = 1 / 4 ∧ (coneIntervals n k d).a (Fin.last _) s = 3 / 4
  simp [coneIntervals, hd, endIntervals, hl]

/-- The vertex lies at `0`, over the times `1/2` up to the direction of the cone, with the label
`x`, and its frame reads off the later directions. -/
theorem vertex_value {z : X.toShape.Graph (Fin.last (k + 1)) 0}
    (hz : z ∈ (X.cone x).1.2 (Fin.last (k + 1)) (0 : Fin 1)) :
    z.1.1.1 = 0 ∧ (∀ d : Fin n, (d : ℕ) ≤ k → z.1.1.2.1 d = 1 / 2) ∧ z.1.2.1 = 0 ∧
      z.2.proj.ofTopology = x ∧
      ∀ (e : Fin (n - (k + 1))) (d : Fin n), (d : ℕ) = k + 1 + e →
        (show EuclideanSpace ℝ (Fin (n - (k + 1))) from z.2.snd) e = z.1.2.2 d := by
  have h : z ∈ X.coneGraphs x (Fin.last (k + 1)) 0 := hz
  rw [X.coneGraphs_last] at h
  obtain ⟨h1, -, h3, h4, -, h6⟩ := h
  refine ⟨h1, fun d hd => h3 d (Nat.lt_succ_of_le hd), h4, ?_, fun e d hd => ?_⟩
  · rw [h6]
  · rw [h6]
    exact congrArg z.1.2.2 (Fin.ext hd.symm)

/-- Every point of the box over the times `1/2` up to the direction of the cone is on the vertex. -/
theorem exists_mem_vertex (t : Fin n → ℝ) (ht : ∀ d : Fin n, (d : ℕ) ≤ k → t d = 1 / 2)
    (hbox : ∀ d, 0 < t d ∧ t d < 1) :
    ∃ z ∈ (X.cone x).1.2 (Fin.last (k + 1)) (0 : Fin 1), z.1.1.2.1 = t := by
  let z : X.toShape.Graph (Fin.last (k + 1)) 0 :=
    ((((0 : ℕ → ℝ), (t, ExtSimplex.vertex 0)), ((0 : ℕ → ℝ), (0 : Fin n → ℝ))),
      ⟨WithTopology.toTopology ⊥ x, vertexFrame X.length_le 0⟩)
  refine ⟨z, ?_, rfl⟩
  show z ∈ X.coneGraphs x (Fin.last (k + 1)) 0
  rw [X.coneGraphs_last]
  refine ⟨rfl, fun d => ?_, fun d hd => ht d (Nat.le_of_lt_succ hd), rfl, fun _ _ => rfl, rfl⟩
  rw [(SingularityDatum.coneIntervals_span d _).1, (SingularityDatum.coneIntervals_span d _).2]
  exact hbox d

/-- The vertex is there, whatever the link is. -/
theorem vertex_nonempty : ((X.cone x).1.2 (Fin.last (k + 1)) (0 : Fin 1)).Nonempty := by
  obtain ⟨z, hz, -⟩ := exists_mem_vertex X x (fun _ => 1 / 2) (fun _ _ => rfl)
    fun _ => ⟨by norm_num, by norm_num⟩
  exact ⟨z, hz⟩

/-- A cone is no bordism of the shorter datum. -/
theorem cone_notMem_inclusion :
    ¬ ∃ p, ((X.inclusion.app (1 : ℕ)).app (op (morphismIndex n (k + 1)))).app _ p = X.cone x := by
  rintro ⟨p, hp⟩
  obtain ⟨z, hz⟩ := vertex_nonempty X x
  rw [← hp, inclusion_last] at hz
  exact Set.notMem_empty z hz

/-- The cones at two labels differ. -/
theorem cone_injective : Function.Injective X.cone := by
  intro a b h
  obtain ⟨z, hz⟩ := vertex_nonempty X a
  have ha := (vertex_value X a hz).2.2.2.1
  rw [h] at hz
  exact ha.symm.trans (vertex_value X b hz).2.2.2.1

/-- Every stratum lies at the time `1/2` of the looped directions and at no time below `1/2` in
the direction of the cone. -/
theorem cone_times (j : Fin (k + 2)) (z : X.toShape.Graph j 0)
    (hz : z ∈ (X.cone x).1.2 j (0 : Fin 1)) :
    (∀ d : Fin n, (d : ℕ) < k → z.1.1.2.1 d = 1 / 2) ∧
      ∀ d : Fin n, (d : ℕ) = k → 1 / 2 ≤ z.1.1.2.1 d :=
  ⟨(X.coneGraphs_times x j 0 z hz).1, fun d hd => by
    obtain rfl : d = X.coneDirection := Fin.ext hd
    exact (X.coneGraphs_times x j 0 z hz).2⟩

/-- The looped faces and the start go to the unit. -/
theorem cone_outOfUnit :
    (UnitPart.outOfUnit (⟨k, X.length_le⟩ : Fin n) (morphismIndex n (k + 1))).IsTrivialOn
      (A := X.bord) (X.cone x) :=
  X.isTrivialOn_cone x

/-- The target is the link, among the bordisms with empty last stratum. -/
theorem cone_target :
    ((X.bord.obj (1 : ℕ)).map (targetHom (⟨k, X.length_le⟩ : Fin n)).op).app _ (X.cone x) =
      ((X.inclusion.app (1 : ℕ)).app (op (morphismIndex n k))).app _ (X.linkObject x) :=
  X.target_cone x

/-- Near the vertex the times stand still, and the radial component has the frame that the link
gives to its direction `k`. -/
theorem cone_near_vertex (j : Fin (k + 1)) (z : X.toShape.Graph j.castSucc 0)
    (hz : z ∈ (X.cone x).1.2 j.castSucc (0 : Fin 1)) (h : z.1.1.1 0 < 1) :
    0 ≤ z.1.1.1 0 ∧ (∀ d : Fin n, (d : ℕ) = k → z.1.1.2.1 d = 1 / 2 ∧ z.1.2.2 d = 0) ∧
      ∃ w ∈ (X.linkObject x).1.2 j (0 : Fin 1), z.2 = w.2 ∧
        (∀ p, z.1.1.1 (p + 1) = w.1.1.1 p) ∧
        ∀ d : Fin n, (d : ℕ) = k → z.1.2.1 0 = w.1.2.2 d := by
  have h' : z ∈ X.coneGraphs x j.castSucc 0 := hz
  rw [X.coneGraphs_castSucc] at h'
  obtain ⟨s, hs, w, hw, rfl⟩ := h'
  have hs1 : |s| < 1 := abs_lt.2 ⟨by linarith [hs.1], lt_one_of_coneRadial_lt_one h⟩
  refine ⟨coneRadial_nonneg_iff.2 hs.1, fun d hd => ?_, w, hw, rfl, fun p => rfl, fun d hd => ?_⟩
  · obtain rfl : d = X.coneDirection := Fin.ext hd
    simp only [bendPoint, Function.update_self, coneRise_eq_zero hs1.le,
      deriv_coneRise_eq_zero hs1]
    simp
  · obtain rfl : d = X.coneDirection := Fin.ext hd
    simp [bendPoint, shiftInf, deriv_coneRise_eq_zero hs1]

/-- Along the whole segment the frame of a vector is that of the link at the vector whose
component in the direction `k` is the sum of the radial and the time component. -/
theorem cone_segment_frame (j : Fin (k + 1)) (z : X.toShape.Graph j.castSucc 0)
    (hz : z ∈ (X.cone x).1.2 j.castSucc (0 : Fin 1)) :
    ∃ w ∈ (X.linkObject x).1.2 j (0 : Fin 1), z.2 = w.2 ∧
      (∀ p, z.1.2.1 (p + 1) = w.1.2.1 p) ∧
      ∀ d : Fin n, w.1.2.2 d = if (d : ℕ) = k then z.1.2.1 0 + z.1.2.2 d else z.1.2.2 d := by
  have h' : z ∈ X.coneGraphs x j.castSucc 0 := hz
  rw [X.coneGraphs_castSucc] at h'
  obtain ⟨s, -, w, hw, rfl⟩ := h'
  refine ⟨w, hw, rfl, fun p => rfl, fun d => ?_⟩
  by_cases hd : (d : ℕ) = k
  · obtain rfl : d = X.coneDirection := Fin.ext hd
    simp only [hd, if_true, bendPoint, shiftInf, Function.update_self]
    ring
  · simp only [hd, if_false, bendPoint]
    exact (Function.update_of_ne (fun e => hd (congrArg Fin.val e)) _ _).symm

/-- The whole link is in the cone at every radial coordinate below `1`, the vertex's boundary
included. -/
theorem exists_cone_point (j : Fin (k + 1)) {w : X.below.toShape.Graph j 0}
    (hw : w ∈ (X.linkObject x).1.2 j (0 : Fin 1)) {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) :
    ∃ z ∈ (X.cone x).1.2 j.castSucc (0 : Fin 1), z.2 = w.2 ∧ z.1.1.1 0 = a ∧
      ∀ p, z.1.1.1 (p + 1) = w.1.1.1 p := by
  refine ⟨bendPoint X.coneDirection a w, (Set.ext_iff.1 (X.coneGraphs_castSucc x j 0) _).2
    ⟨a, ⟨h0, by linarith⟩, w, hw, rfl⟩, rfl, ?_, fun p => rfl⟩
  exact coneRadial_eq_self (abs_le.2 ⟨by linarith, h1.le⟩)

/-- Every point of the other strata comes from a point of the link: the same label and frame, the
link's coordinates after the radial one, and its times outside the direction of the cone. -/
theorem cone_point_from_link (j : Fin (k + 1)) (z : X.toShape.Graph j.castSucc 0)
    (hz : z ∈ (X.cone x).1.2 j.castSucc (0 : Fin 1)) :
    ∃ w ∈ (X.linkObject x).1.2 j (0 : Fin 1), z.2 = w.2 ∧
      (∀ p, z.1.1.1 (p + 1) = w.1.1.1 p) ∧ 0 ≤ z.1.1.1 0 ∧
      ∀ d : Fin n, (d : ℕ) ≠ k → z.1.1.2.1 d = w.1.1.2.1 d := by
  have h' : z ∈ X.coneGraphs x j.castSucc 0 := hz
  rw [X.coneGraphs_castSucc] at h'
  obtain ⟨s, hs, w, hw, rfl⟩ := h'
  exact ⟨w, hw, rfl, fun p => rfl, coneRadial_nonneg_iff.2 hs.1,
    fun d hd => Function.update_of_ne (fun e => hd (congrArg Fin.val e)) _ _⟩

/-- With empty links the cone is the vertex alone. -/
theorem emptyLinks_cone (n k : ℕ) (j : Fin (k + 1)) :
    ((emptyLinks n (k + 1)).cone PUnit.unit).1.2 j.castSucc (0 : Fin 1) = ∅ := by
  refine (SingularityDatum.coneGraphs_castSucc (emptyLinks n (k + 1)) PUnit.unit j 0).trans ?_
  refine Set.eq_empty_of_forall_notMem ?_
  rintro z ⟨s, -, w, ⟨v, hv, -⟩, -⟩
  exact hv

/-- The middle of the box over the intervals of the point link. -/
theorem middle_mem (n : ℕ) :
    (((fun d : Fin (n + 1) => if (d : ℕ) = 0 then (7 / 8 : ℝ) else 1 / 2), ExtSimplex.vertex 0) :
      (Fin (n + 1) → ℝ) × ExtSimplex 0) ∈ boxFamily (linkIntervals (n + 1) 0) := by
  intro d
  simp only [linkIntervals, Nat.not_lt_zero, if_false]
  split
  · exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
  · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- The cone on the framed point reaches the vertex: its regular part has points at radial
coordinate `0`, with every value of the radial component. -/
theorem pointDatum_cone_boundary (n : ℕ) (b : ℝ) :
    ∃ z ∈ ((pointDatum n).cone PUnit.unit).1.2 ((0 : Fin 1).castSucc) (0 : Fin 1),
      z.1.1.1 0 = 0 ∧ z.1.2.1 0 = b := by
  let c := (pointDatum n).coneDirection
  let w : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
      (Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) 0 :=
    (((0, ((fun d : Fin (n + 1) => if (d : ℕ) = 0 then (7 / 8 : ℝ) else 1 / 2),
      ExtSimplex.vertex 0)), (0, Pi.single c b)),
      ⟨PUnit.unit, standardFrame (n + 1) (Pi.single c b)⟩)
  have hw : w ∈ (pointLink n).1.2 0 :=
    (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, middle_mem n, rfl, rfl⟩
  let y : StratumGraph (n + 1) 0 PUnit 0 := (w.1, ⟨WithTopology.toTopology ⊥ PUnit.unit, w.2.snd⟩)
  refine ⟨bendPoint c 0 (linkGraph 0 0 y), (Set.ext_iff.1
    (SingularityDatum.coneGraphs_castSucc (pointDatum n) PUnit.unit 0 0) _).2
    ⟨0, ⟨le_rfl, by norm_num⟩, _, ⟨y, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, ?_, ?_⟩
  · show coneRadial 0 = 0
    exact coneRadial_eq_self (by norm_num)
  · show (1 - deriv coneRise 0) * (Pi.single c b : Fin (n + 1) → ℝ) c = b
    rw [deriv_coneRise_eq_zero (by norm_num), Pi.single_eq_same]
    ring

/-- On the cone on the framed point the first frame coordinate of a vector is its radial component
plus its component in time: the frame points away from the vertex and on to later times. -/
theorem pointDatum_cone_frame (n : ℕ)
    (z : (pointDatum n).toShape.Graph ((0 : Fin 1).castSucc) 0)
    (hz : z ∈ ((pointDatum n).cone PUnit.unit).1.2 ((0 : Fin 1).castSucc) (0 : Fin 1)) :
    (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.snd) 0 = z.1.2.1 0 + z.1.2.2 0 := by
  have h := (Set.ext_iff.1
    (SingularityDatum.coneGraphs_castSucc (pointDatum n) PUnit.unit 0 0) z).1 hz
  obtain ⟨s, -, _, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩ := h
  obtain ⟨-, -, -, hw4⟩ := (StrSimplex.mem_graphInf_box _ _ _ w).1 hw
  show (show EuclideanSpace ℝ (Fin (n + 1)) from w.2.snd) 0 =
    (1 - deriv coneRise s) * w.1.2.2 0 + Function.update w.1.2.2 0 (deriv coneRise s * w.1.2.2 0) 0
  rw [hw4, Function.update_self]
  show w.1.2.2 0 = _
  ring

/-- **Example of codimension two.**  The cone on a framed circle has, at every radial coordinate
below `1`, points over the time `1/2` of both directions up to its own: it is not the vertex
alone. -/
theorem exists_circle_cone (n : ℕ) {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) :
    ∃ (X : SingularityDatum (n + 2) 2) (x : X.Label (Fin.last 2)),
      ∃ z ∈ (X.cone x).1.2 ((0 : Fin 2).castSucc) (0 : Fin 1),
        z.1.1.1 0 = a ∧ ∀ d : Fin (n + 2), (d : ℕ) ≤ 1 → z.1.1.2.1 d = 1 / 2 := by
  obtain ⟨X, x, u, hu, -⟩ := exists_link_codim_two n
  obtain ⟨z, hz, -, ha, -⟩ := exists_cone_point X x 0 (w := linkGraph 1 1 u) ⟨u, hu, rfl⟩ h0 h1
  refine ⟨X, x, z, hz, ha, fun d hd => ?_⟩
  rcases hd.lt_or_eq with hd | hd
  · exact (cone_times X x _ z hz).1 d hd
  · exact ((cone_near_vertex X x 0 z hz (ha.trans_lt h1)).2.1 d hd).1

/-- **Example.** The sweep runs towards later times: a cone on a circle has points later than the
vertex in its own direction. -/
theorem exists_cone_rising (n : ℕ) :
    ∃ (X : SingularityDatum (n + 2) 2) (x : X.Label (Fin.last 2)),
      ∃ z ∈ (X.cone x).1.2 ((0 : Fin 2).castSucc) (0 : Fin 1),
        ∀ d : Fin (n + 2), (d : ℕ) = 1 → 1 / 2 < z.1.1.2.1 d := by
  obtain ⟨X, x, u, hu, -⟩ := exists_link_codim_two n
  refine ⟨X, x, bendPoint X.coneDirection (11 / 8) (linkGraph 1 1 u),
    (Set.ext_iff.1 (X.coneGraphs_castSucc x 0 0) _).2
      ⟨11 / 8, ⟨by norm_num, by norm_num⟩, _, ⟨u, hu, rfl⟩, rfl⟩, fun d hd => ?_⟩
  obtain rfl : d = X.coneDirection := Fin.ext hd
  simp only [bendPoint, Function.update_self]
  rw [coneRise_of_le (by norm_num)]
  norm_num

/-- The cone on the link of a domain wall has regular points of both sides at radial
coordinate `0`. -/
theorem exists_cone_both_sides (n : ℕ) (s : Bool) :
    ∃ z ∈ ((wallDatum n).cone PUnit.unit).1.2 0 (0 : Fin 1),
      z.2.proj.ofTopology = s ∧ z.1.1.1 0 = 0 := by
  obtain ⟨zS, hS⟩ := vertex_nonempty (wallDatum n) PUnit.unit
  obtain ⟨z, hz, hs, -, h0⟩ := domainWall_both_sides
    ((wallDatum n).cone PUnit.unit) (0 : Fin 1) hS s
  exact ⟨z, hz, hs, h0⟩

end CobordismSingularities.ConeSanity
