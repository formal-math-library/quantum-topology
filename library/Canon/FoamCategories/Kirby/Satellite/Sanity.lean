/-
Tests of the satellite of a framed tangle.
-/
import Canon.FoamCategories.Kirby.LocalMove.Sanity
import Canon.FoamCategories.Kirby.Satellite
import Canon.Lemmas.FoamCategories.Kirby.CableShift
import Canon.Lemmas.FoamCategories.Kirby.CircuitChecks
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Targets
import Canon.Lemmas.FoamCategories.Kirby.DirectedCable
import Canon.Lemmas.FoamCategories.Kirby.Normalisation.Satellites
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.AnnulusRelations
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.Homology
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkIndependence
import Canon.Lemmas.FoamCategories.Kirby.Moves.AnnulusTowers
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Annular
import Canon.Lemmas.RefinedNotions.Satellite.AnnularFunctor
import Canon.Lemmas.RefinedNotions.Satellite.FramedLinks
import Canon.Lemmas.RefinedNotions.Satellite.Models.Unknot
import Canon.Lemmas.RefinedNotions.Satellite.Normalisation
import Canon.Lemmas.RefinedNotions.Satellite.SlicedHomology
import Canon.Lemmas.RefinedNotions.Satellite.SpaceAnnuli
import Canon.Lemmas.FurtherNotions.FoamCategories.SatelliteHomology

/-!
# Tests of satellites

* Two parallels of a circle are two nested cups and caps, and each crossing with them becomes two;
  the word of every cable is that of the diagram, cabled layer by layer.
* The stages fit together, also while an annulus grows, and are directed diagrams between parallels
  directed alternately.
* A turnback between parallels lies at the place counted along the component, so on opposite sides
  of the two legs of a cup.
* The shifts of a cable are Khovanov's for the directed diagram: one positive crossing of two upward
  strands has the quantum shift one.  Satellites have these degrees if nothing is to be off.
* If no normalisation is given, half of the writhe is off, and the colours have both degrees lowered
  by half of the crossings of their cable, rounded down, whatever the directions; besides, the
  quantum shifts add the given ones, at the marked points.
* The writhe of a cable is the same for all multiplicities of the same parities.
* The shift of a colour sits at the marked point; the dot is at the place of its parallel there.
* The movie of an annulus in the cable of a circle, from both sides.  Over a field a saddle and a
  birth made of discs span the maps of their steps.
* Over a field annuli are born and die between all parallels of all components.  Their maps are the
  multiples of one by units; those of an annulus that dies where it was born, or beside that place,
  compose to a unit.  A dot may as well be on either of the two new parallels.  Annuli before and
  after a parallel of a circle have different maps.
* Every framed tangle has, up to isomorphism, one satellite functor in every normalisation, which
  framed isotopy keeps; all functors isomorphic to it are satellite functors.
* The homology of the satellites of a link is linear in each colour and extends in one way to the
  Bar-Natan category of the annulus; for the round circle it is the polynomial representation.
* For every framed link its values are the Khovanov homologies of the cables, and on the surfaces
  without dots it is the functor of the cables in space, with the maps of their annuli.  For an
  unknot of framing zero it is this functor with dots too.
* Two normalisations differ by one shift for all colours of the same parities.
* A straight strand has a satellite functor, the constant one; the zero functor is the satellite
  neither of a straight strand nor of a circle.
* The round circle coloured by the power `n` is the unlink of `n` circles in degree zero, shifted.
* Colours are not all killed: coloured by the empty power a circle has a nonzero satellite.
-/

noncomputable section

namespace FoamCat.SatelliteTest

open CategoryTheory CategoryTheory.Limits Diagram.Layered BarNatan LocalMove.Sanity

/-- The circle of one component: a cup and a cap. -/
def circleLayers : List (TangleLayer 1) :=
  [([], .cup (some 0, true), []), ([], .cap (some 0, false), [])]

/-- The round circle as a framed link. -/
def circleLink : FramedTangle 1 [] [] :=
  ⟨circleLayers, ⟨rfl, rfl, rfl⟩, fun i => ⟨[(0, 0), (1, 0)], by decide +revert⟩,
    not_isCycle_of_forall (by decide)⟩

/-- The round circle marked where the way from its cup begins. -/
def circleMarking : TangleMarking circleLink :=
  ⟨fun _ => [(0, 0), (1, 0)], by decide⟩

/-- The Hopf link: of two circles that cross twice each is above once. -/
def hopfLayers : List (TangleLayer 2) :=
  [([], .cup (some 0, true), []), ([(some 0, true), (some 0, false)], .cup (some 1, true), []),
    ([(some 0, true)], .cross (some 0, false) (some 1, true) true, [(some 1, false)]),
    ([(some 0, true)], .cross (some 1, true) (some 0, false) true, [(some 1, false)]),
    ([], .cap (some 0, false), [(some 1, true), (some 1, false)]), ([], .cap (some 1, false), [])]

/-- The ways around the two circles from their cups. -/
def hopfWays : Fin 2 → List (ℕ × ℕ) :=
  ![[(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (3, 2), (2, 1), (1, 1)],
    [(1, 2), (2, 2), (3, 1), (4, 1), (5, 0), (4, 2), (3, 3), (2, 3)]]

/-- The Hopf link as a framed link. -/
def hopfLink : FramedTangle 2 [] [] :=
  ⟨hopfLayers, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun i => ⟨hopfWays i, by decide +revert⟩,
    not_isCycle_of_forall (by decide)⟩

/-- The Hopf link marked between its crossings. -/
def hopfMarking : TangleMarking hopfLink :=
  ⟨![[(2, 1), (1, 1), (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (3, 2)],
    [(2, 3), (1, 2), (2, 2), (3, 1), (4, 1), (5, 0), (4, 2), (3, 3)]], by decide⟩

/-- The Hopf link with its second circle reversed. -/
def reversedLayers : List (TangleLayer 2) :=
  [([], .cup (some 0, true), []), ([(some 0, true), (some 0, false)], .cup (some 1, false), []),
    ([(some 0, true)], .cross (some 0, false) (some 1, false) true, [(some 1, true)]),
    ([(some 0, true)], .cross (some 1, false) (some 0, false) true, [(some 1, true)]),
    ([], .cap (some 0, false), [(some 1, false), (some 1, true)]), ([], .cap (some 1, true), [])]

/-- The ways around its circles. -/
def reversedWays : Fin 2 → List (ℕ × ℕ) :=
  ![[(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (3, 2), (2, 1), (1, 1)],
    [(1, 2), (2, 3), (3, 3), (4, 2), (5, 0), (4, 1), (3, 1), (2, 2)]]

/-- This link as a framed link. -/
def reversedLink : FramedTangle 2 [] [] :=
  ⟨reversedLayers, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun i => ⟨reversedWays i, by decide +revert⟩, not_isCycle_of_forall (by decide)⟩

/-- This link marked at its cups. -/
def reversedMarking : TangleMarking reversedLink :=
  ⟨reversedWays, by decide⟩

/-- A circle with one kink. -/
def kinkedLayers : List (TangleLayer 1) :=
  [([], .cup (some 0, true), []), ([(some 0, true)], .cup (some 0, true), [(some 0, false)]),
    ([], .cross (some 0, true) (some 0, true) true, [(some 0, false), (some 0, false)]),
    ([(some 0, true)], .cap (some 0, false), [(some 0, false)]), ([], .cap (some 0, false), [])]

/-- The way around the kinked circle from its lowest cup. -/
def kinkedWay : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (2, 0), (3, 1), (2, 2), (1, 1), (2, 1), (3, 0), (4, 0), (3, 2), (2, 3), (1, 2)]

/-- The kinked circle as a framed link. -/
def kinkedLink : FramedTangle 1 [] [] :=
  ⟨kinkedLayers, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun i => ⟨kinkedWay, by decide +revert⟩,
    not_isCycle_of_forall (by decide)⟩

/-- The kinked circle marked at its lowest cup. -/
def kinkedMarking : TangleMarking kinkedLink :=
  ⟨fun _ => kinkedWay, by decide⟩

/-- **Two parallels of a circle**: nested cups, then nested caps. -/
theorem cableTower_circle : cableTower circleLink ![2] =
    [(0, 0, []), (0, 0, [.cup 0, .cup 1]), (0, 0, []), (0, 0, [.cap 1, .cap 0]), (0, 0, [])] :=
  rfl

/-- **Two parallels of one circle of the Hopf link**: each crossing with the other circle becomes
two, with the same strand above. -/
theorem cableTower_hopf : (cableTower hopfLink ![1, 2]).map TowerStage.word =
    [[], [.cup 0], [], [.cup 2, .cup 3], [], [.cross 1 true, .cross 2 true], [],
      [.cross 2 true, .cross 1 true], [], [.cap 0], [], [.cap 1, .cap 0], []] := by
  decide

/-- A normalisation moves only the lowest stage. -/
theorem map_word_normalizedTower (ν : Option (ℤ → ℤ × ℤ)) (S : List TowerStage) :
    (normalizedTower ν S).map TowerStage.word = S.map TowerStage.word := by
  cases S <;> rfl

/-- Without shifts of the colours their tower is that of the cable, normalised. -/
theorem colourTower_zero {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
    (m : Fin r → ℕ) (ν : Option (ℤ → ℤ × ℤ)) :
    M.colourTower 0 m ν = normalizedTower ν (cableTower T m) :=
  List.mapIdx_eq_iff.2 fun i => by simp

/-- The words of the stages of a cable, level by level. -/
theorem map_word_cableTower {r : ℕ} {u v : List Bool} (T : FramedTangle r u v) (m : Fin r → ℕ) :
    (cableTower T m).map TowerStage.word =
      (levelTower u T.layers (cableBase m) (segmentBase T.layers m) 0 0).map TowerStage.word := by
  rw [← normalizedTower_cableTower, map_word_normalizedTower]

/-- **The word of a cable**: each cup becomes nested cups, each cap nested caps and each crossing a
grid of crossings. -/
theorem cableTower_word : ∀ (r : ℕ) (u v : List Bool) (T : FramedTangle r u v) (m : Fin r → ℕ),
    (cableTower T m).flatMap TowerStage.word = cabledWord (cableBase m) T.layers := by
  intro r u v T m
  have hf : ∀ (ls : List (TangleLayer r)) (f : TangleLayer r → List PlanarPiece),
      ((List.range (ls.length + 1)).flatMap fun j => (ls[j]?).elim [] f) = ls.flatMap f := by
    intro ls f
    have e : ((List.range ls.length).map fun j => (ls[j]?).elim [] f) = ls.map f :=
      List.ext_getElem (by simp) fun i h _ => by
        simp [List.getElem?_eq_getElem (show i < ls.length by simpa using h)]
    rw [List.range_succ, List.flatMap_append, List.flatMap_def, e, ← List.flatMap_def]
    simp
  have hc : ∀ ls : List (TangleLayer r), cabledWord (cableBase m) ls =
      ls.flatMap fun l => cabledWord (cableBase m) [l] := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l ls ih => rw [List.flatMap_cons, ← ih, ← cabledWord_append, List.singleton_append]
  rw [List.flatMap_def, map_word_cableTower, ← List.flatMap_def, levelTower, List.flatMap_assoc, hc,
    ← hf]
  refine List.flatMap_congr fun j hj => ?_
  obtain ⟨hb, ha⟩ := multiplicities_straight T (base := cableBase m) rfl m
    (Nat.lt_succ_iff.1 (List.mem_range.1 hj))
  have h₀ : (junctionStage u T.layers (cableBase m) (segmentBase T.layers m) 0 0 j).word = [] := by
    rw [junctionStage, hb, ha]
    exact junctionWord_eq_nil _ _ _ fun z hz => eq_of_mem_zip_zip hz
  rw [levelStages, List.flatMap_cons, h₀, List.nil_append]
  cases hl : T.layers[j]? with
  | none => rfl
  | some l =>
    simp only [Option.elim_some, List.flatMap_singleton]
    rw [layerStage_eq_balanced (cableBase m) _ l j fun s σ hs => by
      simp [segmentBase, segmentAt, hl, hs]]
    rfl

/-- **The stages of a cable fit together**, from the bottom ends to the top ends. -/
theorem cableTower_fits : ∀ (r : ℕ) (u v : List Bool) (T : FramedTangle r u v) (m : Fin r → ℕ),
    towerAfter u.length (cableTower T m) = v.length := by
  intro r u v T m
  obtain ⟨M⟩ := T.nonempty_marking
  rw [← M.towerAfter_colourTower 0 m, colourTower_zero]
  rcases cableTower T m with _ | ⟨s, _ | ⟨s', S⟩⟩ <;> rfl

/-- The strands of a cable over a word of strands, with `m i` parallels of the component `i`. -/
def parallelsOf {r : ℕ} (m : Fin r → ℕ) (w : List (TangleStrand r)) : List (TangleStrand r) :=
  w.flatMap fun x => parallelStrands (cableBase m x.1) x

/-- **Cables are directed**: between the stages run parallels of the strands, directed alternately,
and each stage is a directed diagram between them.  So neighbouring parallels bound an oriented
annulus. -/
theorem cableTower_directed : ∀ (r : ℕ) (u v : List Bool) (T : FramedTangle r u v)
    (m : Fin r → ℕ) (s : ℕ) (x : TowerStage), (cableTower T m)[s]? = some x →
    ∃ D : List (TangleLayer r), D.map PlanarPiece.ofLayer = x.word ∧
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
        (parallelsOf m (levelWord u T.layers (s / 2))) D
        (parallelsOf m (levelWord u T.layers ((s + 1) / 2))) := by
  intro r u v T m s x hx
  have hμ : ∀ s σ, segmentAt T.layers s = some σ → segmentBase T.layers m s =
      cableBase m σ.strand.1 ∨ segmentBase T.layers m s = cableBase m σ.strand.1 + 2 :=
    fun s _ hs => by simp [segmentBase, hs]
  have key : ∀ s, s / 2 ≤ T.layers.length → directedStrands (levelWord u T.layers (s / 2))
      (stageMultiplicities u T.layers (cableBase m) (segmentBase T.layers m) s) =
        parallelsOf m (levelWord u T.layers (s / 2)) := fun s hs => by
    obtain ⟨hb, ha⟩ := multiplicities_straight T (base := cableBase m) rfl m hs
    have hz := List.zip_map' (f := id) (g := fun y : TangleStrand r => cableBase m y.1)
      (l := levelWord u T.layers (s / 2))
    rw [List.map_id] at hz
    rw [stageMultiplicities, hb, ha, ite_self, directedStrands, parallelsOf, hz, List.flatMap_map]
    rfl
  have hw := congrArg (·[s]?) (map_word_cableTower T m)
  simp only [List.getElem?_map, hx, Option.map_some] at hw
  obtain ⟨y, hy, hyx⟩ := Option.map_eq_some_iff.1 hw.symm
  have hs := length_levelTower ▸ (List.getElem?_eq_some_iff.1 hy).1
  rw [← key s (by omega), ← key (s + 1) (by omega), ← hyx]
  exact exists_isPath_stage T.isPath hμ 0 _ hy

/-- **The shifts of the colours are at the marks**: the junction of the level `j` is the stage
number `junctionPosition j` and has the shifts of the colours marked there; no other stage has
unequal shifts. -/
theorem colourTower_marks : ∀ (r : ℕ) (u v : List Bool) (T : FramedTangle r u v)
    (M : TangleMarking T) (t : Fin r → ℤ) (m : Fin r → ℕ),
    (∀ j ≤ T.layers.length, ((M.colourTower t m)[junctionPosition j]?).map
      (fun s => s.qShift - s.hShift) = some (∑ i, if (M.point i).1 = j then -t i else 0)) ∧
    ((M.colourTower t m).map fun s => s.qShift - s.hShift).sum = ∑ i, -t i := by
  intro r u v T M t m
  constructor
  · intro j hj
    have e : List.range (T.layers.length + 1) =
        List.range j ++ j :: List.range' (j + 1) (T.layers.length - j) := by
      rw [List.range_eq_range', List.range_eq_range', show T.layers.length + 1 =
        j + (T.layers.length - j + 1) by omega, ← List.range'_append_1, List.range'_succ,
        Nat.zero_add]
    rw [M.colourTower_eq, levelTower, e, List.flatMap_append, List.flatMap_cons, levelStages,
      List.getElem?_append_right (by rw [length_flatMap_levelStages _ _ _ _ hj]),
      length_flatMap_levelStages _ _ _ _ hj]
    simp [junctionStage, TowerStage.qShift, TowerStage.hShift, TangleMarking.levelShift]
  · have h : ∀ js : List ℕ, ((js.flatMap (levelStages u T.layers (cableBase m)
        (segmentBase T.layers m) 0 (M.levelShift fun i => -t i))).map
          fun s => s.qShift - s.hShift).sum = (js.map (M.levelShift fun i => -t i)).sum := by
      intro js
      induction js with
      | nil => rfl
      | cons j js ih =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
        cases hl : T.layers[j]? <;> simp [levelStages, hl, junctionStage, layerStage,
          TowerStage.balanced, TowerStage.qShift, TowerStage.hShift]
    rw [M.colourTower_eq, levelTower, h, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
    have := (M.exists_point_strand i).1
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le this))]

/-- The sums of the two shifts of the stages of a tower. -/
def totalShift (S : List TowerStage) : ℤ × ℤ :=
  ((S.map TowerStage.hShift).sum, (S.map TowerStage.qShift).sum)

/-- The layer of a crossing of two upward strands. -/
def crossingLayers (o : Bool) : List (TangleLayer 0) :=
  [([], .cross (none, true) (none, true) o, [])]

/-- A crossing of two upward strands, positive if the first is above. -/
def crossingTangle (o : Bool) : FramedTangle 0 [true, true] [true, true] :=
  ⟨crossingLayers o, ⟨rfl, rfl⟩, fun i => i.elim0, by
    have h : ∀ s σ, segmentAt (crossingLayers o) s = some σ → σ.head.1 = 1 ∧ σ.tail.1 = 0 :=
      (forall_segmentAt_iff (p := fun _ σ => σ.head.1 = 1 ∧ σ.tail.1 = 0)).2 (by decide +revert)
    rintro (_ | ⟨s, _ | ⟨t, l⟩⟩) ⟨hne, -, -, hc⟩
    · exact hne rfl
    all_goals
      obtain ⟨σ, τ, hσ, hτ, e⟩ := (List.isChain_cons_cons.1 hc).1
      have := (h _ _ hσ).1.symm.trans ((congrArg Prod.fst e).trans (h _ _ hτ).2)
      exact absurd this one_ne_zero⟩

/-- **One crossing** of two upward strands has Khovanov's shifts: a positive one the quantum shift
one, a negative one the shifts `-1` and `-2`. -/
theorem cableTower_crossing : totalShift (cableTower (crossingTangle true) ![]) = (0, 1) ∧
    totalShift (cableTower (crossingTangle false) ![]) = (-1, -2) := by
  decide

/-- **The shifts of some cables**: two circles crossing twice, with single and with multiple
parallels, and a circle with a kink. -/
theorem totalShift_values :
    ([![1, 1], ![1, 2], ![3, 3]].map fun m => totalShift (cableTower hopfLink m)) =
        [(-2, -4), (-2, -2), (-10, -12)] ∧
      ([![1], ![2], ![3]].map fun m => totalShift (cableTower kinkedLink m)) =
        [(0, 1), (-2, -2), (-4, -3)] := by
  decide

/-- **Colours see no directions**: Khovanov's shifts change when one circle of the Hopf link is
reversed, those of its colours do not; half of the crossings is off both of these. -/
theorem totalShift_colours :
    ([![1, 1], ![1, 2], ![3, 3]].map fun m => totalShift (cableTower reversedLink m)) =
        [(0, 2), (-2, -2), (-8, -6)] ∧
      ([![1, 1], ![1, 2], ![3, 3]].map fun m => totalShift (hopfMarking.colourTower 0 m)) =
        [(-1, -1), (-2, -2), (-9, -9)] ∧
      ([![1, 1], ![1, 2], ![3, 3]].map fun m => totalShift (reversedMarking.colourTower 0 m)) =
        [(-1, -1), (-2, -2), (-9, -9)] ∧
      ([![1], ![2], ![3]].map fun m => totalShift (kinkedMarking.colourTower 0 m)) =
        [(0, 0), (-2, -2), (-4, -4)] := by
  decide

/-- The cable of a diagram, its parallels alternately directed. -/
def cableDiagram {r : ℕ} (ls : List (TangleLayer r)) (m : Fin r → ℕ) : List (TangleLayer r) :=
  ls.zipIdx.flatMap fun lj => cableLayer (fun s => ((layerSegments lj.1 lj.2)[s]?).elim []
    fun σ => parallelStrands (segmentBase ls m (lj.2, s)) σ.strand) lj.1

/-- The cabled layers, put together. -/
theorem flatten_cabledLayers {r : ℕ} (ls : List (TangleLayer r)) (m : Fin r → ℕ) :
    (cabledLayers ls (segmentBase ls m)).flatten = cableDiagram ls m := by
  refine congrArg List.flatten (List.ext_getElem (by simp) fun j hj _ => ?_)
  have h (l : TangleLayer r) (i s : ℕ) : ((layerSegments l i)[s]?).elim []
      (fun σ => parallelStrands (segmentBase ls m (j, s)) σ.strand) =
        (((layerSegments l i).map Segment.strand)[s]?).elim []
          (parallelStrands (segmentBase ls m (j, s))) := by
    rw [List.getElem?_map]
    cases (layerSegments l i)[s]? <;> rfl
  simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, List.getElem_zipIdx,
    Nat.zero_add, cabledLayer, h, map_strand_layerSegments]

/-- **The shifts of a cable are Khovanov's** for the directed cable, `[-n₋]{n₊-2n₋}`. -/
theorem cableTower_khovanov : ∀ (r : ℕ) (u v : List Bool) (T : FramedTangle r u v)
    (m : Fin r → ℕ) (p n : ℤ), p = crossingCount 1 (cableDiagram T.layers m) →
      n = crossingCount (-1) (cableDiagram T.layers m) →
        totalShift (cableTower T m) = (-n, p - 2 * n) := by
  rintro r u v T m _ _ rfl rfl
  rw [totalShift, cableTower, ← flatten_cabledLayers, blockTower,
    ← List.length_map fun ls => TowerStage.balanced (ls.map PlanarPiece.ofLayer)]
  exact Prod.ext
    ((sum_map_flatMap_range _ _ _ fun j hj => if_neg hj).trans (sub_add_cancel _ _))
    ((sum_map_flatMap_range _ _ _ fun j hj => if_neg hj).trans (sub_add_cancel _ _))

/-- The shifts of a cable have the difference `(n₊ - 2n₋) - (-n₋)`, its writhe. -/
theorem writhe_cableTower {r : ℕ} {u v : List Bool} (T : FramedTangle r u v) (m : Fin r → ℕ) :
    ((cableTower T m).map TowerStage.qShift).sum - ((cableTower T m).map TowerStage.hShift).sum =
      crossingSum (fun _ _ => True) (cableDiagram T.layers m) := by
  have h := cableTower_khovanov r u v T m _ _ rfl rfl
  rw [totalShift, Prod.mk.injEq] at h
  rw [crossingSum_eq_sub, h.1, h.2]
  ring

/-- **The normalisation** takes its share for the writhe `w` of the directed cable off the degrees
of colours, and half of it if none is given. -/
theorem colourTower_writhe : ∀ (r : ℕ) (u v : List Bool) (T : FramedTangle r u v)
    (M : TangleMarking T) (m : Fin r → ℕ) (ν : ℤ → ℤ × ℤ) (w : ℤ),
    w = crossingSum (fun _ _ => True) (cableDiagram T.layers m) →
      totalShift (M.colourTower 0 m (some ν)) = totalShift (cableTower T m) - ν w ∧
        totalShift (M.colourTower 0 m) = totalShift (cableTower T m) - (w / 2, 3 * w / 2) := by
  rintro r u v T M m ν _ rfl
  constructor <;>
  · rw [colourTower_zero, normalizedTower, writhe_cableTower, cableTower, blockTower,
      List.range_succ_eq_map, List.flatMap_cons]
    refine Prod.ext ?_ ?_ <;>
    · simp only [totalShift, List.cons_append, List.modifyHead_cons, List.map_cons, List.sum_cons,
        TowerStage.addShift, Prod.fst_sub, Prod.snd_sub, Option.elim_some, Option.elim_none]
      ring

/-- **The degrees of colours do not depend on directions**: half of all crossings of the cable,
rounded down, is off both of them. -/
theorem colourTower_unoriented : ∀ (r : ℕ) (u v : List Bool) (T : FramedTangle r u v)
    (M : TangleMarking T) (t : Fin r → ℤ) (m : Fin r → ℕ) (N : ℕ),
    N = ((M.colourTower t m).map TowerStage.crossings).sum →
      totalShift (M.colourTower t m) = (-((N / 2 : ℕ) : ℤ), -((N / 2 : ℕ) : ℤ) - ∑ i, t i) := by
  rintro r u v T M t m N rfl
  have h : ((M.colourTower t m).map TowerStage.hShift).sum =
      -((((M.colourTower t m).map TowerStage.crossings).sum / 2 : ℕ) : ℤ) := by
    rw [M.colourTower_eq]
    exact sum_hShift_levelTower _ (fun s σ hs => by simp [segmentBase, hs]) 0 _
  have hq := (colourTower_marks r u v T M t m).2
  have hs : ((M.colourTower t m).map TowerStage.qShift).sum =
      ((M.colourTower t m).map fun s => s.qShift - s.hShift).sum +
        ((M.colourTower t m).map TowerStage.hShift).sum := by
    rw [← List.sum_map_add]
    simp
  rw [totalShift, hs, hq, h, Finset.sum_neg_distrib, neg_add_eq_sub]

/-- **The orientations shift all colours of a parity alike**: the writhe of a cable sees only the
parities of the multiplicities. -/
theorem writhe_parity : ∀ (r : ℕ) (ls : List (TangleLayer r)) (m m' : Fin r → ℕ),
    (∀ i, Odd (m' i) ↔ Odd (m i)) → crossingSum (fun _ _ => True) (cableDiagram ls m') =
      crossingSum (fun _ _ => True) (cableDiagram ls m) :=
  fun _ ls m _ h => crossingSum_cable_eq_of_parity ls m h

/-- **With nothing off, the colours have Khovanov's degrees**, those of the directed cable. -/
theorem colourTower_khovanov : ∀ (r : ℕ) (u v : List Bool) (T : FramedTangle r u v)
    (M : TangleMarking T) (m : Fin r → ℕ), M.colourTower 0 m (some 0) = cableTower T m := by
  intro r u v T M m
  rw [colourTower_zero]
  cases cableTower T m <;> simp [normalizedTower, TowerStage.addShift]

/-- **The shift of a colour is at the marked point.** -/
theorem colourTower_circle :
    (circleMarking.colourTower ![5] ![2]).map TowerStage.hShift = [0, 0, 0, 0, 0] ∧
      (circleMarking.colourTower ![5] ![2]).map TowerStage.qShift = [0, 0, -5, 0, 0] ∧
      (circleMarking.colourTower ![5] ![2]).map TowerStage.word =
        [[], [.cup 0, .cup 1], [], [.cap 1, .cap 0], []] := by
  decide

/-- **The marked parallels**: at a downward strand they are counted from the other side. -/
theorem markedStrand_circle :
    circleMarking.markedStrand ![3] 0 0 = 5 ∧ circleMarking.markedStrand ![3] 0 2 = 3 := by
  decide

/-- The same circle marked on its other side. -/
def circleMarking' : TangleMarking circleLink :=
  ⟨fun _ => [(1, 0), (0, 0)], by decide⟩

/-- **The marked parallels on the other side**: at an upward strand they are counted from the
left. -/
theorem markedStrand_circle' :
    circleMarking'.markedStrand ![3] 0 0 = 0 ∧ circleMarking'.markedStrand ![3] 0 2 = 2 := by
  decide

/-- **The movie of an annulus next to one parallel of a circle**: a small circle beside the marked
strand, a disc stretched over the cup, and the saddle that closes the annulus; all in one degree. -/
theorem annulusTower_circle :
    (List.range 3).map (fun p => (circleMarking.annulusTower ![1] 0 0 p).map TowerStage.word) =
      [[[], [.cup 0], [.cup 2, .cap 2], [.cap 0], []],
        [[], [.cup 0, .cup 1, .cup 2], [.cap 0, .cap 2], [.cap 0], []],
        [[], [.cup 0, .cup 1, .cup 2], [.cap 4, .cup 4], [.cap 2, .cap 1, .cap 0], []]] ∧
    (List.range 3).map (fun p =>
        (circleMarking.movieTower ![5] ![1] 0 0 (-1) p).map TowerStage.qShift) =
      List.replicate 3 [0, 0, -6, 0, 0] := by
  decide

/-- **From the other side** the disc is first stretched over the cap, and the parallels are counted
from the left of the upward strand. -/
theorem annulusTower_circle' :
    (List.range 3).map (fun p => (circleMarking'.annulusTower ![1] 0 1 p).map TowerStage.word) =
      [[[], [.cup 0], [.cup 1, .cap 1], [.cap 0], []],
        [[], [.cup 0], [.cup 1, .cup 3], [.cap 2, .cap 1, .cap 0], []],
        [[], [.cup 0, .cup 1, .cup 2], [.cap 1, .cup 1], [.cap 2, .cap 1, .cap 0], []]] ∧
    (List.range 3).map (fun p =>
        (circleMarking'.movieTower ![5] ![1] 0 1 1 p).map TowerStage.qShift) =
      List.replicate 3 [0, 0, -4, 0, 0] := by
  decide

/-- **An annulus over the cup of a circle with two parallels**, before the first of them, between
the two and after them: the cup has two parallels more, and above it the turnbacks on the two legs
are at mirrored places. -/
theorem annulusTower_turnback : ([0, 1, 2, 7].map fun a =>
      (circleMarking.annulusTower ![2] 0 a 1).map TowerStage.word) =
    [[.cap 0, .cap 4], [.cap 1, .cap 3], [.cap 2, .cap 2], [.cap 2, .cap 2]].map fun w =>
      [[], [.cup 0, .cup 1, .cup 2, .cup 3], w, [.cap 1, .cap 0], []] := by
  decide

/-- **An annulus over one strand of a crossing, or over a strand beside it**: two turnbacks, with
three crossings or one between them. -/
theorem annulusTower_crossing : ([0, 1].map fun i =>
      (((hopfMarking.annulusTower ![1, 1] i 1 1).map TowerStage.word).drop 4).take 3) =
    [[[.cup 1], [.cross 3 true, .cross 2 true, .cross 1 true], [.cap 2]],
      [[.cup 3], [.cross 1 true], [.cap 3]]] := by
  decide

/-- **The movie begins at the cable and ends at the cable with two parallels more**, the colours
being shifted by `δ`: its first diagram has besides a small circle at the marked point, and its last
one is cut there between the two. -/
theorem annulusTower_ends : ∀ (r : ℕ) (u v : List Bool) (T : FramedTangle r u v)
    (M : TangleMarking T) (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r) (a : ℕ) (δ : ℤ),
    (∃ (pre post : List TowerStage) (h q : ℤ) (g : ℕ), pre.length = junctionPosition (M.point i).1 ∧
      M.colourTower t m = pre ++ (h, q, []) :: post ∧
      M.movieTower t m i a δ 0 = pre ++ (h, q + δ, [.cup g, .cap g]) :: post) ∧
    ∃ (pre post : List TowerStage) (h q : ℤ) (g : ℕ), pre.length = junctionPosition (M.point i).1 ∧
      M.colourTower t (Function.update m i (m i + 2)) = pre ++ (h, q, []) :: post ∧
      M.movieTower t m i a δ (M.path i).length =
        pre ++ (h, q + δ, [.cap g, .cup g]) :: post := by
  intro r u v T M t m i a δ
  obtain ⟨pre, post, h, q, hl, -, e, e'⟩ := exists_circle_cut M t m i a δ
  obtain ⟨pre', post', h', q', hl', -, f, f'⟩ := exists_gap_cut M t m i a δ le_rfl
  exact ⟨⟨pre, post, h, q, _, hl, e, e'⟩, pre', post', h', q', _, hl', f, f'⟩

/-- **The diagrams of the movie are isotopic**: its stages fit together between the ends of the
tangle, and isotopies of a segment after another join its diagrams. -/
theorem annulusTower_isotopic : ∀ (k : Type) [CommRing k] (r : ℕ) (u v : List Bool)
    (T : FramedTangle r u v) (M : TangleMarking T) (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r)
    (a : ℕ) (δ : ℤ), a ≤ m i → ∃ (h : ∀ p, towerAfter u.length (M.movieTower t m i a δ p) =
      v.length) (φ : ∀ p, towerObj k u.length _ (h 0) ≅ towerObj k u.length _ (h p)),
      IsStretching (M.path i) h φ :=
  fun k _ _ _ _ _ M t m i _ δ ha =>
    ⟨_, exists_isStretching M t m i k ha δ (towerAfter_movieTower M t m i ha δ)⟩

/-- Multiples of one vector. -/
theorem eq_smul_of_eq_smul {k M : Type*} [Field k] [AddCommGroup M] [Module k M] {x y z : M}
    {c d : k} (hc : x = c • z) (hd : y = d • z) (h : c ≠ 0) : y = (d * c⁻¹) • x := by
  rw [hc, hd, smul_smul, mul_assoc, inv_mul_cancel₀ h, mul_one]

/-- Discs between two words without crossings span the maps of their degree. -/
theorem exists_isDiscMap_span (k : Type) [Field k] {n : ℕ} {w w' : List PlanarPiece} {q q' : ℤ}
    (hp : IsPlanarWord n n w) (hp' : IsPlanarWord n n w') {D D' : TemperleyLiebB.Diagram n n}
    {l l' : ℕ}
    (hs : HasSmoothing k n w D l) (hs' : HasSmoothing k n w' D' l')
    (ha : IsApart (q - q') D l D' l') :
    ∃ f : (castTop hp.after (towerComplex k n [(0, q, w)])).1 ⟶
        (castTop hp'.after (towerComplex k n [(0, q', w')])).1,
      IsDiscMap f ∧ (tangleClass k (n + n)).map f ≠ 0 ∧
        ∀ g, ∃ c : k, (tangleClass k (n + n)).map g = c • (tangleClass k (n + n)).map f := by
  have h₁ := summandData_stage hp.fits hs 0 q hp.after
  have h₂ := summandData_stage hp'.fits hs' 0 q' hp'.after
  obtain ⟨f, hf⟩ := exists_isDiscMap h₁ h₂ ha
  have hf0 := hf.map_ne_zero h₁ h₂
  have ht : IsTopPair (planarObj k hp q) (planarObj k hp' q') := isTopPair_planarObj hs hs' ha rfl
  refine ⟨f, hf, hf0, fun g => ?_⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_topClass 0 ht (toHtpy.map f)
  obtain ⟨d, hd⟩ := exists_eq_smul_topClass 0 ht (toHtpy.map g)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hf0 (hc.trans (zero_smul k _))
  exact ⟨d * c⁻¹, eq_smul_of_eq_smul hc hd hc0⟩

/-- **The saddle** from a cap below a cup to straight strands, one shift higher. -/
theorem exists_isDiscMap_saddle (k : Type) [Field k] (q : ℤ) :
    ∃ f : (towerComplex k 2 [(0, q, [.cap 0, .cup 0])]).1 ⟶ (towerComplex k 2 [(0, q + 1, [])]).1,
      IsDiscMap f ∧ (tangleClass k 4).map f ≠ 0 ∧
        ∀ g, ∃ c : k, (tangleClass k 4).map g = c • (tangleClass k 4).map f := by
  have hp : IsPlanarWord 2 2 [.cap 0, .cup 0] :=
    ⟨by simp [Fits, PlanarPiece.after, PlanarPiece.place, PlanarPiece.ins], rfl, rfl⟩
  have h₁ : HasSmoothing k 2 [] (TemperleyLiebB.Diagram.id 2) 0 := HasSmoothing.nil 2
  have h₂ : HasSmoothing k 2 ([] ++ [.cap 0, .cup 0]) _ 0 :=
    (HasSmoothing.cap (k := k) (n := 0) (i := 0) le_rfl).snoc_cup (i := 0) (le_refl 0)
  have ha := (h₁.isApart_saddle_above (m := 0) (j := 0) le_rfl h₂).symm
  exact exists_isDiscMap_span k hp (isPlanarWord_nil 2) h₂ h₁
    (by rwa [show q - (q + 1) = -1 by ring])

/-- **The birth** of a circle, one shift lower. -/
theorem exists_isDiscMap_birth (k : Type) [Field k] (q : ℤ) :
    ∃ f : (towerComplex k 0 [(0, q, [])]).1 ⟶ (towerComplex k 0 [(0, q - 1, [.cup 0, .cap 0])]).1,
      IsDiscMap f ∧ (tangleClass k 0).map f ≠ 0 ∧
        ∀ g, ∃ c : k, (tangleClass k 0).map g = c • (tangleClass k 0).map f :=
  exists_isDiscMap_span k (isPlanarWord_nil 0) (isPlanarWord_circle le_rfl) (HasSmoothing.nil 0)
    (hasSmoothing_circle le_rfl)
    (by simpa using isApart_birth (TemperleyLiebB.Diagram.id 0) 0 1)

/-- **The zero map is no birth.** -/
theorem not_isMorseMove_zero : ∀ (k : Type) [CommRing k] [Nontrivial k] (q : ℤ),
    ¬ IsMorseMove (k := k) (n := 0) (b := 0) 0 [] [.cup 0, .cap 0] (S := [(0, q, [])])
      (S' := [(0, q - 1, [.cup 0, .cap 0])]) (hS := rfl) (hS' := rfl) 0 := by
  rintro k _ _ q ⟨pre, post, x, x', h, Ψ, hl, -, -, hΨ, hf⟩
  obtain rfl := List.length_eq_zero_iff.1 hl
  obtain ⟨-, e, e', -⟩ := isLocalMove_iff.1 hf
  simp only [List.nil_append, List.cons_append, List.cons.injEq] at e e'
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨rfl, -⟩ := e'
  have h₁ := summandData_stage (k := k) (isPlanarWord_nil 0).fits (HasSmoothing.nil 0) 0 q rfl
  have h₂ := summandData_stage (k := k) (isPlanarWord_circle (m := 0) le_rfl).fits
    (hasSmoothing_circle le_rfl) 0 (q - 1) rfl
  refine hΨ.map_ne_zero h₁ h₂ ?_
  obtain ⟨e₁, e₂, h₃, h₄, e⟩ := hf
  exact (congrArg toHtpy.map ((Category.id_comp _).trans (Category.comp_id _))).symm.trans
    (((Category.id_comp _).trans (Category.comp_id _)).symm.trans e.symm)

/-- **Annuli are born and die between all parallels** of every component of a tangle: before,
between and after them, and at no other places. -/
theorem exists_isAnnulus : ∀ (k : Type) [CommRing k] [Nontrivial k] (r : ℕ) (u v : List Bool)
    (T : FramedTangle r u v) (M : TangleMarking T) (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r)
    (a : ℕ) (hX : towerAfter u.length (M.colourTower t m) = v.length) hY,
    ((∃ f, IsAnnulusBirth (k := k) M t t m (Function.update m i (m i + 2)) i a hX hY f) ↔
      a ≤ m i) ∧
    ((∃ f, IsAnnulusDeath (k := k) M t t (Function.update m i (m i + 2)) m i a hY hX f) ↔
      a ≤ m i) :=
  fun k _ _ _ _ _ _ M t m i _ hX hY =>
    ⟨⟨fun ⟨_, h⟩ => h.1, fun h => exists_isAnnulusBirth M t m i k h hX hY⟩,
      fun ⟨_, h⟩ => h.1, fun h => exists_isAnnulusDeath M t m i k h hY hX⟩

/-- **The maps of an annulus born are the multiples of one by units.** -/
theorem isAnnulusBirth_iff_unit : ∀ (k : Type) [Field k] (r : ℕ) (u v : List Bool)
    (T : FramedTangle r u v) (M : TangleMarking T) (t t' : Fin r → ℤ) (m m' : Fin r → ℕ)
    (i : Fin r) (a : ℕ) (hX : towerAfter u.length (M.colourTower t m) = v.length) hY f f',
    IsAnnulusBirth (k := k) M t t' m m' i a hX hY f →
    (IsAnnulusBirth M t t' m m' i a hX hY f' ↔ ∃ c : kˣ, f' = (c : k) • f) :=
  fun k _ r u v T M t t' m m' i a hX hY f f' h => ⟨fun h' => h'.exists_unit h, by
    rintro ⟨c, rfl⟩
    exact isAnnulusBirth_smul h c⟩

/-- **The maps of an annulus dying are the multiples of one by units.** -/
theorem isAnnulusDeath_iff_unit : ∀ (k : Type) [Field k] (r : ℕ) (u v : List Bool)
    (T : FramedTangle r u v) (M : TangleMarking T) (t' t : Fin r → ℤ) (m' m : Fin r → ℕ)
    (i : Fin r) (a : ℕ) (hY : towerAfter u.length (M.colourTower t' m') = v.length) hX f f',
    IsAnnulusDeath (k := k) M t' t m' m i a hY hX f →
    (IsAnnulusDeath M t' t m' m i a hY hX f' ↔ ∃ c : kˣ, f' = (c : k) • f) :=
  fun k _ r u v T M t' t m' m i a hY hX f f' h => ⟨fun h' => h'.exists_unit h, by
    rintro ⟨c, rfl⟩
    exact isAnnulusDeath_smul h c⟩

/-- **An annulus that dies where it was born, or one place beside it, multiplies by a unit**: there
are such annuli, and they form a torus or a cylinder. -/
theorem isAnnulus_comp : ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (u v : List Bool)
    (T : FramedTangle r u v) (M : TangleMarking T) (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r)
    (a a' : ℕ), a' = a ∨ a' = a + 1 ∨ a = a' + 1 → a ≤ m i → a' ≤ m i →
    ∀ (hX : towerAfter u.length (M.colourTower t m) = v.length) hY,
    (∃ f, IsAnnulusBirth (k := k) M t t m (Function.update m i (m i + 2)) i a hX hY f) ∧
    (∃ g, IsAnnulusDeath (k := k) M t t (Function.update m i (m i + 2)) m i a' hY hX g) ∧
    ∀ f g, IsAnnulusBirth (k := k) M t t m (Function.update m i (m i + 2)) i a hX hY f →
    IsAnnulusDeath (k := k) M t t (Function.update m i (m i + 2)) m i a' hY hX g →
      ∃ c : kˣ, f ≫ g = (c : k) • 𝟙 _ := by
  intro k _ _ r u v T M t m i a a' h ha ha' hX hY
  refine ⟨exists_isAnnulusBirth M t m i k ha hX hY, exists_isAnnulusDeath M t m i k ha' hY hX,
    fun f g hf hg => ?_⟩
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hf.1
  obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le hg.1
  have h₁ : a + DottedTLGen.cup.dom + b = m i := hb.symm
  have h₂ : a + DottedTLGen.cup.cod + b = Function.update m i (m i + 2) i := by
    rw [Function.update_self, hb]
    exact Nat.add_right_comm a 2 b
  have h₃ : a' + DottedTLGen.cap.dom + b' = Function.update m i (m i + 2) i := by
    rw [Function.update_self, hb']
    exact Nat.add_right_comm a' 2 b'
  have h₄ : a' + DottedTLGen.cap.cod + b' = m i := hb'.symm
  have h₀ : (0 : ℤ) = t i - t i := (sub_self _).symm
  have key : ∀ c : k, c ≠ 0 → ShiftedDottedTL.gen (k := k) .cup a b h₁ h₂ h₀ ≫
      ShiftedDottedTL.gen .cap a' b' h₃ h₄ h₀ = c • 𝟙 _ → ∃ c : kˣ, f ≫ g = (c : k) • 𝟙 _ := by
    intro c hc e
    obtain ⟨x, hx⟩ := M.exists_unit_comp_isGenMap (g := .cup) (g' := .cap) h₁ h₂ h₀
      (fun j hj => ⟨rfl, (Function.update_of_ne hj ..).symm⟩) h₃ h₄ h₀ e
      (isAnnulusBirth_iff.1 hf) (isAnnulusDeath_iff.1 hg)
    exact ⟨x * Units.mk0 c hc, hx⟩
  rcases h with rfl | rfl | rfl
  · exact key 2 two_ne_zero
      (Subtype.ext (DottedTL.cup_cap_self rfl (by omega) h₁ h₂ h₃ h₄))
  · refine key 1 one_ne_zero ?_
    rw [one_smul]
    exact Subtype.ext (DottedTL.cup_cap_left rfl (by omega) h₁ h₂ h₃ h₄)
  · refine key 1 one_ne_zero ?_
    rw [one_smul]
    exact Subtype.ext (DottedTL.cup_cap_right rfl (by omega) h₁ h₂ h₃ h₄)

/-- The maps of dots and annuli at a marking are the values of one functor, up to units. -/
theorem exists_values (k : Type) [Field k] [CharZero k] {r : ℕ} {u v : List Bool}
    {T : FramedTangle r u v} (M : TangleMarking T) :
    ∃ (Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length))
      (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ M.cableObj k t m), LinearInEach Φ ∧
      ∀ (i : Fin r) (g : DottedTLGen) (a b : ℕ) {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
        (hn : a + g.dom + b = m i) (hm : a + g.cod + b = m' i) (hd : g.degree = t i - t' i)
        (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j) (f : M.cableObj k t m ⟶ M.cableObj k t' m'),
        M.IsGenMap g i a t t' m m' f → ∃ x : kˣ, (g = .dot → x = 1) ∧ f = (x : k) •
          ((e t m).inv ≫ Φ.map (ShiftedDottedTL.genAt i g a b hn hm hd ho) ≫ (e t' m').hom) := by
  obtain ⟨Φ, e, hΦ, he⟩ := M.exists_satellite_of_gen (gen := (M.soloFamily k).gen)
    (fun i g a b {_ _ _ _} hn hm hd ho => M.isGenMap_soloFamily k i g a b hn hm hd ho)
    (M.soloFamily_keepsLaws k).toHomotopy
  refine ⟨Φ, e, hΦ.1, fun i g a b t t' m m' hn hm hd ho f hf => ?_⟩
  obtain rfl : t' = Function.update t i (t i - g.degree) := funext fun l => by
    rcases eq_or_ne l i with rfl | h
    · simp [hd]
    · simp [h, (ho l h).1]
  obtain rfl : m' = Function.update m i (a + g.cod + b) := funext fun l => by
    rcases eq_or_ne l i with rfl | h
    · simp [hm]
    · simp [h, (ho l h).2]
  obtain ⟨f', hf', e'⟩ := he g t m i a b hn
  obtain ⟨x, hx₁, hx⟩ := M.exists_unit_of_isGenMap g hn hm hd ho hf hf'
  refine ⟨x, hx₁, ?_⟩
  rw [ShiftedDottedTL.genAt_eq_tupleGen, e', hx]
  simp

/-- **A dot on one of two parallels that bound an annulus may as well be on the other.** -/
theorem isAnnulusBirth_dot : ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (u v : List Bool)
    (T : FramedTangle r u v) (M : TangleMarking T) (t : Fin r → ℤ) (m m' : Fin r → ℕ) (i : Fin r)
    (a : ℕ) (hX : towerAfter u.length (M.colourTower t m) = v.length) hY hZ f D D',
    IsAnnulusBirth (k := k) M t t m m' i a hX hY f →
    IsDotMap (M.markedStrand m' i a) (junctionPosition (M.point i).1) (M.colourTower t m')
      (M.colourTower (Function.update t i (t i - 2)) m') hY hZ D →
    IsDotMap (M.markedStrand m' i (a + 1)) (junctionPosition (M.point i).1) (M.colourTower t m')
      (M.colourTower (Function.update t i (t i - 2)) m') hY hZ D' → f ≫ D = f ≫ D' := by
  intro k _ _ r u v T M t m m' i a hX hY hZ f D D' hf hD hD'
  obtain ⟨Φ, e, -, he⟩ := exists_values k M
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hf.1
  have hm : m' i = m i + 2 := by rw [hf.2.2.1, Function.update_self]
  have ho : ∀ j, j ≠ i → m j = m' j := fun j hj => by rw [hf.2.2.1, Function.update_of_ne hj]
  have h₁ : a + DottedTLGen.cup.dom + b = m i := hb.symm
  have h₂ : a + DottedTLGen.cup.cod + b = m' i := by
    simp only [DottedTLGen.cod]
    omega
  have h₃ : a + DottedTLGen.dot.dom + (b + 1) = m' i := by
    simp only [DottedTLGen.dom]
    omega
  have h₄ : a + 1 + DottedTLGen.dot.dom + b = m' i := by
    simp only [DottedTLGen.dom]
    omega
  have hd : DottedTLGen.dot.degree = t i - Function.update t i (t i - 2) i := by
    simp [DottedTLGen.degree]
  have ho' : ∀ j, j ≠ i → t j = Function.update t i (t i - 2) j ∧ m' j = m' j :=
    fun j hj => ⟨(Function.update_of_ne hj ..).symm, rfl⟩
  have hd₀ : DottedTLGen.cup.degree = t i - t i := (sub_self _).symm
  obtain ⟨x, -, hx⟩ := he i .cup a b h₁ h₂ hd₀ (fun j hj => ⟨rfl, ho j hj⟩) f
    (isAnnulusBirth_iff.1 hf)
  obtain ⟨y, hy, hy'⟩ := he i .dot a (b + 1) h₃ h₃ hd ho' D hD
  obtain ⟨z, hz, hz'⟩ := he i .dot (a + 1) b h₄ h₄ hd ho' D' hD'
  rw [hx, hy', hz', hy rfl, hz rfl]
  simp only [Units.val_one, one_smul, Linear.smul_comp, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (Φ.map _), ← Φ.map_comp, ← Category.assoc (Φ.map _), ← Φ.map_comp]
  congr 4
  funext l
  change ShiftedDottedTL.genAt i _ _ _ _ _ _ _ l ≫ ShiftedDottedTL.genAt i _ _ _ _ _ _ _ l =
    ShiftedDottedTL.genAt i _ _ _ _ _ _ _ l ≫ ShiftedDottedTL.genAt i _ _ _ _ _ _ _ l
  rcases eq_or_ne l i with rfl | h
  · rw [ShiftedDottedTL.genAt_self l .cup a b h₁ h₂ hd₀,
      ShiftedDottedTL.genAt_self l .dot a (b + 1) h₃ h₃ hd ho',
      ShiftedDottedTL.genAt_self l .dot (a + 1) b h₄ h₄ hd ho']
    exact Subtype.ext (DottedTL.dot_slide_cup rfl rfl rfl rfl h₃ h₃ h₄ h₄ h₁ h₂)
  · rw [ShiftedDottedTL.genAt_other i .dot a (b + 1) h₃ h₃ hd ho' h,
      ShiftedDottedTL.genAt_other i .dot (a + 1) b h₄ h₄ hd ho' h]

/-- The cables of a circle are not zero. -/
theorem circleTower_ne_zero {k : Type} [CommRing k] [Nontrivial k] {T : FramedTangle 1 [] []}
    (M : TangleMarking T) (hT : T.layers = circleLayers) (t : Fin 1 → ℤ) (m : Fin 1 → ℕ)
    (h : towerAfter 0 (M.colourTower t m) = 0) :
    ¬ IsZero (towerObj k 0 (M.colourTower t m) h) := fun hz => by
  obtain ⟨O, -, ⟨i⟩⟩ := exists_nestedTower_iso (k := k) _ _ (FoamCat.colourTower_circle M hT t m) h
  refine BarNatan.id_shiftedDotted_ne_zero (ShiftedDotted.of k O (-t 0))
    ((map_oneSummandHom_bijective (0 : ℤ)).1 ?_)
  exact (hz.of_iso i.symm).eq_of_src _ _

/-- **The maps of annuli on a circle are not zero.** -/
theorem isAnnulus_circle_ne_zero : ∀ (k : Type) [Field k] [CharZero k] (T : FramedTangle 1 [] [])
    (M : TangleMarking T) (t : Fin 1 → ℤ) (m : Fin 1 → ℕ) (a : ℕ), T.layers = circleLayers →
    ∀ (hX : towerAfter 0 (M.colourTower t m) = 0) hY,
      (∀ f, IsAnnulusBirth (k := k) M t t m (Function.update m 0 (m 0 + 2)) 0 a hX hY f → f ≠ 0) ∧
      ∀ g, IsAnnulusDeath (k := k) M t t (Function.update m 0 (m 0 + 2)) m 0 a hY hX g → g ≠ 0 := by
  intro k _ _ T M t m a hT hX hY
  have h0 := circleTower_ne_zero (k := k) M hT t m hX
  have key : ∀ f g, IsAnnulusBirth (k := k) M t t m (Function.update m 0 (m 0 + 2)) 0 a hX hY f →
      IsAnnulusDeath (k := k) M t t (Function.update m 0 (m 0 + 2)) m 0 a hY hX g → f ≫ g ≠ 0 := by
    intro f g hf hg e
    obtain ⟨-, -, h⟩ := isAnnulus_comp k 1 [] [] T M t m 0 a a (Or.inl rfl) hf.1 hf.1 hX hY
    obtain ⟨c, hc⟩ := h f g hf hg
    exact h0 ((IsZero.iff_id_eq_zero _).2 (((IsUnit.smul_eq_zero c.isUnit).1 (hc.symm.trans e))))
  refine ⟨fun f hf e => ?_, fun g hg e => ?_⟩
  · obtain ⟨g, hg⟩ := (exists_isAnnulus k 1 [] [] T M t m 0 a hX hY).2.2 hf.1
    exact key f g hf hg (by rw [e, zero_comp])
  · obtain ⟨f, hf⟩ := (exists_isAnnulus k 1 [] [] T M t m 0 a hX hY).1.2 hg.1
    exact key f g hf hg (by rw [e, comp_zero])

/-- **Annuli born before and after a parallel of a circle have different maps**, even up to
scalars. -/
theorem isAnnulusBirth_place : ∀ (k : Type) [Field k] [CharZero k] (T : FramedTangle 1 [] [])
    (M : TangleMarking T) (t : Fin 1 → ℤ) (m m' : Fin 1 → ℕ) (a : ℕ), T.layers = circleLayers →
    ∀ (hX : towerAfter 0 (M.colourTower t m) = 0) hY f f',
      IsAnnulusBirth (k := k) M t t m m' 0 a hX hY f →
      IsAnnulusBirth (k := k) M t t m m' 0 (a + 1) hX hY f' → ∀ c : k, f' ≠ c • f := by
  rintro k _ _ T M t m m' a hT hX hY f f' hf hf' c rfl
  have h0 : 𝟙 (M.cableObj k t m) ≠ 0 := fun h =>
    circleTower_ne_zero (k := k) M hT t m hX ((IsZero.iff_id_eq_zero _).2 h)
  obtain ⟨Φ, e, hΦ, he⟩ := exists_values k M
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hf'.1
  have hm : m' 0 = m 0 + 2 := by rw [hf.2.2.1, Function.update_self]
  have ho : ∀ j : Fin 1, j ≠ 0 → t j = t j ∧ m j = m' j := fun j hj =>
    absurd (Subsingleton.elim j 0) hj
  have ho' : ∀ j : Fin 1, j ≠ 0 → t j = t j ∧ m' j = m j := fun j hj =>
    absurd (Subsingleton.elim j 0) hj
  have hd : DottedTLGen.cup.degree = t 0 - t 0 := (sub_self _).symm
  have hd' : DottedTLGen.cap.degree = t 0 - t 0 := (sub_self _).symm
  have h₁ : a + DottedTLGen.cup.dom + (b + 1) = m 0 := by simp only [DottedTLGen.dom]; omega
  have h₂ : a + DottedTLGen.cup.cod + (b + 1) = m' 0 := by simp only [DottedTLGen.cod]; omega
  have h₃ : a + 1 + DottedTLGen.cup.dom + b = m 0 := by simp only [DottedTLGen.dom]; omega
  have h₄ : a + 1 + DottedTLGen.cup.cod + b = m' 0 := by simp only [DottedTLGen.cod]; omega
  obtain ⟨x, -, hx⟩ := he 0 .cup a (b + 1) h₁ h₂ hd ho f (isAnnulusBirth_iff.1 hf)
  obtain ⟨y, -, hy⟩ := he 0 .cup (a + 1) b h₃ h₄ hd ho _ (isAnnulusBirth_iff.1 hf')
  have key : ∀ (a' b' : ℕ) (h₅ : a' + DottedTLGen.cap.dom + b' = m' 0)
      (h₆ : a' + DottedTLGen.cap.cod + b' = m 0) (p q : k),
      ShiftedDottedTL.gen (k := k) .cup a (b + 1) h₁ h₂ hd ≫
        ShiftedDottedTL.gen .cap a' b' h₅ h₆ hd' = p • 𝟙 _ →
      ShiftedDottedTL.gen (k := k) .cup (a + 1) b h₃ h₄ hd ≫
        ShiftedDottedTL.gen .cap a' b' h₅ h₆ hd' = q • 𝟙 _ → c * x * p = y * q := by
    intro a' b' h₅ h₆ p q hp hq
    have e₁ := hΦ.map_genAt_comp h₁ h₂ hd ho h₅ h₆ hd' ho' p hp
    have e₂ := hΦ.map_genAt_comp h₃ h₄ hd ho h₅ h₆ hd' ho' q hq
    have e₃ := congrArg (· ≫ (e t m').inv ≫
      Φ.map (ShiftedDottedTL.genAt 0 .cap a' b' h₅ h₆ hd' ho') ≫ (e t m).hom) hy
    rw [hx] at e₃
    simp only [Linear.smul_comp, Category.assoc, Iso.hom_inv_id_assoc] at e₃
    rw [← Category.assoc (Φ.map _), ← Φ.map_comp, e₁, ← Category.assoc (Φ.map _), ← Φ.map_comp,
      e₂] at e₃
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id, smul_smul]
      at e₃
    exact (mul_assoc c (x : k) p).trans (smul_left_injective k h0 e₃)
  have h₅ : a + DottedTLGen.cap.dom + (b + 1) = m' 0 := h₂
  have h₆ : a + DottedTLGen.cap.cod + (b + 1) = m 0 := h₁
  have h₇ : a + 1 + DottedTLGen.cap.dom + b = m' 0 := h₄
  have h₈ : a + 1 + DottedTLGen.cap.cod + b = m 0 := h₃
  have k₁ := key a (b + 1) h₅ h₆ 2 1 (Subtype.ext (DottedTL.cup_cap_self rfl rfl h₁ h₂ h₅ h₆))
    (by rw [one_smul]; exact Subtype.ext (DottedTL.cup_cap_right rfl rfl h₃ h₄ h₅ h₆))
  have k₂ := key (a + 1) b h₇ h₈ 1 2
    (by rw [one_smul]; exact Subtype.ext (DottedTL.cup_cap_left rfl rfl h₁ h₂ h₇ h₈))
    (Subtype.ext (DottedTL.cup_cap_self rfl rfl h₃ h₄ h₇ h₈))
  have h3 : (3 : k) * y = 0 := by linear_combination k₁ - 2 * k₂
  exact (mul_ne_zero three_ne_zero y.ne_zero) h3

/-- **Every framed tangle has one satellite functor up to isomorphism** in every normalisation,
whatever the marks, and it depends on the tangle only up to framed isotopy. -/
theorem isSatelliteFunctor_exists_unique : ∀ (k : Type) [Field k] [CharZero k] (r : ℕ)
    (u v : List Bool) (T T' : FramedTangle r u v) (ν : Option (ℤ → ℤ × ℤ)), T.IsFramedIsotopic T' →
    (∃ Φ, IsSatelliteFunctor (k := k) T Φ ν) ∧
      ∀ Φ Φ', IsSatelliteFunctor (k := k) T Φ ν → IsSatelliteFunctor (k := k) T' Φ' ν →
        Nonempty (Φ ≅ Φ') :=
  fun k _ _ _ _ _ T _ ν h => ⟨exists_isSatelliteFunctor_normalised k T ν,
    fun _ _ => IsSatelliteFunctor.nonempty_iso_normalised h⟩

/-- **The satellite functors of a framed tangle** in a normalisation are the functors isomorphic to
one of them. -/
theorem isSatelliteFunctor_iff_iso : ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (u v : List Bool)
    (T : FramedTangle r u v) (ν : Option (ℤ → ℤ × ℤ))
    (Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)),
    IsSatelliteFunctor T Φ ν → (IsSatelliteFunctor T Φ' ν ↔ Nonempty (Φ' ≅ Φ)) :=
  fun _ _ _ _ _ _ T _ _ _ h =>
    ⟨fun h' => h'.nonempty_iso_normalised (.refl T) h, fun ⟨α⟩ => h.of_iso α⟩

/-- **The homology functor of a framed link** is linear in each of its colours, in every
normalisation. -/
theorem exists_multilinearFunctor : ∀ (k : Type) [CommRing k] (r : ℕ) (T : FramedTangle r [] [])
    (Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0) (ν : Option (ℤ → ℤ × ℤ)),
    IsSatelliteFunctor T Φ ν →
    ∃ F : KirbyColour.MultilinearFunctor k r, F.toFunctor = Φ ⋙ tautologicalHomology k := by
  intro k _ r T Φ ν hΦ
  refine ⟨⟨Φ ⋙ tautologicalHomology k, fun i X A B c f g p => ?_⟩, rfl⟩
  let G := (linearCoyoneda k (TangleHomotopyCategory k 0)).obj (Opposite.op ((tangleClass k 0).obj
    (summandKom p.1 (ShiftedDotted.emptyShifted k (-p.2))).1))
  obtain ⟨h₁, h₂⟩ := LinearInEach.comp (Φ := Φ) hΦ.1 G i X
  let F := Prod.sectR X (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ ⋙ G
  have e : F.map (c • f + g) = c • F.map f + F.map g := by rw [F.map_add, F.map_smul]
  exact e

/-- **The functor of cables** to bigraded vector spaces, as the source describes it: it is linear in
each colour, the cables have their homologies as values, and dots and annuli go to the maps that
they induce.  Every such functor is the homology of the satellite functor, for all marks and in
every normalisation. -/
theorem nonempty_iso_cableFunctor : ∀ (k : Type) [Field k] [CharZero k] (r : ℕ)
    (T : FramedTangle r [] []) (Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0)
    (ν : Option (ℤ → ℤ × ℤ)), IsSatelliteFunctor T Φ ν →
    ∀ (F : KirbyColour.MultilinearFunctor k r) (M : TangleMarking T)
      (hM : ∀ t m, towerAfter 0 (M.colourTower t m ν) = 0)
      (η : ∀ t m, F.toFunctor.obj (powerTuple k t m) ≅
        (tautologicalHomology k).obj (towerObj k 0 (M.colourTower t m ν) (hM t m))),
      (∀ (g : DottedTLGen) (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r) (a b : ℕ)
        (hn : a + g.dom + b = m i), ∃ f, M.IsGeneratorMap g t _ m _ i a (hM t m) (hM _ _) f ∧
          F.toFunctor.map (tupleGen g t m i a b hn) ≫ (η _ _).hom =
            (η t m).hom ≫ (tautologicalHomology k).map f) →
      Nonempty (F.toFunctor ≅ Φ ⋙ tautologicalHomology k) :=
  fun _ _ _ _ _ _ _ hΦ F M hM η hη => FurtherNotions.SatelliteHomology.nonempty_iso hΦ F M hM η hη

/-- **The homology of the round circle** is the polynomial representation. -/
theorem nonempty_iso_unknotFunctor : ∀ (k : Type) [Field k] [CharZero k] (T : FramedTangle 1 [] [])
    (Φ : (Fin 1 → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0),
    T.layers = circleLayers → IsSatelliteFunctor T Φ → Nonempty (Φ ⋙ tautologicalHomology k ≅
      (KirbyColour.unknotFunctor (k := k)).toFunctor) := by
  rintro k _ _ T Φ hT ⟨hΦ, M, hM, e, H⟩
  exact FoamCat.nonempty_iso_unknotFunctor M hT hM e
    (fun t m a b hn => let ⟨f, hf, p⟩ := H .dot t m 0 a b hn
      ⟨f, hf, by rw [← Category.assoc, Iso.eq_comp_inv, p]⟩) hΦ

/-- **A straight strand has the constant functor as satellite functor.** -/
theorem exists_isSatelliteFunctor_strand (k : Type) [CommRing k] :
    ∃ (T : FramedTangle 0 [true] [true])
      (Φ : (Fin 0 → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 2),
      T.layers = [] ∧ IsSatelliteFunctor T Φ := by
  obtain ⟨T, hT⟩ : ∃ T : FramedTangle 0 [true] [true], T.layers = [] :=
    ⟨⟨[], rfl, fun i => i.elim0, not_isCycle_of_forall (by decide)⟩, rfl⟩
  let M : TangleMarking T := ⟨fun i => i.elim0, fun i => i.elim0⟩
  have hM : ∀ t m, towerAfter [true].length (M.colourTower t m) = [true].length :=
    M.towerAfter_colourTower
  have e₀ : ∀ t m, M.colourTower t m = [(0, 0, [])] := fun t m => by
    simp [M.colourTower_eq, levelTower, levelStages, junctionStage, junctionBalance, oddCrossings,
      belowMultiplicities, aboveMultiplicities, TangleMarking.levelShift, levelWord, hT,
      junctionWord, cableBase]
  exact ⟨T, (Functor.const _).obj (towerObj k 1 [(0, 0, [])] rfl), hT, fun i => i.elim0, M, hM,
    fun t m => eqToIso (towerObj_congr (e₀ t m).symm rfl (hM t m)), fun _ _ _ i => i.elim0⟩

/-- **The zero functor is not the satellite functor of a straight strand.** -/
theorem not_isSatelliteFunctor_strand : ∀ (k : Type) [CommRing k] [Nontrivial k]
    (T : FramedTangle 0 [true] [true])
    (Φ : (Fin 0 → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 2),
    T.layers = [] → (∀ X, IsZero (Φ.obj X)) → ¬ IsSatelliteFunctor T Φ := by
  intro k _ _ T Φ hT hΦ
  rintro ⟨-, M, hM, e, -⟩
  have e₀ : M.colourTower Fin.elim0 Fin.elim0 = [(0, 0, [])] := by
    simp [M.colourTower_eq, levelTower, levelStages, junctionStage, junctionBalance, oddCrossings,
      belowMultiplicities, aboveMultiplicities, TangleMarking.levelShift, levelWord, hT,
      junctionWord, cableBase]
  refine straight_ne_zero (k := k) 1 0 0 ?_
  exact ((hΦ _).of_iso (e Fin.elim0 Fin.elim0).symm).of_iso
    (eqToIso (towerObj_congr e₀.symm rfl (hM _ _)))

/-- **The unknot, as in the source's example**: a satellite functor of the round circle takes the
colour `q^t cⁿ` to the unlink of `n` circles in homological degree zero, shifted by `-t`. -/
theorem circle_value : ∀ (k : Type) [CommRing k] [Nontrivial k] (T : FramedTangle 1 [] [])
    (Φ : (Fin 1 → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0),
    T.layers = circleLayers → IsSatelliteFunctor T Φ → ∀ (t : ℤ) (n : ℕ),
    ∃ O : Smoothing (0 + 0), O.loopCount = n ∧ Nonempty (Φ.obj (powerTuple k ![t] ![n]) ≅
      (tangleClass k (0 + 0)).obj (summandKom 0 (ShiftedDotted.of k O (-t))).1) := by
  rintro k _ _ T Φ hT ⟨-, M, hM, e, -⟩ t n
  obtain ⟨O, hO, ⟨i⟩⟩ := exists_nestedTower_iso (k := k) _ _
    (FoamCat.colourTower_circle M hT ![t] ![n]) (hM _ _)
  exact ⟨O, hO, ⟨e ![t] ![n] ≪≫ i⟩⟩

/-- **With nothing off, the satellites are the complexes of the directed cables**, in Khovanov's
degrees: the colours `cᵐ` of the components go to that of `m` parallels. -/
theorem khovanov_value : ∀ (k : Type) [CommRing k] (r : ℕ) (u v : List Bool)
    (T : FramedTangle r u v)
    (Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)),
    IsSatelliteFunctor T Φ (some 0) → ∀ (m : Fin r → ℕ)
      (h : towerAfter u.length (cableTower T m) = v.length),
        Nonempty (Φ.obj (powerTuple k 0 m) ≅ towerObj k u.length (cableTower T m) h) := by
  rintro k _ r u v T Φ ⟨-, M, hM, e, -⟩ m h
  exact ⟨e 0 m ≪≫ eqToIso (towerObj_congr (colourTower_khovanov r u v T M m) (hM 0 m) h)⟩

/-- **Without closed components** the functor that is constant at Khovanov's complex of the directed
tangle is the satellite functor with nothing off. -/
theorem isSatelliteFunctor_arcs : ∀ (k : Type) [CommRing k] (u v : List Bool)
    (T : FramedTangle 0 u v) (h : towerAfter u.length (cableTower T ![]) = v.length),
    IsSatelliteFunctor T ((Functor.const _).obj (towerObj k u.length (cableTower T ![]) h))
      (some 0) := by
  intro k _ u v T h
  let M : TangleMarking T := ⟨fun i => i.elim0, fun i => i.elim0⟩
  have e₀ : ∀ t m, M.colourTower t m (some 0) = cableTower T ![] := fun t m => by
    rw [Subsingleton.elim t 0, Subsingleton.elim m ![]]
    exact colourTower_khovanov 0 u v T M ![]
  exact ⟨fun i => i.elim0, M, fun t m => (congrArg (towerAfter u.length) (e₀ t m)).trans h,
    fun t m => eqToIso (towerObj_congr (e₀ t m).symm h _), fun _ _ _ i => i.elim0⟩

/-- A satellite functor of a circle takes no power to zero. -/
theorem circle_power_ne_zero : ∀ (k : Type) [CommRing k] [Nontrivial k]
    (T : FramedTangle 1 [] []) (Φ : (Fin 1 → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0),
    T.layers = circleLayers → IsSatelliteFunctor T Φ → ∀ (t : Fin 1 → ℤ) (m : Fin 1 → ℕ),
      ¬ IsZero (Φ.obj (powerTuple k t m)) := by
  rintro k _ _ T Φ hT ⟨-, M, hM, e, -⟩ t m hΦ
  exact circleTower_ne_zero M hT t m (hM t m) (hΦ.of_iso (e t m).symm)

/-- **The zero functor is not the satellite functor of a circle.** -/
theorem not_isSatelliteFunctor_circle : ∀ (k : Type) [CommRing k] [Nontrivial k]
    (T : FramedTangle 1 [] []) (Φ : (Fin 1 → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0),
    T.layers = circleLayers → (∀ X, IsZero (Φ.obj X)) → ¬ IsSatelliteFunctor T Φ :=
  fun k _ _ T Φ hT hΦ h => circle_power_ne_zero k T Φ hT h ![0] ![0] (hΦ _)

/-- **Colours are not all killed by satellites**: a circle has an extension of its satellite functor
to colours, and each takes the empty power to a nonzero ind-complex. -/
theorem coloured_circle_ne_zero : ∀ (k : Type) [Field k] [CharZero k]
    (T : FramedTangle 1 [] []), T.layers = circleLayers →
    ∃ (Φ : (Fin 1 → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0)
      (Ψ : (Fin 1 → AnnularColour k) ⥤ Ind (TangleHomotopyCategory k 0)),
      IsSatelliteFunctor T Φ ∧ IsColourExtension (Φ ⋙ Ind.yoneda) Ψ ∧
        ¬ IsZero (Ψ.obj fun _ => (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 0)) := by
  intro k _ _ T hT
  obtain ⟨Φ, hΦ⟩ := exists_isSatelliteFunctor k T
  obtain ⟨Ψ, hΨ⟩ := exists_isColourExtension_of_isSatelliteFunctor hΦ
  refine ⟨Φ, Ψ, hΦ, hΨ, fun h => ?_⟩
  obtain ⟨e⟩ := hΨ.restriction
  have h0 : IsZero (Ind.yoneda.obj (Φ.obj (powerTuple k ![0] ![0]))) := by
    refine h.of_iso ((e.app (powerTuple k ![0] ![0])).symm ≪≫ eqToIso ?_)
    exact congrArg Ψ.obj (funext fun i => by fin_cases i; rfl)
  refine circle_power_ne_zero k T Φ hT hΦ ![0] ![0] ?_
  exact ⟨fun Y => ⟨⟨⟨Ind.yoneda.preimage (h0.to_ _)⟩,
      fun f => Ind.yoneda.map_injective (h0.eq_of_src _ _)⟩⟩,
    fun Y => ⟨⟨⟨Ind.yoneda.preimage (h0.from_ _)⟩,
      fun f => Ind.yoneda.map_injective (h0.eq_of_tgt _ _)⟩⟩⟩

end FoamCat.SatelliteTest

namespace Supplements.SatelliteTest

open Diagram.Layered FoamCat FoamCat.SatelliteTest

/-- The parallels over a row of strands, split at one strand. -/
theorem parallelsOf_split {r : ℕ} (m : Fin r → ℕ) {w : List (TangleStrand r)} {q : ℕ}
    {x : TangleStrand r} (h : w[q]? = some x) :
    parallelsOf m w = parallelsOf m (w.take q) ++ parallelStrands (cableBase m x.1) x ++
      parallelsOf m (w.drop (q + 1)) := by
  obtain ⟨hq, rfl⟩ := List.getElem?_eq_some_iff.1 h
  conv_lhs => rw [← List.take_append_drop q w, List.drop_eq_getElem_cons hq]
  simp only [parallelsOf, List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-- The parallels over a row of strands, by their multiplicities. -/
theorem directedStrands_eq_parallelsOf {r : ℕ} (m : Fin r → ℕ) (w : List (TangleStrand r)) :
    directedStrands w (w.map fun x => cableBase m x.1) = parallelsOf m w := by
  have h := List.zip_map' (f := id) (g := fun y : TangleStrand r => cableBase m y.1) (l := w)
  rw [List.map_id] at h
  rw [directedStrands, parallelsOf, h, List.flatMap_map]
  rfl

/-- Two turnbacks after each other among the parallels of a strand are a directed diagram. -/
theorem exists_isPath_turnbacks {r : ℕ} (P Q : List (TangleStrand r)) (x : TangleStrand r)
    {A B c : ℕ} (hc : c ≤ min A B) (h : B = A + 2 ∨ A = B + 2) :
    ∃ D : List (TangleLayer r), D.map PlanarPiece.ofLayer =
        (if B = A + 2 then [.cup (P.length + c), .cap (P.length + c)]
          else [.cap (P.length + c), .cup (P.length + c)]) ∧
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
        (P ++ parallelStrands A x ++ Q) D (P ++ parallelStrands A x ++ Q) := by
  obtain ⟨D, hD, eD⟩ := exists_isPath_turnback P Q x hc (.inr h)
  obtain ⟨D', hD', eD'⟩ := exists_isPath_turnback P Q x (min_comm A B ▸ hc) (.inr h.symm)
  refine ⟨D ++ D', ?_, isPath_append_layers hD hD'⟩
  rw [List.map_append, eD, eD']
  rcases h with rfl | rfl
  · simp [show A ≠ A + 2 + 2 by omega]
  · simp [show B ≠ B + 2 + 2 by omega]

/-- The tower of a colour with turnbacks at a marked point is directed like the cable. -/
theorem colourTower_modify_directed {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
    (M : TangleMarking T) (t : Fin r → ℤ) (m' m : Fin r → ℕ) (i : Fin r) (a B : ℕ) (ha : a ≤ m i)
    (hB : B = m' i + 2 ∧ m' i = m i ∨ m' i = B + 2 ∧ B = m i) (s : ℕ) (x : TowerStage)
    (hx : ((M.colourTower t m').modify (2 * (M.point i).1) fun x => (x.1, x.2.1,
      if B = m' i + 2 then [.cup (markedPlace M m' i a (m i)), .cap (markedPlace M m' i a (m i))]
        else [.cap (markedPlace M m' i a (m i)), .cup (markedPlace M m' i a (m i))]))[s]? =
          some x) :
    ∃ D : List (TangleLayer r), D.map PlanarPiece.ofLayer = x.word ∧
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
        (parallelsOf m' (levelWord u T.layers (s / 2))) D
        (parallelsOf m' (levelWord u T.layers ((s + 1) / 2))) := by
  rw [List.getElem?_modify] at hx
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
  by_cases h : 2 * (M.point i).1 = s
  · obtain ⟨-, d, hd⟩ := M.exists_point_strand i
    subst h
    rw [if_pos rfl, show 2 * (M.point i).1 / 2 = (M.point i).1 by omega,
      show (2 * (M.point i).1 + 1) / 2 = (M.point i).1 by omega, parallelsOf_split m' hd]
    obtain ⟨D, eD, hD⟩ := exists_isPath_turnbacks
      (parallelsOf m' ((levelWord u T.layers (M.point i).1).take (M.point i).2))
      (parallelsOf m' ((levelWord u T.layers (M.point i).1).drop ((M.point i).2 + 1)))
      (some i, d) (A := m' i) (B := B) (c := if d then min a (m i) else m i - a)
      (by split_ifs <;> omega) (by omega)
    refine ⟨D, eD.trans ?_, hD⟩
    simp [markedPlace, hd, parallelsOf, List.length_flatMap, length_parallelStrands,
      TowerStage.word]
  · rw [if_neg h]
    rw [TangleMarking.colourTower, TangleMarking.addShifts, List.getElem?_mapIdx] at hy
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
    have hw := congrArg (·[s]?) (map_word_normalizedTower none (cableTower T m'))
    simp only [List.getElem?_map, hz, Option.map_some] at hw
    obtain ⟨y, hy', e⟩ := Option.map_eq_some_iff.1 hw.symm
    have hD := cableTower_directed r u v T m' s y hy'
    rw [e] at hD
    exact hD

/-- **The diagrams of the movie of an annulus are directed**: between their stages run parallels of
the strands directed alternately, `A s` of them below the stage `s`, which are those of the cable or
two more, and each stage is a directed diagram between them.  So annuli are oriented. -/
theorem annulusTower_directed : ∀ (r : ℕ) (u v : List Bool) (T : FramedTangle r u v)
    (M : TangleMarking T) (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r) (a : ℕ) (δ : ℤ) (p : ℕ),
    a ≤ m i → ∃ A : ℕ → List ℕ,
      (∀ s, s / 2 ≤ T.layers.length → List.Forall₂
        (fun x n => n = cableBase m x.1 ∨ n = cableBase m x.1 + 2)
        (levelWord u T.layers (s / 2)) (A s)) ∧
      ∀ s x, (M.movieTower t m i a δ p)[s]? = some x →
        ∃ D : List (TangleLayer r), D.map PlanarPiece.ofLayer = x.word ∧
          IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
            (directedStrands (levelWord u T.layers (s / 2)) (A s)) D
            (directedStrands (levelWord u T.layers ((s + 1) / 2)) (A (s + 1))) := by
  intro r u v T M t m i a δ p ha
  have hrow : ∀ m' : Fin r → ℕ, (∀ c, m' c = m c ∨ m' c = m c + 2) → ∀ w : List (TangleStrand r),
      List.Forall₂ (fun x n => n = cableBase m x.1 ∨ n = cableBase m x.1 + 2) w
        (w.map fun x => cableBase m' x.1) := fun m' hm' w => by
    induction w with
    | nil => exact .nil
    | cons x w ih =>
      obtain ⟨_ | c, b⟩ := x
      exacts [.cons (.inl rfl) ih, .cons (hm' c) ih]
  have h2 := M.one_lt_length_path i
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine ⟨fun s => (levelWord u T.layers (s / 2)).map fun x => cableBase m x.1,
      fun s _ => hrow m (fun _ => .inl rfl) _, fun s x hx => ?_⟩
    rw [directedStrands_eq_parallelsOf, directedStrands_eq_parallelsOf]
    refine colourTower_modify_directed M (t - Pi.single i δ) m m i a (m i + 2) ha (.inl ⟨rfl, rfl⟩)
      s x ?_
    rw [← hx, movieTower_zero, if_pos rfl]
  by_cases hl : (M.path i).length ≤ p
  · refine ⟨fun s => (levelWord u T.layers (s / 2)).map fun x => cableBase (addTwo m i) x.1,
      fun s _ => hrow _ (fun c => ?_) _, fun s x hx => ?_⟩
    · by_cases h : c = i
      · subst h; exact .inr (by simp [addTwo])
      · exact .inl (by simp [addTwo, h])
    rw [directedStrands_eq_parallelsOf, directedStrands_eq_parallelsOf]
    refine colourTower_modify_directed M (t - Pi.single i δ) _ m i a (m i) ha
      (.inr ⟨by simp [addTwo], rfl⟩) s x ?_
    rw [← hx, movieTower_last M hl, if_neg (by simp [addTwo]; omega)]
  · have hμ : ∀ s σ, segmentAt T.layers s = some σ → (segmentBase T.layers m s +
        if s ∈ (M.path i).take p then 2 else 0) = cableBase m σ.strand.1 ∨
        (segmentBase T.layers m s + if s ∈ (M.path i).take p then 2 else 0) =
          cableBase m σ.strand.1 + 2 := fun s σ hs => by
      split_ifs <;> simp [segmentBase, hs]
    refine ⟨stageMultiplicities u T.layers (cableBase m) fun s => segmentBase T.layers m s +
      if s ∈ (M.path i).take p then 2 else 0,
      fun s hs => forall₂_stageMultiplicities T.isPath hμ hs, fun s x hx => ?_⟩
    rw [movieTower_of_lt M (by omega) (by omega), TangleMarking.turnbackTower_eq] at hx
    exact exists_isPath_stage T.isPath hμ a _ hx

end Supplements.SatelliteTest

namespace RefinedNotions.SatelliteTest

open CategoryTheory Diagram.Sliced FoamCat FoamCat.SatelliteTest KirbyColour

/-- **The unknot, in diagrams and in space**: for a diagram of the unknot of framing zero the
homology of the satellites is the functor that a functorial `gl₂` homology gives on cables in space,
where an annulus acts by the map of this surface. -/
theorem nonempty_iso_khovanovCabling : ∀ (k : Type) [Field k] [CharZero k]
    (A : Lasagna.Theory.{0} k 2) (K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 3)) 1) (Θ : Knot.Tube K) (F : MultilinearFunctor k 1)
    (T : FramedTangle 1 [] []) (Φ : (Fin 1 → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0),
    A.IsKhRTwo → K.IsotopicB Knot.unknot → (Θ.corePair 0).linkingNumber 0 1 = 0 →
    IsKhovanovCablingFunctor A Θ F → T.IsFramedIsotopic circleLink →
    IsSatelliteFunctor T Φ (some 0) → Nonempty (Φ ⋙ tautologicalHomology k ≅ F.toFunctor) := by
  intro k _ _ A K Θ F T Φ hA hK hΘ hF hT hΦ
  obtain ⟨Φ₀, h₀⟩ := exists_isSatelliteFunctor_normalised k circleLink (some 0)
  obtain ⟨α⟩ := hΦ.nonempty_iso_normalised hT h₀
  obtain ⟨β⟩ := nonempty_iso_khovanovCabling_unknot hA hK hΘ hF rfl
    (by rintro f ⟨rfl⟩; rfl) h₀
  exact ⟨Functor.isoWhiskerRight α _ ≪≫ β⟩

/-- **Every framed link, in diagrams and in space**: every framed link diagram is one of the mirror
image of a framed link in space, and for every such link the homology of the satellites is, on all
surfaces without dots, the functor that a functorial `gl₂` homology gives on cables in space, where
an annulus acts by the map of this surface. -/
theorem nonempty_iso_dotFree : ∀ (k : Type) [Field k] [CharZero k] (r : ℕ)
    (T : FramedTangle r [] []),
    let Link := Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace ℝ (Fin 3)) r
    (∃ (K : Link) (Θ : Knot.Tube K), DrawsMirror T Θ) ∧
      ∀ (K : Link) (Θ : Knot.Tube K), DrawsMirror T Θ →
        ∀ (A : Lasagna.Theory.{0} k 2) (F : MultilinearFunctor k r)
          (Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0),
          A.IsKhRTwo → IsKhovanovCablingFunctor A Θ F →
          IsSatelliteFunctor T Φ (some fun w => (0, w)) → ∀ t : Fin r → ℤ,
            Nonempty (dotFree k t ⋙ Φ ⋙ tautologicalHomology k ≅ dotFree k t ⋙ F.toFunctor) :=
  fun _ _ _ _ T => ⟨exists_tube_drawsMirror T,
    fun _ _ hT _ _ _ hA hF hΦ => nonempty_iso_dotFree_khovanovCabling hA hF hT hΦ⟩

/-- **Cabling in Khovanov homology**: every framed link has, up to isomorphism, one functor of
tuples of objects of the annular Bar-Natan category to bigraded spaces that is linear in each of
them and is the homology of the satellites on the powers of the essential circle. -/
theorem exists_annularFunctor_unique : ∀ (k : Type) [Field k] [CharZero k] (r : ℕ)
    (T : FramedTangle r [] []) (ν : Option (ℤ → ℤ × ℤ)),
    let IsLinear (Kh : (Fin r → AnnularBarNatan k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)) :=
      ∀ i Y p, (Prod.sectR Y (AnnularBarNatan k) ⋙ colourInsert i ⋙ Kh ⋙
        GradedObject.eval p).Additive ∧ (Prod.sectR Y (AnnularBarNatan k) ⋙ colourInsert i ⋙ Kh ⋙
          GradedObject.eval p).Linear k
    let IsCabling (Kh : (Fin r → AnnularBarNatan k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)) :=
      ∀ Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0, IsSatelliteFunctor T Φ ν →
        Nonempty ((Functor.pi fun _ => Mat_.embedding (ShiftedDottedTL k)) ⋙ Kh ≅
          Φ ⋙ tautologicalHomology k)
    ∃ Kh, IsLinear Kh ∧ IsCabling Kh ∧
      ∀ Kh', IsLinear Kh' → IsCabling Kh' → Nonempty (Kh' ≅ Kh) := by
  intro k _ _ r T ν IsLinear IsCabling
  obtain ⟨Kh, h, h'⟩ := exists_annularFunctor k T ν
  obtain ⟨Φ, hΦ⟩ := exists_isSatelliteFunctor_normalised k T ν
  obtain ⟨e⟩ := h' Φ hΦ
  refine ⟨Kh, h, h', fun Kh' hl hc => ?_⟩
  obtain ⟨e'⟩ := hc Φ hΦ
  exact annularFunctor_unique (.refl T) (fun i Y p => (hl i Y p).1) (fun i Y p => (h i Y p).1)
    hΦ hΦ e' e

/-- **The normalisations are shifts**: on the colours whose multiplicities have given parities the
homology in the normalisation `ν` is that with nothing off, moved by what `ν` takes off for the
writhe of the directed cable. -/
theorem nonempty_iso_homology_writhe : ∀ (k : Type) [Field k] [CharZero k] (r : ℕ)
    (T : FramedTangle r [] []) (Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0)
    (ν : ℤ → ℤ × ℤ) (m : Fin r → ℕ), IsSatelliteFunctor T Φ (some 0) →
    IsSatelliteFunctor T Φ' (some ν) →
    let P : ObjectProperty (Fin r → ShiftedDottedTL k) :=
      fun X => ∀ i, Odd (strandNumbers X i) ↔ Odd (m i)
    let d := ν (crossingSum (fun _ _ => True) (cableDiagram T.layers m))
    Nonempty (P.ι ⋙ Φ' ⋙ tautologicalHomology k ≅ P.ι ⋙ Φ ⋙ tautologicalHomology k ⋙
      GradedObject.comap _ fun p => (p.1 + d.1, p.2 - d.2)) := by
  intro k _ _ r T Φ Φ' ν m h h'
  rw [← flatten_cabledLayers]
  exact Satellite.nonempty_iso_homology_writhe h h' m

/-- **The values are the Khovanov homologies of the cables**, for every framed link: the satellite
with nothing off, coloured by the powers `c^(m i)`, has in the bidegree `(i, j)` the homology
`H^{i,-j}` of the cable, a sliced link diagram directed by its parallels, with rational
coefficients. -/
theorem exists_homology_satellite : ∀ (r : ℕ) (T : FramedTangle r [] [])
    (Φ : (Fin r → ShiftedDottedTL ℚ) ⥤ TangleHomotopyCategory ℚ 0) (m : Fin r → ℕ),
    IsSatelliteFunctor T Φ (some 0) →
    let P := toPD (slicedWord 0 ((cableDiagram T.layers m).map PlanarPiece.ofLayer))
    ∃ o : P.Orientation,
      ((Finset.univ.filter fun c : Fin P.numCrossings => P.sign o c = 1).card =
          crossingCount 1 (cableDiagram T.layers m) ∧
        (Finset.univ.filter fun c : Fin P.numCrossings => P.sign o c = -1).card =
          crossingCount (-1) (cableDiagram T.layers m)) ∧
      ∀ i j : ℤ, Nonempty ((tautologicalHomology ℚ).obj (Φ.obj (powerTuple ℚ 0 m)) (i, j) ≃ₗ[ℚ]
        KhovanovB.homology ℚ P o i (-j)) := by
  intro r T Φ m hΦ
  rw [← flatten_cabledLayers]
  exact exists_homology_slicedCable hΦ m

end RefinedNotions.SatelliteTest

end
