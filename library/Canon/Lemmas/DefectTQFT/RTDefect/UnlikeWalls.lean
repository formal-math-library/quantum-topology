/-
A sphere with two closed walls that pass different numbers of punctures.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.SlabWall
import Canon.Lemmas.FurtherTheory.RTDefect.WallDrawing
import Canon.Lemmas.FurtherNotions.RTDefect.LabelStrands

/-!
# Two unlike closed walls

The boundaries of two opposite faces of an octahedron are closed walls with the same label.  The
equator touches one of them in three punctures and the other in two.

## Main definitions

* `DefectTQFT.RTDefect.unlikeDrawing E w`: this drawing for the wall `w`.

## Main results

* `DefectTQFT.RTDefect.exists_label_hom_eq_zero`: zero is a state of every drawn sphere.
* `DefectTQFT.RTDefect.exists_onWall_iff`: the punctures on the two walls.
-/

open CategoryTheory MonoidalCategory TensorCat Finset DefectTQFT.StratifiedComplex
open FurtherTheory.RTDefect

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

/-- The shade of a simplex of the octahedron with the opposite vertices `a` and `a + 3`: the walls
are the boundaries of `0, 2, 4` and `1, 3, 5`. -/
def oppositeShade (s : Finset ℕ) : Option (Σ i, Shade i) :=
  if s.Nonempty ∧ s ⊆ range 6 ∧ ∀ a ∈ s, (a + 3) % 6 ∉ s then
    if evenPart s = ∅ ∨ oddPart s = ∅ then
      if s.card = 3 then some (regionShade false) else some wallShade
    else some (regionShade true)
  else none

/-- The signs: the walls have their faces on the left. -/
def oppositeSign (s : Finset ℕ) : ℤˣ :=
  (if 2 ≤ (evenPart s).card then 1 else -1) * if s = {0, 4} ∨ s = {1, 5} then -1 else 1

/-- Where there is a simplex. -/
theorem isSome_oppositeShade {s : Finset ℕ} :
    (oppositeShade s).isSome ↔ s.Nonempty ∧ s ⊆ range 6 ∧ ∀ a ∈ s, (a + 3) % 6 ∉ s := by
  unfold oppositeShade
  split_ifs with h
  exacts [iff_of_true rfl h, iff_of_true rfl h, iff_of_true rfl h,
    iff_of_false Bool.false_ne_true h]

/-- The shaded octahedron. -/
def oppositeWalls : StratifiedComplex Shade 1 where
  label := oppositeShade
  label_empty := by simp [oppositeShade]
  finite_faces := (range 6).powerset.finite_toSet.subset fun _ hs =>
    mem_powerset.2 (isSome_oppositeShade.1 hs).2.1
  isSome_of_subset s t hs hts ht :=
    have h := isSome_oppositeShade.1 hs
    isSome_oppositeShade.2 ⟨ht, hts.trans h.2.1, fun a ha h' => h.2.2 a (hts ha) (hts h')⟩
  card_le s x hx := by
    have key : ∀ s ∈ (range 6).powerset,
        ((oppositeShade s).all fun x => decide (s.card + 1 ≤ (x.1 : ℕ) + 1)) = true := by
      decide +kernel
    have h := key s (mem_powerset.2 (isSome_oppositeShade.1 (by rw [hx]; rfl)).2.1)
    rw [hx] at h
    simpa using h
  orient := topOrient oppositeShade 1 oppositeSign
  orient_eq_one := topOrient_eq_one _ _ _

/-- Its signs. -/
theorem hasSigns_oppositeWalls : HasSigns oppositeWalls oppositeSign :=
  fun _ ⟨x, hx, hc⟩ => if_pos ⟨x, hx, hc⟩

/-- Its vertices. -/
theorem liesIn_oppositeWalls : LiesIn oppositeWalls (range 6) :=
  fun _ hs => (isSome_oppositeShade.1 hs).2.1

/-- The link of a vertex is the circle around a point of a wall. -/
theorem equivalent_link_oppositeWalls :
    ∀ a < 6, Equivalent (oppositeWalls.link a) (circleModel ((-1) ^ a)) := by
  intro a ha
  refine equivalent_of_cuts (hasSigns_oppositeWalls.link a) (hasSigns_circleModel _)
    (liesIn_oppositeWalls.link a) (liesIn_circleModel _) (l := [((a + 2) % 6, (a + 4) % 6, 6)])
    (l' := [(0, 3, 5)]) ?_ ?_
    [(6, 1), ((a + 2) % 6, 0), ((a + 1) % 6, 5), ((a + 5) % 6, 3), ((a + 4) % 6, 2)] ?_ ?_ ?_
  all_goals revert ha; revert a; decide +kernel

/-- The octahedron is a tetrahedron with two edges cut. -/
theorem equivalent_underlying_oppositeWalls :
    Equivalent oppositeWalls.underlying (interiorModel 1) := by
  refine equivalent_of_cuts (hasSigns_underlying hasSigns_oppositeWalls) (hasSigns_interiorModel 1)
    (liesIn_underlying liesIn_oppositeWalls) (liesIn_interiorModel 1) (l := [])
    (l' := [(0, 2, 8), (4, 6, 10)]) rfl ?_
    [(0, 0), (1, 4), (2, 8), (3, 2), (4, 6), (5, 10)] ?_ ?_ ?_
  all_goals decide +kernel

/-- The octahedron with a vertex `6` between `4` and `5` and a vertex `7` between `2` and `3`. -/
def unlikeWalls : StratifiedComplex Shade 1 :=
  cutEdges oppositeWalls [(4, 5, 6), (2, 3, 7)]

/-- The signs of the top simplices. -/
def unlikeSign : Finset ℕ → ℤˣ :=
  cutSigns oppositeSign [(4, 5, 6), (2, 3, 7)]

theorem hasSigns_unlikeWalls : HasSigns unlikeWalls unlikeSign :=
  hasSigns_oppositeWalls.cutEdges _

/-- Its vertices. -/
theorem liesIn_unlikeWalls : LiesIn unlikeWalls (range 8) := fun s hs =>
  (liesIn_oppositeWalls.cutEdges [(4, 5, 6), (2, 3, 7)] s hs).trans (by decide)

/-- If edges are cut, a smooth surface is still triangulated. -/
theorem isRealisable_cutEdges {L : Fin 4 → Type u} : ∀ {K : StratifiedComplex L 1}
    {l : List (ℕ × ℕ × ℕ)}, canCut K l = true → Supplements.IsRealisable K →
      Supplements.IsRealisable (cutEdges K l)
  | _, [], _, hK => hK
  | K, e :: l, h, hK => by
    simp only [canCut, Bool.and_eq_true, bne_iff_ne, Option.isNone_iff_eq_none] at h
    have hw : e.2.2 ∉ K.vertices := fun hw => by simpa [h.1.1.2] using mem_faces.1 hw
    exact isRealisable_cutEdges (K := K.starEdge e.1 e.2.1 e.2.2) h.2
      (hK.starEdge h.1.1.1 hw (mem_faces.2 h.1.2))

/-- It triangulates a smooth surface. -/
theorem isRealisable_unlikeWalls : Supplements.IsRealisable unlikeWalls :=
  isRealisable_cutEdges (by decide +kernel) (Supplements.isRealisable_of_table
    hasSigns_oppositeWalls liesIn_oppositeWalls 0 3 (fun i => [1, 2, 4, 5].getD i 0) (m := 3)
    (by norm_num) (by decide +kernel))

/-- The marks: the upper row runs through `0, 1, 2` and the lower one through `4, 3`. -/
abbrev unlikeMarks (b : Bool) : List ℕ :=
  if b then [0, 1, 2] else [4, 3]

/-- The vertices before and after a mark in its row. -/
def unlikeRow : ℕ → ℕ × ℕ
  | 0 => (6, 1)
  | 1 => (0, 2)
  | 2 => (1, 7)
  | 3 => (4, 7)
  | _ => (6, 3)

/-- The marks and their rows. -/
theorem unlikeMarks_table : ∀ (b : Bool) (i : Fin (unlikeMarks b).length),
    (unlikeMarks b)[i] < 5 ∧ ((unlikeMarks b)[i] < 3 ↔ b = true) ∧
      [(unlikeRow (unlikeMarks b)[i]).1, (unlikeMarks b)[i], (unlikeRow (unlikeMarks b)[i]).2] <:+:
        6 :: unlikeMarks b ++ [7] := by
  decide

/-- The neighbours of a mark in their order after the one in its row. -/
def unlikeStar : ℕ → List ℕ
  | 0 => [2, 4, 6, 5]
  | 1 => [0, 5, 3, 7]
  | 2 => [4, 0, 1]
  | 3 => [4, 6, 5, 1]
  | _ => [7, 2, 0, 6]

/-- The next vertices in the wall at a mark, in this order. -/
def unlikeEnd (v : ℕ) (second : Bool) : ℕ :=
  (v + if (v < 3 ↔ v % 2 = 0) ↔ second then 4 else 2) % 6

/-- The wall through `0`, `2` and `4` lies behind the equator and the other one in front of it. -/
def unlikeNext (v : ℕ) (behind : Bool) : List ℕ :=
  if behind = decide (v % 2 = 0) then [unlikeEnd v false, unlikeEnd v true] else []

theorem unlikeNext_append (v : ℕ) :
    unlikeNext v true ++ unlikeNext v false = [unlikeEnd v false, unlikeEnd v true] := by
  by_cases h : v % 2 = 0 <;> simp [unlikeNext, h]

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The octahedron with the wall `w` twice is a decorated sphere. -/
theorem isDefectSphere_oppositeWalls (w : WallLabel P) :
    IsDefectSphere (higherAdjacency P E) (i := 0) (withWall E oppositeWalls w) := by
  refine isDefectSphere_of_link (D := higherData P E) (fun a ha => ⟨(-1) ^ a, Or.inr ?_⟩)
    equivalent_underlying_oppositeWalls rfl
  have ha := mem_range.1 (liesIn_oppositeWalls {a} ha (mem_singleton_self a))
  exact ⟨by interval_cases a <;> decide +kernel, equivalent_link_oppositeWalls a ha⟩

/-- The order around a mark. -/
theorem isAround_unlikeWalls (w : WallLabel P) : ∀ v < 5, ∀ m ∈ [[(unlikeRow v).1], []],
    IsAround (withWall E unlikeWalls w) v (if v < 3 then 1 else -1)
      ((unlikeRow v).2 :: unlikeNext v true ++ (m ++ unlikeNext v false)) := by
  refine fun v hv m hm => isAround_of_table _ hasSigns_unlikeWalls liesIn_unlikeWalls
    (unlikeRow v).2 (unlikeStar v) ?_
  revert m
  interval_cases v <;> decide +kernel

/-- The marks are punctures of the wall. -/
theorem isPuncture_unlikeWalls (w : WallLabel P) : ∀ v < 5,
    IsPuncture (withWall E unlikeWalls w) {q | q.1 ∈ unlikeMarks (decide (q.2 = 1))} v
      (.inr (ownWall w, 1)) (unlikeRow v).2 (if v < 3 then 1 else -1)
      [unlikeEnd v false, unlikeEnd v true] := by
  intro v hv
  have key : ∀ v < 5, unlikeWalls.label {v} = some wallShade ∧
      v ∈ unlikeMarks (decide ((if v < 3 then 1 else -1 : ℤˣ) = 1)) ∧
      (unlikeWalls.label {v, (unlikeRow v).2}).map Sigma.fst = some 3 ∧
      ∀ second, unlikeWalls.label {v, unlikeEnd v second} = some wallShade ∧
        ({v, unlikeEnd v second} : Finset ℕ).card = 2 ∧
        (unlikeSign {v, unlikeEnd v second} = shuffleSign {unlikeEnd v second} {v} ↔
          (if second then 1 else -1 : ℤˣ) = if v < 3 then 1 else -1) := by
    decide +kernel
  obtain ⟨h₁, h₂, h₃, h⟩ := key v hv
  have h (second : Bool) := And.intro (label_withWall_wall E (w := w) (h second).1)
    ((isInward_iff_of_table (shadeMap (D := higherData P E) w w.source w.target)
      hasSigns_unlikeWalls ⟨congrArg (Option.map Sigma.fst) (h second).1, (h second).2.1⟩).trans
        (h second).2.2)
  refine ⟨⟨label_withWall_wall E h₁, h₂⟩, (exists_label_mapLabel _).2 h₃, ?_,
    .cons (h false) (.cons (h true) .nil)⟩
  rw [← unlikeNext_append]
  exact isAround_unlikeWalls E w v hv [] (by simp)

/-- The pieces of the two walls. -/
theorem exists_piece_unlikeWalls (w : WallLabel P) {u t : ℕ}
    (h : IsWallEdge (withWall E unlikeWalls w) u t) :
    ∃ l, IsArc (withWall E unlikeWalls w) {v | ∃ b, v ∈ unlikeMarks b} l ∧ [u, t] <:+: l :=
  exists_piece_of_table _ liesIn_unlikeWalls (marks := unlikeMarks false ++ unlikeMarks true)
    (fun v => by rw [Set.mem_ofPred_eq, Bool.exists_bool, List.mem_append])
    [[0, 2], [2, 0], [0, 4], [4, 0], [2, 4], [4, 2], [1, 3], [3, 1], [1, 5, 3], [3, 5, 1]]
    (by decide +kernel) h

open Classical in
/-- The sphere with the wall `w` twice. -/
def unlikeDrawing (w : WallLabel P) : EquatorialSphere P E where
  sphere := withWall E unlikeWalls w
  mem_defectSpheres := ⟨withWall E oppositeWalls w,
    class_mk_eq_mk_iff.2 ((equivalent_cutEdges (by decide +kernel)).mapLabel _),
    isDefectSphere_oppositeWalls E w⟩
  regions := ownRegions w
  mem_regions := mem_ownRegions_iff E
    (fun b => ⟨if b then {6} else {0, 2, 4}, by revert b; decide +kernel⟩) w
  marks := unlikeMarks
  nodup_marks := by decide
  mem_marks _ _ h := (label_withWall_ne_line E _ h).elim
  exists_mark _ _ h := exists_mark_of_piece (exists_piece_unlikeWalls E w h)
  strand _ _ := .inr (ownWall w, 1)
  tangent b i := (unlikeRow (unlikeMarks b)[i]).2
  around b i := [unlikeEnd (unlikeMarks b)[i] false, unlikeEnd (unlikeMarks b)[i] true]
  isPuncture b i := by
    obtain ⟨hv, hb, -⟩ := unlikeMarks_table b i
    have h := isPuncture_unlikeWalls E w _ hv
    rwa [if_congr hb rfl rfl] at h
  surface := (isRealisable_unlikeWalls.mapLabel _).punctured (marks := unlikeMarks) (by decide)
    (fun _ _ => StrandLabel.obj (.inr (ownWall w, 1))) fun b i => (unlikeRow (unlikeMarks b)[i]).2
  isPunctured := Supplements.IsRealisable.isPunctured_punctured ..
  left := 6
  right := 7
  left_ne_right := by decide
  label_ends v hv := by
    refine (exists_label_mapLabel _).2 ?_
    revert v
    decide +kernel
  chain_circle := by
    refine (Cycle.chain_coe_cons _ _ _).2 ?_
    have h : List.IsChain (fun u w : ℕ => (unlikeWalls.label {u, w}).map Sigma.fst = some 3)
        [6, 0, 1, 2, 7, 3, 4, 6] := by decide +kernel
    exact h.imp fun _ _ => (exists_label_mapLabel _).2
  next b i := unlikeNext (unlikeMarks b)[i]
  next_append _ _ := unlikeNext_append _
  isAround b i := by
    obtain ⟨hv, hb, hr⟩ := unlikeMarks_table b i
    have h := isAround_unlikeWalls E w _ hv [_] (List.mem_cons_self ..)
    rw [if_congr hb rfl rfl] at h
    exact ⟨_, hr, h⟩

/-- Both walls have the label `w`. -/
theorem label_unlikeDrawing (w : WallLabel P) :
    ∀ c < 2, (unlikeDrawing E w).sphere.label {c} = some ⟨2, w⟩ := fun c hc =>
  label_withWall_wall E ((by decide +kernel : ∀ c < 2, unlikeWalls.label {c} = some wallShade) c hc)

/-- The wall through `c` passes the punctures with the parity of `c`: three if `c` is `0` and two if
it is `1`. -/
theorem exists_onWall_iff (w : WallLabel P) (b : Bool) (i : Fin (unlikeMarks b).length) {c : ℕ}
    (hc : c < 2) : (∃ v ∈ ({c} : Finset ℕ), Relation.ReflTransGen (fun u v =>
      (unlikeDrawing E w).sphere.label {v} = (unlikeDrawing E w).sphere.label {c} ∧
        (unlikeDrawing E w).sphere.label {u, v} = (unlikeDrawing E w).sphere.label {c})
      (unlikeMarks b)[i] v) ↔ (unlikeMarks b)[i] % 2 = c := by
  have hv := (unlikeMarks_table b i).1
  generalize (unlikeMarks b)[i] = v at hv
  rw [label_unlikeDrawing E w c hc]
  constructor
  · rintro ⟨u, hu, h⟩
    obtain rfl := mem_singleton.1 hu
    have key : ∀ a ∈ range 8, ∀ b ∈ range 8,
        (unlikeWalls.label {a, b}).map Sigma.fst = some 2 → a % 2 = b % 2 := by
      decide +kernel
    have step {a b : ℕ} (h : (unlikeDrawing E w).sphere.label {a, b} = some ⟨2, w⟩) :
        a % 2 = b % 2 := by
      have h' := (exists_label_mapLabel _).1 ⟨_, h⟩
      obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 h'
      have hs := liesIn_unlikeWalls _ (mem_faces.2 (Option.isSome_iff_exists.2 ⟨x, hx⟩))
      exact key a (hs (by simp)) b (hs (by simp)) h'
    refine Eq.trans ?_ (Nat.mod_eq_of_lt hc)
    clear hu hc
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (step h.2)
  · intro h
    have key : ∀ v < 5, v = v % 2 ∨ unlikeWalls.label {v, v % 2} = some wallShade := by
      decide +kernel
    obtain rfl := h
    refine ⟨_, mem_singleton_self _, ?_⟩
    rcases key v hv with h | h
    · rw [← h]
    · exact .single ⟨label_unlikeDrawing E w _ hc, label_withWall_wall E h⟩

/-- Zero is a state of every surface around a point. -/
theorem exists_label_hom_eq_zero (d : EquatorialSphere P E) : ∃ x : d.Label, x.hom = 0 :=
  let ⟨L, h⟩ := FurtherNotions.RTDefect.exists_submodule_label d
  (h 0).1 L.zero_mem

end DefectTQFT.RTDefect

end
