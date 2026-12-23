/-
The pairs of the newest colour read as letters behind the ends of the others.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.EndsOnto
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.LayerMoves

/-!
# The newest colour behind the others

When the newest pairs join the newest colour to itself and the older pairs miss it, the ends of
the newest pairs and the letters of that colour are a row behind the ends of the older pairs.  A
move of such rows splits the twists of segments into those of the row and those it carries.

## Main definitions

* `Push.newestEnds`, `Push.regroup`: the newest ends as letters of a row.
* `Push.rowLift`: a move of rows behind the newest ends.
* `Push.frontSegments`: the twists of segments of the row.

## Main results

* `Push.segments_step_le`, `Push.frontSegments_mapped_le`.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q : ℕ}

/-- The older pairs in the colours with a newest one added. -/
abbrev olderPairs (ps : List (Fin q × Fin q)) : List (Fin (q + 1) × Fin (q + 1)) :=
  ps.map fun x => (x.1.succ, x.2.succ)

/-- Letters with the ends of the newest pairs in front. -/
abbrev newestEnds (q g : ℕ) (L : List PUnit.{u + 1}) : List PUnit.{u + 1} :=
  endsList (List.replicate g ((0 : Fin (q + 1)), (0 : Fin (q + 1)))) L

/-- The row of the newest colour, behind the older ends, as the forest of ends and letters. -/
def regroup (ps : List (Fin q × Fin q)) : (g : ℕ) → (L : List PUnit.{u + 1}) →
    Aut (Forest.openForest D.mul D.unit (q + 1)
      (endsColouring (olderPairs ps) (constNest 0 (newestEnds q g L)))) →*
    Aut (Forest.openForest D.mul D.unit (q + 1)
      (endsColouring (List.replicate g (0, 0) ++ olderPairs ps)
        (constNest (0 : Fin (q + 1)) L)))
  | 0, _ => MonoidHom.id _
  | g + 1, L => regroup ps g (PUnit.unit :: PUnit.unit :: L)

/-- A move of rows behind the newest ends. -/
def rowLift : (g : ℕ) → {L L' : List PUnit.{u + 1}} →
    Move (row D.mul D.unit (0 : Fin (q + 1)) L') (row D.mul D.unit (0 : Fin (q + 1)) L) →
    Move (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g L'))
      (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g L))
  | 0, _, _, ν => ν
  | g + 1, _, _, ν => rowLift g ν.lift.lift

/-- The twists of segments of the row of the newest colour. -/
abbrev frontSegments (ps : List (Fin q × Fin q)) (g : ℕ) (L : List PUnit.{u + 1}) :
    Subgroup (Aut (Forest.openForest D.mul D.unit (q + 1)
      (endsColouring (List.replicate g (0, 0) ++ olderPairs ps)
        (constNest (0 : Fin (q + 1)) L)))) :=
  (segments D (constNest (0 : Fin (q + 1)) (newestEnds q g L))).map
    ((regroup D ps g L).comp (endsBehind D (olderPairs ps) _))

variable {D}

/-- A move behind ends carries what is behind them behind them. -/
theorem endsLift_endsBehind : ∀ (ps : List (Fin q × Fin q)) {L L' : List PUnit.{u + 1}}
    {cs : NestColouring q L} {cs' : NestColouring q L'}
    (ν : Move (Forest.openForest D.mul D.unit q cs') (Forest.openForest D.mul D.unit q cs))
    (x : Aut (Forest.openForest D.mul D.unit q cs')),
    (endsLift D ps ν).pull (endsBehind D ps cs' x) = endsBehind D ps cs (ν.pull x)
  | [], _, _, _, _, _, _ => rfl
  | p :: ps, L, L', cs, cs', ν, x => by
    refine (endsLift_endsBehind ps (L := PUnit.unit :: PUnit.unit :: L)
      (L' := PUnit.unit :: PUnit.unit :: L') (cs := (p.1, p.2, cs)) (cs' := (p.1, p.2, cs'))
      ν.lift.lift _).trans (congrArg _ ?_)
    exact (Move.pull_lift _ _).trans (congrArg _ (Move.pull_lift _ _))

/-- A move behind all ends is the move of rows behind the older ends. -/
theorem endsLift_regroup (ps : List (Fin q × Fin q)) : ∀ (g : ℕ) {L L' : List PUnit.{u + 1}}
    (ν : Move (row D.mul D.unit (0 : Fin (q + 1)) L') (row D.mul D.unit (0 : Fin (q + 1)) L))
    (x : Aut (Forest.openForest D.mul D.unit (q + 1)
      (endsColouring (olderPairs ps) (constNest 0 (newestEnds q g L'))))),
    (endsLift D (List.replicate g (0, 0) ++ olderPairs ps) ν).pull (regroup D ps g L' x) =
      regroup D ps g L ((endsLift D (olderPairs ps) (rowLift D g ν)).pull x)
  | 0, _, _, _, _ => rfl
  | g + 1, L, L', ν, x =>
    endsLift_regroup ps g (L := PUnit.unit :: PUnit.unit :: L)
      (L' := PUnit.unit :: PUnit.unit :: L') ν.lift.lift x

/-- Twists of segments of the regrouped forest are twists of segments. -/
theorem regroup_mem (ps : List (Fin q × Fin q)) : ∀ (g : ℕ) (L : List PUnit.{u + 1})
    {x : Aut (Forest.openForest D.mul D.unit (q + 1)
      (endsColouring (olderPairs ps) (constNest 0 (newestEnds q g L))))},
    x ∈ segments D (endsColouring (olderPairs ps) (constNest 0 (newestEnds q g L))) →
      regroup D ps g L x ∈ segments D (endsColouring (List.replicate g (0, 0) ++ olderPairs ps)
        (constNest (0 : Fin (q + 1)) L))
  | 0, _, _, h => h
  | g + 1, L, _, h => regroup_mem ps g (PUnit.unit :: PUnit.unit :: L) h

/-- All twists of segments are those of the regrouped forest. -/
theorem segments_regroup_le (ps : List (Fin q × Fin q)) : ∀ (g : ℕ) (L : List PUnit.{u + 1}),
    segments D (endsColouring (List.replicate g (0, 0) ++ olderPairs ps)
        (constNest (0 : Fin (q + 1)) L)) ≤
      (segments D (endsColouring (olderPairs ps) (constNest 0 (newestEnds q g L)))).map
        (regroup D ps g L)
  | 0, _ => fun x hx => ⟨x, hx, rfl⟩
  | g + 1, L => segments_regroup_le ps g (PUnit.unit :: PUnit.unit :: L)

/-- A stable move of rows is stable behind the newest ends. -/
theorem isStable_rowLift (hl : HasPlanarColourLaws D (q + 1)) :
    ∀ (g : ℕ) {L L' : List PUnit.{u + 1}}
      {ν : Move (row D.mul D.unit (0 : Fin (q + 1)) L') (row D.mul D.unit (0 : Fin (q + 1)) L)},
      IsStable D ν → IsStable D (rowLift D g ν)
  | 0, _, _, _, h => h
  | g + 1, L, L', _, h =>
    isStable_rowLift hl g (L := PUnit.unit :: PUnit.unit :: L)
      (L' := PUnit.unit :: PUnit.unit :: L') ((h.lift hl PUnit.unit 0).lift hl PUnit.unit 0)

/-- A move of rows of one colour carries the twists of another colour. -/
theorem pull_headSegment_row {M : Type*} [Bicategory M]
    [Canon.SymmetricMonoidalBicategory M] {a : M}
    {m : Canon.SymmetricMonoidalBicategoryData.tensorObj a a ⟶ a}
    {i : Canon.SymmetricMonoidalBicategoryData.unit ⟶ a} {n : ℕ}
    {μ : (c : Fin n) → Forest.Carries (Forest.pantsHead m (Forest.slots a n)) (Forest.act m n c)
      (Forest.act m n c)}
    {σ : (c d : Fin n) → Forest.Carries (Forest.shift (Forest.act m n c)) (Forest.act m n c)
      (Forest.act m n d)}
    {θ : Aut (𝟙 a)} {c e : Fin n} (he : c ≠ e) {L L' : List PUnit.{u + 1}}
    (ν : Move (row m i c L') (row m i c L)) : ∀ j,
    (ν.lift (p := Forest.act m n e)).pull (headSegment m i e μ σ θ L' (constNest c L') j) =
      headSegment m i e μ σ θ L (constNest c L) j
  | 0 => by rw [headSegment, headSegment, Move.pull_lift_letterLoop]
  | j + 1 => by rw [headSegment_constNest he, headSegment_constNest he, map_one]

/-- An older colour is not the newest. -/
theorem olderPairs_ne (ps : List (Fin q × Fin q)) {e : Fin (q + 1)}
    (he : ∃ p ∈ olderPairs ps, e = p.1 ∨ e = p.2) : (0 : Fin (q + 1)) ≠ e := by
  obtain ⟨p, hp, hpe⟩ := he
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hp
  rcases hpe with rfl | rfl <;> exact (Fin.succ_ne_zero _).symm

/-- **A stable move of rows splits the twists of segments.** -/
theorem segments_step_le (hl : HasPlanarColourLaws D (q + 1)) (ps : List (Fin q × Fin q))
    (g : ℕ) {L L' : List PUnit.{u + 1}}
    (ν : Move (row D.mul D.unit (0 : Fin (q + 1)) L') (row D.mul D.unit (0 : Fin (q + 1)) L)) :
    segments D (endsColouring (List.replicate g (0, 0) ++ olderPairs ps)
        (constNest (0 : Fin (q + 1)) L)) ≤
      frontSegments D ps g L ⊔
        (segments D (endsColouring (List.replicate g (0, 0) ++ olderPairs ps)
          (constNest (0 : Fin (q + 1)) L'))).map
          (endsLift D (List.replicate g (0, 0) ++ olderPairs ps) ν).pull := by
  refine (segments_regroup_le ps g L).trans ((Subgroup.map_mono (segments_endsLift_le hl
    (olderPairs ps) (cs := constNest 0 (newestEnds q g L))
    (cs' := constNest 0 (newestEnds q g L')) (ν := rowLift D g ν) (B := segments D _)
    le_sup_left fun e he => pull_headSegment_row (olderPairs_ne ps he) _)).trans ?_)
  rw [Subgroup.map_sup, Subgroup.map_map]
  refine sup_le le_sup_left (le_trans ?_ le_sup_right)
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact ⟨_, regroup_mem ps g L' hy, endsLift_regroup ps g ν y⟩

/-- A stable move of rows carries the twists of segments of the row to those. -/
theorem frontSegments_mapped_le (hl : HasPlanarColourLaws D (q + 1)) (ps : List (Fin q × Fin q))
    (g : ℕ) {L L' : List PUnit.{u + 1}}
    {ν : Move (row D.mul D.unit (0 : Fin (q + 1)) L') (row D.mul D.unit (0 : Fin (q + 1)) L)}
    (hν : IsStable D ν) :
    (frontSegments D ps g L').map
        (endsLift D (List.replicate g (0, 0) ++ olderPairs ps) ν).pull ≤
      frontSegments D ps g L := by
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact ⟨_, (isStable_rowLift hl g hν).pull_mem hy,
    ((endsLift_regroup ps g ν _).trans (congrArg _ (endsLift_endsBehind _ _ _))).symm⟩

/-- A splitting is carried by a stable move of rows. -/
theorem segments_step (hl : HasPlanarColourLaws D (q + 1)) (ps : List (Fin q × Fin q))
    (g : ℕ) {L L' : List PUnit.{u + 1}}
    {ν : Move (row D.mul D.unit (0 : Fin (q + 1)) L') (row D.mul D.unit (0 : Fin (q + 1)) L)}
    (hν : IsStable D ν)
    {B : Subgroup (Aut (Forest.openForest D.mul D.unit (q + 1)
      (endsColouring (List.replicate g (0, 0) ++ olderPairs ps)
        (constNest (0 : Fin (q + 1)) L'))))}
    (h : segments D (endsColouring (List.replicate g (0, 0) ++ olderPairs ps)
        (constNest (0 : Fin (q + 1)) L')) ≤ frontSegments D ps g L' ⊔ B) :
    segments D (endsColouring (List.replicate g (0, 0) ++ olderPairs ps)
        (constNest (0 : Fin (q + 1)) L)) ≤
      frontSegments D ps g L ⊔
        B.map (endsLift D (List.replicate g (0, 0) ++ olderPairs ps) ν).pull := by
  refine (segments_step_le hl ps g ν).trans (sup_le le_sup_left ((Subgroup.map_mono h).trans ?_))
  rw [Subgroup.map_sup]
  exact sup_le ((frontSegments_mapped_le hl ps g hν).trans le_sup_left) le_sup_right

end BordismPresentation.Push
