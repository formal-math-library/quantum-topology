/-
The bigon of two strands of one direction closed up to two circles.
-/
import Canon.BarNatan.Movie.Sanity
import Canon.ClarkMorrisonWalker.MoveOneTwo
import Canon.ClarkMorrisonWalker.StateSurface.Sanity
import Canon.Lemmas.ClarkMorrisonWalker.GlueLabels
import Canon.Lemmas.ClarkMorrisonWalker.SurfaceTransport

/-!
# The closed bigon of one direction

Two strands of one direction closed up to two circles, the same with a bigon, the surfaces that
add the bigon, and the equality of their two composites with the saddles into the state of height
one.

## Main results

* `ClarkMorrisonWalker.MoveOneTwoSanity.isHomeomorphic_bandBigon`.
-/

namespace ClarkMorrisonWalker.MoveOneTwoSanity

open BarNatan CategoryTheory Sum

section band

open MovieSanity

/-- The closure of two strands of one direction: arcs from the point `0` to the point `3` and from
the point `1` to the point `2`, so that each strand is closed up by itself. -/
def stack : OrientedPlanarArcCode (Fin (0 + 1)) (alone [true, true, !true, !true]) [] :=
  .mk (.mk { pair := aroundPair (s₀ := [true, true, !true, !true]) ![3, 2, 1, 0]
             pair_pair := by decide
             pair_ne := by decide
             loops := 0 } 3 (aroundRegion (s₀ := [true, true, !true, !true]) ![1, 2, 0, 2])
    (fun c => c.elim 2 fun _ => 1) Fin.elim0) Fin.elim0 fun l => l.elim0

set_option synthInstance.maxSize 32768 in
/-- Two strands of one direction closed up to two circles: first that of the end `0`, then that of
the end `1`. -/
noncomputable abbrev flatBand :
    Numbering stack (solo (OrientedTangleDiagram.parallel true true)) :=
  .mk _ (nonempty_numbering _ _).some.region
    (numberingOfList
      [seamAt stack (OrientedTangleDiagram.parallel true true) (0 : Fin 4) (by decide +kernel),
        seamAt stack (OrientedTangleDiagram.parallel true true) (1 : Fin 4) (by decide +kernel)]
      (by decide +kernel) (by decide +kernel))
    (nonempty_numbering _ _).some.isRegionGluing

/-- The bigon of two strands of one direction closed up: two circles that overlap. -/
noncomputable abbrev bigonBand :
    Numbering stack (solo (OrientedTangleDiagram.bigon true true)) :=
  (nonempty_numbering _ _).some

/-- A state of the closed overlapping bigon smooths its two crossings differently. -/
abbrev IsBandMixed (a' : Fin bigonBand.frame.numCrossings → Bool) : Prop :=
  ∀ i, holeState (OrientedTangleDiagram.bigon true true) noPieces a' (Fin.rev i) =
    !holeState (OrientedTangleDiagram.bigon true true) noPieces a' i

/-- The seams of the second move on the closed overlapping bigon. -/
noncomputable abbrev bandMate (a : Fin flatBand.frame.numCrossings → Bool)
    (a' : Fin bigonBand.frame.numCrossings → Bool) :
    RecordMark flatBand.frame a ⊕ RecordMark bigonBand.frame a' →
      RecordMark flatBand.frame a ⊕ RecordMark bigonBand.frame a' :=
  actMate (L := OrientedTangleDiagram.parallel true true)
    (L' := OrientedTangleDiagram.bigon true true) stack noPieces flatBand.region
    flatBand.seam flatBand.isRegionGluing bigonBand.region bigonBand.seam bigonBand.isRegionGluing
    (Sum.map id fun x => (Fin.rev x.1, !x.2))

/-- The marks of a diagram at a state are finitely many. -/
local instance fintypeBandStateMark (X : OrientedTangleDiagram []) (a : Fin X.numCrossings → Bool) :
    Fintype (RecordMark X a) :=
  @instFintypeProd _ _ (Subtype.fintype fun c => IsDisoriented X a c) _

set_option synthInstance.maxSize 16384 in
/-- On the closed overlapping bigon the seams pair each sink with a source. -/
theorem bandMate_pairs : ∀ a a', IsBandMixed a' → ∀ m : RecordMark flatBand.frame a ⊕
    RecordMark bigonBand.frame a', bandMate a a' (bandMate a a' m) = m ∧
      Sum.elim (fun x => x.2) (fun x => !x.2) (bandMate a a' m) =
        !Sum.elim (fun x => x.2) (fun x => !x.2) m := by
  decide +kernel

/-- On the closed overlapping bigon the seams of a second move are seams between the smoothings. -/
theorem isSeamPairing_bandMate (a : Fin flatBand.frame.numCrossings → Bool)
    (a' : Fin bigonBand.frame.numCrossings → Bool) (h : IsBandMixed a') :
    IsSeamPairing (Diagram.PD.stateMate (bandMate a a')) := by
  have hk : ∀ {D D' : Diagram.PD} {o : D.Orientation} {o' : D'.Orientation} {s s'}
      (x : D.StateMark o s ⊕ D'.StateMark o' s'),
      EndMark.isEntry (Sum.map (D.markEquiv o s) (D'.markEquiv o' s') x) =
        Sum.elim (fun x => x.2) (fun x => !x.2) x := by
    rintro _ _ _ _ _ _ (⟨c, _ | _⟩ | ⟨c, _ | _⟩) <;> rfl
  refine ⟨fun m => ?_, fun m => ?_⟩
  · unfold Diagram.PD.stateMate
    simp only [Sum.map_map, Equiv.symm_comp_self, Sum.map_id_id, id_eq,
      (bandMate_pairs a a' h _).1]
    simp only [Equiv.self_comp_symm, Sum.map_id_id, id_eq]
  · unfold Diagram.PD.stateMate
    refine (hk _).trans ((bandMate_pairs a a' h _).2.trans
      (congrArg not ((hk _).symm.trans ?_)))
    simp only [Sum.map_map, Equiv.self_comp_symm, Sum.map_id_id, id_eq]

end band

section bandCertificate

open CategoryTheory MovieSanity Diagram.PD

/-- The marks of a state of a code are finitely many. -/
local instance fintypeBandStateMark2 (X : OrientedTangleDiagram []) (a : Fin X.numCrossings → Bool) :
    Fintype (X.toCode.1.StateMark X.toCode.2 a) :=
  @instFintypeProd _ _ (Subtype.fintype fun c => IsDisoriented X a c) _

set_option synthInstance.maxSize 32768

/-- The code of the closed overlapping bigon. -/
noncomputable abbrev bandCode : Diagram.PD := bigonBand.frame.toCode.1

/-- The code of the closed parallel strands. -/
noncomputable abbrev bandFlatCode : Diagram.PD := flatBand.frame.toCode.1

/-- The state of the closed overlapping bigon with the given smoothings at its crossings. -/
abbrev bandState (x y : Bool) : Fin bigonBand.frame.numCrossings → Bool :=
  fun c => if c.val = 0 then x else y

/-- The darts of the closed overlapping bigon on the outer arcs of the given strand. -/
abbrev BandOuter (u : Fin 2) (d : bandCode.Dart) : Prop :=
  if u = 0 then (d.1.val = 0 ∧ d.2 = 0) ∨ (d.1.val = 1 ∧ d.2 = 3)
  else (d.1.val = 0 ∧ d.2 = 1) ∨ (d.1.val = 1 ∧ d.2 = 2)

/-- The joins of a second move on the closed overlapping bigon. -/
abbrev BandJoin : TwoPoint bandFlatCode bandCode → TwoPoint bandFlatCode bandCode → Prop :=
  ActJoin (L := OrientedTangleDiagram.parallel true true)
    (L' := OrientedTangleDiagram.bigon true true) stack noPieces flatBand.region
    flatBand.seam flatBand.isRegionGluing bigonBand.region bigonBand.seam bigonBand.isRegionGluing
    fun _ _ => False

/-- The circle of the given strand among the closed strands. -/
noncomputable abbrev bandLoop (u : Fin 2) : Fin bandFlatCode.loops :=
  Fin.cast (by decide +kernel) u

/-- The number of the strand of a circle of the closed strands. -/
noncomputable abbrev strandOf (u : Fin bandFlatCode.loops) : Fin 2 :=
  Fin.cast (by decide +kernel) u

set_option synthInstance.maxSize 16384 in
/-- A second move on the closed overlapping bigon joins each closed strand to its outer darts only. -/
theorem bandJoin_iff (p q : TwoPoint bandFlatCode bandCode) :
    BandJoin p q ↔ ∃ u d, BandOuter u d ∧ p = inl (inr (bandLoop u)) ∧ q = inr (inl d) := by
  have hnone : IsEmpty (Fin flatBand.frame.numCrossings) ∧
      IsEmpty (Fin bigonBand.frame.arcs.loops) :=
    ⟨⟨fun c => Fin.elim0 (Fin.cast (by decide +kernel) c)⟩,
      ⟨fun c => Fin.elim0 (Fin.cast (by decide +kernel) c)⟩⟩
  have hloop : ∀ (u : Fin bandFlatCode.loops) (δ : stack.SeamLoop
      (solo (OrientedTangleDiagram.parallel true true))),
      stack.loopKind (solo (OrientedTangleDiagram.parallel true true)) flatBand.seam u = inr δ →
        (strandOf u).val = (flatBand.seam.symm δ).val := by
    intro u δ h
    obtain rfl := (Equiv.eq_symm_apply _).2 h
    show ((finSumFinEquiv (inr (flatBand.seam.symm δ))) : ℕ) = _
    rw [finSumFinEquiv_apply_right, Fin.val_natAdd]
    exact Nat.zero_add _
  have hon : ∀ (z : ArcEnd (Fin (0 + 1))
      (fun j => (alone [true, true, !true, !true] j).length) ([] : List Bool).length)
      (d : Fin (∑ i, (pieces (OrientedTangleDiagram.bigon true true) noPieces i).numCrossings) ×
        ZMod 4),
      stack.toPlanarArcCode.toArcDiagram.OnStrand
        (pieces (OrientedTangleDiagram.bigon true true) noPieces) false (inl z)
        (ArcDiagram.dartPoint (pieces (OrientedTangleDiagram.bigon true true) noPieces) d) →
      ∀ k : Fin (Fintype.card (stack.SeamLoop (solo (OrientedTangleDiagram.parallel true true)))),
        Quotient.mk _ (inl z) = (flatBand.seam k).1 → BandOuter (Fin.cast (by decide +kernel) k) d := by
    decide +kernel
  have hat : ∀ (k : Fin (Fintype.card
      (stack.SeamLoop (solo (OrientedTangleDiagram.parallel true true))))) (d : bandCode.Dart),
      BandOuter (Fin.cast (by decide +kernel) k) d → ∃ z,
        stack.toPlanarArcCode.toArcDiagram.OnStrand
          (pieces (OrientedTangleDiagram.bigon true true) noPieces) false (inl z)
          (ArcDiagram.dartPoint (pieces (OrientedTangleDiagram.bigon true true) noPieces) d) ∧
        Quotient.mk _ (inl z) = (flatBand.seam k).1 := by decide +kernel
  constructor
  · rintro (⟨u, v, z, rfl, rfl, hu, hv⟩ | ⟨x, -, -⟩ | ⟨x, y, hxy, -, -⟩)
    · rcases u with ⟨c, i⟩ | u
      · exact (hnone.1.false c).elim
      rcases v with d | v
      · obtain ⟨δ, hk, hz⟩ := hu
        refine ⟨strandOf u, d, ?_, rfl, rfl⟩
        rw [show strandOf u = Fin.cast (by decide +kernel) (flatBand.seam.symm δ) from
          Fin.ext (hloop u δ hk)]
        exact hon z d hv _ (hz.trans (congrArg Subtype.val (flatBand.seam.apply_symm_apply δ).symm))
      · exact (hnone.2.false v).elim
    · rcases x with ⟨j, -⟩ | l | ⟨j, -⟩
      · exact j.elim0
      · exact l.elim0
      · exact j.elim0
    · exact hxy.elim
  · rintro ⟨u, d, hd, rfl, rfl⟩
    rcases hk : stack.loopKind (solo (OrientedTangleDiagram.parallel true true))
        flatBand.seam (bandLoop u) with (l | ⟨j, l⟩) | δ
    · exact l.elim0
    · fin_cases j; exact l.elim0
    · obtain ⟨z, hz, hz'⟩ := hat (flatBand.seam.symm δ) d (by
        rw [show Fin.cast _ (flatBand.seam.symm δ) = u from Fin.ext (hloop _ δ hk).symm]
        exact hd)
      refine .inl ⟨inr _, inl d, z, rfl, rfl, ⟨δ, hk, hz'.trans ?_⟩, hz⟩
      rw [Equiv.apply_symm_apply]

/-- A value at each dart of the closed overlapping bigon, listed by crossings and positions. -/
def bandValue {n : ℕ} [NeZero n] (l : List (Fin n)) (d : bandCode.Dart) : Fin n :=
  l.getD (4 * d.1.val + (show Fin 4 from d.2).val) 0

/-- Labels for the surface of a second move into a state of the closed overlapping bigon. -/
noncomputable def bandLabel {n : ℕ} [NeZero n] (f : Fin 2 → Fin n) (l : List (Fin n)) :
    TwoPoint bandFlatCode bandCode → Fin n
  | inr (inl d) => bandValue l d
  | inl (inr u) => f (strandOf u)
  | _ => 0

/-- Labels for a saddle between two states of the closed overlapping bigon. -/
def bandSaddleLabel {n : ℕ} [NeZero n] (l l' : List (Fin n)) :
    TwoPoint bandCode bandCode → Fin n
  | inl (inl d) => bandValue l d
  | inr (inl d) => bandValue l' d
  | _ => 0

/-- From each closed strand to a dart of the bigon that it joins, and back. -/
noncomputable def bandJump : TwoPoint bandFlatCode bandCode → TwoPoint bandFlatCode bandCode
  | inl (inr u) => inr (inl (Fin.cast (by decide +kernel) (0 : Fin 2),
      if strandOf u = 0 then 0 else 1))
  | inr (inl d) => if BandOuter 0 d then inl (inr (bandLoop 0))
      else if BandOuter 1 d then inl (inr (bandLoop 1)) else inr (inl d)
  | p => p

/-- Every jump is along a join of the second move. -/
theorem bandJump_spec (p : TwoPoint bandFlatCode bandCode) :
    bandJump p = p ∨ BandJoin p (bandJump p) ∨ BandJoin (bandJump p) p := by
  rcases p with (d | u) | (d | v)
  · exact .inl rfl
  · refine .inr (.inl ((bandJoin_iff _ _).2 ⟨strandOf u, _, ?_, rfl, rfl⟩))
    revert u
    decide +kernel
  · by_cases h₀ : BandOuter 0 d
    · refine .inr (.inr ?_)
      simp only [bandJump, if_pos h₀]
      exact (bandJoin_iff _ _).2 ⟨0, d, h₀, rfl, rfl⟩
    · by_cases h₁ : BandOuter 1 d
      · refine .inr (.inr ?_)
        simp only [bandJump, if_neg h₀, if_pos h₁]
        exact (bandJoin_iff _ _).2 ⟨1, d, h₁, rfl, rfl⟩
      · exact .inl ((if_neg h₀).trans (if_neg h₁))
  · exact .inl rfl

/-- A labelling that gives each closed strand and the outer darts on it one value keeps the
joins. -/
theorem bandLabel_join {n : ℕ} [NeZero n] (f : Fin 2 → Fin n) (l : List (Fin n))
    (hl : ∀ u d, BandOuter u d → bandValue l d = f u) (p q : TwoPoint bandFlatCode bandCode)
    (h : BandJoin p q) : bandLabel f l p = bandLabel f l q := by
  obtain ⟨u, d, hd, rfl, rfl⟩ := (bandJoin_iff p q).1 h
  exact (hl u d hd).symm

/-- The joins of a saddle between two states of the closed overlapping bigon. -/
abbrev BandSaddleJoin (p q : TwoPoint bandCode bandCode) : Prop := ∃ x, p = inl x ∧ q = inr x

/-- A saddle joins each point to itself at the other end. -/
theorem bandSaddleJoin_swap (p : TwoPoint bandCode bandCode) :
    p.swap = p ∨ BandSaddleJoin p p.swap ∨ BandSaddleJoin p.swap p := by
  rcases p with x | x
  exacts [.inr (.inl ⟨x, rfl, rfl⟩), .inr (.inr ⟨x, rfl, rfl⟩)]

/-- The state of the closed strands, which have no crossing. -/
abbrev bandFlatState : Fin flatBand.frame.numCrossings → Bool := fun _ => false

/-- The dart at a position of a crossing of the closed overlapping bigon. -/
noncomputable abbrev bandDart (c : Fin 2) (i : ZMod 4) : bandCode.Dart :=
  (Fin.cast (by decide +kernel) c, i)

/-- The saddles at the edges of the closed overlapping bigon into the state of height one. -/
noncomputable abbrev bandTopMate (x y : Bool) :
    bandCode.StateMark bigonBand.frame.toCode.2 (bandState x y) ⊕
        bandCode.StateMark bigonBand.frame.toCode.2 (bandState true true) →
      bandCode.StateMark bigonBand.frame.toCode.2 (bandState x y) ⊕
        bandCode.StateMark bigonBand.frame.toCode.2 (bandState true true) :=
  bandCode.saddleMate bigonBand.frame.toCode.2 (bandState x y) (bandState true true)

/-- The two annuli of the move into the oriented state. -/
noncomputable def bandRegions₁ : PointLabelling (bandMate bandFlatState (bandState false true))
    BandJoin (Fin 2) :=
  .ofReach (bandLabel id [0, 1, 1, 0, 0, 1, 1, 0]) (fun r => inl (inr (bandLoop r)))
    bandJump 6 (by decide +kernel) (bandLabel_join _ _ (by decide +kernel)) bandJump_spec
    (by decide +kernel) (by decide +kernel)

/-- The curves of the move into the oriented state. -/
noncomputable def bandCurves₁ : PointLabelling (bandMate bandFlatState (bandState false true))
    (fun _ _ => False) (Fin 4) :=
  .ofReach (bandLabel ![0, 1] [2, 3, 3, 2, 2, 3, 3, 2])
    ![inl (inr (bandLoop 0)), inl (inr (bandLoop 1)), inr (inl (bandDart 0 0)),
      inr (inl (bandDart 0 1))]
    id 6 (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl) (by decide +kernel)
    (by decide +kernel)

/-- The regions of the move into the state against the directions. -/
noncomputable def bandRegions₂ : PointLabelling (bandMate bandFlatState (bandState true false))
    BandJoin (Fin 4) :=
  .ofReach (bandLabel ![0, 1] [0, 1, 2, 3, 3, 2, 1, 0])
    (fun r => inr (inl (bandDart 0 (![0, 1, 2, 3] r))))
    bandJump 6 (by decide +kernel) (bandLabel_join _ _ (by decide +kernel)) bandJump_spec
    (by decide +kernel) (by decide +kernel)

/-- The curves of the move into the state against the directions. -/
noncomputable def bandCurves₂ : PointLabelling (bandMate bandFlatState (bandState true false))
    (fun _ _ => False) (Fin 6) :=
  .ofReach (bandLabel ![0, 1] [2, 3, 4, 5, 5, 4, 3, 2])
    ![inl (inr (bandLoop 0)), inl (inr (bandLoop 1)), inr (inl (bandDart 0 0)),
      inr (inl (bandDart 0 1)), inr (inl (bandDart 0 2)), inr (inl (bandDart 0 3))]
    id 6 (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl) (by decide +kernel)
    (by decide +kernel)

/-- The regions of the saddle out of the oriented state. -/
noncomputable def bandSaddleRegions₁ :
    PointLabelling (bandTopMate false true) BandSaddleJoin (Fin 2) :=
  .ofReach (bandSaddleLabel [0, 1, 1, 0, 0, 1, 1, 0] [0, 1, 1, 0, 0, 1, 1, 0])
    ![inl (inl (bandDart 0 0)), inl (inl (bandDart 0 1))]
    Sum.swap 8 (by decide +kernel) (by decide +kernel) bandSaddleJoin_swap (by decide +kernel)
    (by decide +kernel)

/-- The curves of the saddle out of the oriented state. -/
noncomputable def bandSaddleCurves₁ :
    PointLabelling (bandTopMate false true) (fun _ _ => False) (Fin 4) :=
  .ofReach (bandSaddleLabel [0, 1, 1, 0, 0, 1, 1, 0] [2, 3, 3, 2, 2, 3, 3, 2])
    ![inl (inl (bandDart 0 0)), inl (inl (bandDart 0 1)), inr (inl (bandDart 0 0)),
      inr (inl (bandDart 0 1))]
    id 8 (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl) (by decide +kernel)
    (by decide +kernel)

/-- The regions of the saddle out of the state against the directions. -/
noncomputable def bandSaddleRegions₂ :
    PointLabelling (bandTopMate true false) BandSaddleJoin (Fin 2) :=
  .ofReach (bandSaddleLabel [0, 1, 1, 0, 0, 1, 1, 0] [0, 1, 1, 0, 0, 1, 1, 0])
    ![inl (inl (bandDart 0 0)), inl (inl (bandDart 0 1))]
    Sum.swap 8 (by decide +kernel) (by decide +kernel) bandSaddleJoin_swap (by decide +kernel)
    (by decide +kernel)

/-- The curves of the saddle out of the state against the directions. -/
noncomputable def bandSaddleCurves₂ :
    PointLabelling (bandTopMate true false) (fun _ _ => False) (Fin 2) :=
  .ofReach (bandSaddleLabel [0, 1, 1, 0, 0, 1, 1, 0] [0, 1, 1, 0, 0, 1, 1, 0])
    ![inl (inl (bandDart 0 0)), inl (inl (bandDart 0 1))]
    id 8 (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl) (by decide +kernel)
    (by decide +kernel)

/-- The glued regions along the oriented state. -/
noncomputable def bandGlued₁ : GlueLabelling bandRegions₁ bandSaddleRegions₁ (Fin 2) :=
  .ofReach _ _ (Sum.elim id id) inl [Sum.elim inr inl] 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The glued regions along the state against the directions. -/
noncomputable def bandGlued₂ : GlueLabelling bandRegions₂ bandSaddleRegions₂ (Fin 2) :=
  .ofReach _ _ (Sum.elim ![0, 1, 1, 0] id) inr
    [Sum.elim (fun r => inr (![0, 1, 1, 0] r)) (fun r => inl (![0, 1] r)),
      Sum.elim (fun r => inr (![0, 1, 1, 0] r)) (fun r => inl (![3, 2] r))] 4
    (by decide +kernel)
    (fun f hf a => by
      rcases List.mem_cons.1 hf with rfl | hf
      · refine .inr ⟨inl (Sum.elim (fun r : Fin 4 => bandDart 0 (![0, 1, 2, 3] r))
          (fun r : Fin 2 => bandDart 0 (![0, 1] r)) a), ?_⟩
        rcases a with a | a <;> fin_cases a
        all_goals first
          | exact .inl ⟨by decide +kernel, by decide +kernel⟩
          | exact .inr ⟨by decide +kernel, by decide +kernel⟩
      · obtain rfl := List.mem_singleton.1 hf
        refine .inr ⟨inl (Sum.elim (fun r : Fin 4 => bandDart 0 (![0, 1, 2, 3] r))
          (fun r : Fin 2 => bandDart 0 (![3, 2] r)) a), ?_⟩
        rcases a with a | a <;> fin_cases a
        all_goals first
          | exact .inl ⟨by decide +kernel, by decide +kernel⟩
          | exact .inr ⟨by decide +kernel, by decide +kernel⟩)
    (by decide +kernel) (by decide +kernel)

/-- The two glued surfaces have the same Euler characteristics. -/
theorem bandGlued_euler : ∀ g,
    bandGlued₁.eulerValue ![0, 1, 0, 1] ![0, 1, 0, 1] g =
      bandGlued₂.eulerValue ![0, 1, 0, 1, 2, 3] ![0, 1] g :=
  Fin.forall_fin_two.2
    ⟨Eq.trans (b := 0) (by decide +kernel) (Eq.symm (by decide +kernel)),
      Eq.trans (b := 0) (by decide +kernel) (Eq.symm (by decide +kernel))⟩

/-- A mark of the state of height one of the closed overlapping bigon. -/
noncomputable def bandTopMark :
    bandCode.StateMark bigonBand.frame.toCode.2 (bandState true true) :=
  (⟨Fin.cast (by decide +kernel) (0 : Fin 2),
    show IsDisoriented bigonBand.frame (bandState true true)
    (Fin.cast (by decide +kernel) (0 : Fin 2)) by decide +kernel⟩, false)

/-- The two composites of a second move with the saddles into the state of height one are one
surface. -/
theorem isHomeomorphic_bandBigon
    (h₁ : IsSeamPairing (stateMate (bandMate bandFlatState (bandState false true))))
    (h₂ : IsSeamPairing (stateMate (bandMate bandFlatState (bandState true false)))) :
    ((stateSurface h₁ BandJoin).comp (bandCode.saddleSurface bigonBand.frame.toCode.2
        (bandState false true) (bandState true true))).IsHomeomorphic
      ((stateSurface h₂ BandJoin).comp (bandCode.saddleSurface bigonBand.frame.toCode.2
        (bandState true false) (bandState true true))) := by
  refine glue_isHomeomorphic (h := h₁) (h' := bandCode.isSeamPairing_saddleMate _ _ _)
    (h₂ := h₂) (h₂' := bandCode.isSeamPairing_saddleMate _ _ _) bandGlued₁ bandGlued₂
    (by decide +kernel) (by decide +kernel)
    (subsingleton_glueSeam (inr (inr bandTopMark)) 4 (by decide +kernel))
    (subsingleton_glueSeam (inr (inr bandTopMark)) 10 (by decide +kernel))
    (bandCode.markEquiv _ _ bandTopMark) fun C => ?_
  rw [bandGlued₂.euler_comp bandCurves₂ bandSaddleCurves₂ (ρ := ![0, 1, 0, 1, 2, 3])
      (ρ' := ![0, 1]) (by decide +kernel) (by decide +kernel),
    bandGlued₁.euler_comp bandCurves₁ bandSaddleCurves₁ (ρ := ![0, 1, 0, 1])
      (ρ' := ![0, 1, 0, 1]) (by decide +kernel) (by decide +kernel),
    Equiv.apply_symm_apply]
  exact (bandGlued_euler _).symm

end bandCertificate

end ClarkMorrisonWalker.MoveOneTwoSanity
