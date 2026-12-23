/-
Tests for the chain maps of the steps of movies and of movies.
-/
import Canon.ClarkMorrisonWalker.MoveOneTwo.Sanity
import Canon.ClarkMorrisonWalker.MoveOneTwo.Witnesses.BandEquivalence
import Canon.ClarkMorrisonWalker.MoveThree.Sanity
import Canon.ClarkMorrisonWalker.StepEntry.Sanity
import Canon.ClarkMorrisonWalker.StepMap
import Canon.ClarkMorrisonWalker.StepMap.Witnesses.CurlRemoval
import Canon.ClarkMorrisonWalker.StepMap.Witnesses.FigureEight
import Canon.ClarkMorrisonWalker.StepSurface.Sanity
import Canon.Lemmas.BarNatan.RelabelOfMap
import Canon.Lemmas.ClarkMorrisonWalker.CircleLine
import Canon.Lemmas.ClarkMorrisonWalker.CurlExample
import Canon.Lemmas.ClarkMorrisonWalker.EntryHomotopy
import Canon.Lemmas.ClarkMorrisonWalker.HopfSwap
import Canon.Lemmas.ClarkMorrisonWalker.IslandExample
import Canon.Lemmas.ClarkMorrisonWalker.RelabelChainMap
import Canon.Lemmas.ClarkMorrisonWalker.RelabelComposite
import Canon.Lemmas.ClarkMorrisonWalker.SaddleExample
import Canon.Lemmas.ClarkMorrisonWalker.SphereClosing
import Canon.Lemmas.ClarkMorrisonWalker.ThirdMoveNonzero
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CrossinglessComplex
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CyclicMoveEquivalence
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.OutsideSaddle

/-!
# Tests for the chain maps of movies

* Birth, death and saddle: exactly one map, a disc or a pair of pants in its one entry, not zero.
* First move: where `ω ^ 2 = -1` a curl of either sign is added to a circle by exactly one map, an
  equivalence, and removed by the maps homotopic to its inverse, and by no others.
* Second move: the same for a bigon of a folded circle and of two overlapping circles.
* Third move: over the Gaussian integers at `ω = i` a strand slides under a crossing by the maps
  homotopic to an equivalence, and back by those homotopic to its inverse.
* At other units a Reidemeister move has no map.
* Locality: the maps of an interaction change nothing outside the hole and commute with the saddles
  there.
* Renumbering: exactly one map; exchanging the crossings of the Hopf link gives minus the product
  where both are disoriented, and the product elsewhere; renumberings compose; exchanging the
  crossings of a bigon that is added takes its sign away.
* Reordering: every order of the crossings is reached, by exactly one map, an isomorphism; the
  exchange of two crossings is `1` or `-1` on every smoothing; reorderings compose.
* Other orders: a move has the maps of the movie that reorders the crossings, performs it and
  reorders them again; the fold of a circle with its crossings exchanged has one map.
* Movies: without steps the identity alone; of one step the maps of the step; maps compose; a move
  and the move back give the class of the identity; a movie without third moves has one class; the
  birth and death of a circle, a sphere, has the map zero alone.
* Movie move 12: two movies make a figure eight; their maps differ by the factor `-ω⁻²`, so they
  are the same where `ω ^ 2 = -1`, and not even homotopic at `ω = 1`.
-/

namespace ClarkMorrisonWalker.StepMapSanity

open BarNatan BarNatan.MovieSanity CategoryTheory Sum
open FurtherNotions.ClarkMorrisonWalker (OrderedMove Reordering)

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- Without crossings there are no marks. -/
instance (X : OrientedTangleDiagram []) (a : Fin X.numCrossings → Bool)
    [IsEmpty (Fin X.numCrossings)] : IsEmpty (RecordMark X a) :=
  ⟨fun x => isEmptyElim (α := Fin X.numCrossings) x.1.1⟩

/-- There are no marks at the ends of a surface between diagrams without crossings. -/
theorem noMark {X Y : OrientedTangleDiagram []} [IsEmpty (Fin X.numCrossings)]
    [IsEmpty (Fin Y.numCrossings)] {a : Fin X.numCrossings → Bool}
    {a' : Fin Y.numCrossings → Bool}
    (m : EndMark (X.toCode.1.disorientedSmoothing X.toCode.2 a)
      (Y.toCode.1.disorientedSmoothing Y.toCode.2 a')) : False := by
  rcases m with (⟨c, -⟩ | ⟨c, -⟩) | (⟨c, -⟩ | ⟨c, -⟩)
  · exact isEmptyElim (α := Fin X.numCrossings) c
  · exact isEmptyElim (α := Fin X.numCrossings) c
  · exact isEmptyElim (α := Fin Y.numCrossings) c
  · exact isEmptyElim (α := Fin Y.numCrossings) c

/-- Seams between diagrams without crossings: none. -/
theorem isSeamPairing_of_isEmpty {X Y : OrientedTangleDiagram []}
    [IsEmpty (Fin X.numCrossings)] [IsEmpty (Fin Y.numCrossings)]
    {a : Fin X.numCrossings → Bool} {a' : Fin Y.numCrossings → Bool}
    (mate : RecordMark X a ⊕ RecordMark Y a' → RecordMark X a ⊕ RecordMark Y a') :
    IsSeamPairing (Diagram.PD.stateMate mate) := by
  exact ⟨fun m => (noMark m).elim, fun m => (noMark m).elim⟩

/-- A chain map is fixed by its entries. -/
theorem hom_ext_of_entries {X Y : OrientedTangleDiagram []}
    {φ ψ : recordComplex R ω X ⟶ recordComplex R ω Y}
    (e : ∀ a a', chainEntry φ a a' = chainEntry ψ a a') : φ = ψ :=
  MoveOneTwoSanity.eq_of_chainEntry e

/-- The entries of the zero map are zero. -/
theorem chainEntry_zero {X Y : OrientedTangleDiagram []} (a a') :
    chainEntry (0 : recordComplex R ω X ⟶ recordComplex R ω Y) a a' = 0 := by
  unfold chainEntry
  exact dite_eq_right_iff.2 fun _ => rfl

section crossingless

variable {X Y : OrientedTangleDiagram []} [IsEmpty (Fin X.numCrossings)]
  [IsEmpty (Fin Y.numCrossings)]

/-- The one state of a diagram without crossings has height zero. -/
theorem stateHeight_of_isEmpty (a : Fin X.numCrossings → Bool) :
    X.toCode.1.stateHeight X.toCode.2 a = 0 :=
  Finset.sum_eq_zero fun c _ => isEmptyElim (α := Fin X.numCrossings) c

/-- A surface from the one state to the one state is a chain map. -/
noncomputable def homOfEntry
    (x : ∀ a a', stateObject R ω X a ⟶ stateObject R ω Y a') :
    recordComplex R ω X ⟶ recordComplex R ω Y where
  f _ := fun s t => x s.1 t.1
  comm' i j hij := by
    have hX : (recordComplex R ω X).d i j = 0 := by
      subst hij
      refine (CochainComplex.of_d (X.toCode.1.cubeObj X.toCode.2 R ω)
        (X.toCode.1.cubeDifferential X.toCode.2 R ω) i).trans ?_
      funext s t
      show X.toCode.1.edgeMap X.toCode.2 R ω s.1 t.1 = 0
      exact Finset.sum_eq_zero fun c _ => isEmptyElim (α := Fin X.numCrossings) c
    have hY : (recordComplex R ω Y).d i j = 0 := by
      subst hij
      refine (CochainComplex.of_d (Y.toCode.1.cubeObj Y.toCode.2 R ω)
        (Y.toCode.1.cubeDifferential Y.toCode.2 R ω) i).trans ?_
      funext s t
      show Y.toCode.1.edgeMap Y.toCode.2 R ω s.1 t.1 = 0
      exact Finset.sum_eq_zero fun c _ => isEmptyElim (α := Fin Y.numCrossings) c
    rw [hX, hY]
    exact Limits.comp_zero.trans Limits.zero_comp.symm

theorem chainEntry_homOfEntry
    (x : ∀ a a', stateObject R ω X a ⟶ stateObject R ω Y a') (a a') :
    chainEntry (homOfEntry x) a a' = x a a' := by
  unfold chainEntry
  exact (dif_pos ((stateHeight_of_isEmpty a').trans (stateHeight_of_isEmpty a).symm)).trans rfl

end crossingless

/-- A surface between diagrams without crossings all of whose circles are on one region is a
sphere with a hole for each of them. -/
theorem eulerChar_of_isEmpty {X Y : OrientedTangleDiagram []}
    [IsEmpty (Fin X.numCrossings)] [IsEmpty (Fin Y.numCrossings)]
    {a : Fin X.numCrossings → Bool} {a' : Fin Y.numCrossings → Bool}
    {mate : RecordMark X a ⊕ RecordMark Y a' → RecordMark X a ⊕ RecordMark Y a'}
    (h : IsSeamPairing (Diagram.PD.stateMate mate))
    (join : CodePoint X.toCode ⊕ CodePoint Y.toCode →
      CodePoint X.toCode ⊕ CodePoint Y.toCode → Prop)
    [Nonempty (X.toCode.1.UnmarkedCircle X.toCode.2 a ⊕ Y.toCode.1.UnmarkedCircle Y.toCode.2 a')]
    (hone : Subsingleton (Diagram.PD.stateSurface h join).Region) :
    (Diagram.PD.stateSurface h join).eulerChar = 2 - Nat.card
        (X.toCode.1.UnmarkedCircle X.toCode.2 a ⊕ Y.toCode.1.UnmarkedCircle Y.toCode.2 a') ∧
      (DisorientedCobordism.mk (Diagram.PD.stateSurface h join)).degree = 2 - Nat.card
        (X.toCode.1.UnmarkedCircle X.toCode.2 a ⊕ Y.toCode.1.UnmarkedCircle Y.toCode.2 a') := by
  set Z := Diagram.PD.stateSurface h join
  have : IsEmpty Z.Seam := ⟨fun z => noMark (X := X) (Y := Y) (a := a) (a' := a') z.1⟩
  obtain ⟨c⟩ := ‹Nonempty
    (X.toCode.1.UnmarkedCircle X.toCode.2 a ⊕ Y.toCode.1.UnmarkedCircle Y.toCode.2 a')›
  let r : Z.Region := Z.regionOf (Sum.elim inl (fun C => inr (inl C)) c)
  have hr : ∀ q, q = r := fun q => Subsingleton.elim q r
  have hcurve : Nat.card (Z.BoundaryCurve r) = Nat.card
      (X.toCode.1.UnmarkedCircle X.toCode.2 a ⊕ Y.toCode.1.UnmarkedCircle Y.toCode.2 a') := by
    let g : Z.BoundaryCurve r →
        X.toCode.1.UnmarkedCircle X.toCode.2 a ⊕ Y.toCode.1.UnmarkedCircle Y.toCode.2 a' :=
      Quot.lift (fun p => Sum.elim inl (Sum.elim inr fun z => isEmptyElim (α := Z.Seam) z.1) p.1)
        fun p q hpq => by
          rcases hpq with ⟨x, -, -⟩ | ⟨x, -, -⟩
          · exact (noMark (X := X) (Y := Y) (a := a) (a' := a') (inl (inl x.1))).elim
          · exact (noMark (X := X) (Y := Y) (a := a) (a' := a') (inr (inl x.1))).elim
    refine Nat.card_eq_of_bijective g ⟨?_, fun C => ?_⟩
    · rintro ⟨⟨p, hp⟩⟩ ⟨⟨q, hq⟩⟩ he
      rcases p with p | p | ⟨z, -⟩
      · rcases q with q | q | ⟨z, -⟩
        · obtain rfl := Sum.inl.inj he
          rfl
        · exact absurd he Sum.inl_ne_inr
        · exact (IsEmpty.false z).elim
      · rcases q with q | q | ⟨z, -⟩
        · exact absurd he Sum.inr_ne_inl
        · obtain rfl := Sum.inr.inj he
          rfl
        · exact (IsEmpty.false z).elim
      · exact (IsEmpty.false z).elim
    · exact ⟨Quot.mk _ ⟨Sum.elim inl (fun C => inr (inl C)) C, hr _⟩, by cases C <;> rfl⟩
  have hchar : Z.eulerChar = 2 - Nat.card
      (X.toCode.1.UnmarkedCircle X.toCode.2 a ⊕ Y.toCode.1.UnmarkedCircle Y.toCode.2 a') := by
    have : IsEmpty {m : EndMark (X.toCode.1.disorientedSmoothing X.toCode.2 a)
        (Y.toCode.1.disorientedSmoothing Y.toCode.2 a') // m.isEntry = true} :=
      ⟨fun m => noMark m.1⟩
    rw [DisorientedSurface.eulerChar, finsum_eq_single _ r fun q hq => absurd (hr q) hq,
      Nat.card_of_isEmpty]
    show (2 : ℤ) - (Nat.card (Z.BoundaryCurve r) : ℤ) - 0 = _
    rw [hcurve, sub_zero]
  refine ⟨hchar, ?_⟩
  show Z.eulerChar - 2 * ∑ᶠ q, (Z.dots q : ℤ) = _
  have hd : ∑ᶠ q, (Z.dots q : ℤ) = 0 := finsum_eq_zero_of_forall_eq_zero fun q => rfl
  rw [hchar, hd, mul_zero, sub_zero]

instance : IsEmpty (Fin islandEmpty.frame.numCrossings) :=
  Fintype.card_eq_zero_iff.1 (by decide +kernel)

instance (b : Bool) : IsEmpty (Fin (islandCircle b).frame.numCrossings) :=
  Fintype.card_eq_zero_iff.1 (by cases b <;> decide +kernel)

/-- The surface of the birth. -/
noncomputable def birthSurface (b : Bool) (a a') :=
  Diagram.PD.stateSurface
    (isSeamPairing_of_isEmpty (actMate island noPieces islandEmpty.region islandEmpty.seam
      islandEmpty.isRegionGluing (islandCircle b).region (islandCircle b).seam
      (islandCircle b).isRegionGluing id (a := a) (a' := a')))
    (ActJoin island noPieces islandEmpty.region islandEmpty.seam
      islandEmpty.isRegionGluing (islandCircle b).region (islandCircle b).seam
      (islandCircle b).isRegionGluing fun _ _ => False)

/-- The birth of a circle has exactly one chain map, whose one entry is the disc. -/
theorem existsUnique_birth (b : Bool) :
    ∃! φ : recordComplex R ω islandEmpty.frame ⟶
        recordComplex R ω (islandCircle b).frame,
      IsStepMap (birthStep b) φ := by
  have agree : ∀ a a', AgreesOutside (OrientedTangleDiagram.circles 0 Fin.elim0)
      (OrientedTangleDiagram.circles 1 fun _ => b) noPieces a a' := fun _ _ y => y.1.elim0
  refine ⟨homOfEntry fun a a' =>
    DisCob.ofSurface (birthSurface b a a'), ⟨⟨rfl, rfl, ⟨.birth b⟩⟩, fun a a' => .inl ⟨agree a a',
      1,
      id, fun _ _ => False, ⟨rfl, rfl, rfl⟩, isSeamPairing_of_isEmpty _, ?_⟩⟩, fun φ hφ => ?_⟩
  · rw [one_smul]
    exact chainEntry_homOfEntry _ a a'
  · refine hom_ext_of_entries fun a a' => ?_
    rcases hφ.2 a a' with ⟨-, k, mate, join, ⟨rfl, rfl, rfl⟩, _, hx⟩ | ⟨hno, -⟩
    · rw [one_smul] at hx
      exact hx.trans (chainEntry_homOfEntry
        (fun a a' => DisCob.ofSurface (birthSurface b a a')) a a').symm
    · exact absurd ⟨rfl, rfl, rfl⟩ (hno (agree a a') 1 id fun _ _ => False)

set_option synthInstance.maxSize 1024

/-- The circle born on the island is the one circle between the two diagrams. -/
theorem birth_card (b : Bool) :
    ∀ a a', Fintype.card (islandEmpty.frame.toCode.1.UnmarkedCircle islandEmpty.frame.toCode.2 a ⊕
      (islandCircle b).frame.toCode.1.UnmarkedCircle (islandCircle b).frame.toCode.2 a') = 1 := by
  cases b <;> decide +kernel

/-- The empty diagram has no circle. -/
theorem birth_no_circle (a : islandEmpty.frame.toCode.1.State) :
    IsEmpty (islandEmpty.frame.toCode.1.UnmarkedCircle islandEmpty.frame.toCode.2 a) := by
  rw [← Fintype.card_eq_zero_iff]
  revert a
  decide +kernel

/-- The surface of a birth has one region. -/
theorem birth_subsingleton (b : Bool) (a : islandEmpty.frame.toCode.1.State)
    (a' : (islandCircle b).frame.toCode.1.State) : Subsingleton (birthSurface b a a').Region := by
  obtain ⟨c, hc⟩ := Fintype.card_eq_one_iff.1 (birth_card b a a')
  have := birth_no_circle a
  refine ⟨Quot.ind fun p => Quot.ind fun q => congrArg _ ?_⟩
  rcases p with p | p | ⟨⟨z, -⟩, -⟩
  · exact this.elim p
  · rcases q with q | q | ⟨⟨z, -⟩, -⟩
    · exact this.elim q
    · exact congrArg (fun x => inr (inl x)) (Sum.inr.inj ((hc (inr p)).trans (hc (inr q)).symm))
    · exact (noMark z).elim
  · exact (noMark z).elim

/-- The disc of a birth has Euler characteristic and degree one. -/
theorem birth_degree (b : Bool) (a : islandEmpty.frame.toCode.1.State)
    (a' : (islandCircle b).frame.toCode.1.State) :
    (birthSurface b a a').eulerChar = 1 ∧
      (DisorientedCobordism.mk (birthSurface b a a')).degree = 1 := by
  have hc := birth_card b a a'
  obtain ⟨c, hc'⟩ := Fintype.card_eq_one_iff.1 hc
  have : Nonempty _ := ⟨c⟩
  have hn : (Nat.card (islandEmpty.frame.toCode.1.UnmarkedCircle islandEmpty.frame.toCode.2 a ⊕
      (islandCircle b).frame.toCode.1.UnmarkedCircle (islandCircle b).frame.toCode.2 a') : ℤ) =
        1 := by
    rw [Nat.card_eq_fintype_card, hc]; rfl
  have h := eulerChar_of_isEmpty (isSeamPairing_of_isEmpty _) (X := islandEmpty.frame)
    (Y := (islandCircle b).frame) (a := a) (a' := a')
    (mate := actMate island noPieces islandEmpty.region islandEmpty.seam
      islandEmpty.isRegionGluing (islandCircle b).region (islandCircle b).seam
      (islandCircle b).isRegionGluing id)
    (join := ActJoin island noPieces islandEmpty.region islandEmpty.seam
      islandEmpty.isRegionGluing (islandCircle b).region (islandCircle b).seam
      (islandCircle b).isRegionGluing fun _ _ => False) (birth_subsingleton b a a')
  rw [hn] at h
  exact h

open FigureEight in
/-- The entries of a birth are discs. -/
theorem isDisc_birth {b : Bool}
    {φ : recordComplex R ω islandEmpty.frame ⟶ recordComplex R ω (islandCircle b).frame}
    (hφ : IsStepMap (birthStep b) φ) (a a') : IsDisc (chainEntry φ a a') := by
  rcases hφ.2 a a' with ⟨-, k, mate, join, ⟨rfl, rfl, rfl⟩, _, hx⟩ | ⟨hno, -⟩
  · rw [one_smul] at hx
    have := birth_subsingleton b a a'
    refine ⟨birthSurface b a a', ⟨fun z => noMark z.1⟩, this, fun r => ⟨?_, rfl⟩, hx⟩
    have : IsEmpty {m : EndMark
        (islandEmpty.frame.toCode.1.disorientedSmoothing islandEmpty.frame.toCode.2 a)
        ((islandCircle b).frame.toCode.1.disorientedSmoothing (islandCircle b).frame.toCode.2 a') //
          m.isEntry = true} := ⟨fun m => noMark m.1⟩
    have h := (birth_degree b a a').1
    rwa [DisorientedSurface.eulerChar,
      finsum_eq_single _ r fun q hq => absurd (Subsingleton.elim q r) hq, Nat.card_of_isEmpty,
      Nat.cast_zero, sub_zero] at h
  · exact absurd ⟨rfl, rfl, rfl⟩ (hno (fun y => y.1.elim0) 1 id fun _ _ => False)

instance (a : Bool) : IsEmpty (Fin (ringFlat a).frame.numCrossings) :=
  Fintype.card_eq_zero_iff.1 (by cases a <;> decide +kernel)

instance (a : Bool) : IsEmpty (Fin (ringTurnback a).frame.numCrossings) :=
  Fintype.card_eq_zero_iff.1 (by cases a <;> decide +kernel)

/-- The saddle that splits the circle leaves a circle. -/
theorem split_circle_pos (a : Bool) (w : (ringTurnback a).frame.toCode.1.State) :
    0 < Fintype.card ((ringTurnback a).frame.toCode.1.UnmarkedCircle
      (ringTurnback a).frame.toCode.2 w) := by
  revert w
  cases a <;> decide +kernel

/-- The saddle that splits a circle is a pair of pants: one region with three boundary circles,
of Euler characteristic and degree `-1`. -/
theorem split_degree (a : Bool) (v : (ringFlat a).frame.toCode.1.State)
    (w : (ringTurnback a).frame.toCode.1.State)
    (h : IsSeamPairing (Diagram.PD.stateMate (actMate (ring a) noPieces (ringFlat a).region
      (ringFlat a).seam (ringFlat a).isRegionGluing (ringTurnback a).region (ringTurnback a).seam
      (ringTurnback a).isRegionGluing id (a := v) (a' := w)))) :
    let Z := Diagram.PD.stateSurface h (ActJoin (ring a) noPieces (ringFlat a).region
      (ringFlat a).seam (ringFlat a).isRegionGluing (ringTurnback a).region (ringTurnback a).seam
      (ringTurnback a).isRegionGluing fun _ _ => False)
    Z.eulerChar = -1 ∧ (DisorientedCobordism.mk Z).degree = -1 := by
  intro Z
  have facts : ∀ (a : Bool) (v : (ringFlat a).frame.toCode.1.State)
      (w : (ringTurnback a).frame.toCode.1.State),
      Fintype.card ((ringFlat a).frame.toCode.1.UnmarkedCircle (ringFlat a).frame.toCode.2 v ⊕
          (ringTurnback a).frame.toCode.1.UnmarkedCircle (ringTurnback a).frame.toCode.2 w) = 3 ∧
        (∀ C : (ringFlat a).frame.toCode.1.UnmarkedCircle (ringFlat a).frame.toCode.2 v,
          ∃ l : Fin 1, (ringFlat a).frame.toCode.1.loopCircle v
            (Fin.cast (by cases a <;> decide +kernel) l) = C.1) ∧
        ∀ C : (ringTurnback a).frame.toCode.1.UnmarkedCircle (ringTurnback a).frame.toCode.2 w,
          (∃ l : Fin 2, (ringTurnback a).frame.toCode.1.loopCircle w
            (Fin.cast (by cases a <;> decide +kernel) l) = C.1) ∧
          0 < Fintype.card
            ((ringFlat a).frame.toCode.1.UnmarkedCircle (ringFlat a).frame.toCode.2 v) := by
    intro a
    cases a <;> decide +kernel
  obtain ⟨hc, hl, hl'⟩ := facts a v w
  have hsplit : 0 < Fintype.card ((ringTurnback a).frame.toCode.1.UnmarkedCircle
      (ringTurnback a).frame.toCode.2 w) := split_circle_pos a w
  have : Nonempty ((ringFlat a).frame.toCode.1.UnmarkedCircle (ringFlat a).frame.toCode.2 v ⊕
      (ringTurnback a).frame.toCode.1.UnmarkedCircle (ringTurnback a).frame.toCode.2 w) :=
    Fintype.card_pos_iff.1 (by omega)
  have hconn : ∀ C C', (Z.regionOf (inl C)) = Z.regionOf (inr (inl C')) := fun C C' => by
    obtain ⟨l, hl⟩ := hl C
    obtain ⟨⟨l', hl'⟩, -⟩ := hl' C'
    exact Quot.sound (.inr ⟨inl (inl C), inr (inl C'),
      ⟨_, _, StepSurfaceSanity.actJoin_split a l l', .inl hl, .inr hl'⟩, rfl, rfl⟩)
  obtain ⟨C'⟩ := Fintype.card_pos_iff.1 hsplit
  obtain ⟨C₀⟩ := Fintype.card_pos_iff.1 (hl' C').2
  have hone : ∀ p, Z.regionOf p = Z.regionOf (inr (inl C')) := by
    rintro (C | C | ⟨⟨z, -⟩, -⟩)
    · exact hconn C C'
    · exact (hconn C₀ C).symm.trans (hconn C₀ C')
    · exact (noMark z).elim
  have hh := eulerChar_of_isEmpty h _ (X := (ringFlat a).frame) (Y := (ringTurnback a).frame)
    ⟨Quot.ind fun p => Quot.ind fun q => (hone p).trans (hone q).symm⟩
  rw [Nat.card_eq_fintype_card, hc] at hh
  exact hh

/-- The surface of the saddle that splits a circle, between the one state before and the one
after. -/
noncomputable def splitSurface (a : Bool) (v : Fin (ringFlat a).frame.numCrossings → Bool)
    (w : Fin (ringTurnback a).frame.numCrossings → Bool) :=
  Diagram.PD.stateSurface
    (isSeamPairing_of_isEmpty (X := (ringFlat a).frame) (Y := (ringTurnback a).frame) (a := v)
      (a' := w) (actMate (ring a) noPieces (ringFlat a).region (ringFlat a).seam
        (ringFlat a).isRegionGluing (ringTurnback a).region (ringTurnback a).seam
        (ringTurnback a).isRegionGluing id (a := v) (a' := w)))
    (ActJoin (ring a) noPieces (ringFlat a).region (ringFlat a).seam (ringFlat a).isRegionGluing
      (ringTurnback a).region (ringTurnback a).seam (ringTurnback a).isRegionGluing
      fun _ _ => False)

/-- The saddle that splits a circle has exactly one map, the pair of pants in its one entry. -/
theorem existsUnique_split (a : Bool) :
    ∃! φ : recordComplex R ω (ringFlat a).frame ⟶ recordComplex R ω (ringTurnback a).frame,
      IsStepMap (splitStep a) φ := by
  have agree : ∀ v w, AgreesOutside (OrientedTangleDiagram.flat a)
      (OrientedTangleDiagram.turnback a) noPieces v w := fun _ _ y => y.1.elim0
  refine ⟨homOfEntry fun v w => DisCob.ofSurface (splitSurface a v w),
    ⟨⟨rfl, rfl, ⟨.saddle a⟩⟩, fun v w => .inl ⟨agree v w, 1, id, fun _ _ => False,
      ⟨rfl, rfl, rfl⟩, isSeamPairing_of_isEmpty _, ?_⟩⟩, fun φ hφ => ?_⟩
  · rw [one_smul]
    exact chainEntry_homOfEntry _ v w
  · refine hom_ext_of_entries fun v w => ?_
    rcases hφ.2 v w with ⟨-, k, mate, join, ⟨rfl, rfl, rfl⟩, _, hx⟩ | ⟨hno, -⟩
    · rw [one_smul] at hx
      exact hx.trans (chainEntry_homOfEntry
        (fun v w => DisCob.ofSurface (splitSurface a v w)) v w).symm
    · exact absurd ⟨rfl, rfl, rfl⟩ (hno (agree v w) 1 id fun _ _ => False)

/-- A movie without steps has the identity alone; a movie of one step has the maps of that
step. -/
theorem isMovieMap_nil_and_one
    {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y)
    (φ : recordComplex R ω X ⟶ recordComplex R ω Y) :
    (∀ ψ : recordComplex R ω X ⟶ _, IsMovieMap (Movie.nil X) ψ ↔ ψ = 𝟙 _) ∧
      (IsMovieMap (Movie.snoc (Movie.nil X) σ) φ ↔ IsStepMap σ φ) := by
  refine ⟨fun ψ => Iff.rfl, ⟨?_, fun h => ⟨_, φ, rfl, h, (Category.id_comp φ).symm⟩⟩⟩
  rintro ⟨ψ, χ, rfl, h, rfl⟩
  rwa [Category.id_comp]

open IslandExample in
/-- Over the field with two elements every entry of a map of the interaction that births a circle
on the island is nonzero. -/
theorem isActMap_birth_ne_zero
    (φ : recordComplex (ZMod 2) 1 frame ⟶ recordComplex (ZMod 2) 1 circleFrame)
    (hφ : IsActMap (D := IslandExample.code) others (LocalStep.birth true) φ) (a a') :
    chainEntry φ a a' ≠ 0 := by
  rcases hφ.2 a a' with ⟨-, k, mate, join, ⟨rfl, -, -⟩, hs, hx⟩ | ⟨hno, -⟩
  · rw [hx, one_smul]
    exact ofSurface_circle_ne_zero _ hs _
  · exact absurd ⟨rfl, rfl, rfl⟩ (hno (fun z => z.1.elim0) 1 id fun _ _ => False)

open IslandExample in
/-- Over the field with two elements zero is no map of the birth of a circle on the island. -/
theorem not_isStepMap_zero :
    ¬ IsStepMap (MovieStep.act IslandExample.code (LocalStep.birth true) others region seam
        isRegionGluing circleRegion circleSeam isRegionGluing_circle)
      (0 : recordComplex (ZMod 2) 1 frame ⟶ recordComplex (ZMod 2) 1 circleFrame) :=
  fun h => isActMap_birth_ne_zero _ h (fun c => isEmptyElim (α := Fin frame.numCrossings) c)
    (fun c => isEmptyElim (α := Fin circleFrame.numCrossings) c)
    (chainEntry_zero _ _)

/-- Two homotopy equivalences with homotopic inverses are homotopic. -/
theorem homotopic_of_homotopic_inv {C C' : CochainComplex (Mat_ (DisCob R ω)) ℤ}
    (e e' : HomotopyEquiv C C') (H : Nonempty (Homotopy e.inv e'.inv)) :
    Nonempty (Homotopy e.hom e'.hom) := by
  obtain ⟨H⟩ := H
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩
  have hi : (HomotopyCategory.isoOfHomotopyEquiv e).inv =
      (HomotopyCategory.isoOfHomotopyEquiv e').inv :=
    HomotopyCategory.eq_of_homotopy _ _ H
  have he : (HomotopyCategory.isoOfHomotopyEquiv e).symm =
      (HomotopyCategory.isoOfHomotopyEquiv e').symm := Iso.ext hi
  exact congrArg Iso.inv he

/-! ### Interactions -/

section interaction

open OrientedTangleDiagram (strand kink parallel bigon triangle triangle')

variable {d : ℕ} {ss : Fin d → List Bool} {T : ∀ j, OrientedTangleDiagram (ss j)} {s₀ : List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀}

/-- The maps of an interaction in the hole `0` of `D`, between two numbered diagrams. -/
abbrev IsActMapOf (σ : LocalStep L L') (N : Numbering D (withActive L T))
    (N' : Numbering D (withActive L' T))
    (φ : recordComplex R ω N.frame ⟶ recordComplex R ω N'.frame) : Prop :=
  IsActMap (D := D) T σ φ

/-- **A Reidemeister move**, an interaction with crossings, **has maps only where
`ω ^ 2 = -1`**. -/
theorem sq_eq_neg_one_of_isActMapOf {σ : LocalStep L L'}
    (hσ : L.numCrossings + L'.numCrossings ≠ 0) {N : Numbering D (withActive L T)}
    {N' : Numbering D (withActive L' T)}
    {φ : recordComplex R ω N.frame ⟶ recordComplex R ω N'.frame} (hφ : IsActMapOf σ N N' φ) :
    (ω : R) ^ 2 = -1 := by
  cases σ with
  | r1 | r1Inv | r2 | r2Inv | r3 | r3Inv => exact hφ.1
  | birth | death | saddle => exact absurd rfl hσ

/-- A Reidemeister move and the move back. -/
inductive IsBack : ∀ {s₀ : List Bool} {L L' : OrientedTangleDiagram s₀},
    LocalStep L L' → LocalStep L' L → Prop
  | curl (b a) : IsBack (.r1Inv b a) (.r1 b a)
  | bigon (a c) : IsBack (.r2Inv a c) (.r2 a c)
  | triangle (h a b c) : IsBack (.r3 h a b c) (.r3Inv h a b c)

/-- The maps of the move back are the homotopy inverses of those of the move. -/
theorem isActMapOf_back_iff {σ : LocalStep L L'} {τ : LocalStep L' L} (h : IsBack σ τ)
    (N : Numbering D (withActive L T)) (N' : Numbering D (withActive L' T))
    (φ : recordComplex R ω N'.frame ⟶ recordComplex R ω N.frame) :
    IsActMapOf τ N' N φ ↔ ∃ e : HomotopyEquiv _ _, e.hom = φ ∧ IsActMapOf σ N N' e.inv := by
  cases h <;> exact ⟨fun ⟨hω, e, h, he⟩ => ⟨e, h, hω, he⟩, fun ⟨e, h, hω, he⟩ => ⟨hω, e, h, he⟩⟩

/-- **The choice of the inverse is free up to homotopy only**: what is homotopic to a map of the
move back is one. -/
theorem isActMapOf_back_of_homotopy {σ : LocalStep L L'} {τ : LocalStep L' L} (h : IsBack σ τ)
    {N : Numbering D (withActive L T)} {N' : Numbering D (withActive L' T)}
    {φ ψ : recordComplex R ω N'.frame ⟶ recordComplex R ω N.frame} (hφ : IsActMapOf τ N' N φ)
    (H : Homotopy ψ φ) : IsActMapOf τ N' N ψ := by
  obtain ⟨e, rfl, he⟩ := (isActMapOf_back_iff h N N' φ).1 hφ
  exact (isActMapOf_back_iff h N N' ψ).2 ⟨⟨ψ, e.inv, (H.compRight e.inv).trans e.homotopyHomInvId,
    (H.compLeft e.inv).trans e.homotopyInvHomId⟩, rfl, he⟩

/-- The maps of a third move are closed under homotopy. -/
theorem isActMapOf_third_of_homotopy {h : Equiv.Perm (Fin 3)} {a b c : Bool}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) []}
    {N : Numbering D (withActive (triangle h a b c) T)}
    {N' : Numbering D (withActive (triangle' h a b c) T)}
    {φ ψ : recordComplex R ω N.frame ⟶ recordComplex R ω N'.frame}
    (hφ : IsActMapOf (.r3 h a b c) N N' φ) (H : Homotopy ψ φ) :
    IsActMapOf (.r3 h a b c) N N' ψ :=
  ⟨hφ.1, MoveThreeSanity.isThirdMoveMap_of_homotopy hφ.2 H⟩

/-- The third moves, forwards and backwards. -/
def IsThird {s₀ : List Bool} {L L' : OrientedTangleDiagram s₀} : LocalStep L L' → Prop
  | .r3 .. | .r3Inv .. => True
  | _ => False

/-- **An interaction other than a third move has one class of maps up to homotopy**, over every
ring. -/
theorem homotopic_of_isActMapOf {σ : LocalStep L L'} (hσ : ¬ IsThird σ)
    {N : Numbering D (withActive L T)} {N' : Numbering D (withActive L' T)}
    {φ φ' : recordComplex R ω N.frame ⟶ recordComplex R ω N'.frame} (hφ : IsActMapOf σ N N' φ)
    (hφ' : IsActMapOf σ N N' φ') : Nonempty (Homotopy φ φ') := by
  cases σ with
  | r1 b a =>
    obtain ⟨-, e, rfl, he⟩ := hφ
    obtain ⟨-, e', rfl, he'⟩ := hφ'
    exact homotopic_of_homotopic_inv e e' ⟨Homotopy.ofEq (hom_ext_of_entries fun s t =>
      MoveOneTwoSanity.isKinkMap_unique b a he he' s t)⟩
  | r1Inv b a =>
    exact ⟨Homotopy.ofEq (hom_ext_of_entries fun s t =>
      MoveOneTwoSanity.isKinkMap_unique b a hφ.2 hφ'.2 s t)⟩
  | r2 a c =>
    obtain ⟨-, e, rfl, he⟩ := hφ
    obtain ⟨-, e', rfl, he'⟩ := hφ'
    exact homotopic_of_homotopic_inv e e' ⟨Homotopy.ofEq (hom_ext_of_entries fun s t =>
      MoveOneTwoSanity.isBigonMap_unique a c he he' s t)⟩
  | r2Inv a c =>
    exact ⟨Homotopy.ofEq (hom_ext_of_entries fun s t =>
      MoveOneTwoSanity.isBigonMap_unique a c hφ.2 hφ'.2 s t)⟩
  | r3 => exact (hσ trivial).elim
  | r3Inv => exact (hσ trivial).elim
  | birth b => exact ⟨Homotopy.ofEq (StepEntrySanity.isMorseMap_unique _ _ _ _ _ _ _ _ hφ hφ')⟩
  | death b => exact ⟨Homotopy.ofEq (StepEntrySanity.isMorseMap_unique _ _ _ _ _ _ _ _ hφ hφ')⟩
  | saddle b => exact ⟨Homotopy.ofEq (StepEntrySanity.isMorseMap_unique _ _ _ _ _ _ _ _ hφ hφ')⟩

/-- The states of the diagram with `L` in the hole. -/
abbrev StateWith (L : OrientedTangleDiagram s₀) (T : ∀ j, OrientedTangleDiagram (ss j)) : Type :=
  Fin (∑ j, (withActive L T j).numCrossings) → Bool

/-- A crossing outside the hole, among those of the diagram. -/
abbrev outside (L : OrientedTangleDiagram s₀) (T : ∀ j, OrientedTangleDiagram (ss j))
    (y : Σ j, Fin (T j).numCrossings) : Fin (∑ j, (withActive L T j).numCrossings) :=
  (holeCrossing L T).symm (inr y)

/-- The state with the second resolution at a crossing outside the hole. -/
abbrev raised (s : StateWith L T) (y : Σ j, Fin (T j).numCrossings) : StateWith L T :=
  Function.update s (outside L T y) true

/-- The surface of the saddles between two states. -/
noncomputable abbrev saddleEntry (R : Type) [CommRing R] (ω : Rˣ) (X : OrientedTangleDiagram [])
    (s t : Fin X.numCrossings → Bool) : stateObject R ω X s ⟶ stateObject R ω X t :=
  DisCob.ofSurface (X.toCode.1.saddleSurface X.toCode.2 s t)

/-- A birth, a death, a saddle or a move that adds crossings. -/
abbrev IsDirect (_ : LocalStep L L') : Prop :=
  L.numCrossings + L'.numCrossings = 0 ∨ L.numCrossings < L'.numCrossings

/-- **The maps of an interaction are local**: between states that disagree outside the hole they
have no entry, and they commute with the saddle at every crossing there. -/
theorem isActMapOf_local {σ : LocalStep L L'} (hσ : IsDirect σ) {N : Numbering D (withActive L T)}
    {N' : Numbering D (withActive L' T)}
    {φ : recordComplex R ω N.frame ⟶ recordComplex R ω N'.frame} (hφ : IsActMapOf σ N N' φ)
    (s : StateWith L T) (t : StateWith L' T) :
    (¬ AgreesOutside L L' T s t → chainEntry φ s t = 0) ∧
      ∀ y, s (outside L T y) = false → t (outside L' T y) = false →
        chainEntry φ s t ≫ saddleEntry R ω N'.frame t (raised t y) =
          saddleEntry R ω N.frame s (raised s y) ≫ chainEntry φ (raised s y) (raised t y) :=
  ⟨FurtherTheory.chainEntry_eq_zero_of_isActMap hσ hφ s t,
    fun y hs ht => FurtherTheory.saddle_outside_comp hσ hφ y s t hs ht⟩

end interaction

/-! ### Reidemeister moves on circles -/

section moves

open MoveOneTwoSanity (flatRing bigonRing flatBand bigonBand stack)

/-- If an equivalence is the one map of a move, the maps of the move back are those homotopic to
its inverse. -/
theorem isActMapOf_back_iff_homotopy {d : ℕ} {ss : Fin d → List Bool}
    {T : ∀ j, OrientedTangleDiagram (ss j)} {s₀ : List Bool}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
    {L L' : OrientedTangleDiagram s₀} {σ : LocalStep L L'} {τ : LocalStep L' L} (h : IsBack σ τ)
    {N : Numbering D (withActive L T)} {N' : Numbering D (withActive L' T)}
    (e : HomotopyEquiv (recordComplex R ω N.frame) (recordComplex R ω N'.frame))
    (he : ∀ φ, IsActMapOf σ N N' φ ↔ φ = e.hom)
    (ψ : recordComplex R ω N'.frame ⟶ recordComplex R ω N.frame) :
    IsActMapOf τ N' N ψ ↔ Nonempty (Homotopy ψ e.inv) := by
  refine ⟨fun hψ => ?_, fun ⟨H⟩ => isActMapOf_back_of_homotopy h
    ((isActMapOf_back_iff h N N' e.inv).2 ⟨e.symm, rfl, (he _).2 rfl⟩) H⟩
  obtain ⟨e', rfl, he'⟩ := (isActMapOf_back_iff h N N' ψ).1 hψ
  exact homotopic_of_homotopic_inv e' e.symm ⟨Homotopy.ofEq ((he _).1 he')⟩

/-- **A positive curl on a circle**: where `ω ^ 2 = -1` it is added by one map, an equivalence, and
removed by the maps homotopic to the inverse, whichever way the circle runs. -/
theorem isActMapOf_curl_positive (a : Bool) (hω : (ω : R) ^ 2 = -1) :
    ∃ e : HomotopyEquiv (recordComplex R ω (loopStrand a).frame)
        (recordComplex R ω (loopKink false a).frame),
      (∀ φ, IsActMapOf (.r1Inv false a) (loopStrand a) (loopKink false a) φ ↔ φ = e.hom) ∧
        ∀ ψ, IsActMapOf (.r1 false a) (loopKink false a) (loopStrand a) ψ ↔
          Nonempty (Homotopy ψ e.inv) :=
  let ⟨e, he⟩ := MoveOneTwoSanity.isKinkMap_positive_homotopyEquiv a R ω
  have he := fun φ => (and_iff_right hω).trans (he φ)
  ⟨e, he, isActMapOf_back_iff_homotopy (.curl false a) e he⟩

/-- **A negative curl on a circle**: the same. -/
theorem isActMapOf_curl_negative (hω : (ω : R) ^ 2 = -1) :
    ∃ e : HomotopyEquiv (recordComplex R ω (loopStrand false).frame)
        (recordComplex R ω (loopKink true false).frame),
      (∀ φ, IsActMapOf (.r1Inv true false) (loopStrand false) (loopKink true false) φ ↔
          φ = e.hom) ∧
        ∀ ψ, IsActMapOf (.r1 true false) (loopKink true false) (loopStrand false) ψ ↔
          Nonempty (Homotopy ψ e.inv) :=
  let ⟨e, he⟩ := MoveOneTwoSanity.isKinkMap_negative_homotopyEquiv R ω
  have he := fun φ => (and_iff_right hω).trans (he φ)
  ⟨e, he, isActMapOf_back_iff_homotopy (.curl true false) e he⟩

/-- **A bigon of a circle folded over itself**, whose two strands are of opposite directions: where
`ω ^ 2 = -1` it is added by one map, an equivalence, and removed by the maps homotopic to the
inverse. -/
theorem isActMapOf_fold (hω : (ω : R) ^ 2 = -1) :
    ∃ e : HomotopyEquiv (recordComplex R ω flatRing.frame) (recordComplex R ω bigonRing.frame),
      (∀ φ, IsActMapOf (.r2Inv true false) flatRing bigonRing φ ↔ φ = e.hom) ∧
        ∀ ψ, IsActMapOf (.r2 true false) bigonRing flatRing ψ ↔ Nonempty (Homotopy ψ e.inv) :=
  let ⟨e, he⟩ := MoveOneTwoSanity.isBigonMap_homotopyEquiv R ω
  have he := fun φ => (and_iff_right hω).trans (he φ)
  ⟨e, he, isActMapOf_back_iff_homotopy (.bigon true false) e he⟩

/-- **A bigon of two overlapping circles**, whose two strands are of one direction: the same. -/
theorem isActMapOf_overlap (hω : (ω : R) ^ 2 = -1) :
    ∃ e : HomotopyEquiv (recordComplex R ω flatBand.frame) (recordComplex R ω bigonBand.frame),
      (∀ φ, IsActMapOf (.r2Inv true true) flatBand bigonBand φ ↔ φ = e.hom) ∧
        ∀ ψ, IsActMapOf (.r2 true true) bigonBand flatBand ψ ↔ Nonempty (Homotopy ψ e.inv) :=
  let ⟨e, he⟩ := MoveOneTwoSanity.isBigonMap_parallel_homotopyEquiv R ω
  have he := fun φ => (and_iff_right hω).trans (he φ)
  ⟨e, he, isActMapOf_back_iff_homotopy (.bigon true true) e he⟩

/-- **A third move and the move back**: over the Gaussian integers at `ω = i` the slide has the maps
homotopic to an equivalence, and the slide back those homotopic to its inverse. -/
theorem isActMap_slide :
    ∃ e : HomotopyEquiv (recordComplex GaussianInt gaussianI CyclicClosure.frame₀)
        (recordComplex GaussianInt gaussianI CyclicClosure.frame₁),
      (∀ φ : recordComplex GaussianInt gaussianI CyclicClosure.frame₀ ⟶
          recordComplex GaussianInt gaussianI CyclicClosure.frame₁,
        IsActMap (D := CyclicClosure.code) CyclicClosure.others (LocalStep.r3 1 true false true) φ ↔
          Nonempty (Homotopy φ e.hom)) ∧
      ∀ ψ : recordComplex GaussianInt gaussianI CyclicClosure.frame₁ ⟶
          recordComplex GaussianInt gaussianI CyclicClosure.frame₀,
        IsActMap (D := CyclicClosure.code) CyclicClosure.others
            (LocalStep.r3Inv 1 true false true) ψ ↔
          Nonempty (Homotopy ψ e.inv) := by
  obtain ⟨e, he⟩ := CyclicClosure.exists_homotopyEquiv_moveMap
  have hm := he ▸ MoveThreeSanity.isThirdMoveMap_moveMap CyclicClosure.gaussianI_sq
  have hω := CyclicClosure.gaussianI_sq
  have key : ∀ φ, IsActMap (D := CyclicClosure.code) CyclicClosure.others
      (LocalStep.r3 1 true false true) φ ↔ Nonempty (Homotopy φ e.hom) := fun φ =>
    ⟨fun hφ => MoveThreeSanity.homotopic_of_isThirdMoveMap_gaussian hφ.2 hm, fun ⟨H⟩ =>
      ⟨hω, MoveThreeSanity.isThirdMoveMap_of_homotopy hm H⟩⟩
  refine ⟨e, key, fun ψ => ⟨?_, fun ⟨H⟩ => ⟨hω, ⟨ψ, e.hom, (H.compRight _).trans
    e.homotopyInvHomId, (H.compLeft _).trans e.homotopyHomInvId⟩, rfl, hm⟩⟩⟩
  rintro ⟨-, e', rfl, he'⟩
  exact homotopic_of_homotopic_inv e' e.symm ((key _).1 ⟨hω, he'⟩)

end moves

/-! ### Steps -/

section steps

open MoveOneTwoSanity (flatRing bigonRing flatBand bigonBand stack bandFlatState bandState)

/-- A circle is folded over itself: a second move. -/
noncomputable abbrev foldStep : MovieStep flatRing.frame bigonRing.frame :=
  actStep (ring true) (.r2Inv true false) noPieces flatRing bigonRing

/-- The fold is taken away. -/
noncomputable abbrev unfoldStep : MovieStep bigonRing.frame flatRing.frame :=
  actStep (ring true) (.r2 true false) noPieces bigonRing flatRing

/-- A circle is pushed over another one: a second move. -/
noncomputable abbrev overlapStep : MovieStep flatBand.frame bigonBand.frame :=
  actStep stack (.r2Inv true true) noPieces flatBand bigonBand

/-- The two circles are pulled apart. -/
noncomputable abbrev separateStep : MovieStep bigonBand.frame flatBand.frame :=
  actStep stack (.r2 true true) noPieces bigonBand flatBand

/-- The lowest of three strands, closed up by nested arcs, slides under the crossing of the other
two: a third move. -/
abbrev slideStep : MovieStep CyclicClosure.frame₀ CyclicClosure.frame₁ :=
  .act CyclicClosure.code (.r3 1 true false true) CyclicClosure.others CyclicClosure.region₀
    CyclicClosure.seam₀ CyclicClosure.isRegionGluing₀ CyclicClosure.region₁ CyclicClosure.seam₁
    CyclicClosure.isRegionGluing₁

/-- **The second move on a circle**: where `ω ^ 2 = -1` one map folds the circle, an equivalence,
and the maps that unfold it are those homotopic to its inverse. -/
theorem isStepMap_fold (hω : (ω : R) ^ 2 = -1) :
    ∃ e : HomotopyEquiv (recordComplex R ω flatRing.frame) (recordComplex R ω bigonRing.frame),
      (∀ φ, IsStepMap foldStep φ ↔ φ = e.hom) ∧
        ∀ ψ, IsStepMap unfoldStep ψ ↔ Nonempty (Homotopy ψ e.inv) :=
  isActMapOf_fold hω

/-- **The second move on two circles**: the same. -/
theorem isStepMap_overlap (hω : (ω : R) ^ 2 = -1) :
    ∃ e : HomotopyEquiv (recordComplex R ω flatBand.frame) (recordComplex R ω bigonBand.frame),
      (∀ φ, IsStepMap overlapStep φ ↔ φ = e.hom) ∧
        ∀ ψ, IsStepMap separateStep ψ ↔ Nonempty (Homotopy ψ e.inv) :=
  isActMapOf_overlap hω

/-- At `ω = 1` over the integers no map folds a circle or unfolds it in a movie. -/
theorem not_isStepMap_at_one :
    (∀ φ, ¬ IsStepMap (R := ℤ) (ω := 1) foldStep φ) ∧
      ∀ φ, ¬ IsStepMap (R := ℤ) (ω := 1) unfoldStep φ :=
  ⟨fun _ h => absurd h.1 (by decide), fun _ h => absurd h.1 (by decide)⟩

/-- **The entries of a second move**: pushing one circle over another gives an isomorphism at the
state that smooths both crossings along the directions, minus the surface of the move at the state
that smooths both against them, and zero at the two other states. -/
theorem chainEntry_overlap
    {φ : recordComplex R ω flatBand.frame ⟶ recordComplex R ω bigonBand.frame}
    (hφ : IsStepMap overlapStep φ) :
    IsIso (chainEntry φ bandFlatState (bandState false true)) ∧
      chainEntry φ bandFlatState (bandState true false) =
        -BandRing.moveEntry R ω _ ((BandRing.isBandMixed_iff _).2 (.inl rfl)) ∧
      ∀ b, chainEntry φ bandFlatState (bandState b b) = 0 := by
  have entry : ∀ t (ht : MoveOneTwoSanity.IsBandMixed t), chainEntry φ bandFlatState t =
      bigonCoeff R true true (holeState (OrientedTangleDiagram.bigon true true) noPieces t) •
        BandRing.moveEntry R ω t ht := fun t ht => by
    rcases hφ.2 bandFlatState t with ⟨-, y, hy, hx⟩ | ⟨hno, -⟩
    · exact hx.trans (congrArg (_ • ·) (MoveOneTwoSanity.isStateSurfaceClass_unique hy
        ⟨MoveOneTwoSanity.isSeamPairing_bandMate bandFlatState t ht, rfl⟩))
    · exact absurd ⟨fun z => z.1.elim0, ht⟩ hno
  refine ⟨?_, ?_, fun b => ?_⟩
  · rw [entry _ ((BandRing.isBandMixed_iff _).2 (.inr rfl)), (BandRing.bigonCoeff_mixed R).2,
      one_smul]
    show IsIso (BandRing.orientedEntry R ω)
    rw [BandRing.orientedEntry_eq]
    infer_instance
  · rw [entry _ ((BandRing.isBandMixed_iff _).2 (.inl rfl)), (BandRing.bigonCoeff_mixed R).1,
      neg_one_smul]
  · rcases hφ.2 bandFlatState (bandState b b) with ⟨⟨-, hw⟩, -⟩ | ⟨-, hx⟩
    · exact absurd hw (by cases b <;> decide +kernel)
    · exact hx

/-- **A third move has one class of maps**: over the Gaussian integers at `ω = i` the slide has a
map, and the maps of the slide are those homotopic to it. -/
theorem isStepMap_slide :
    ∃ φ : recordComplex GaussianInt gaussianI CyclicClosure.frame₀ ⟶
        recordComplex GaussianInt gaussianI CyclicClosure.frame₁,
      ∀ ψ, IsStepMap slideStep ψ ↔ Nonempty (Homotopy ψ φ) := by
  have hω : (gaussianI : GaussianInt) ^ 2 = -1 := by decide +kernel
  refine ⟨CyclicClosure.moveMap hω, fun ψ => ⟨fun hψ => ?_, fun ⟨H⟩ => ?_⟩⟩
  · exact MoveThreeSanity.homotopic_of_isThirdMoveMap_gaussian hψ.2
      (MoveThreeSanity.isThirdMoveMap_moveMap hω)
  · exact ⟨hω, MoveThreeSanity.isThirdMoveMap_of_homotopy
      (MoveThreeSanity.isThirdMoveMap_moveMap hω) H⟩

end steps

/-! ### Renumberings -/

/-- A renumbering that keeps every name has exactly one map, the identity. -/
theorem isStepMap_keep_iff (X : OrientedTangleDiagram [])
    (h : X.IsRelabelling X (Equiv.refl _) (fun _ => 0) (Equiv.refl _))
    (φ : recordComplex R ω X ⟶ recordComplex R ω X) :
    IsStepMap (MovieStep.relabel (Equiv.refl _) (fun _ => 0) (Equiv.refl _) h) φ ↔ φ = 𝟙 _ := by
  refine ⟨fun hφ => hom_ext_of_entries fun a a' => ?_, ?_⟩
  · by_cases e : a = a'
    · subst e
      rw [chainEntry_id_self]
      exact (StepEntrySanity.isRelabelEntry_keep_iff X a _).1 (hφ a a)
    · rw [chainEntry_id_of_ne e]
      rcases hφ a a' with ⟨-, ⟨ha, -⟩ | ⟨-, hx⟩⟩
      · exact absurd (funext fun c => (ha c).symm) e
      · exact hx
  · rintro rfl a a'
    by_cases e : a = a'
    · subst e
      rw [chainEntry_id_self]
      exact (StepEntrySanity.isRelabelEntry_keep_iff X a _).2 rfl
    · exact ⟨h, .inr ⟨fun ha => e (funext fun c => (ha c).symm), chainEntry_id_of_ne e⟩⟩

/-- Every renumbering of a record has exactly one chain map. -/
theorem existsUnique_isStepMap_relabel {X Y : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops) (h : X.IsRelabelling Y e r π) :
    ∃! φ : recordComplex R ω X ⟶ recordComplex R ω Y,
      IsStepMap (MovieStep.relabel e r π h) φ := by
  obtain ⟨φ, hφ⟩ := exists_relabelHom (R := R) (ω := ω) h
  exact ⟨φ, hφ, fun ψ hψ => hom_ext_of_entries fun a a' =>
    (StepEntrySanity.existsUnique_isRelabelEntry h a a').unique (hψ a a') (hφ a a')⟩

open HopfSwap in
/-- The surface of the exchange of the crossings of the Hopf link is not its negative where both
crossings are disoriented: it has an inverse, and the product is not its negative. -/
theorem hopfSwap_ofSurface_ne_neg (a : Fin (hopfLink true).numCrossings → Bool)
    (ha : ∀ c, IsDisoriented (hopfLink true) a c)
    (hp : IsSeamPairing (Diagram.PD.stateMate (relabelMate (X := hopfLink true) (Y := hopfLink true)
      exchange (a := a) (a' := (relabelRenaming HopfSwap.isRelabelling).state a)))) :
    (DisCob.ofSurface (Diagram.PD.stateSurface hp
        (RelabelJoin (X := hopfLink true) (Y := hopfLink true) exchange turns (Equiv.refl _))) :
      (DisCob.of _ : DisCob Seventeen 1) ⟶ DisCob.of _) ≠
      -DisCob.ofSurface (Diagram.PD.stateSurface hp
        (RelabelJoin (X := hopfLink true) (Y := hopfLink true) exchange turns (Equiv.refl _))) := by
  intro h
  let D := (hopfLink true).toCode
  let E := D.1.saddleSurface D.2 a a
  let τ := (relabelRenaming HopfSwap.isRelabelling).smoothingIso a
  let Q := E.carry τ (SmoothingIso.refl _)
  have hPQ : ((Diagram.PD.stateSurface hp
      (RelabelJoin (X := hopfLink true) (Y := hopfLink true) exchange turns (Equiv.refl _))).comp
        Q).IsHomeomorphic (DisorientedSurface.product _) :=
    ((relabelSurface_carry HopfSwap.isRelabelling a hp).comp
      (DisorientedSurface.IsHomeomorphic.rfl' Q)).trans
      ((DisorientedSurface.carry_comp_carry _ _ _ _ _).trans
        ((DisorientedSurface.carry_refl _).trans
          ((Diagram.PD.saddleSurface_comp_isHomeomorphic
            (D := D.1) (o := D.2) (s := a) (t := a) (u := a) fun _ => .inl Iff.rfl).trans
            (StateSurfaceTest.saddleSurface_self D.1 D.2 a))))
  have hid : (DisCob.ofSurface (Diagram.PD.stateSurface hp
      (RelabelJoin (X := hopfLink true) (Y := hopfLink true) exchange turns (Equiv.refl _))) :
        (DisCob.of _ : DisCob Seventeen 1) ⟶ DisCob.of _) ≫ DisCob.ofSurface Q = 𝟙 _ :=
    (DisCob.ofCobordism_comp _ _).trans
      ((congrArg DisCob.ofCobordism (Quotient.sound hPQ)).trans DisCob.ofSurface_product)
  refine HopfSwap.id_ne_neg a ha ?_
  refine hid.symm.trans ((congrArg (· ≫ _) h).trans ?_)
  rw [Preadditive.neg_comp]
  exact congrArg Neg.neg hid

open HopfSwap in
/-- Exchanging the two crossings of the Hopf link has one map.  From a state to the exchanged
state its entry is minus the product if both crossings are disoriented and the product otherwise,
and to the other states it is zero. -/
theorem isStepMap_hopf_exchange :
    ∃! φ : recordComplex R ω (hopfLink true) ⟶ recordComplex R ω (hopfLink true),
      IsStepMap (MovieStep.relabel exchange turns (Equiv.refl _) HopfSwap.isRelabelling) φ ∧
      ∀ a, ∃ hp : IsSeamPairing (Diagram.PD.stateMate (relabelMate (X := hopfLink true)
          (Y := hopfLink true) exchange (a := a) (a' := a ∘ exchange.symm))),
        chainEntry φ a (a ∘ exchange.symm) =
          (if ∀ c, IsDisoriented (hopfLink true) a c then (-1 : R) else 1) •
            DisCob.ofSurface (Diagram.PD.stateSurface hp (RelabelJoin (X := hopfLink true)
              (Y := hopfLink true) exchange turns (Equiv.refl _))) ∧
        ∀ a', a' ≠ a ∘ exchange.symm → chainEntry φ a a' = 0 := by
  obtain ⟨φ, hφ, hu⟩ := existsUnique_isStepMap_relabel (R := R) (ω := ω) exchange turns
    (Equiv.refl _) HopfSwap.isRelabelling
  refine ⟨φ, ⟨hφ, fun a => ?_⟩, fun ψ hψ => hu ψ hψ.1⟩
  have ha : ∀ c, (a ∘ exchange.symm) (exchange c) = a c :=
    fun c => congrArg a (exchange.symm_apply_apply c)
  rcases (hφ a (a ∘ exchange.symm)).2 with ⟨-, hp, hx⟩ | ⟨hne, -⟩
  · refine ⟨hp, hx.trans (congrArg (· • _) ?_), fun a' ha' => ?_⟩
    · rw [(StepEntrySanity.relabelSign_hopf a).1]
      split_ifs <;> simp
    · rcases (hφ a a').2 with ⟨h', -⟩ | ⟨-, hz⟩
      · refine absurd (funext fun c => ?_) ha'
        obtain ⟨c, rfl⟩ := exchange.surjective c
        exact (h' c).trans (ha c).symm
      · exact hz
  · exact absurd ha hne

open HopfSwap in
/-- At the field with seventeen elements and `ω = 1` the entry of the exchange where both
crossings are disoriented is minus the product and differs from the product. -/
theorem isStepMap_hopf_negates :
    ∃ φ : recordComplex (ZMod 17) 1 (hopfLink true) ⟶ recordComplex (ZMod 17) 1 (hopfLink true),
      IsStepMap (MovieStep.relabel exchange turns (Equiv.refl _) HopfSwap.isRelabelling) φ ∧
      ∀ a, (∀ c, IsDisoriented (hopfLink true) a c) →
        ∀ hp : IsSeamPairing (Diagram.PD.stateMate (relabelMate (X := hopfLink true)
          (Y := hopfLink true) exchange (a := a) (a' := a ∘ exchange.symm))),
        chainEntry φ a (a ∘ exchange.symm) ≠
            DisCob.ofSurface (Diagram.PD.stateSurface hp (RelabelJoin (X := hopfLink true)
              (Y := hopfLink true) exchange turns (Equiv.refl _))) := by
  obtain ⟨φ, ⟨hφ, he⟩, -⟩ := isStepMap_hopf_exchange (R := ZMod 17) (ω := 1)
  refine ⟨φ, hφ, fun a ha hp => ?_⟩
  obtain ⟨_, hx, -⟩ := he a
  rw [if_pos ha, neg_one_smul] at hx
  rw [hx]
  exact fun h => hopfSwap_ofSurface_ne_neg a ha hp h.symm

/-- A renumbering of the crossings, of their darts and of the circles that joins two records. -/
abbrev Renumbering (X Y : OrientedTangleDiagram []) : Type :=
  {ρ : (Fin X.numCrossings ≃ Fin Y.numCrossings) × (Fin X.numCrossings → Fin 4) ×
    (Fin X.arcs.loops ≃ Fin Y.arcs.loops) // X.IsRelabelling Y ρ.1 ρ.2.1 ρ.2.2}

/-- The step of a movie that renumbers. -/
abbrev Renumbering.step {X Y : OrientedTangleDiagram []} (ρ : Renumbering X Y) : MovieStep X Y :=
  .relabel ρ.1.1 ρ.1.2.1 ρ.1.2.2 ρ.2

/-- One renumbering after another. -/
def Renumbering.trans {X Y Z : OrientedTangleDiagram []} (ρ : Renumbering X Y)
    (σ : Renumbering Y Z) : Renumbering X Z :=
  ⟨(ρ.1.1.trans σ.1.1, fun c => ρ.1.2.1 c + σ.1.2.1 (ρ.1.1 c), ρ.1.2.2.trans σ.1.2.2),
    isRelabelling_trans ρ.2 σ.2⟩

/-- **Reorderings compose**: the signs of one renumbering and of a second one multiply to those of
the composite, so it does not show in which order the crossings are moved. -/
theorem isStepMap_relabel_comp {X Y Z : OrientedTangleDiagram []} (ρ : Renumbering X Y)
    (σ : Renumbering Y Z) {φ : recordComplex R ω X ⟶ recordComplex R ω Y}
    {ψ : recordComplex R ω Y ⟶ recordComplex R ω Z} (hφ : IsStepMap ρ.step φ)
    (hψ : IsStepMap σ.step ψ) : IsStepMap (ρ.trans σ).step (φ ≫ ψ) :=
  isRelabelEntry_comp ρ.2 σ.2 (isRelabelling_trans ρ.2 σ.2) hφ hψ fun s =>
    StepEntrySanity.relabelSign_trans ρ.1.1 σ.1.1 s ((relabelRenaming ρ.2).state s) fun c =>
      StepEntrySanity.isDisoriented_relabel ρ.2 ((relabelRenaming ρ.2).state_crossing s c)

section order

open OrientedTangleDiagram (parallel bigon)

variable {d : ℕ} {ss : Fin d → List Bool} {T : ∀ j, OrientedTangleDiagram (ss j)} {a : Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, a, !a, !a] ss) []}

/-- A crossing of the bigon, among those of the diagram. -/
abbrev bigonAt (a : Bool) (T : ∀ j, OrientedTangleDiagram (ss j)) (i : Fin 2) :
    Fin (∑ j, (withActive (bigon a a) T j).numCrossings) :=
  (holeCrossing (bigon a a) T).symm (inl i)

/-- A renumbering that exchanges the crossings of the bigon and keeps the order of all others. -/
def ExchangesBigon {N' : Numbering D (withActive (bigon a a) T)} {Y : OrientedTangleDiagram []}
    (ρ : Renumbering N'.frame Y) : Prop :=
  ∀ u v, u < v → (ρ.1.1 v < ρ.1.1 u ↔ u = bigonAt a T 0 ∧ v = bigonAt a T 1)

/-- A surface without dots, with coefficient one. -/
def IsPlain {X Y : OrientedTangleDiagram []} {s : Fin X.numCrossings → Bool}
    {t : Fin Y.numCrossings → Bool} (f : stateObject R ω X s ⟶ stateObject R ω Y t) : Prop :=
  ∃ Z : DisorientedSurface _ _, (∀ r, Z.dots r = 0) ∧ f = DisCob.ofSurface Z

/-- **The order of the crossings**: if a bigon is added to two strands of one direction and its
crossings are exchanged, then no entry of the composite is negated.  (In the first order one is.) -/
theorem chainEntry_bigon_exchange {N : Numbering D (withActive (parallel a a) T)}
    {N' : Numbering D (withActive (bigon a a) T)}
    {φ : recordComplex R ω N.frame ⟶ recordComplex R ω N'.frame}
    (hφ : IsActMapOf (.r2Inv a a) N N' φ) {Y : OrientedTangleDiagram []}
    {ρ : Renumbering N'.frame Y} (hρ : ExchangesBigon ρ)
    {τ : recordComplex R ω N'.frame ⟶ recordComplex R ω Y} (hτ : IsStepMap ρ.step τ)
    {s : StateWith (parallel a a) T} {t : StateWith (bigon a a) T}
    (hst : AgreesOutside (parallel a a) (bigon a a) T s t)
    (ht : t (bigonAt a T 1) = !t (bigonAt a T 0)) :
    IsPlain (chainEntry (φ ≫ τ) s ((relabelRenaming ρ.2).state t)) := by
  have hw : ∀ i, holeState (bigon a a) T t (Fin.rev i) = !holeState (bigon a a) T t i := by
    refine fun i => ?_
    fin_cases i
    · exact ht
    · exact (Bool.not_not _).symm.trans (congrArg _ ht.symm)
  obtain ⟨y, ⟨h, rfl⟩, hx⟩ :=
    MoveOneTwoSanity.isBigonMap_negative_first a hφ.2 ρ.1.1 hρ s t hst hw
  refine ⟨(Diagram.PD.stateSurface h (ActJoin D T N.region N.seam N.isRegionGluing N'.region N'.seam
    N'.isRegionGluing fun _ _ => False)).carry (SmoothingIso.refl _)
      ((relabelRenaming ρ.2).smoothingIso t), fun _ => rfl, ?_⟩
  refine ((chainEntry_comp_relabel ρ.2 hτ φ s t).trans ?_).trans
    (SmoothingIso.ofSurface_carry_refl _ _).symm
  exact (Linear.comp_smul _ _ _ _ _ _).trans
    ((Linear.smul_comp _ _ _ _ _ _).symm.trans (congrArg (· ≫ _) hx))

end order

/-- The steps other than third moves: the renumberings, the Morse moves and the first and second
moves in both directions. -/
def IsNotThird {X Y : OrientedTangleDiagram []} : MovieStep X Y → Prop
  | .act _ σ _ _ _ _ _ _ _ => ¬ IsThird σ
  | .relabel _ _ _ _ => True

/-- **Such a step has one class of maps up to homotopy**, over every ring and for every `ω`. -/
theorem homotopic_of_isStepMap {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y)
    (hσ : IsNotThird σ) {φ φ' : recordComplex R ω X ⟶ recordComplex R ω Y}
    (hφ : IsStepMap σ φ) (hφ' : IsStepMap σ φ') : Nonempty (Homotopy φ φ') := by
  cases σ with
  | relabel e r π h =>
    exact ⟨Homotopy.ofEq ((existsUnique_isStepMap_relabel e r π h).unique hφ hφ')⟩
  | act D σ T J ν hJ J' ν' hJ' =>
    exact homotopic_of_isActMapOf (N := .mk _ J ν hJ) (N' := .mk _ J' ν' hJ') hσ hφ hφ'

/-- **The sign of such a step is fixed**: over the Gaussian integers at `ω = i`, if one of the two
diagrams has no crossings, minus an equivalence that is a map of the step is none. -/
theorem not_isStepMap_neg {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y}
    (hσ : IsNotThird σ) (h0 : X.numCrossings = 0 ∨ Y.numCrossings = 0)
    (e : HomotopyEquiv (recordComplex GaussianInt gaussianI X)
      (recordComplex GaussianInt gaussianI Y))
    (he : IsStepMap σ e.hom) : ¬ IsStepMap σ (-e.hom) := fun h => by
  obtain ⟨H⟩ := homotopic_of_isStepMap σ hσ he h
  rcases h0 with hX | hY
  exacts [(isEmpty_homotopy_neg hX e).1.false H, (isEmpty_homotopy_neg hY e.symm).2.false H]

/-! ### Movies -/

/-- The maps of two movies, one after the other, compose to maps of the joined movie. -/
theorem isMovieMap_comp {X Y Z : OrientedTangleDiagram []} (m : Movie X Y)
    (n : @Quiver.Path _ movieQuiver Y Z)
    {φ : recordComplex R ω X ⟶ recordComplex R ω Y} {ψ : recordComplex R ω Y ⟶ recordComplex R ω Z}
    (hφ : IsMovieMap m φ) (hψ : IsMovieMap n ψ) :
    IsMovieMap (@Quiver.Path.comp _ movieQuiver _ _ _ m n) (φ ≫ ψ) := by
  induction n with
  | nil =>
    obtain rfl : ψ = 𝟙 _ := hψ
    rwa [Category.comp_id]
  | cons n σ ih =>
    obtain ⟨α, β, hα, hβ, rfl⟩ := hψ
    exact ⟨φ ≫ α, β, ih hα, hβ, (Category.assoc _ _ _).symm⟩

/-- All steps of the movie are of one class up to homotopy. -/
def HasOneClassSteps (R : Type) [CommRing R] (ω : Rˣ) {X : OrientedTangleDiagram []} :
    ∀ {Y : OrientedTangleDiagram []}, Movie X Y → Prop
  | _, @Quiver.Path.nil _ movieQuiver _ => True
  | _, @Quiver.Path.cons _ movieQuiver _ Y Z m σ => HasOneClassSteps R ω m ∧
      ∀ φ φ' : recordComplex R ω Y ⟶ recordComplex R ω Z,
        IsStepMap σ φ → IsStepMap σ φ' → Nonempty (Homotopy φ φ')

/-- **The maps of a movie are of one class up to homotopy when those of its steps are**: the
choices made step by step do not show. -/
theorem homotopic_of_isMovieMap {X Y : OrientedTangleDiagram []} (m : Movie X Y)
    (hm : HasOneClassSteps R ω m) {φ φ' : recordComplex R ω X ⟶ recordComplex R ω Y}
    (hφ : IsMovieMap m φ) (hφ' : IsMovieMap m φ') : Nonempty (Homotopy φ φ') := by
  induction m with
  | nil =>
    obtain rfl : φ = 𝟙 _ := hφ
    obtain rfl : φ' = 𝟙 _ := hφ'
    exact ⟨Homotopy.refl _⟩
  | cons m σ ih =>
    obtain ⟨ψ, χ, hψ, hχ, rfl⟩ := hφ
    obtain ⟨ψ', χ', hψ', hχ', rfl⟩ := hφ'
    obtain ⟨H⟩ := ih hm.1 hψ hψ'
    obtain ⟨K⟩ := hm.2 χ χ' hχ hχ'
    exact ⟨H.comp K⟩

/-- The movie of two steps. -/
abbrev twoSteps {X Y Z : OrientedTangleDiagram []} (σ : MovieStep X Y) (τ : MovieStep Y Z) :
    Movie X Z :=
  Movie.snoc (Movie.snoc (Movie.nil X) σ) τ

/-- The maps of a movie of two steps are the composites of maps of the first and of the second. -/
theorem isMovieMap_twoSteps_iff {X Y Z : OrientedTangleDiagram []} (σ : MovieStep X Y)
    (τ : MovieStep Y Z) (φ : recordComplex R ω X ⟶ recordComplex R ω Z) :
    IsMovieMap (twoSteps σ τ) φ ↔
      ∃ (ψ : recordComplex R ω X ⟶ recordComplex R ω Y)
        (χ : recordComplex R ω Y ⟶ recordComplex R ω Z),
        IsStepMap σ ψ ∧ IsStepMap τ χ ∧ φ = ψ ≫ χ :=
  ⟨fun ⟨ψ, χ, hψ, hχ, h⟩ => ⟨ψ, χ, (isMovieMap_nil_and_one σ ψ).2.1 hψ, hχ, h⟩,
    fun ⟨ψ, χ, hψ, hχ, h⟩ => ⟨ψ, χ, (isMovieMap_nil_and_one σ ψ).2.2 hψ, hχ, h⟩⟩

section back

variable {d : ℕ} {ss : Fin d → List Bool} {T : ∀ j, OrientedTangleDiagram (ss j)} {s₀ : List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {σ : LocalStep L L'} {τ : LocalStep L' L}

/-- **A first or second move and the move back, in either order, give the class of the identity**,
in every diagram and whatever maps are taken. -/
theorem homotopic_id_of_isMovieMap_back (h : IsBack σ τ) (hσ : ¬ IsThird σ)
    (N : Numbering D (withActive L T)) (N' : Numbering D (withActive L' T)) :
    (∀ φ : recordComplex R ω N.frame ⟶ recordComplex R ω N.frame,
      IsMovieMap (twoSteps (actStep D σ T N N') (actStep D τ T N' N)) φ →
        Nonempty (Homotopy φ (𝟙 _))) ∧
      ∀ φ : recordComplex R ω N'.frame ⟶ recordComplex R ω N'.frame,
        IsMovieMap (twoSteps (actStep D τ T N' N) (actStep D σ T N N')) φ →
          Nonempty (Homotopy φ (𝟙 _)) := by
  have key : ∀ (ψ : recordComplex R ω N.frame ⟶ recordComplex R ω N'.frame)
      (χ : recordComplex R ω N'.frame ⟶ recordComplex R ω N.frame),
      IsStepMap (actStep D σ T N N') ψ → IsStepMap (actStep D τ T N' N) χ →
        Nonempty (Homotopy (ψ ≫ χ) (𝟙 _)) ∧ Nonempty (Homotopy (χ ≫ ψ) (𝟙 _)) := by
    intro ψ χ hψ hχ
    obtain ⟨e, rfl, he⟩ := (isActMapOf_back_iff h N N' χ).1 hχ
    obtain ⟨H⟩ := homotopic_of_isActMapOf (N := N) (N' := N') hσ hψ he
    exact ⟨⟨(H.compRight _).trans e.homotopyInvHomId⟩, ⟨(H.compLeft _).trans e.homotopyHomInvId⟩⟩
  constructor <;> intro φ hφ <;> obtain ⟨ψ, χ, hψ, hχ, rfl⟩ := (isMovieMap_twoSteps_iff _ _ φ).1 hφ
  exacts [(key ψ χ hψ hχ).1, (key χ ψ hχ hψ).2]

end back

/-- Where `ω ^ 2 = -1`, folding a circle and unfolding it again has a map, homotopic to the
identity; so has pushing a circle over another one and pulling it back. -/
theorem exists_isMovieMap_back (hω : (ω : R) ^ 2 = -1) :
    (∃ φ, IsMovieMap (R := R) (ω := ω) (twoSteps foldStep unfoldStep) φ ∧
        Nonempty (Homotopy φ (𝟙 _))) ∧
      ∃ φ, IsMovieMap (R := R) (ω := ω) (twoSteps overlapStep separateStep) φ ∧
        Nonempty (Homotopy φ (𝟙 _)) := by
  obtain ⟨e, he, he'⟩ := isStepMap_fold hω
  obtain ⟨f, hf, hf'⟩ := isStepMap_overlap hω
  exact ⟨⟨e.hom ≫ e.inv, (isMovieMap_twoSteps_iff _ _ _).2 ⟨_, _, (he _).2 rfl,
      (he' _).2 ⟨Homotopy.refl _⟩, rfl⟩, ⟨e.homotopyHomInvId⟩⟩,
    ⟨f.hom ≫ f.inv, (isMovieMap_twoSteps_iff _ _ _).2 ⟨_, _, (hf _).2 rfl,
      (hf' _).2 ⟨Homotopy.refl _⟩, rfl⟩, ⟨f.homotopyHomInvId⟩⟩⟩

open IslandExample in
/-- The death of a circle on the island has exactly one map. -/
theorem existsUnique_death :
    ∃! φ : recordComplex R ω circleFrame ⟶ recordComplex R ω frame,
      IsStepMap (MovieStep.act IslandExample.code (LocalStep.death true) others circleRegion
        circleSeam isRegionGluing_circle region seam isRegionGluing) φ := by
  obtain ⟨φ, hφ⟩ := (StepEntrySanity.isMorseMap_death (R := R) (ω := ω)).1
  exact ⟨φ, hφ, fun ψ hψ => StepEntrySanity.isMorseMap_unique _ _ _ _ _ _ _ _ hψ hφ⟩

open SaddleExample in
/-- The saddle between two arcs that splits a circle has exactly one map. -/
theorem existsUnique_saddle :
    ∃! φ : recordComplex R ω flatFrame ⟶ recordComplex R ω turnbackFrame,
      IsStepMap (MovieStep.act SaddleExample.code (LocalStep.saddle true) IslandExample.others
        flatRegion flatSeam isRegionGluing_flat turnbackRegion turnbackSeam
        isRegionGluing_turnback) φ := by
  obtain ⟨φ, hφ⟩ := (StepEntrySanity.isMorseMap_saddle (R := R) (ω := ω)).1
  exact ⟨φ, hφ, fun ψ hψ => StepEntrySanity.isMorseMap_unique _ _ _ _ _ _ _ _ hψ hφ⟩

open IslandExample in
/-- **The sphere is zero**: the movie in which a circle is born on the island and dies has the map
zero and no other. -/
theorem isMovieMap_sphere (φ : recordComplex R ω frame ⟶ recordComplex R ω frame) :
    IsMovieMap (twoSteps (MovieStep.act IslandExample.code (LocalStep.birth true) others region seam
        isRegionGluing circleRegion circleSeam isRegionGluing_circle)
      (MovieStep.act IslandExample.code (LocalStep.death true) others circleRegion circleSeam
        isRegionGluing_circle region seam isRegionGluing)) φ ↔ φ = 0 := by
  obtain ⟨⟨χ₀, hχ₀⟩, disc, disc'⟩ := StepEntrySanity.isMorseMap_death (R := R) (ω := ω)
  have key : ∀ (ψ : recordComplex R ω frame ⟶ recordComplex R ω circleFrame)
      (χ : recordComplex R ω circleFrame ⟶ recordComplex R ω frame),
      IsActMap (D := IslandExample.code) others (LocalStep.birth true) ψ →
        IsActMap (D := IslandExample.code) others (LocalStep.death true) χ → ψ ≫ χ = 0 := by
    refine fun ψ χ hψ hχ => hom_ext_of_entries fun (a c : frame.toCode.1.State) =>
      (chainEntry_comp_eq_sum ψ χ a c).trans (Eq.trans (Finset.sum_eq_zero
        fun (b : circleFrame.toCode.1.State) _ => ?_) (chainEntry_zero a c).symm)
    obtain ⟨Z, hZ, _, h₁, h₂⟩ := disc' ψ hψ a b
    obtain ⟨W, hW, _, h₃, h₄⟩ := disc χ hχ b c
    obtain ⟨C, -⟩ := Fintype.card_eq_one_iff.1 (card_circle_circle b)
    rw [hZ, hW]
    exact comp_eq_zero_of_discs C h₁ h₃ h₂ h₄
  rw [isMovieMap_twoSteps_iff]
  constructor
  · rintro ⟨ψ, χ, hψ, hχ, rfl⟩
    exact key ψ χ hψ hχ
  · rintro rfl
    obtain ⟨ψ₀, hψ₀⟩ := StepEntrySanity.exists_isMorseMap_birth (R := R) (ω := ω)
    exact ⟨ψ₀, χ₀, hψ₀, hχ₀, (key ψ₀ χ₀ hψ₀ hχ₀).symm⟩

/-! ### The figure eight -/

section figureEight

open FigureEight

instance (s : Fin islandEmpty.frame.numCrossings → Bool) :
    IsEmpty (islandEmpty.frame.toCode.1.disorientedSmoothing islandEmpty.frame.toCode.2 s).Circle :=
  birth_no_circle s

instance (s : Fin islandEmpty.frame.numCrossings → Bool) :
    IsEmpty (islandEmpty.frame.toCode.1.disorientedSmoothing islandEmpty.frame.toCode.2 s).Source :=
  ⟨fun m => isEmptyElim (α := Fin islandEmpty.frame.numCrossings) m.1⟩

instance (s : Fin islandEmpty.frame.numCrossings → Bool) :
    IsEmpty (islandEmpty.frame.toCode.1.disorientedSmoothing islandEmpty.frame.toCode.2 s).Sink :=
  ⟨fun m => isEmptyElim (α := Fin islandEmpty.frame.numCrossings) m.1⟩

/-- The circle that is born becomes a strand closed up by an arc. -/
abbrev drawStep (a : Bool) : MovieStep (islandCircle a).frame (closedStrand a) :=
  .relabel _ _ _ (isRelabelling_circle a)

/-- The strand gets a positive curl. -/
abbrev curlStep (a : Bool) : MovieStep (closedStrand a) (figureEight a) :=
  .act (outerRegions a).code (.r1Inv false a) noPieces _ _ _ _ _ _

/-- The figure eight is turned by a half turn. -/
abbrev turnStep : MovieStep (figureEight true) (figureEight false) :=
  .relabel _ _ _ isRelabelling_turn

/-- A circle is born and gets a positive curl. -/
abbrev eight (a : Bool) : Movie islandEmpty.frame (figureEight a) :=
  (((Movie.nil _).snoc (birthStep a)).snoc (drawStep a)).snoc (curlStep a)

/-- The maps of a birth, of the renumbering and of a curl, one after the other, for any unit
`ω`. -/
def IsEightMap (ω : Rˣ) (a : Bool)
    (φ : recordComplex R ω islandEmpty.frame ⟶ recordComplex R ω (figureEight a)) : Prop :=
  ∃ β ρ κ, IsStepMap (birthStep a) β ∧ IsStepMap (drawStep a) ρ ∧
    IsKinkMap (D := (outerRegions a).code) (T := noPieces) false a κ ∧ φ = (β ≫ ρ) ≫ κ

/-- There are such maps at every unit. -/
theorem exists_isEightMap (R : Type) [CommRing R] (ω : Rˣ) (a : Bool) :
    ∃ φ : recordComplex R ω islandEmpty.frame ⟶ _, IsEightMap ω a φ := by
  obtain ⟨β, hβ, -⟩ := existsUnique_birth (R := R) (ω := ω) a
  obtain ⟨ρ, hρ, -⟩ := existsUnique_isStepMap_relabel (R := R) (ω := ω) _ _ _
    (isRelabelling_circle a)
  obtain ⟨κ, hκ⟩ := exists_isKinkMap_add R ω (outerRegions a) _ _ _ _
  exact ⟨_, β, ρ, κ, hβ, hρ, hκ, rfl⟩

/-- **Movie move 12**: either lobe of a figure eight may be the curl of a circle that is born.  The
maps of the two ways differ by the factor `-ω⁻²`. -/
theorem chainEntry_eight
    {φ : recordComplex R ω islandEmpty.frame ⟶ recordComplex R ω (figureEight true)}
    (hφ : IsEightMap ω true φ) {τ : _ ⟶ recordComplex R ω (figureEight false)}
    (hτ : IsStepMap turnStep τ) {ψ : _ ⟶ _} (hψ : IsEightMap ω false ψ) (s t) :
    chainEntry (φ ≫ τ) s t = -((ω⁻¹ : Rˣ) : R) ^ 2 • chainEntry ψ s t := by
  obtain ⟨β, ρ, κ, hβ, hρ, hκ, rfl⟩ := hφ
  obtain ⟨β', ρ', κ', hβ', hρ', hκ', rfl⟩ := hψ
  exact chainEntry_turn_eq_smul isRelabelling_turn
    (isDisc_comp_relabel (isRelabelling_circle true) (isDisc_birth hβ s) hρ)
    (isDisc_comp_relabel (isRelabelling_circle false) (isDisc_birth hβ' s) hρ') hκ hκ' hτ t

/-- **At `ω = 1` movies would not act**: over the field with seventeen elements the maps of the two
ways are not homotopic. -/
theorem isEmpty_homotopy_eight
    {φ : recordComplex (ZMod 17) 1 islandEmpty.frame ⟶ recordComplex (ZMod 17) 1 (figureEight true)}
    (hφ : IsEightMap 1 true φ) {τ : _ ⟶ recordComplex (ZMod 17) 1 (figureEight false)}
    (hτ : IsStepMap turnStep τ) {ψ : _ ⟶ _} (hψ : IsEightMap 1 false ψ) :
    IsEmpty (Homotopy (φ ≫ τ) ψ) := by
  refine ⟨fun H => ?_⟩
  let s : Fin islandEmpty.frame.numCrossings → Bool := fun c => isEmptyElim c
  have h := chainEntry_eight hφ hτ hψ s (PositiveCurl.curlState false false)
  rw [eq_of_homotopy_of_nonneg stateHeight_of_isEmpty (by decide +kernel) H, inv_one, Units.val_one,
    one_pow, neg_one_smul] at h
  obtain ⟨β, ρ, κ, hβ, hρ, hκ, rfl⟩ := hψ
  exact chainEntry_add_ne_neg
    (isDisc_comp_relabel (isRelabelling_circle false) (isDisc_birth hβ s) hρ) hκ h

/-- **Where `ω ^ 2 = -1` both movies have one map, and it is the same.** -/
theorem isMovieMap_eight (hω : (ω : R) ^ 2 = -1) :
    ∃ φ : recordComplex R ω islandEmpty.frame ⟶ recordComplex R ω (figureEight false),
      (∀ ψ, IsMovieMap (eight false) ψ ↔ ψ = φ) ∧
        ∀ ψ, IsMovieMap ((eight true).snoc turnStep) ψ ↔ ψ = φ := by
  have hω' : -((ω⁻¹ : Rˣ) : R) ^ 2 = 1 := by
    have h : ((ω⁻¹ : Rˣ) : R) ^ 2 * (ω : R) ^ 2 = 1 := by rw [← mul_pow, ω.inv_mul, one_pow]
    rwa [hω, mul_neg_one] at h
  have key : ∀ a φ, IsMovieMap (eight a) φ ↔ IsEightMap ω a φ := by
    refine fun a φ => ⟨?_, ?_⟩
    · rintro ⟨_, κ, ⟨_, ρ, hβ, hρ, rfl⟩, hκ, rfl⟩
      exact ⟨_, ρ, κ, (isMovieMap_nil_and_one _ _).2.1 hβ, hρ, hκ.2, rfl⟩
    · rintro ⟨β, ρ, κ, hβ, hρ, hκ, rfl⟩
      exact ⟨_, κ, ⟨β, ρ, (isMovieMap_nil_and_one _ _).2.2 hβ, hρ, rfl⟩, ⟨hω, hκ⟩, rfl⟩
  have eq : ∀ {φ τ ψ}, IsEightMap ω true φ → IsStepMap turnStep τ → IsEightMap ω false ψ →
      φ ≫ τ = ψ := fun hφ hτ hψ => hom_ext_of_entries fun s t =>
    (chainEntry_eight hφ hτ hψ s t).trans (by rw [hω', one_smul])
  obtain ⟨φ, hφ⟩ := exists_isEightMap R ω true
  obtain ⟨τ, hτ, -⟩ := existsUnique_isStepMap_relabel (R := R) (ω := ω) _ _ _ isRelabelling_turn
  obtain ⟨ψ₀, hψ₀⟩ := exists_isEightMap R ω false
  refine ⟨ψ₀, fun ψ => ⟨fun hψ => ?_, fun h => h ▸ (key _ _).2 hψ₀⟩, fun ψ => ⟨?_, fun h => ?_⟩⟩
  · exact (eq hφ hτ ((key _ _).1 hψ)).symm.trans (eq hφ hτ hψ₀)
  · rintro ⟨φ', τ', hφ', hτ', rfl⟩
    exact eq ((key _ _).1 hφ') hτ' hψ₀
  · exact ⟨φ, τ, (key _ _).2 hφ, hτ, h.trans (eq hφ hτ hψ₀).symm⟩

end figureEight

open IslandExample in
/-- Over the field with two elements zero is no map of the death of a circle on the island. -/
theorem not_isActMap_death_zero :
    ¬ IsActMap (D := IslandExample.code) others (LocalStep.death true)
      (0 : recordComplex (ZMod 2) 1 circleFrame ⟶ recordComplex (ZMod 2) 1 frame) := fun h => by
  let a : circleFrame.toCode.1.State := fun c => isEmptyElim (α := Fin circleFrame.numCrossings) c
  let a' : frame.toCode.1.State := fun c => isEmptyElim (α := Fin frame.numCrossings) c
  obtain ⟨Z, hZ, h₁, h₂, h₃⟩ := StepEntrySanity.isMorseMap_death.2.1 0 h a a'
  let S := circleFrame.toCode.1.disorientedSmoothing circleFrame.toCode.2 a
  let T := frame.toCode.1.disorientedSmoothing frame.toCode.2 a'
  let : Fintype S.Circle :=
    (inferInstance : Fintype (circleFrame.toCode.1.UnmarkedCircle circleFrame.toCode.2 a))
  let : Fintype T.Circle :=
    (inferInstance : Fintype (frame.toCode.1.UnmarkedCircle frame.toCode.2 a'))
  have : IsEmpty S.Source := ⟨fun x => isEmptyElim (α := Fin circleFrame.numCrossings) x.1⟩
  have : IsEmpty S.Sink := ⟨fun x => isEmptyElim (α := Fin circleFrame.numCrossings) x.1⟩
  have : IsEmpty T.Source := ⟨fun x => isEmptyElim (α := Fin frame.numCrossings) x.1⟩
  have : IsEmpty T.Sink := ⟨fun x => isEmptyElim (α := Fin frame.numCrossings) x.1⟩
  have hs : Fintype.card S.Circle = 1 := card_circle_circle a
  have ht : Fintype.card T.Circle = 0 := card_circle a'
  have : Nonempty (S.Circle ⊕ T.Circle) := Fintype.card_pos_iff.1 (by
    rw [Fintype.card_sum, hs, ht]; norm_num)
  refine DisCob.ofSurface_ne_zero_of_sphere (R := ZMod 2) 1 Z ?_ h₃
    (hZ.symm.trans (chainEntry_zero _ _))
  rw [h₂, Nat.card_eq_fintype_card, Fintype.card_sum, hs, ht]
  norm_num

open SaddleExample in
/-- Over the field with two elements zero is no map of the saddle that splits a circle. -/
theorem not_isActMap_saddle_zero :
    ¬ IsActMap (D := SaddleExample.code) IslandExample.others (LocalStep.saddle true)
      (0 : recordComplex (ZMod 2) 1 flatFrame ⟶ recordComplex (ZMod 2) 1 turnbackFrame) :=
    fun h => by
  let a : flatFrame.toCode.1.State := fun c => isEmptyElim (α := Fin flatFrame.numCrossings) c
  let a' : turnbackFrame.toCode.1.State := fun c =>
    isEmptyElim (α := Fin turnbackFrame.numCrossings) c
  obtain ⟨Z, hZ, h₁, h₂, h₃⟩ := StepEntrySanity.isMorseMap_saddle.2 0 h a a'
  let S := flatFrame.toCode.1.disorientedSmoothing flatFrame.toCode.2 a
  let T := turnbackFrame.toCode.1.disorientedSmoothing turnbackFrame.toCode.2 a'
  let : Fintype S.Circle :=
    (inferInstance : Fintype (flatFrame.toCode.1.UnmarkedCircle flatFrame.toCode.2 a))
  let : Fintype T.Circle :=
    (inferInstance : Fintype (turnbackFrame.toCode.1.UnmarkedCircle turnbackFrame.toCode.2 a'))
  have : IsEmpty S.Source := ⟨fun x => isEmptyElim (α := Fin flatFrame.numCrossings) x.1⟩
  have : IsEmpty S.Sink := ⟨fun x => isEmptyElim (α := Fin flatFrame.numCrossings) x.1⟩
  have : IsEmpty T.Source := ⟨fun x => isEmptyElim (α := Fin turnbackFrame.numCrossings) x.1⟩
  have : IsEmpty T.Sink := ⟨fun x => isEmptyElim (α := Fin turnbackFrame.numCrossings) x.1⟩
  obtain ⟨n₁, n₂⟩ := SaddleExample.card_seamLoop
  have hs : Fintype.card S.Circle = 1 := (StepEntrySanity.card_unmarkedCircle a).trans
    ((Fintype.card_fin _).symm.trans ((Fintype.card_congr
      (code.loopKind (withActive flat IslandExample.others) flatSeam)).trans
      (by rw [Fintype.card_sum, n₁]; rfl)))
  have ht : Fintype.card T.Circle = 2 := (StepEntrySanity.card_unmarkedCircle a').trans
    ((Fintype.card_fin _).symm.trans ((Fintype.card_congr
      (code.loopKind (withActive turnback IslandExample.others) turnbackSeam)).trans
      (by rw [Fintype.card_sum, n₂]; rfl)))
  have : Nonempty (S.Circle ⊕ T.Circle) := Fintype.card_pos_iff.1 (by
    rw [Fintype.card_sum, hs, ht]; norm_num)
  refine DisCob.ofSurface_ne_zero_of_sphere (R := ZMod 2) 1 Z ?_ h₃
    (hZ.symm.trans (chainEntry_zero _ _))
  rw [h₂, Nat.card_eq_fintype_card, Fintype.card_sum, hs, ht]
  norm_num

section circle

open CurlExample (strandFrame kinkFrame)

/-- Over two elements no homotopy equivalence onto the complex of the circle is zero. -/
theorem hom_ne_zero_strandFrame {C : CochainComplex (Mat_ (DisCob (ZMod 2) 1)) ℤ}
    (e : HomotopyEquiv C (recordComplex (ZMod 2) 1 strandFrame)) : e.hom ≠ 0 := by
  let D := strandFrame.toCode.1
  have : IsEmpty D.Crossing := Fintype.card_eq_zero_iff.1 (by decide +kernel)
  let s : D.State := fun c => isEmptyElim c
  have h1 : ∀ s : D.State, Fintype.card (D.UnmarkedCircle strandFrame.toCode.2 s) = 1 := by
    decide +kernel
  obtain ⟨K, hK⟩ := Fintype.card_eq_one_iff.1 (h1 s)
  have : Subsingleton (D.disorientedSmoothing strandFrame.toCode.2 s).Circle :=
    ⟨fun p q => (hK p).trans (hK q).symm⟩
  have : Nonempty (D.disorientedSmoothing strandFrame.toCode.2 s).Circle := ⟨K⟩
  exact hom_ne_zero_of_circle D strandFrame.toCode.2 s e

set_option synthInstance.maxSize 1024 in
/-- Over two elements zero is no map of the removal of the curl on a circle. -/
theorem not_isActMap_uncurl_zero :
    ¬ IsActMap (D := CurlExample.code) IslandExample.others (LocalStep.r1 true true)
      (0 : recordComplex (ZMod 2) 1 kinkFrame ⟶ recordComplex (ZMod 2) 1 strandFrame) := fun h => by
  obtain ⟨-, e, he, -⟩ := h
  exact hom_ne_zero_strandFrame e he

open NestedClosure in
/-- Over two elements zero is no map of a third move between closed triangles. -/
theorem not_isActMap_r3_zero :
    ¬ IsActMap (D := code) others (LocalStep.r3 (1 : Equiv.Perm (Fin 3)) true true true)
      (0 : recordComplex (ZMod 2) 1 frame₀ ⟶ recordComplex (ZMod 2) 1 frame₁) := fun h =>
  not_isThirdMoveMap_zero h.2

/-- **The sign of a movie counts**: over the Gaussian integers at `ω = i` minus the identity, an
equivalence, is no map of the movie without steps at a circle. -/
theorem not_isMovieMap_nil_neg :
    ¬ IsMovieMap (Movie.nil strandFrame) (-𝟙 (recordComplex GaussianInt gaussianI strandFrame)) :=
  fun h => id_ne_neg (by decide +kernel) (Eq.symm h)

/-- **Where a step has no map, no movie with that step has one**: over the integers at `ω = 1` no
movie ends with a slide. -/
theorem not_isMovieMap_slide_at_one {X : OrientedTangleDiagram []}
    (m : Movie X CyclicClosure.frame₀) (φ : recordComplex ℤ 1 X ⟶ _) :
    ¬ IsMovieMap (m.snoc slideStep) φ :=
  fun ⟨_, _, _, h, _⟩ => absurd h.1 (by decide)

/-- Over two elements zero is no map of the movie without steps at a circle. -/
theorem not_isMovieMap_nil_zero :
    ¬ IsMovieMap (R := ZMod 2) (ω := 1) (Movie.nil strandFrame) 0 := fun h =>
  hom_ne_zero_strandFrame (HomotopyEquiv.refl _) (Eq.symm h)

open IslandExample in
/-- Over two elements zero is no map of the movie of the birth of a circle. -/
theorem not_isMovieMap_birth_zero :
    ¬ IsMovieMap (Movie.snoc (Movie.nil frame) (MovieStep.act IslandExample.code
        (LocalStep.birth true) others region seam isRegionGluing circleRegion circleSeam
        isRegionGluing_circle))
      (0 : recordComplex (ZMod 2) 1 frame ⟶ recordComplex (ZMod 2) 1 circleFrame) := fun h =>
  not_isStepMap_zero ((isMovieMap_nil_and_one _ _).2.1 h)

end circle

/-! ### Reorderings -/

section reordering

variable {X Y Z : OrientedTangleDiagram []}

/-- No reordering turns round one circle of the Hopf link. -/
theorem isEmpty_reordering_hopfLink : IsEmpty (Reordering (hopfLink true) (hopfLink false)) :=
  ⟨fun ρ => not_isRelabelling_hopfLink ⟨_, _, _, ρ.isRelabelling⟩⟩

/-- A record with its crossings in another order. -/
def inOrder (X : OrientedTangleDiagram []) (e : Equiv.Perm (Fin X.numCrossings)) :
    OrientedTangleDiagram [] where
  numCrossings := X.numCrossings
  arcs := X.arcs.reindex e
  oddOver := fun c => X.oddOver (e.symm c)
  regions := X.regions
  region := fun x => X.region (ArcDiagram.reindexEndSymm e x)
  base := fun c => X.base (c.map e.symm)
  sides := X.sides
  isRegions := ((PlanarArcCode.mk X.arcs X.regions X.region X.base X.sides X.isRegions).reindex
    e).isRegions
  start := fun x => X.start (ArcDiagram.reindexEndSymm e x)
  start_pair := fun _ => (congrArg X.start (ArcDiagram.reindexEndSymm_reindexEnd e _)).trans
    (X.start_pair _)
  start_opp := fun c p => X.start_opp (e.symm c) p
  start_outer := fun q => X.start_outer q
  left := X.left
  left_mem := X.left_mem

/-- **The crossings of a diagram can be brought into every order.** -/
def reorder (X : OrientedTangleDiagram []) (e : Equiv.Perm (Fin X.numCrossings)) :
    Reordering X (inOrder X e) where
  crossing := e
  loops_eq := rfl
  isRelabelling := by
    have h : ∀ x : ArcEnd (Fin X.numCrossings) (fun _ => 4) ([] : List Bool).length,
        TangleDiagram.relabel e (fun _ => 0) x = ArcDiagram.reindexEnd e x := by
      rintro (q | ⟨c, p⟩)
      · rfl
      · exact congrArg (fun p => (inr ⟨e c, p⟩ : ArcEnd (Fin X.numCrossings) (fun _ => 4) _))
          (add_zero p)
    have h' : ∀ x : ArcEnd (Fin X.numCrossings) (fun _ => 4) ([] : List Bool).length,
        ArcDiagram.reindexEndSymm e (TangleDiagram.relabel e (fun _ => 0) x) = x := fun x =>
      (congrArg _ (h x)).trans (ArcDiagram.reindexEndSymm_reindexEnd e x)
    refine OrientedTangleDiagram.isRelabelling_of_map (fun x => ?_) (fun c => ?_) (fun x => ?_) id
      (fun x => ?_) rfl (fun l => ?_) fun _ => rfl
    · exact (congrArg (fun y => ArcDiagram.reindexEnd e (X.arcs.pair y)) (h' x)).trans (h _).symm
    · show X.oddOver (e.symm (e c)) = _
      simp
    · exact congrArg X.start (h' x)
    · exact congrArg X.region (h' x)
    · exact (congrFun Sym2.map_id' (X.sides l)).symm

/-- The reordering that changes nothing. -/
abbrev keep (X : OrientedTangleDiagram []) : Reordering X X :=
  ⟨Equiv.refl _, rfl, StepEntrySanity.isRelabelling_refl X⟩

/-- The reordering back. -/
def back (ρ : Reordering X Y) : Reordering Y X where
  crossing := ρ.crossing.symm
  loops_eq := ρ.loops_eq.symm
  isRelabelling := ρ.isRelabelling.symm

/-- One reordering after another. -/
def andThen (ρ : Reordering X Y) (σ : Reordering Y Z) : Reordering X Z where
  crossing := ρ.crossing.trans σ.crossing
  loops_eq := ρ.loops_eq.trans σ.loops_eq
  isRelabelling := isRelabelling_trans ρ.isRelabelling σ.isRelabelling

/-- A reordering renumbers the crossings alone. -/
abbrev renumbering (ρ : Reordering X Y) : Renumbering X Y :=
  ⟨(ρ.crossing, fun _ => 0, finCongr ρ.loops_eq), ρ.isRelabelling⟩

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)}

/-- The maps of a reordering are those of the step of a movie that reorders. -/
theorem isActMap_reordering_iff (ρ : Reordering X Y)
    (φ : recordComplex R ω X ⟶ recordComplex R ω Y) :
    IsActMap T (OrderedMove.reordering (D := D) ρ) φ ↔ IsStepMap (renumbering ρ).step φ := by
  have h := ρ.isRelabelling
  refine ⟨fun hφ a a' => ?_, fun hφ r s t => chainEntry_eq_f φ s t ▸ hφ s.1 t.1⟩
  by_cases hr : Y.toCode.1.stateHeight Y.toCode.2 a' = X.toCode.1.stateHeight X.toCode.2 a
  · exact (chainEntry_eq_f φ ⟨a, rfl⟩ ⟨a', hr⟩).symm ▸ hφ _ ⟨a, rfl⟩ ⟨a', hr⟩
  · refine (chainEntry_eq_zero φ hr).symm ▸ ⟨h, .inr ⟨fun ha => hr ?_, rfl⟩⟩
    rw [show a' = (relabelRenaming h).state a from funext fun y => ?_]
    · exact stateHeight_relabel h a
    · obtain ⟨c, rfl⟩ := ρ.crossing.surjective y
      exact (ha c).trans ((relabelRenaming h).state_crossing a c).symm

/-- Every reordering has exactly one map. -/
theorem existsUnique_isActMap_reordering (ρ : Reordering X Y) :
    ∃! φ : recordComplex R ω X ⟶ recordComplex R ω Y,
      IsActMap T (OrderedMove.reordering (D := D) ρ) φ := by
  simpa only [isActMap_reordering_iff] using
    existsUnique_isStepMap_relabel _ _ _ ρ.isRelabelling

/-- The map of the reordering that changes nothing is the identity. -/
theorem isActMap_keep_iff (φ : recordComplex R ω X ⟶ recordComplex R ω X) :
    IsActMap T (OrderedMove.reordering (D := D) (keep X)) φ ↔ φ = 𝟙 _ :=
  (isActMap_reordering_iff _ φ).trans (isStepMap_keep_iff X (keep X).isRelabelling φ)

/-- **Reorderings compose**: it does not show in which order the crossings are moved. -/
theorem isActMap_andThen {ρ : Reordering X Y} {σ : Reordering Y Z}
    {φ : recordComplex R ω X ⟶ recordComplex R ω Y} {ψ : recordComplex R ω Y ⟶ recordComplex R ω Z}
    (hφ : IsActMap T (OrderedMove.reordering (D := D) ρ) φ)
    (hψ : IsActMap T (OrderedMove.reordering (D := D) σ) ψ) :
    IsActMap T (OrderedMove.reordering (D := D) (andThen ρ σ)) (φ ≫ ψ) := by
  rw [isActMap_reordering_iff] at hφ hψ ⊢
  exact isStepMap_relabel_comp (renumbering ρ) (renumbering σ) hφ hψ

/-- **Reorderings are isomorphisms**: the map of the reordering back is the inverse. -/
theorem isActMap_back {ρ : Reordering X Y} {φ : recordComplex R ω X ⟶ recordComplex R ω Y}
    {ψ : recordComplex R ω Y ⟶ recordComplex R ω X}
    (hφ : IsActMap T (OrderedMove.reordering (D := D) ρ) φ)
    (hψ : IsActMap T (OrderedMove.reordering (D := D) (back ρ)) ψ) :
    φ ≫ ψ = 𝟙 _ ∧ ψ ≫ φ = 𝟙 _ := by
  constructor
  · refine (isActMap_keep_iff (T := T) (D := D) _).1 ?_
    convert isActMap_andThen hφ hψ using 2
    simp [andThen, back, keep]
  · refine (isActMap_keep_iff (T := T) (D := D) _).1 ?_
    convert isActMap_andThen hψ hφ using 2
    simp [andThen, back, keep]

/-- A reordering exchanges two crossings and keeps the order of all others. -/
def Exchanges (ρ : Reordering X Y) (i j : Fin X.numCrossings) : Prop :=
  i < j ∧ ∀ p q, p < q → (ρ.crossing q < ρ.crossing p ↔ p = i ∧ q = j)

open Classical in
/-- **Exchanging two crossings is `1` or `-1` on every smoothing**: `-1` if both are resolved in the
disoriented way, and `1` otherwise. -/
theorem chainEntry_exchange {ρ : Reordering X Y} {i j} (hρ : Exchanges ρ i j)
    {φ : recordComplex R ω X ⟶ recordComplex R ω Y}
    (hφ : IsActMap T (OrderedMove.reordering (D := D) ρ) φ) (s) :
    chainEntry φ s ((relabelRenaming ρ.isRelabelling).state s) =
      (if IsDisoriented X s i ∧ IsDisoriented X s j then (-1 : R) else 1) •
        ((relabelRenaming ρ.isRelabelling).smoothingIso s).toIso.hom := by
  refine (chainEntry_relabel ρ.isRelabelling ((isActMap_reordering_iff ρ φ).1 hφ) s _).trans
    ((CurlRemoval.single_self _).trans ?_)
  rw [StepEntrySanity.relabelSign_switch ρ.crossing s i j hρ.2 hρ.1]
  split_ifs <;> simp

/-- Where a reordering has the sign `-1` it does not copy the smoothing. -/
theorem chainEntry_ne_of_sign (ρ : Reordering X Y)
    {φ : recordComplex R ω X ⟶ recordComplex R ω Y} (hφ : IsStepMap (renumbering ρ).step φ)
    {a : Fin X.numCrossings → Bool} (ha : relabelSign ρ.crossing a = -1)
    (hid : 𝟙 (stateObject R ω X a) ≠ -𝟙 _)
    (h : IsSeamPairing (Diagram.PD.stateMate (relabelMate ρ.crossing (a := a)
      (a' := (relabelRenaming ρ.isRelabelling).state a)))) :
    chainEntry φ a ((relabelRenaming ρ.isRelabelling).state a) ≠ DisCob.ofSurface
      (Diagram.PD.stateSurface h (RelabelJoin ρ.crossing (fun _ => 0) (finCongr ρ.loops_eq))) := by
  intro e
  have key : (DisCob.ofSurface (Diagram.PD.stateSurface h
      (RelabelJoin ρ.crossing (fun _ => 0) (finCongr ρ.loops_eq))) :
        stateObject R ω X a ⟶ stateObject R ω Y _) =
      ((relabelRenaming ρ.isRelabelling).smoothingIso a).toIso.hom :=
    congrArg DisCob.ofCobordism (Quotient.sound ((relabelSurface_carry ρ.isRelabelling a h).trans
      ((StateSurfaceTest.saddleSurface_self X.toCode.1 X.toCode.2 a).carry _ _)))
  have hσ := ((chainEntry_relabel ρ.isRelabelling hφ a _).trans
    (CurlRemoval.single_self _)).symm.trans (e.trans key)
  rw [ha, Int.cast_neg, Int.cast_one, neg_one_smul] at hσ
  refine hid ((Iso.hom_inv_id _).symm.trans ((congrArg (· ≫ _) hσ.symm).trans ?_))
  rw [Preadditive.neg_comp, Iso.hom_inv_id]

end reordering

open HopfSwap in
open IslandExample (code others) in
/-- **A reordering can negate**: exchanging the crossings of the Hopf link negates the smoothing in
which both are resolved in the disoriented way. -/
theorem exists_reordering_negates :
    ∃ (Y : OrientedTangleDiagram []) (ρ : Reordering (hopfLink true) Y)
      (φ : recordComplex Seventeen 1 (hopfLink true) ⟶ recordComplex Seventeen 1 Y),
      IsActMap others (OrderedMove.reordering (D := code) ρ) φ ∧
        ∃ a a', (∀ c, a' (ρ.crossing c) = a c) ∧
          ∀ h : IsSeamPairing (Diagram.PD.stateMate (relabelMate ρ.crossing (a := a) (a' := a'))),
            chainEntry φ a a' ≠ DisCob.ofSurface (Diagram.PD.stateSurface h
              (RelabelJoin ρ.crossing (fun _ => 0) (finCongr ρ.loops_eq))) := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_isActMap_reordering (R := Seventeen) (ω := 1) (T := others)
    (D := code) (reorder (hopfLink true) exchange)
  let a : Fin (hopfLink true).numCrossings → Bool :=
    fun c => !(hopfLink true).toCode.1.orientedState (hopfLink true).toCode.2 c
  have ha : ∀ c, IsDisoriented (hopfLink true) a c := fun c => Bool.not_ne_self _
  exact ⟨_, _, φ, hφ, a, _,
    (relabelRenaming (reorder (hopfLink true) exchange).isRelabelling).state_crossing a,
    chainEntry_ne_of_sign _ ((isActMap_reordering_iff _ φ).1 hφ)
      (((StepEntrySanity.relabelSign_hopf a).1).trans (if_pos ha)) (HopfSwap.id_ne_neg a ha)⟩

/-! ### Moves between diagrams with ordered crossings -/

section ordered

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)} {L L' : OrientedTangleDiagram s₀}
  {X Y : OrientedTangleDiagram []}

/-- A move between diagrams whose crossings have any orders. -/
abbrev moveBetween {N : Numbering D (withActive L T)} {N' : Numbering D (withActive L' T)}
    (ρ : Reordering X N.frame) (σ : LocalStep L L') (ρ' : Reordering N'.frame Y) :
    OrderedMove D T X Y :=
  .between ρ σ ρ'

/-- **The crossings of both diagrams may have any orders.** -/
theorem nonempty_inOrder (σ : LocalStep L L') (N : Numbering D (withActive L T))
    (N' : Numbering D (withActive L' T)) (e : Equiv.Perm (Fin N.frame.numCrossings))
    (e' : Equiv.Perm (Fin N'.frame.numCrossings)) :
    Nonempty (OrderedMove D T (inOrder N.frame e) (inOrder N'.frame e')) :=
  ⟨moveBetween (back (reorder _ e)) σ (reorder _ e')⟩

/-- The crossings of a composite diagram: those in the hole `0` and those in the others. -/
theorem sum_withActive (L : OrientedTangleDiagram s₀) :
    ∑ j, (withActive L T j).numCrossings = L.numCrossings + ∑ j, (T j).numCrossings :=
  Fin.sum_univ_succ _

/-- A move changes the number of crossings by two at most. -/
theorem numCrossings_le (σ : OrderedMove D T X Y) :
    X.numCrossings ≤ Y.numCrossings + 2 ∧ Y.numCrossings ≤ X.numCrossings + 2 := by
  have key : ∀ {L L' : OrientedTangleDiagram s₀}, LocalStep L L' →
      ∑ j, (withActive L T j).numCrossings ≤ ∑ j, (withActive L' T j).numCrossings + 2 ∧
        ∑ j, (withActive L' T j).numCrossings ≤ ∑ j, (withActive L T j).numCrossings + 2 := by
    intro L L' σ
    have h : L.numCrossings ≤ L'.numCrossings + 2 ∧ L'.numCrossings ≤ L.numCrossings + 2 := by
      cases σ <;> exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    have hL := sum_withActive (T := T) L
    have hL' := sum_withActive (T := T) L'
    omega
  cases σ with
  | interaction σ => exact key σ
  | reordering ρ =>
    have := Fin.equiv_iff_eq.1 ⟨ρ.crossing⟩
    omega
  | between ρ σ ρ' =>
    have h := Fin.equiv_iff_eq.1 ⟨ρ.crossing⟩
    have h' := Fin.equiv_iff_eq.1 ⟨ρ'.crossing⟩
    have := key σ
    exact ⟨h.trans_le (this.1.trans (Nat.add_le_add_right h'.le 2)),
      h'.symm.trans_le (this.2.trans (Nat.add_le_add_right h.symm.le 2))⟩

/-- No move makes a trefoil of a diagram without crossings. -/
theorem isEmpty_trefoil (hX : X.numCrossings = 0) :
    IsEmpty (OrderedMove D T X BesideExample.trefoil) :=
  ⟨fun σ => Nat.not_le_of_gt (by rw [hX]; exact Nat.lt_succ_self 2) (numCrossings_le σ).2⟩

/-- The movie that performs a move: a reordering, an interaction, or an interaction between two
reorderings. -/
def movieOf : OrderedMove D T X Y → Movie X Y
  | .interaction σ => (Movie.nil _).snoc (.act D σ T _ _ _ _ _ _)
  | .reordering ρ => (Movie.nil _).snoc (renumbering ρ).step
  | .between ρ σ ρ' => (((Movie.nil _).snoc (renumbering ρ).step).snoc
      (.act D σ T _ _ _ _ _ _)).snoc (renumbering ρ').step

/-- **Other orders of the crossings**: the maps are those of the first order, composed with the maps
of the reorderings. -/
theorem isActMap_between_iff {N : Numbering D (withActive L T)} {N' : Numbering D (withActive L' T)}
    {ρ : Reordering X N.frame} (σ : LocalStep L L') {ρ' : Reordering N'.frame Y}
    {τ : recordComplex R ω X ⟶ recordComplex R ω N.frame}
    (hτ : IsActMap T (OrderedMove.reordering (D := D) ρ) τ)
    {τ' : recordComplex R ω N'.frame ⟶ recordComplex R ω Y}
    (hτ' : IsActMap T (OrderedMove.reordering (D := D) ρ') τ')
    (φ : recordComplex R ω X ⟶ recordComplex R ω Y) :
    IsActMap T (moveBetween ρ σ ρ') φ ↔ ∃ ψ, IsActMapOf σ N N' ψ ∧ φ = τ ≫ ψ ≫ τ' := by
  refine ⟨?_, fun ⟨ψ, hψ, h⟩ => ⟨τ, ψ, τ', hτ, hψ, hτ', h⟩⟩
  rintro ⟨τ₁, ψ, τ₁', h, hψ, h', rfl⟩
  refine ⟨ψ, hψ, ?_⟩
  rw [(existsUnique_isActMap_reordering ρ).unique hτ h,
    (existsUnique_isActMap_reordering ρ').unique hτ' h']

/-- Reorderings that change nothing add no map. -/
theorem isActMap_between_keep_iff (σ : LocalStep L L') (N : Numbering D (withActive L T))
    (N' : Numbering D (withActive L' T))
    (φ : recordComplex R ω N.frame ⟶ recordComplex R ω N'.frame) :
    IsActMap T (moveBetween (keep N.frame) σ (keep N'.frame)) φ ↔ IsActMapOf σ N N' φ := by
  rw [isActMap_between_iff σ ((isActMap_keep_iff _).2 rfl) ((isActMap_keep_iff _).2 rfl)]
  simp

/-- **The maps of a move are those of the movie that performs it.** -/
theorem isActMap_iff_isMovieMap (σ : OrderedMove D T X Y)
    (φ : recordComplex R ω X ⟶ recordComplex R ω Y) :
    IsActMap T σ φ ↔ IsMovieMap (movieOf σ) φ := by
  have key {X Y : OrientedTangleDiagram []} (ρ : Reordering X Y)
      (τ : recordComplex R ω X ⟶ recordComplex R ω Y) :=
    isActMap_reordering_iff (T := T) (D := D) ρ τ
  cases σ with
  | interaction σ => exact (isMovieMap_nil_and_one (.act D σ T _ _ _ _ _ _) φ).2.symm
  | reordering ρ => exact (key ρ φ).trans (isMovieMap_nil_and_one (renumbering ρ).step φ).2.symm
  | between ρ σ ρ' =>
    constructor
    · rintro ⟨τ, ψ, τ', hτ, hψ, hτ', rfl⟩
      exact ⟨_, τ', ⟨τ, ψ, (isMovieMap_nil_and_one _ _).2.2 ((key ρ τ).1 hτ), hψ, rfl⟩,
        (key ρ' τ').1 hτ', (Category.assoc _ _ _).symm⟩
    · rintro ⟨_, τ', ⟨τ, ψ, hτ, hψ, rfl⟩, hτ', rfl⟩
      exact ⟨τ, ψ, τ', (key ρ τ).2 ((isMovieMap_nil_and_one _ _).2.1 hτ), hψ, (key ρ' τ').2 hτ',
        Category.assoc _ _ _⟩

end ordered

open IslandExample (code others) in
/-- In an empty disk circles are born and die: no move there turns round one circle of the Hopf
link. -/
theorem isEmpty_orderedMove_hopfLink :
    IsEmpty (OrderedMove code others (hopfLink true) (hopfLink false)) := by
  have key : ∀ {X Y : OrientedTangleDiagram []}, OrderedMove code others X Y →
      X.numCrossings ≠ 0 → Nonempty (Reordering X Y) := by
    intro X Y σ hX
    have h0 : ∀ {L L' : OrientedTangleDiagram []}, LocalStep L L' →
        ∑ j, (withActive L others j).numCrossings = 0 := by
      intro L L' σ
      cases σ <;> rfl
    cases σ with
    | interaction σ => exact (hX (h0 σ)).elim
    | reordering ρ => exact ⟨ρ⟩
    | between ρ σ _ => exact (hX ((Fin.equiv_iff_eq.1 ⟨ρ.crossing⟩).trans (h0 σ))).elim
  exact ⟨fun σ => (key σ two_ne_zero).elim isEmpty_reordering_hopfLink.false⟩

open IslandExample in
/-- Over two elements zero is no map of the birth of a circle between two reorderings. -/
theorem not_isActMap_between_zero {X Y : OrientedTangleDiagram []} (ρ : Reordering X frame)
    (ρ' : Reordering circleFrame Y) :
    ¬ IsActMap others (OrderedMove.between (D := IslandExample.code) ρ (LocalStep.birth true) ρ')
      (0 : recordComplex (ZMod 2) 1 X ⟶ recordComplex (ZMod 2) 1 Y) := by
  rintro ⟨τ, ψ, τ', hτ, hψ, hτ', h⟩
  obtain ⟨σ, hσ, -⟩ := existsUnique_isActMap_reordering (R := ZMod 2) (ω := 1) (T := others)
    (D := IslandExample.code) (back ρ)
  obtain ⟨σ', hσ', -⟩ := existsUnique_isActMap_reordering (R := ZMod 2) (ω := 1) (T := others)
    (D := IslandExample.code) (back ρ')
  have e := (isActMap_back (T := others) (D := IslandExample.code) (ρ := ρ) hτ hσ).2
  have e' := (isActMap_back (T := others) (D := IslandExample.code) (ρ := ρ') hτ' hσ').1
  refine not_isStepMap_zero ((?_ : ψ = 0) ▸ hψ)
  simpa [e', reassoc_of% e] using congrArg (fun χ => σ ≫ χ ≫ σ') h.symm

open IslandExample (noStrings others) in
open OrientedTangleDiagram (strand kink) in
/-- Over the Gaussian integers at `ω = i` some curl is added by a map and removed by a map. -/
theorem exists_isActMap_curl :
    ∃ (D : OrientedPlanarArcCode (Fin (0 + 1)) (withActiveString [true, false] noStrings) [])
      (m : ℕ) (J : _ → Fin m) (ν : _ ≃ _)
      (hJ : D.IsRegionGluing (withActive (strand true) others) J)
      (n : ℕ) (K : _ → Fin n) (μ : _ ≃ _)
      (hK : D.IsRegionGluing (withActive (kink false true) others) K)
      (φ : recordComplex GaussianInt gaussianI (D.composite _ J ν hJ) ⟶
        recordComplex GaussianInt gaussianI (D.composite _ K μ hK))
      (ψ : recordComplex GaussianInt gaussianI (D.composite _ K μ hK) ⟶
        recordComplex GaussianInt gaussianI (D.composite _ J ν hJ)),
      IsActMap (D := D) others (LocalStep.r1Inv false true) φ ∧
        IsActMap (D := D) others (LocalStep.r1 false true) ψ := by
  obtain ⟨e, he, he'⟩ := isActMapOf_curl_positive (R := GaussianInt) (ω := gaussianI) true
    (by decide +kernel)
  exact ⟨_, _, _, _, _, _, _, _, _, e.hom, e.inv, (he _).2 rfl, (he' _).2 ⟨Homotopy.refl _⟩⟩

section fold

open MoveOneTwoSanity (flatRing bigonRing flatState bigonState)
open BigonRing (crossing middleEntry fourEntry)

/-- The entries of the map that folds a circle over itself: surfaces with coefficient one. -/
theorem chainEntry_fold {φ : recordComplex R ω flatRing.frame ⟶ recordComplex R ω bigonRing.frame}
    (hφ : IsActMapOf (.r2Inv true false) flatRing bigonRing φ) :
    chainEntry φ flatState (bigonState true false) = middleEntry R ω ∧
      chainEntry φ flatState (bigonState false true) = fourEntry R ω := by
  have entry : ∀ t (ht : MoveOneTwoSanity.IsMixed t),
      chainEntry φ flatState t = BigonRing.moveEntry R ω t ht := fun t ht => by
    rcases hφ.2 flatState t with ⟨-, y, hy, hx⟩ | ⟨hno, -⟩
    · refine hx.trans (((congrArg (· • y) (BigonRing.bigonCoeff_eq_one _)).trans
        (one_smul _ _)).trans (MoveOneTwoSanity.isStateSurfaceClass_unique hy
          ⟨MoveOneTwoSanity.isSeamPairing_bigonMate flatState t ht, rfl⟩))
    · exact absurd ⟨fun z => z.1.elim0, ht⟩ hno
  exact ⟨entry _ _, entry _ _⟩

/-- The folded circle with its two crossings in the other order. -/
noncomputable abbrev exchangeFold : Reordering bigonRing.frame
    (inOrder bigonRing.frame (Equiv.swap (crossing 0) (crossing 1))) :=
  reorder _ _

theorem exchanges_exchangeFold : Exchanges exchangeFold (crossing 0) (crossing 1) := by
  show (crossing 0 < crossing 1 ∧ ∀ p q : Fin bigonRing.frame.numCrossings, p < q →
    (Equiv.swap (crossing 0) (crossing 1) q < Equiv.swap (crossing 0) (crossing 1) p ↔
      p = crossing 0 ∧ q = crossing 1))
  decide +kernel

/-- The fold of a circle after which the two crossings are exchanged. -/
noncomputable abbrev otherFold : OrderedMove (ring true) noPieces flatRing.frame
    (inOrder bigonRing.frame (Equiv.swap (crossing 0) (crossing 1))) :=
  moveBetween (keep flatRing.frame) (.r2Inv true false) exchangeFold

/-- **A fold with its crossings in the other order**: where `ω ^ 2 = -1` it has one map.  Into the
state that smooths both crossings against the directions this is minus the surface of the move, into
the state that smooths them along the directions it is that surface. -/
theorem isActMap_otherFold (hω : (ω : R) ^ 2 = -1) :
    ∃ φ : recordComplex R ω flatRing.frame ⟶ recordComplex R ω _,
      (∀ ψ, IsActMap noPieces otherFold ψ ↔ ψ = φ) ∧
        chainEntry φ flatState
            ((relabelRenaming exchangeFold.isRelabelling).state (bigonState false true)) =
          -fourEntry R ω ≫
            ((relabelRenaming exchangeFold.isRelabelling).smoothingIso _).toIso.hom ∧
        chainEntry φ flatState
            ((relabelRenaming exchangeFold.isRelabelling).state (bigonState true false)) =
          middleEntry R ω ≫
            ((relabelRenaming exchangeFold.isRelabelling).smoothingIso _).toIso.hom := by
  obtain ⟨e, he, -⟩ := isActMapOf_fold hω
  obtain ⟨τ, hτ, -⟩ := existsUnique_isActMap_reordering (R := R) (ω := ω) (T := noPieces)
    (D := ring true) exchangeFold
  have key : ∀ ψ, IsActMap noPieces otherFold ψ ↔ ψ = e.hom ≫ τ := fun ψ => by
    rw [isActMap_between_iff _ ((isActMap_keep_iff _).2 rfl) hτ]
    simp [he]
  have entry := fun t => (chainEntry_comp_relabel exchangeFold.isRelabelling
    ((isActMap_reordering_iff _ τ).1 hτ) e.hom flatState t).trans (congrArg (fun k : ℤ =>
      chainEntry e.hom flatState t ≫ ((k : R) • _)) (StepEntrySanity.relabelSign_switch _ t _ _
        exchanges_exchangeFold.2 exchanges_exchangeFold.1))
  refine ⟨_, key, (entry _).trans ?_, (entry _).trans ?_⟩
  · have h : IsDisoriented bigonRing.frame (bigonState false true) (crossing 0) ∧
        IsDisoriented bigonRing.frame (bigonState false true) (crossing 1) := by decide +kernel
    rw [if_pos h, (chainEntry_fold ((he _).2 rfl)).2]
    simp
  · rw [if_neg fun h => BigonRing.not_isDisoriented_middle _ h.1,
      (chainEntry_fold ((he _).2 rfl)).1]
    simp

end fold

end ClarkMorrisonWalker.StepMapSanity
