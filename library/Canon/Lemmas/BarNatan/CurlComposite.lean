/-
The composites with a strand and with a curl in a disk crossed by one strand.
-/
import Canon.Lemmas.BarNatan.CurlCut
import Canon.Lemmas.BarNatan.PlanarGenus

/-!
# A curl placed on a strand

In a diagram cut open at a small disk crossed by one strand, the composite with a strand in that
disk is the diagram again, and the composite with a curl there is any record that has the arcs of
the diagram, one more crossing with a loop at it, and corresponding regions.

## Main definitions

* `BarNatan.OrientedTangleDiagram.curlRecord`, `BarNatan.OrientedTangleDiagram.lineRecord`: the
  two composites.

## Main results

* `BarNatan.OrientedTangleDiagram.isRelabelling_curlRecord`,
  `BarNatan.OrientedTangleDiagram.isRelabelling_lineRecord`: what the composites relabel to.
-/

noncomputable section

open CombinatorialMapB

namespace BarNatan

open ArcDiagram

/-- The data of a composite at a dart of a piece. -/
theorem OrientedPlanarArcCode.composite_dart {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    (D : OrientedPlanarArcCode (Fin d) ss s) (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ}
    (J : D.PieceRegion T → Fin m) (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
    (hJ : D.IsRegionGluing T J) (i : Fin d) (c : Fin (T i).numCrossings) (p : Fin 4) :
    (D.composite T J ν hJ).region (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩) =
        J (Sum.inr ⟨i, (T i).region (Sum.inr ⟨c, p⟩)⟩) ∧
      (D.composite T J ν hJ).start (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩) =
        (T i).start (Sum.inr ⟨c, p⟩) ∧
      (D.composite T J ν hJ).oddOver (finSigmaFinEquiv ⟨i, c⟩) = (T i).oddOver c :=
  ⟨congrArg (fun w : Σ i, Fin (T i).numCrossings =>
      J (Sum.inr ⟨w.1, (T w.1).region (Sum.inr ⟨w.2, p⟩)⟩))
      (finSigmaFinEquiv.symm_apply_apply _),
    congrArg (fun w : Σ i, Fin (T i).numCrossings => (T w.1).start (Sum.inr ⟨w.2, p⟩))
      (finSigmaFinEquiv.symm_apply_apply _),
    congrArg (fun w : Σ i, Fin (T i).numCrossings => (T w.1).oddOver w.2)
      (finSigmaFinEquiv.symm_apply_apply _)⟩

namespace OrientedTangleDiagram

/-- The arcs and the regions of a curl. -/
theorem kink_tables (b : Bool) :
    (∀ q : Fin 2, (TangleDiagram.kink b).arcs.pair (Sum.inl q) =
        Sum.inr ⟨(0 : Fin 1), if q = 0 then (0 : Fin 4) else (3 : Fin 4)⟩) ∧
      (TangleDiagram.kink b).arcs.pair (Sum.inr ⟨(0 : Fin 1), (1 : Fin 4)⟩) =
        Sum.inr ⟨(0 : Fin 1), (2 : Fin 4)⟩ ∧
      (∀ q : Fin 2, (TangleDiagram.kink b).region (Sum.inl q) = (![0, 1] q : Fin 3)) ∧
      ∀ p : Fin 4, (TangleDiagram.kink b).region (Sum.inr ⟨(0 : Fin 1), p⟩) =
        (![1, 0, 2, 0] p : Fin 3) := by
  change (∀ q : Fin 2, (TangleDiagram.tableArcs 2 1 ![2, 5, 0, 4, 3, 1] (by decide)
        (by decide)).pair (Sum.inl q) =
      (Sum.inr ⟨(0 : Fin 1), if q = 0 then (0 : Fin 4) else (3 : Fin 4)⟩ :
        ArcEnd (Fin 1) (fun _ => 4) 2)) ∧
    (TangleDiagram.tableArcs 2 1 ![2, 5, 0, 4, 3, 1] (by decide) (by decide)).pair
        (Sum.inr ⟨(0 : Fin 1), (1 : Fin 4)⟩) =
      (Sum.inr ⟨(0 : Fin 1), (2 : Fin 4)⟩ : ArcEnd (Fin 1) (fun _ => 4) 2) ∧
    (∀ q : Fin 2, (![0, 1, 1, 0, 2, 0] : Fin (2 + 1 * 4) → Fin 3)
        (TangleDiagram.pointEquiv 2 1 (Sum.inl q)) = ![0, 1] q) ∧
    ∀ p : Fin 4, (![0, 1, 1, 0, 2, 0] : Fin (2 + 1 * 4) → Fin 3)
      (TangleDiagram.pointEquiv 2 1 (Sum.inr ⟨(0 : Fin 1), p⟩)) = ![1, 0, 2, 0] p
  decide

variable (R : OrientedTangleDiagram []) {a : Bool}
  (D : OrientedPlanarArcCode (Fin (R.numCrossings + 1)) (R.cutStrings a) []) (b : Bool)

/-- The regions at the two points of the extra disk: `false` the first, `true` the second. -/
abbrev holeSide (t : Bool) : Fin D.toPlanarArcCode.regions :=
  D.toPlanarArcCode.region (R.cutEnd a (Sum.inr t))

theorem base_hole : D.toPlanarArcCode.base (some 0) = R.holeSide D false :=
  (D.toPlanarArcCode.isRegions.2.2.1.2 0 (0 : Fin 2) rfl).symm

section Curl

/-- A curl in the extra disk, the crossings in the others. -/
abbrev curlFill : ∀ i, OrientedTangleDiagram (R.cutStrings a i) :=
  withActive (OrientedTangleDiagram.kink b a) R.holePieces

/-- The crossing of each piece. -/
def curlOnly : ∀ i, Fin (R.curlFill (a := a) b i).numCrossings :=
  Fin.cases (0 : Fin 1) fun _ => (0 : Fin 1)

theorem eq_curlOnly : ∀ i (c : Fin (R.curlFill (a := a) b i).numCrossings), c = R.curlOnly b i :=
  Fin.cases (fun c => Subsingleton.elim (α := Fin 1) c _)
    fun _ c => Subsingleton.elim (α := Fin 1) c _

/-- The dart to which a marked point of a hole leads inside. -/
def curlSlot : ∀ i, Fin (R.cutStrings a i).length → Fin 4 :=
  Fin.cases (fun p : Fin 2 => if p = 0 then 0 else 3) fun _ p => p

theorem curlFill_pair : ∀ i (p : Fin (R.cutStrings a i).length),
    (R.curlFill b i).arcs.pair (Sum.inl p) = Sum.inr ⟨R.curlOnly b i, R.curlSlot i p⟩ :=
  Fin.cases (kink_tables b).1 fun j p => (R.holePieces_pair j p).1

/-- The regions with a curl: those outside and the inside of the curl. -/
def curlRegion : D.PieceRegion (R.curlFill b) → Fin (D.toPlanarArcCode.regions + 1) :=
  Sum.elim Fin.castSucc fun y =>
    Fin.cases (motive := fun i => Fin (R.curlFill (a := a) b i).regions →
        Fin (D.toPlanarArcCode.regions + 1))
      (fun q : Fin 3 => ![(R.holeSide D true).castSucc, (R.holeSide D false).castSucc,
        Fin.last _] q)
      (fun j (q : Fin 4) =>
        (D.toPlanarArcCode.region (R.cutEnd a (Sum.inl (Sum.inr ⟨j, q + 1⟩)))).castSucc) y.1 y.2

theorem isRegionGluing_curlRegion : D.IsRegionGluing (R.curlFill b) (R.curlRegion D b) := by
  have h0 : ∀ t : Bool,
      (TangleDiagram.kink b).region (rotPerm (Fin 1) (fun _ => 4) 2
        (Sum.inl (if t then (1 : Fin 2) else (0 : Fin 2)))) =
      (if t then (0 : Fin 3) else (1 : Fin 3)) := fun t => by
    cases t
    · exact (kink_tables b).2.2.1 1
    · exact (kink_tables b).2.2.1 0
  refine ⟨fun r => ?_, fun i p => ?_, fun i => ?_, fun f hseam hbase => ?_⟩
  · induction r using Fin.lastCases with
    | last => exact ⟨Sum.inr ⟨0, (2 : Fin 3)⟩, rfl⟩
    | cast r => exact ⟨Sum.inl r, rfl⟩
  · obtain ⟨(w | ⟨j, q⟩) | t, hz⟩ := (R.cutEnd a).surjective (Sum.inr ⟨i, p⟩)
    · exact w.elim0
    · cases hz
      let s : Fin 4 := (R.holePieces j).region (Sum.inl ((finRotate 4).symm q))
      show Fin.castSucc _ = Fin.castSucc (D.toPlanarArcCode.region
        (R.cutEnd a (Sum.inl (Sum.inr ⟨j, s + 1⟩))))
      have hs : s + 1 = (q : Fin 4) := by
        dsimp only [s]
        rw [(R.holePieces_region j _).1, ← finRotate_apply]
        exact (finRotate 4).apply_symm_apply _
      exact congrArg (fun s : Fin 4 => Fin.castSucc (D.toPlanarArcCode.region
        (R.cutEnd a (Sum.inl (Sum.inr ⟨j, s⟩))))) hs.symm
    · cases hz
      show Fin.castSucc _ = (![_, _, _] : Fin 3 → _)
        ((TangleDiagram.kink b).region (rotPerm (Fin 1) (fun _ => 4) 2
          (Sum.inl (if t then (1 : Fin 2) else (0 : Fin 2)))))
      rw [h0 t]
      cases t <;> rfl
  · cases i using Fin.cases with
    | zero => exact congrArg Fin.castSucc (R.base_hole D)
    | succ j =>
      show Fin.castSucc _ = Fin.castSucc (D.toPlanarArcCode.region
        (R.cutEnd a (Sum.inl (Sum.inr ⟨j, (3 : Fin 4) + 1⟩))))
      rw [show ((3 : Fin 4) + 1) = 0 from rfl]
      exact congrArg Fin.castSucc (D.toPlanarArcCode.isRegions.2.2.1.2 j.succ (0 : Fin 4) rfl).symm
  · let F : Fin (D.toPlanarArcCode.regions + 1) → Bool :=
      Fin.lastCases (f (Sum.inr ⟨0, (2 : Fin 3)⟩)) fun r => f (Sum.inl r)
    have hl : ∀ r, F (Fin.castSucc r) = f (Sum.inl r) := fun r => Fin.lastCases_castSucc r
    suffices key : ∀ x, f x = F (R.curlRegion D b x) from
      fun x y hxy => (key x).trans ((congrArg F hxy).trans (key y).symm)
    rintro (r | ⟨i, q⟩)
    · exact (hl r).symm
    · cases i using Fin.cases with
      | zero =>
        have hs : ∀ t : Bool, f (Sum.inl (R.holeSide D t)) =
            f (Sum.inr ⟨0, if t then (0 : Fin 3) else (1 : Fin 3)⟩) := fun t => by
          refine (hseam 0 (if t then (1 : Fin 2) else (0 : Fin 2))).trans ?_
          exact congrArg (fun s : Fin 3 => f (Sum.inr ⟨0, s⟩)) (h0 t)
        rcases (show q = (0 : Fin 3) ∨ q = (1 : Fin 3) ∨ q = (2 : Fin 3) from
          (by decide : ∀ q : Fin 3, q = 0 ∨ q = 1 ∨ q = 2) q) with rfl | rfl | rfl
        · exact (hs true).symm.trans (hl _).symm
        · exact (hs false).symm.trans (hl _).symm
        · exact (Fin.lastCases_last (motive := fun _ => Bool)).symm
      | succ j =>
        let q' : Fin 4 := q
        refine Eq.trans ?_ (hl _).symm
        refine Eq.trans ?_ (hseam j.succ (q' + 1 : Fin 4)).symm
        show f (Sum.inr ⟨j.succ, q⟩) = f (Sum.inr ⟨j.succ,
          (R.holePieces j).region (Sum.inl ((finRotate 4).symm (q' + 1)))⟩)
        rw [(R.holePieces_region j _).1, ← finRotate_apply, Equiv.symm_apply_apply]

/-- No closed curve of the composite with a curl runs through the seams. -/
instance isEmpty_seamLoop_curl : IsEmpty (D.SeamLoop (R.curlFill b)) := by
  refine ⟨fun c => ?_⟩
  obtain ⟨c, hc⟩ := c
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  rcases x with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · exact q.elim0
  · refine hc (Sum.inr ⟨i, Sum.inr ⟨R.curlOnly b i, R.curlSlot i p⟩⟩)
      (Quotient.sound ?_) rfl
    refine (curveSetoid _ _).symm ((curveSetoid_iff_eqvGen _ _ _ _).2
      (.trans _ (Sum.inr ⟨i, Sum.inl p⟩) _ (.rel _ _ (.inr rfl)) (.rel _ _ (.inl ?_))))
    exact congrArg (fun v => (Sum.inr ⟨i, v⟩ : SubstEnd (Fin (R.numCrossings + 1))
      (fun i => (R.cutStrings a i).length) 0 (fun i => Fin (R.curlFill (a := a) b i).numCrossings)
        fun _ _ => 4)) (R.curlFill_pair b i p).symm
  · refine hc (Sum.inr ⟨i, Sum.inr ⟨R.curlOnly b i, R.curlSlot i p⟩⟩)
      (Quotient.sound ?_) rfl
    refine (curveSetoid _ _).symm ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl ?_)))
    exact congrArg (fun v => (Sum.inr ⟨i, v⟩ : SubstEnd (Fin (R.numCrossings + 1))
      (fun i => (R.cutStrings a i).length) 0 (fun i => Fin (R.curlFill (a := a) b i).numCrossings)
        fun _ _ => 4)) (R.curlFill_pair b i p).symm
  · exact hc _ rfl rfl

/-- The order of the closed curves through the seams, of which there is none. -/
def curlOrder : Fin (Fintype.card (D.SeamLoop (R.curlFill b))) ≃ D.SeamLoop (R.curlFill b) :=
  (Fintype.equivFin _).symm

/-- The record with a curl in the extra disk. -/
def curlRecord : OrientedTangleDiagram [] :=
  D.composite (R.curlFill b) (R.curlRegion D b) (R.curlOrder D b) (R.isRegionGluing_curlRegion D b)

/-- The crossings with a curl: the first is that of the curl. -/
def curlCrossing : Fin (R.numCrossings + 1) ≃ Fin (R.curlRecord D b).numCrossings :=
  Equiv.trans
    { toFun := fun i => (⟨i, R.curlOnly b i⟩ : Σ i, Fin (R.curlFill (a := a) b i).numCrossings)
      invFun := Sigma.fst
      left_inv := fun _ => rfl
      right_inv := fun w => Sigma.ext rfl (heq_of_eq (R.eq_curlOnly b w.1 w.2).symm) }
    finSigmaFinEquiv

/-- A dart of the composite with a curl. -/
def curlDart (i : Fin (R.numCrossings + 1)) (p : Fin 4) :
    ArcEnd (Fin (R.curlRecord D b).numCrossings) (fun _ => 4) 0 :=
  Sum.inr ⟨R.curlCrossing D b i, p⟩

/-- The dart to which a marked point at the holes leads. -/
def curlTip : ArcEnd (Fin (R.numCrossings + 1)) (fun i => (R.cutStrings a i).length) 0 →
    ArcEnd (Fin (R.curlRecord D b).numCrossings) (fun _ => 4) 0 :=
  Sum.elim (fun q => Fin.elim0 q) fun y => R.curlDart D b y.1 (R.curlSlot y.1 y.2)

theorem curlRecord_pair_tip
    (z : ArcEnd (Fin (R.numCrossings + 1)) (fun i => (R.cutStrings a i).length) 0) :
    (R.curlRecord D b).arcs.pair (R.curlTip D b z) =
      R.curlTip D b (D.toPlanarArcCode.toArcDiagram.pair z) := by
  rcases z with q | ⟨i, p⟩
  · exact q.elim0
  rcases hz : D.toPlanarArcCode.toArcDiagram.pair (Sum.inr ⟨i, p⟩) with q | ⟨i', p'⟩
  · exact q.elim0
  show reindexEnd finSigmaFinEquiv ((D.toPlanarArcCode.toArcDiagram.subst
    fun i => (R.curlFill b i).arcs).pair (reindexEndSymm finSigmaFinEquiv
      (reindexEnd (ks := fun _ => 4) finSigmaFinEquiv (Sum.inr ⟨(⟨i, R.curlOnly b i⟩ :
        Σ i, Fin (R.curlFill (a := a) b i).numCrossings), R.curlSlot i p⟩)))) =
    reindexEnd (ks := fun _ => 4) finSigmaFinEquiv (Sum.inr ⟨(⟨i', R.curlOnly b i'⟩ :
      Σ i, Fin (R.curlFill (a := a) b i).numCrossings), R.curlSlot i' p'⟩)
  rw [reindexEndSymm_reindexEnd]
  refine congrArg _ ?_
  have ha := substArc_involutive D.toPlanarArcCode.toArcDiagram fun i => (R.curlFill b i).arcs
  have hb := substSeam_involutive (ι := Fin (R.numCrossings + 1))
    (ks := fun i => (R.cutStrings a i).length) (k := 0)
    (κ := fun i => Fin (R.curlFill (a := a) b i).numCrossings) (ls := fun _ _ => 4)
  refine substIncl_injective ((substIncl_subst_pair ..).trans
    (through_eq_of_iterate ha hb rfl 2 ?_ rfl))
  have hpair :
      (R.curlFill b i).arcs.pair (Sum.inr ⟨R.curlOnly b i, R.curlSlot i p⟩) = Sum.inl p :=
    by rw [← R.curlFill_pair b i p, (R.curlFill b i).arcs.pair_pair]
  have h1 : substArc D.toPlanarArcCode.toArcDiagram (fun i => (R.curlFill b i).arcs)
      (substIncl (ls := fun _ _ => 4) (Sum.inr ⟨⟨i, R.curlOnly b i⟩, R.curlSlot i p⟩)) =
      Sum.inr ⟨i, Sum.inl p⟩ :=
    congrArg (fun v => (Sum.inr ⟨i, v⟩ : SubstEnd (Fin (R.numCrossings + 1))
      (fun i => (R.cutStrings a i).length) 0
        (fun i => Fin (R.curlFill (a := a) b i).numCrossings) fun _ _ => 4)) hpair
  rw [h1]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [show throughStep (substArc D.toPlanarArcCode.toArcDiagram
      fun i => (R.curlFill b i).arcs) substSeam (Sum.inr ⟨i, Sum.inl p⟩) =
      Sum.inl (Sum.inr ⟨i', p'⟩) from (if_neg Sum.inl_ne_inr).trans (congrArg Sum.inl hz)]
  exact (if_neg Sum.inr_ne_inl).trans
    (congrArg (fun v => (Sum.inr ⟨i', v⟩ : SubstEnd (Fin (R.numCrossings + 1))
      (fun i => (R.cutStrings a i).length) 0
        (fun i => Fin (R.curlFill (a := a) b i).numCrossings) fun _ _ => 4))
      (R.curlFill_pair b i' p'))

theorem curlRecord_pair_loop :
    (R.curlRecord D b).arcs.pair (R.curlDart D b 0 1) = R.curlDart D b 0 2 := by
  show reindexEnd finSigmaFinEquiv ((D.toPlanarArcCode.toArcDiagram.subst
    fun i => (R.curlFill b i).arcs).pair (reindexEndSymm finSigmaFinEquiv
      (reindexEnd (ks := fun _ => 4) finSigmaFinEquiv (Sum.inr ⟨(⟨0, R.curlOnly b 0⟩ :
        Σ i, Fin (R.curlFill (a := a) b i).numCrossings), 1⟩)))) =
    reindexEnd (ks := fun _ => 4) finSigmaFinEquiv (Sum.inr ⟨(⟨0, R.curlOnly b 0⟩ :
      Σ i, Fin (R.curlFill (a := a) b i).numCrossings), 2⟩)
  rw [reindexEndSymm_reindexEnd]
  refine congrArg _ (substIncl_injective ((substIncl_subst_pair ..).trans
    (through_eq_of_iterate (substArc_involutive _ _) substSeam_involutive rfl 0 ?_ rfl)))
  show substArc _ _ _ = _
  have hk := (kink_tables b).2.1
  exact congrArg (fun v => (Sum.inr ⟨0, v⟩ : SubstEnd (Fin (R.numCrossings + 1))
    (fun i => (R.cutStrings a i).length) 0
      (fun i => Fin (R.curlFill (a := a) b i).numCrossings) fun _ _ => 4)) hk

/-- The closed curves with a curl. -/
def curlLoop : Fin D.toPlanarArcCode.toArcDiagram.loops ≃
    Fin (R.curlRecord D b).arcs.loops :=
  Equiv.trans
    { toFun := fun l => Sum.inl (Sum.inl l)
      invFun := Sum.elim (Sum.elim id fun y => Fin.cases
          (motive := fun i => Fin (R.curlFill (a := a) b i).arcs.loops →
            Fin D.toPlanarArcCode.toArcDiagram.loops)
          (fun l => Fin.elim0 l) (fun _ l => Fin.elim0 l) y.1 y.2)
        fun γ => isEmptyElim γ
      left_inv := fun _ => rfl
      right_inv := by
        rintro ((l | ⟨i, l⟩) | γ)
        · rfl
        · cases i using Fin.cases with
          | zero => exact Fin.elim0 l
          | succ j => exact Fin.elim0 l
        · exact isEmptyElim γ }
    (D.loopKind (R.curlFill b) (R.curlOrder D b)).symm

/-- **The record with a curl in the extra disk relabels** to any record with one crossing more,
the arcs of the diagram outside, a loop at the new crossing and corresponding regions. -/
theorem isRelabelling_curlRecord {U : OrientedTangleDiagram []}
    (e : Fin (R.numCrossings + 1) ≃ Fin U.numCrossings) (r : Fin (R.numCrossings + 1) → Fin 4)
    (π : Fin D.toPlanarArcCode.toArcDiagram.loops ≃ Fin U.arcs.loops)
    (u : Fin (R.numCrossings + 1) → Fin 4 → ArcEnd (Fin U.numCrossings) (fun _ => 4) 0)
    (hu : ∀ i p, u i p = Sum.inr ⟨e i, p + r i⟩)
    (hpair : ∀ i p i' p',
      D.toPlanarArcCode.toArcDiagram.pair (Sum.inr ⟨i, p⟩) = Sum.inr ⟨i', p'⟩ →
      U.arcs.pair (u i (R.curlSlot i p)) = u i' (R.curlSlot i' p'))
    (hcurl : U.arcs.pair (u 0 1) = u 0 2)
    (hover₀ : U.oddOver (e 0) = (b != decide (r 0 = 1 ∨ r 0 = 3)))
    (hover : ∀ j, U.oddOver (e j.succ) =
      (R.oddOver j != decide (r j.succ = 1 ∨ r j.succ = 3)))
    (hstart₀ : ∀ p, U.start (u 0 p) = ![!a, !a, a, a] p)
    (hstart : ∀ j p, U.start (u j.succ p) = R.start (Sum.inr ⟨j, p⟩))
    (g : Fin D.toPlanarArcCode.regions → Fin U.regions)
    (hregion : ∀ j p, U.region (u j.succ p) =
      g (D.toPlanarArcCode.region (R.cutEnd a (Sum.inl (Sum.inr ⟨j, p⟩)))))
    (h₀ : U.region (u 0 0) = g (R.holeSide D false))
    (h₁ : U.region (u 0 1) = g (R.holeSide D true))
    (h₃ : U.region (u 0 3) = g (R.holeSide D true))
    (hbase : U.base none = g (D.toPlanarArcCode.base none))
    (hsides : ∀ l, U.sides (π l) = (D.toPlanarArcCode.sides l).map g)
    (hleft : ∀ l, U.left (π l) = g (D.left l)) :
    (R.curlRecord D b).IsRelabelling U ((R.curlCrossing D b).symm.trans e)
      (fun c => r ((R.curlCrossing D b).symm c)) ((R.curlLoop D b).symm.trans π) := by
  have hsurj : ∀ y : ArcEnd (Fin (R.curlRecord D b).numCrossings) (fun _ => 4) 0,
      ∃ i p, y = R.curlDart D b i p := by
    rintro (q | ⟨c, p⟩)
    · exact q.elim0
    · obtain ⟨i, rfl⟩ := (R.curlCrossing D b).surjective c
      exact ⟨i, p, rfl⟩
  have hrl : ∀ i p, TangleDiagram.relabel ((R.curlCrossing D b).symm.trans e)
      (fun c => r ((R.curlCrossing D b).symm c)) (R.curlDart D b i p) = u i p := fun i p => by
    rw [hu]
    simp [TangleDiagram.relabel, curlDart]
  have hdata := fun i p => D.composite_dart (R.curlFill b) (R.curlRegion D b) (R.curlOrder D b)
    (R.isRegionGluing_curlRegion D b) i (R.curlOnly b i) p
  refine isRelabelling_of_map (fun y => ?_) (fun c => ?_) (fun y => ?_)
    (Fin.lastCases (U.region (u 0 2)) g) (fun y => ?_) ?_ (fun l => ?_) fun l => ?_
  · obtain ⟨i, p, rfl⟩ := hsurj y
    have key : ∀ i q, U.arcs.pair (u i (R.curlSlot i q)) =
        TangleDiagram.relabel _ _ ((R.curlRecord D b).arcs.pair
          (R.curlTip D b (Sum.inr ⟨i, q⟩))) := fun i q => by
      rw [curlRecord_pair_tip]
      rcases hz : D.toPlanarArcCode.toArcDiagram.pair (Sum.inr ⟨i, q⟩) with w | ⟨i', q'⟩
      · exact w.elim0
      rw [hpair i q i' q' hz]
      exact (hrl i' (R.curlSlot i' q')).symm
    rw [hrl]
    cases i using Fin.cases with
    | succ j => exact key j.succ p
    | zero =>
      rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 from
        (by decide : ∀ p : Fin 4, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) p)
        with rfl | rfl | rfl | rfl
      · exact key 0 (0 : Fin 2)
      · rw [curlRecord_pair_loop, hrl, hcurl]
      · rw [← curlRecord_pair_loop, (R.curlRecord D b).arcs.pair_pair, hrl, ← hcurl,
          U.arcs.pair_pair]
      · exact key 0 (1 : Fin 2)
  · obtain ⟨i, rfl⟩ := (R.curlCrossing D b).surjective c
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [show (R.curlRecord D b).oddOver (R.curlCrossing D b i) = _ from (hdata i 0).2.2]
    cases i using Fin.cases with
    | zero => exact hover₀
    | succ j => exact hover j
  · obtain ⟨i, p, rfl⟩ := hsurj y
    rw [hrl]
    refine Eq.trans ?_ (hdata i p).2.1.symm
    cases i using Fin.cases with
    | zero =>
      rw [hstart₀]
      show _ = tableStart 2 1 ![a, !a, !a, !a, a, a] (Sum.inr ⟨(0 : Fin 1), p⟩)
      have key : ∀ (a : Bool) (p : Fin 4), ![!a, !a, a, a] p =
          tableStart 2 1 ![a, !a, !a, !a, a, a] (Sum.inr ⟨(0 : Fin 1), p⟩) := by decide
      exact key a p
    | succ j => exact hstart j p
  · obtain ⟨i, p, rfl⟩ := hsurj y
    rw [hrl]
    refine Eq.trans ?_ (congrArg _ (hdata i p).1).symm
    cases i using Fin.cases with
    | succ j =>
      let q : Fin 4 := (R.holePieces j).region (Sum.inr ⟨(0 : Fin 1), p⟩)
      show _ = (Fin.lastCases _ g : Fin _ → Fin U.regions) (Fin.castSucc
        (D.toPlanarArcCode.region (R.cutEnd a (Sum.inl (Sum.inr ⟨j, q + 1⟩)))))
      refine (hregion j p).trans
        (Eq.trans ?_ (Fin.lastCases_castSucc (motive := fun _ => Fin U.regions) _).symm)
      dsimp only [q]
      rw [(R.holePieces_region j p).2, sub_add_cancel]
    | zero =>
      show _ = (Fin.lastCases _ g : Fin _ → Fin U.regions) ((![_, _, _] : Fin 3 → _)
        ((TangleDiagram.kink b).region (Sum.inr ⟨(0 : Fin 1), p⟩)))
      rw [(kink_tables b).2.2.2 p]
      rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 from
        (by decide : ∀ p : Fin 4, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) p)
        with rfl | rfl | rfl | rfl
      · exact h₀.trans (Fin.lastCases_castSucc (motive := fun _ => Fin U.regions) _).symm
      · exact h₁.trans (Fin.lastCases_castSucc (motive := fun _ => Fin U.regions) _).symm
      · exact (Fin.lastCases_last (motive := fun _ => Fin U.regions)).symm
      · exact h₃.trans (Fin.lastCases_castSucc (motive := fun _ => Fin U.regions) _).symm
  · exact hbase.trans (Fin.lastCases_castSucc (motive := fun _ => Fin U.regions) _).symm
  · obtain ⟨z, rfl⟩ := (R.curlLoop D b).surjective l
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    refine (hsides z).trans ?_
    show _ = Sym2.map _ (OrientedPlanarArcCode.compositeSides _ _ _)
    unfold OrientedPlanarArcCode.compositeSides
    rw [show D.loopKind (R.curlFill b) (R.curlOrder D b) (R.curlLoop D b z) =
      Sum.inl (Sum.inl z) from Equiv.apply_symm_apply _ _]
    show _ = Sym2.map _ ((D.toPlanarArcCode.sides z).map fun r => Fin.castSucc r)
    rw [Sym2.map_map]
    exact congrArg (fun f => Sym2.map f _)
      (funext fun r => (Fin.lastCases_castSucc (motive := fun _ => Fin U.regions) r).symm)
  · obtain ⟨z, rfl⟩ := (R.curlLoop D b).surjective l
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    refine (hleft z).trans ?_
    show _ = (Fin.lastCases _ g : Fin _ → Fin U.regions)
      (OrientedPlanarArcCode.compositeLeft _ _ _)
    unfold OrientedPlanarArcCode.compositeLeft
    rw [show D.loopKind (R.curlFill b) (R.curlOrder D b) (R.curlLoop D b z) =
      Sum.inl (Sum.inl z) from Equiv.apply_symm_apply _ _]
    exact (Fin.lastCases_castSucc (motive := fun _ => Fin U.regions) _).symm

end Curl

section Line

/-- A strand in the extra disk, the crossings in the others. -/
abbrev lineFill : ∀ i, OrientedTangleDiagram (R.cutStrings a i) :=
  withActive (OrientedTangleDiagram.strand a) R.holePieces

/-- A marked point of a piece, among the points of the composite before the seams are closed. -/
abbrev LinePoint (a : Bool) : Type :=
  SubstEnd (Fin (R.numCrossings + 1)) (fun i => (R.cutStrings a i).length) 0
    (fun i => Fin (R.lineFill (a := a) i).numCrossings) fun _ _ => 4

/-- A dart of the piece at a crossing, among these points. -/
abbrev linePieceDart (j : Fin R.numCrossings) (p : Fin 4) : R.LinePoint a :=
  Sum.inr ⟨j.succ, R.pieceEnd j (Sum.inr ⟨(0 : Fin 1), p⟩)⟩

theorem lineFill_arc_succ (j : Fin R.numCrossings) (p : Fin 4) :
    substArc D.toPlanarArcCode.toArcDiagram (fun i => (R.lineFill i).arcs)
        (Sum.inr ⟨j.succ, Sum.inl p⟩) = R.linePieceDart j p ∧
      substArc D.toPlanarArcCode.toArcDiagram (fun i => (R.lineFill i).arcs)
        (R.linePieceDart j p) = Sum.inr ⟨j.succ, Sum.inl p⟩ :=
  ⟨congrArg (fun y => (Sum.inr ⟨j.succ, R.pieceEnd j y⟩ : R.LinePoint a))
      (R.holePieces_pair j p).1,
    congrArg (fun y => (Sum.inr ⟨j.succ, R.pieceEnd j y⟩ : R.LinePoint a))
      (R.holePieces_pair j p).2⟩

/-- An end of the strand in the extra disk, among these points. -/
abbrev lineEnd (t : Bool) : R.LinePoint a :=
  Sum.inr ⟨0, Sum.inl (if t then (1 : Fin 2) else (0 : Fin 2))⟩

theorem substArc_lineEnd (t : Bool) :
    substArc D.toPlanarArcCode.toArcDiagram (fun i => (R.lineFill i).arcs) (R.lineEnd t) =
      R.lineEnd !t := by
  refine congrArg (fun y : ArcEnd (Fin 0) (fun _ => 4) 2 =>
    (Sum.inr ⟨0, y⟩ : R.LinePoint a)) ?_
  show (TangleDiagram.tableArcs 2 0 ![1, 0] (by decide) (by decide)).pair
    (Sum.inl (if t then (1 : Fin 2) else (0 : Fin 2))) =
    (Sum.inl (if !t then (1 : Fin 2) else (0 : Fin 2)) : ArcEnd (Fin 0) (fun _ => 4) 2)
  revert t
  decide

/-- The regions with a strand: those outside. -/
def lineRegion : D.PieceRegion R.lineFill → Fin D.toPlanarArcCode.regions :=
  Sum.elim id fun y =>
    Fin.cases (motive := fun i => Fin (R.lineFill (a := a) i).regions →
        Fin D.toPlanarArcCode.regions)
      (fun q : Fin 2 => ![R.holeSide D true, R.holeSide D false] q)
      (fun j (q : Fin 4) =>
        D.toPlanarArcCode.region (R.cutEnd a (Sum.inl (Sum.inr ⟨j, q + 1⟩)))) y.1 y.2

theorem isRegionGluing_lineRegion : D.IsRegionGluing R.lineFill (R.lineRegion D) := by
  have h0 : ∀ t : Bool,
      TangleDiagram.strand.region (rotPerm (Fin 0) (fun _ => 4) 2
        (Sum.inl (if t then (1 : Fin 2) else (0 : Fin 2)))) =
      (if t then (0 : Fin 2) else (1 : Fin 2)) := fun t => by
    show (![0, 1] : Fin (2 + 0 * 4) → Fin 2) (TangleDiagram.pointEquiv 2 0
      (rotPerm (Fin 0) (fun _ => 4) 2 (Sum.inl (if t then (1 : Fin 2) else (0 : Fin 2))))) = _
    revert t
    decide
  refine ⟨fun r => ⟨Sum.inl r, rfl⟩, fun i p => ?_, fun i => ?_, fun f hseam hbase => ?_⟩
  · obtain ⟨(w | ⟨j, q⟩) | t, hz⟩ := (R.cutEnd a).surjective (Sum.inr ⟨i, p⟩)
    · exact w.elim0
    · cases hz
      let s : Fin 4 := (R.holePieces j).region (Sum.inl ((finRotate 4).symm q))
      show D.toPlanarArcCode.region _ = D.toPlanarArcCode.region
        (R.cutEnd a (Sum.inl (Sum.inr ⟨j, s + 1⟩)))
      have hs : s + 1 = (q : Fin 4) := by
        dsimp only [s]
        rw [(R.holePieces_region j _).1, ← finRotate_apply]
        exact (finRotate 4).apply_symm_apply _
      exact congrArg (fun s : Fin 4 => D.toPlanarArcCode.region
        (R.cutEnd a (Sum.inl (Sum.inr ⟨j, s⟩)))) hs.symm
    · cases hz
      show D.toPlanarArcCode.region _ = (![_, _] : Fin 2 → _)
        (TangleDiagram.strand.region (rotPerm (Fin 0) (fun _ => 4) 2
          (Sum.inl (if t then (1 : Fin 2) else (0 : Fin 2)))))
      rw [h0 t]
      cases t <;> rfl
  · cases i using Fin.cases with
    | zero => exact R.base_hole D
    | succ j =>
      show _ = D.toPlanarArcCode.region (R.cutEnd a (Sum.inl (Sum.inr ⟨j, (3 : Fin 4) + 1⟩)))
      rw [show ((3 : Fin 4) + 1) = 0 from rfl]
      exact (D.toPlanarArcCode.isRegions.2.2.1.2 j.succ (0 : Fin 4) rfl).symm
  · suffices key : ∀ x, f x = f (Sum.inl (R.lineRegion D x)) from
      fun x y hxy => (key x).trans ((congrArg (fun r => f (Sum.inl r)) hxy).trans (key y).symm)
    rintro (r | ⟨i, q⟩)
    · rfl
    · cases i using Fin.cases with
      | zero =>
        have hs : ∀ t : Bool, f (Sum.inl (R.holeSide D t)) =
            f (Sum.inr ⟨0, if t then (0 : Fin 2) else (1 : Fin 2)⟩) := fun t => by
          refine (hseam 0 (if t then (1 : Fin 2) else (0 : Fin 2))).trans ?_
          exact congrArg (fun s : Fin 2 => f (Sum.inr ⟨0, s⟩)) (h0 t)
        rcases (show q = (0 : Fin 2) ∨ q = (1 : Fin 2) from
          (by decide : ∀ q : Fin 2, q = 0 ∨ q = 1) q) with rfl | rfl
        · exact (hs true).symm
        · exact (hs false).symm
      | succ j =>
        let q' : Fin 4 := q
        refine Eq.trans ?_ (hseam j.succ (q' + 1 : Fin 4)).symm
        show f (Sum.inr ⟨j.succ, q⟩) = f (Sum.inr ⟨j.succ,
          (R.holePieces j).region (Sum.inl ((finRotate 4).symm (q' + 1)))⟩)
        rw [(R.holePieces_region j _).1, ← finRotate_apply, Equiv.symm_apply_apply]

/-- The order of the closed curves through the seams. -/
def lineOrder : Fin (Fintype.card (D.SeamLoop R.lineFill)) ≃ D.SeamLoop R.lineFill :=
  (Fintype.equivFin _).symm

/-- The record with a strand in the extra disk. -/
def lineRecord : OrientedTangleDiagram [] :=
  D.composite R.lineFill (R.lineRegion D) (R.lineOrder D) (R.isRegionGluing_lineRegion D)

/-- The crossings with a strand. -/
def lineCrossing : Fin R.numCrossings ≃ Fin (R.lineRecord D).numCrossings :=
  Equiv.trans
    { toFun := fun j => (⟨j.succ, (0 : Fin 1)⟩ : Σ i, Fin (R.lineFill (a := a) i).numCrossings)
      invFun := fun y => Fin.cases
        (motive := fun i => Fin (R.lineFill (a := a) i).numCrossings → Fin R.numCrossings)
        (fun c => Fin.elim0 c) (fun j _ => j) y.1 y.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨i, c⟩
        cases i using Fin.cases with
        | zero => exact Fin.elim0 c
        | succ j =>
          obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          rfl } finSigmaFinEquiv

/-- A dart of the composite with a strand. -/
def lineDart (j : Fin R.numCrossings) (p : Fin 4) :
    ArcEnd (Fin (R.lineRecord D).numCrossings) (fun _ => 4) 0 :=
  Sum.inr ⟨R.lineCrossing D j, p⟩

/-- A marked point at a hole of a crossing. -/
abbrev crossingHole (a : Bool) (j : Fin R.numCrossings) (p : Fin 4) :
    ArcEnd (Fin (R.numCrossings + 1)) (fun i => (R.cutStrings a i).length) 0 :=
  R.cutEnd a (Sum.inl (Sum.inr ⟨j, p⟩))

theorem lineRecord_pair {j j' : Fin R.numCrossings} {p p' : Fin 4}
    (h : D.toPlanarArcCode.toArcDiagram.pair (R.crossingHole a j p) = R.crossingHole a j' p' ∨
      ∃ t, D.toPlanarArcCode.toArcDiagram.pair (R.crossingHole a j p) =
          R.cutEnd a (Sum.inr t) ∧
        D.toPlanarArcCode.toArcDiagram.pair (R.cutEnd a (Sum.inr !t)) = R.crossingHole a j' p') :
    (R.lineRecord D).arcs.pair (R.lineDart D j p) = R.lineDart D j' p' := by
  show reindexEnd finSigmaFinEquiv ((D.toPlanarArcCode.toArcDiagram.subst
    fun i => (R.lineFill i).arcs).pair (reindexEndSymm finSigmaFinEquiv
      (reindexEnd (ks := fun _ => 4) finSigmaFinEquiv (Sum.inr ⟨(⟨j.succ, (0 : Fin 1)⟩ :
        Σ i, Fin (R.lineFill (a := a) i).numCrossings), p⟩)))) =
    reindexEnd (ks := fun _ => 4) finSigmaFinEquiv (Sum.inr ⟨(⟨j'.succ, (0 : Fin 1)⟩ :
      Σ i, Fin (R.lineFill (a := a) i).numCrossings), p'⟩)
  rw [reindexEndSymm_reindexEnd]
  refine congrArg _ (substIncl_injective ((substIncl_subst_pair ..).trans ?_))
  have ha := substArc_involutive D.toPlanarArcCode.toArcDiagram fun i => (R.lineFill i).arcs
  have hb := substSeam_involutive (ι := Fin (R.numCrossings + 1))
    (ks := fun i => (R.cutStrings a i).length) (k := 0)
    (κ := fun i => Fin (R.lineFill (a := a) i).numCrossings) (ls := fun _ _ => 4)
  show through (substArc D.toPlanarArcCode.toArcDiagram fun i => (R.lineFill i).arcs) substSeam
    (R.linePieceDart j p) = R.linePieceDart j' p'
  have hD : ∀ (i : Fin (R.numCrossings + 1)) (q : Fin (R.cutStrings a i).length),
      throughStep (substArc D.toPlanarArcCode.toArcDiagram fun i => (R.lineFill i).arcs) substSeam
        (Sum.inr ⟨i, Sum.inl q⟩ : R.LinePoint a) =
      Sum.inl (D.toPlanarArcCode.toArcDiagram.pair (Sum.inr ⟨i, q⟩)) := fun i q =>
    if_neg Sum.inl_ne_inr
  have hP : ∀ (i : Fin (R.numCrossings + 1)) (q : Fin (R.cutStrings a i).length),
      throughStep (substArc D.toPlanarArcCode.toArcDiagram fun i => (R.lineFill i).arcs) substSeam
        (Sum.inl (Sum.inr ⟨i, q⟩) : R.LinePoint a) =
      substArc D.toPlanarArcCode.toArcDiagram (fun i => (R.lineFill i).arcs)
        (Sum.inr ⟨i, Sum.inl q⟩) := fun i q => if_neg Sum.inr_ne_inl
  rcases h with h | ⟨t, h, h'⟩
  · refine through_eq_of_iterate ha hb rfl 2 ?_ rfl
    rw [(R.lineFill_arc_succ D j p).2]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hD j.succ p, show D.toPlanarArcCode.toArcDiagram.pair (Sum.inr ⟨j.succ, p⟩) = _ from h]
    exact (hP j'.succ p').trans (R.lineFill_arc_succ D j' p').1
  · refine through_eq_of_iterate ha hb rfl 4 ?_ rfl
    rw [(R.lineFill_arc_succ D j p).2]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hD j.succ p, show D.toPlanarArcCode.toArcDiagram.pair (Sum.inr ⟨j.succ, p⟩) = _ from h]
    refine Eq.trans (congrArg _ (congrArg _ ((hP 0 _).trans (R.substArc_lineEnd D t)))) ?_
    rw [hD 0 _, show D.toPlanarArcCode.toArcDiagram.pair
      (Sum.inr ⟨0, if !t then (1 : Fin 2) else (0 : Fin 2)⟩) = _ from h']
    exact (hP j'.succ p').trans (R.lineFill_arc_succ D j' p').1

/-- The closed curves with a strand: those outside and those through the disk. -/
def lineLoop : Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ D.SeamLoop R.lineFill ≃
    Fin (R.lineRecord D).arcs.loops :=
  Equiv.trans
    { toFun := Sum.map Sum.inl id
      invFun := Sum.map (Sum.elim id fun y => Fin.cases
          (motive := fun i => Fin (R.lineFill (a := a) i).arcs.loops →
            Fin D.toPlanarArcCode.toArcDiagram.loops)
          (fun l => Fin.elim0 l) (fun _ l => Fin.elim0 l) y.1 y.2) id
      left_inv := by rintro (l | γ) <;> rfl
      right_inv := by
        rintro ((l | ⟨i, l⟩) | γ)
        · rfl
        · cases i using Fin.cases with
          | zero => exact Fin.elim0 l
          | succ j => exact Fin.elim0 l
        · rfl }
    (D.loopKind R.lineFill (R.lineOrder D)).symm

theorem lineLoop_inl_val (l : Fin D.toPlanarArcCode.toArcDiagram.loops) :
    (R.lineLoop D (Sum.inl l) : ℕ) = l := rfl

theorem le_lineLoop_inr (γ : D.SeamLoop R.lineFill) :
    D.toPlanarArcCode.toArcDiagram.loops ≤ (R.lineLoop D (Sum.inr γ) : ℕ) :=
  le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- **The record with a strand in the extra disk relabels** to the record that was cut, when the
arcs outside do, and corresponding regions and curves are given. -/
theorem isRelabelling_lineRecord
    (hpair : ∀ j (p : Fin 4) j' (p' : Fin 4),
      R.arcs.pair (Sum.inr ⟨j, p⟩) = Sum.inr ⟨j', p'⟩ →
      (R.lineRecord D).arcs.pair (R.lineDart D j p) = R.lineDart D j' p')
    (π : Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ D.SeamLoop R.lineFill ≃ Fin R.arcs.loops)
    (g : Fin D.toPlanarArcCode.regions → Fin R.regions)
    (hregion : ∀ j (p : Fin 4), R.region (Sum.inr ⟨j, p⟩) =
      g (D.toPlanarArcCode.region (R.crossingHole a j p)))
    (hbase : R.base none = g (D.toPlanarArcCode.base none))
    (hsides : ∀ l, R.sides (π (Sum.inl l)) = (D.toPlanarArcCode.sides l).map g)
    (hleft : ∀ l, R.left (π (Sum.inl l)) = g (D.left l))
    (hseam : ∀ γ, R.sides (π (Sum.inr γ)) =
        Sym2.map g s((OrientedPlanarArcCode.seamCrossing (R.isRegionGluing_lineRegion D) γ).1,
          (OrientedPlanarArcCode.seamCrossing (R.isRegionGluing_lineRegion D) γ).2) ∧
      R.left (π (Sum.inr γ)) =
        g (OrientedPlanarArcCode.seamCrossing (R.isRegionGluing_lineRegion D) γ).2) :
    (R.lineRecord D).IsRelabelling R (R.lineCrossing D).symm (fun _ => 0)
      ((R.lineLoop D).symm.trans π) := by
  have hsurj : ∀ y : ArcEnd (Fin (R.lineRecord D).numCrossings) (fun _ => 4) 0,
      ∃ j p, y = R.lineDart D j p := by
    rintro (q | ⟨c, p⟩)
    · exact q.elim0
    · obtain ⟨i, rfl⟩ := (R.lineCrossing D).surjective c
      exact ⟨i, p, rfl⟩
  have hrl : ∀ j p, TangleDiagram.relabel (R.lineCrossing D).symm (fun _ => 0)
      (R.lineDart D j p) = Sum.inr ⟨j, p⟩ := fun j p => by
    simp [TangleDiagram.relabel, lineDart]
  have hdata := fun (j : Fin R.numCrossings) p => D.composite_dart R.lineFill (R.lineRegion D)
    (R.lineOrder D) (R.isRegionGluing_lineRegion D) j.succ (0 : Fin 1) p
  refine isRelabelling_of_map (fun y => ?_) (fun c => ?_) (fun y => ?_) g (fun y => ?_) ?_
    (fun l => ?_) fun l => ?_
  · obtain ⟨j, p, rfl⟩ := hsurj y
    rcases hx : R.arcs.pair (Sum.inr ⟨j, p⟩) with q | ⟨j', p'⟩
    · exact q.elim0
    rw [hpair j p j' p' hx, hrl, hrl, hx]
  · obtain ⟨j, rfl⟩ := (R.lineCrossing D).surjective c
    rw [Equiv.symm_apply_apply,
      show (R.lineRecord D).oddOver (R.lineCrossing D j) = _ from (hdata j 0).2.2]
    exact (Bool.bne_false (R.oddOver j)).symm
  · obtain ⟨j, p, rfl⟩ := hsurj y
    rw [hrl]
    exact (hdata j p).2.1.symm
  · obtain ⟨j, p, rfl⟩ := hsurj y
    rw [hrl]
    refine (hregion j p).trans (congrArg g (Eq.trans ?_ (hdata j p).1.symm))
    let q : Fin 4 := (R.holePieces j).region (Sum.inr ⟨(0 : Fin 1), p⟩)
    show _ = D.toPlanarArcCode.region (R.cutEnd a (Sum.inl (Sum.inr ⟨j, q + 1⟩)))
    dsimp only [q]
    rw [(R.holePieces_region j p).2, sub_add_cancel]
  · exact hbase
  · obtain ⟨z, rfl⟩ := (R.lineLoop D).surjective l
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    show _ = Sym2.map g (OrientedPlanarArcCode.compositeSides _ _ _)
    unfold OrientedPlanarArcCode.compositeSides
    rw [show D.loopKind R.lineFill (R.lineOrder D) (R.lineLoop D z) = Sum.map Sum.inl id z from
      Equiv.apply_symm_apply _ _]
    rcases z with l | γ
    · refine (hsides l).trans ?_
      show _ = Sym2.map g ((D.toPlanarArcCode.sides l).map fun r => r)
      rw [Sym2.map_id']
      rfl
    · exact (hseam γ).1
  · obtain ⟨z, rfl⟩ := (R.lineLoop D).surjective l
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    show _ = g (OrientedPlanarArcCode.compositeLeft _ _ _)
    unfold OrientedPlanarArcCode.compositeLeft
    rw [show D.loopKind R.lineFill (R.lineOrder D) (R.lineLoop D z) = Sum.map Sum.inl id z from
      Equiv.apply_symm_apply _ _]
    rcases z with l | γ
    · exact hleft l
    · exact (hseam γ).2

end Line

section Arc

variable (x₀ : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0)

theorem arcCutCode_pair (z : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0 ⊕ Bool) :
    (R.arcCutCode x₀).toPlanarArcCode.toArcDiagram.pair (R.cutEnd (R.start x₀) z) =
      R.cutEnd (R.start x₀) (R.arcCutPerm x₀ z) :=
  congrArg (fun w => R.cutEnd (R.start x₀) (R.arcCutPerm x₀ w))
    ((R.cutEnd (R.start x₀)).symm_apply_apply z)

theorem arcCutCode_region (z : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0 ⊕ Bool) :
    (R.arcCutCode x₀).toPlanarArcCode.region (R.cutEnd (R.start x₀) z) =
      R.arcCutRegion x₀ z :=
  congrArg (R.arcCutRegion x₀) ((R.cutEnd (R.start x₀)).symm_apply_apply z)

/-- No closed curve runs through the disk on an arc. -/
instance isEmpty_seamLoop_arcLine :
    IsEmpty ((R.arcCutCode x₀).SeamLoop (R.lineFill (a := R.start x₀))) := by
  refine ⟨fun γ => ?_⟩
  obtain ⟨c, hc⟩ := γ
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  have ha := substArc_involutive (R.arcCutCode x₀).toPlanarArcCode.toArcDiagram
    fun i => (R.lineFill (a := R.start x₀) i).arcs
  have hb := substSeam_involutive (ι := Fin (R.numCrossings + 1))
    (ks := fun i => (R.cutStrings (R.start x₀) i).length) (k := 0)
    (κ := fun i => Fin (R.lineFill (a := R.start x₀) i).numCrossings) (ls := fun _ _ => 4)
  -- a dart on the curve through a point
  have hsucc : ∀ (j : Fin R.numCrossings) (p : Fin 4) {w : R.LinePoint (R.start x₀)},
      Relation.EqvGen (fun u v => v = substArc _ _ u ∨ v = substSeam u) w
        (Sum.inr ⟨j.succ, Sum.inl p⟩) →
      ∃ j p, Relation.EqvGen (fun u v =>
        v = substArc (R.arcCutCode x₀).toPlanarArcCode.toArcDiagram
          (fun i => (R.lineFill (a := R.start x₀) i).arcs) u ∨ v = substSeam u) w
        (R.linePieceDart j p) := fun j p w hw =>
    ⟨j, p, .trans _ _ _ hw
      (.rel _ _ (.inl (R.lineFill_arc_succ (R.arcCutCode x₀) j p).1.symm))⟩
  obtain ⟨j, p, hjp⟩ : ∃ j p, Relation.EqvGen (fun u v =>
      v = substArc (R.arcCutCode x₀).toPlanarArcCode.toArcDiagram
        (fun i => (R.lineFill (a := R.start x₀) i).arcs) u ∨ v = substSeam u) x
      (R.linePieceDart j p) := by
    rcases x with z | ⟨i, (q | y)⟩
    · obtain ⟨(w | ⟨j, p⟩) | t, rfl⟩ := (R.cutEnd (R.start x₀)).surjective z
      · exact w.elim0
      · refine hsucc j p ?_
        exact .rel _ _ (.inr rfl)
      · have h1 : (R.arcCutPerm x₀ (Sum.inr t)) =
            Sum.inl (if t then R.arcs.pair x₀ else x₀) := by
          cases t
          · exact (R.arcCutPerm_apply x₀).2.1
          · exact (R.arcCutPerm_apply x₀).2.2.2.1
        rcases hz : (if t then R.arcs.pair x₀ else x₀) with w | ⟨j, p⟩
        · exact w.elim0
        refine hsucc j p (.trans _ (Sum.inl (R.crossingHole (R.start x₀) j p)) _
          (.rel _ _ (.inl ?_)) (.rel _ _ (.inr rfl)))
        exact congrArg Sum.inl
          (((R.arcCutCode_pair x₀ _).trans (congrArg _ (h1.trans (congrArg Sum.inl hz)))).symm)
    · obtain ⟨(w | ⟨j, p⟩) | t, hz⟩ :=
        (R.cutEnd (R.start x₀)).surjective (Sum.inr ⟨i, q⟩)
      · exact w.elim0
      · cases hz
        exact hsucc j p (.refl _)
      · cases hz
        have h1 : (R.arcCutPerm x₀ (Sum.inr t)) =
            Sum.inl (if t then R.arcs.pair x₀ else x₀) := by
          cases t
          · exact (R.arcCutPerm_apply x₀).2.1
          · exact (R.arcCutPerm_apply x₀).2.2.2.1
        rcases hz : (if t then R.arcs.pair x₀ else x₀) with w | ⟨j, p⟩
        · exact w.elim0
        refine hsucc j p (.trans _ (Sum.inl (R.crossingHole (R.start x₀) j p)) _
          (.trans _ (Sum.inl (R.cutEnd (R.start x₀) (Sum.inr t))) _ (.rel _ _ (.inr rfl))
            (.rel _ _ (.inl ?_))) (.rel _ _ (.inr rfl)))
        exact congrArg Sum.inl
          (((R.arcCutCode_pair x₀ _).trans (congrArg _ (h1.trans (congrArg Sum.inl hz)))).symm)
    · cases i using Fin.cases with
      | zero => exact Fin.elim0 y.1
      | succ j =>
        obtain ⟨c, p⟩ := y
        obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact ⟨j, p, .refl _⟩
  refine hc (R.linePieceDart j p) (Quotient.sound ?_) rfl
  exact (curveSetoid ha hb).symm ((curveSetoid_iff_eqvGen ha hb _ _).2 hjp)

/-- The closed curves of the diagram cut at an arc. -/
def arcLineLoop : Fin (R.arcCutCode x₀).toPlanarArcCode.toArcDiagram.loops ⊕
      (R.arcCutCode x₀).SeamLoop (R.lineFill (a := R.start x₀)) ≃ Fin R.arcs.loops :=
  Equiv.sumEmpty _ _

/-- **A strand on the cut arc gives back the record.** -/
theorem isRelabelling_arcLine :
    (R.lineRecord (R.arcCutCode x₀)).IsRelabelling R (R.lineCrossing (R.arcCutCode x₀)).symm
      (fun _ => 0) ((R.lineLoop (R.arcCutCode x₀)).symm.trans (R.arcLineLoop x₀)) := by
  refine R.isRelabelling_lineRecord (R.arcCutCode x₀) (fun j p j' p' h => ?_) _ id
    (fun j p => (R.arcCutCode_region x₀ (Sum.inl (Sum.inr ⟨j, p⟩))).symm) rfl
    (fun l => (congrFun Sym2.map_id _).symm) (fun l => rfl) fun γ => isEmptyElim γ
  obtain ⟨h1, h2, h3, h4, h5⟩ := R.arcCutPerm_apply x₀
  refine R.lineRecord_pair _ ?_
  unfold crossingHole
  rw [arcCutCode_pair]
  by_cases hz : Sum.inr ⟨j, p⟩ = x₀
  · refine .inr ⟨false, ?_, ?_⟩
    · rw [hz, h1]
    · rw [arcCutCode_pair, Bool.not_false, h4, ← hz, h]
  by_cases hz' : Sum.inr ⟨j, p⟩ = R.arcs.pair x₀
  · refine .inr ⟨true, ?_, ?_⟩
    · rw [hz', h3]
    · rw [arcCutCode_pair, Bool.not_true, h2, ← h, hz', R.arcs.pair_pair]
  exact .inl (by rw [h5 _ hz hz', h])

end Arc

section Loop

variable (a : Bool) (l₀ : Fin R.arcs.loops) {u v : Fin R.regions} (huv : R.sides l₀ = s(u, v))

theorem loopCutCode_pair (z : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0 ⊕ Bool) :
    (R.loopCutCode a l₀ u v huv).toPlanarArcCode.toArcDiagram.pair (R.cutEnd a z) =
      R.cutEnd a (cutRot R.arcs.pairPerm z) :=
  congrArg (fun w => R.cutEnd a (cutRot R.arcs.pairPerm w)) ((R.cutEnd a).symm_apply_apply z)

/-- Whether a marked point lies at the extra disk. -/
def AtHole : R.LinePoint a → Prop :=
  Sum.elim (Sum.elim (fun _ => False) fun y => y.1 = 0) fun y => y.1 = 0

theorem atHole_of_eqvGen {x y : R.LinePoint a}
    (h : Relation.EqvGen (fun u' v' =>
      v' = substArc (R.loopCutCode a l₀ u v huv).toPlanarArcCode.toArcDiagram
        (fun i => (R.lineFill (a := a) i).arcs) u' ∨ v' = substSeam u') x y) :
    R.AtHole a x ↔ R.AtHole a y := by
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · rcases x with z | y
      · obtain ⟨(w | ⟨j, p⟩) | t, rfl⟩ := (R.cutEnd a).surjective z
        · exact w.elim0
        · show _ ↔ R.AtHole a (Sum.inl _)
          rw [loopCutCode_pair]
          rcases hx : R.arcs.pair (Sum.inr ⟨j, p⟩) with w | ⟨j', p'⟩
          · exact w.elim0
          show _ ↔ R.AtHole a (Sum.inl (R.cutEnd a (Sum.inl (R.arcs.pair (Sum.inr ⟨j, p⟩)))))
          rw [hx]
          exact ⟨fun h => absurd h (Fin.succ_ne_zero j),
            fun h => absurd h (Fin.succ_ne_zero j')⟩
        · show _ ↔ R.AtHole a (Sum.inl _)
          rw [loopCutCode_pair]
          exact Iff.rfl
      · exact Iff.rfl
    · rcases x with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩ <;> exact Iff.rfl
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The closed curve through the disk on a closed curve. -/
def loopSeam : (R.loopCutCode a l₀ u v huv).SeamLoop (R.lineFill (a := a)) :=
  ⟨Quotient.mk _ (Sum.inl (R.cutEnd a (Sum.inr false))), fun x hx => by
    have h := R.atHole_of_eqvGen a l₀ huv
      ((curveSetoid_iff_eqvGen _ _ _ _).1 (Quotient.exact hx))
    have hhole : R.AtHole a x := h.2 rfl
    rcases x with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
    · exact q.elim0
    · exact Sum.inr_ne_inl
    · exact Sum.inl_ne_inr
    · obtain rfl : i = 0 := hhole
      exact Fin.elim0 y.1⟩

theorem eq_loopSeam (γ : (R.loopCutCode a l₀ u v huv).SeamLoop (R.lineFill (a := a))) :
    γ = R.loopSeam a l₀ huv := by
  obtain ⟨c, hc⟩ := γ
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  have ha := substArc_involutive (R.loopCutCode a l₀ u v huv).toPlanarArcCode.toArcDiagram
    fun i => (R.lineFill (a := a) i).arcs
  have hb := substSeam_involutive (ι := Fin (R.numCrossings + 1))
    (ks := fun i => (R.cutStrings a i).length) (k := 0)
    (κ := fun i => Fin (R.lineFill (a := a) i).numCrossings) (ls := fun _ _ => 4)
  -- a crossing would end the curve
  have hdart : ∀ (j : Fin R.numCrossings) (p : Fin 4),
      ¬ Relation.EqvGen (fun u' v' =>
        v' = substArc (R.loopCutCode a l₀ u v huv).toPlanarArcCode.toArcDiagram
          (fun i => (R.lineFill (a := a) i).arcs) u' ∨ v' = substSeam u') x
        (Sum.inr ⟨j.succ, Sum.inl p⟩) := fun j p h => by
    refine hc (R.linePieceDart j p) (Quotient.sound ?_) rfl
    exact (curveSetoid ha hb).symm ((curveSetoid_iff_eqvGen ha hb _ _).2
      (.trans _ _ _ h (.rel _ _ (.inl (R.lineFill_arc_succ _ j p).1.symm))))
  have hhole : ∀ (t : Bool) (y : R.LinePoint a), y = Sum.inl (R.cutEnd a (Sum.inr t)) →
      Relation.EqvGen (fun u' v' =>
        v' = substArc (R.loopCutCode a l₀ u v huv).toPlanarArcCode.toArcDiagram
          (fun i => (R.lineFill (a := a) i).arcs) u' ∨ v' = substSeam u') x y →
      (⟨_, hc⟩ : (R.loopCutCode a l₀ u v huv).SeamLoop (R.lineFill (a := a))) =
        R.loopSeam a l₀ huv := fun t y hy h => by
    refine Subtype.ext (Quotient.sound ((curveSetoid_iff_eqvGen ha hb _ _).2
      (.trans _ y _ h ?_)))
    subst hy
    cases t
    · exact .refl _
    · exact .rel _ _ (.inl (congrArg Sum.inl
        (R.loopCutCode_pair a l₀ huv (Sum.inr true)).symm))
  rcases x with z | ⟨i, (q | y)⟩
  · obtain ⟨(w | ⟨j, p⟩) | t, rfl⟩ := (R.cutEnd a).surjective z
    · exact w.elim0
    · exact absurd (.rel _ _ (.inr rfl)) (hdart j p)
    · exact hhole t _ rfl (.refl _)
  · obtain ⟨(w | ⟨j, p⟩) | t, hz⟩ := (R.cutEnd a).surjective (Sum.inr ⟨i, q⟩)
    · exact w.elim0
    · cases hz
      exact absurd (.refl _) (hdart j p)
    · cases hz
      exact hhole t _ rfl (.rel _ _ (.inr rfl))
  · exact absurd rfl (hc _ rfl)

/-- The closed curves of the diagram cut at a closed curve. -/
def loopLineLoop : Fin (R.loopCutCode a l₀ u v huv).toPlanarArcCode.toArcDiagram.loops ⊕
      (R.loopCutCode a l₀ u v huv).SeamLoop (R.lineFill (a := a)) ≃ Fin R.arcs.loops where
  toFun := Sum.elim (fun l => (R.keptLoop l₀ l).1) fun _ => l₀
  invFun l := if h : l = l₀ then Sum.inr (R.loopSeam a l₀ huv)
    else Sum.inl ((R.keptLoop l₀).symm ⟨l, h⟩)
  left_inv x := by
    rcases x with l | γ
    · exact (dif_neg (R.keptLoop l₀ l).2).trans
        (congrArg Sum.inl ((R.keptLoop l₀).symm_apply_apply l))
    · exact (dif_pos rfl).trans (congrArg Sum.inr (R.eq_loopSeam a l₀ huv γ).symm)
  right_inv l := by
    by_cases h : l = l₀
    · exact (congrArg _ (dif_pos h)).trans h.symm
    · exact (congrArg _ (dif_neg h)).trans
        (congrArg Subtype.val ((R.keptLoop l₀).apply_symm_apply ⟨l, h⟩))

/-- **A strand on the cut closed curve gives back the record**, when the side on its left is the
one that the direction through the disk gives. -/
theorem isRelabelling_loopLine (hleft : R.left l₀ = if a then u else v) :
    (R.lineRecord (R.loopCutCode a l₀ u v huv)).IsRelabelling R
      (R.lineCrossing (R.loopCutCode a l₀ u v huv)).symm (fun _ => 0)
      ((R.lineLoop (R.loopCutCode a l₀ u v huv)).symm.trans (R.loopLineLoop a l₀ huv)) := by
  refine R.isRelabelling_lineRecord _ (fun j p j' p' h => ?_) _ id (fun j p => ?_) rfl
    (fun l => (congrFun Sym2.map_id _).symm) (fun l => rfl) fun γ => ?_
  · refine R.lineRecord_pair _ (.inl ?_)
    exact (R.loopCutCode_pair a l₀ huv _).trans (congrArg (fun w => R.cutEnd a (Sum.inl w)) h)
  · exact (congrArg (Sum.elim R.region fun t => if t then v else u)
      ((R.cutEnd a).symm_apply_apply (Sum.inl (Sum.inr ⟨j, p⟩)))).symm
  · rw [R.eq_loopSeam a l₀ huv γ]
    have hval : OrientedPlanarArcCode.seamCrossing
        (R.isRegionGluing_lineRegion (R.loopCutCode a l₀ u v huv)) (R.loopSeam a l₀ huv) =
        if (!a) then (u, v) else (v, u) := by
      have hz : substArc (R.loopCutCode a l₀ u v huv).toPlanarArcCode.toArcDiagram
          (fun i => (R.lineFill (a := a) i).arcs) (Sum.inl (R.cutEnd a (Sum.inr false))) =
          Sum.inl (R.cutEnd a (Sum.inr true)) :=
        congrArg Sum.inl (R.loopCutCode_pair a l₀ huv _)
      show OrientedPlanarArcCode.arcSides _ _ _ _ = _
      unfold OrientedPlanarArcCode.arcSides
      rw [hz]
      cases a <;> rfl
    constructor
    · show R.sides l₀ = _
      rw [hval, huv]
      refine Eq.trans ?_ (Sym2.map_mk id _ _).symm
      cases a
      · rfl
      · exact Sym2.eq_swap
    · show R.left l₀ = _
      rw [hval, hleft]
      cases a <;> rfl

end Loop

end OrientedTangleDiagram

end BarNatan

end
