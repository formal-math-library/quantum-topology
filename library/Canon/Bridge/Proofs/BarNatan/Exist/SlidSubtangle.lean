/-
A third move on records from a triangle of darts and the slide of its sides.
-/
import Canon.Bridge.Proofs.BarNatan.Exist.RelabelledFrame
import Canon.Bridge.Proofs.BarNatan.TriangleTransfer
import Canon.Lemmas.BarNatan.SubtangleRecord
import Canon.Lemmas.BarNatan.TangleComposite

/-!
# A slid triangle in a record is a third move

A record contains the triangle of a third move as soon as three of its darts follow one another
round a region that touches nothing else and one side is over at both of its ends.  If the arcs of
a second record are those of the first after the slide along the sides, and its regions away from
the inner one are those of the first, the two records are, up to relabellings, the two ends of a
third move in a small disk.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.isCutShape_triangle`;
* `BarNatan.OrientedTangleDiagram.Subtangle.exists_act_transfer`: a move in the hole of a cut;
* `BarNatan.OrientedTangleDiagram.IsSlide`: the data on the two records;
* `BarNatan.OrientedTangleDiagram.IsSlide.exists_act`: the third move between them.
-/

noncomputable section

namespace BarNatan.OrientedTangleDiagram

open ArcDiagram
open OrientedPlanarArcCode (compositeDart)
open TangleDiagram (relabel)

/-- The triangle of a third move is a tangle that can be cut out. -/
theorem isCutShape_triangle (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    IsCutShape (triangle h a b c) := by
  refine ⟨rfl, Nat.succ_pos 5, exists_pair_inl_triangle h a b c, ?_, rfl, ?_, ?_⟩
  · show (TangleDiagram.triangle 1).arcs.numPieces = 1
    decide +kernel
  · show Function.Injective fun q : Fin 6 => firstRegion (Sum.inl q)
    decide +kernel
  · show ∀ y y' : Σ _ : Fin 3, Fin 4, (∀ q, firstRegion (Sum.inl q) ≠ firstRegion (Sum.inr y)) →
      (∀ q, firstRegion (Sum.inl q) ≠ firstRegion (Sum.inr y')) →
        firstRegion (Sum.inr y) = firstRegion (Sum.inr y')
    decide +kernel

/-- The heights at the corners of a triangle with a side over at both ends are those of three
strands at three levels. -/
theorem exists_triangle_oddOver : ∀ f : Fin 3 → Bool,
    (∃ i, (decide ((triangleSideStart i).2 = 1 ∨ (triangleSideStart i).2 = 3) ==
        f (triangleSideStart i).1) = true ∧
      (decide ((triangleSideStart (i + 1)).2 - 1 = 1 ∨ (triangleSideStart (i + 1)).2 - 1 = 3) ==
        f (triangleSideStart (i + 1)).1) = true) →
    ∃ h ∈ [(1 : Equiv.Perm (Fin 3)), Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1],
      ![decide (h 0 < h 1), decide (h 0 < h 2), decide (h 1 < h 2)] = f := by
  decide +kernel

/-- The sides of a triangle can be directed in every way. -/
theorem exists_triangle_start : ∀ t : Fin 3 → Bool, ∃ a b c : Bool, ∀ j,
    triangleStart a b c (Sum.inr (triangleSideStart j)) = t j := by
  decide +kernel

/-- The darts at one region of the slid triangle are joined along arcs inside it. -/
theorem secondRegion_reach : ∀ y y' : Σ _ : Fin 3, Fin 4,
    secondRegion (Sum.inr y) = secondRegion (Sum.inr y') →
    ∃ n : Fin 4,
      (fun y => Sum.elim (fun _ => y) (fun z : Σ _ : Fin 3, Fin 4 => ⟨z.1, z.2 + 1⟩)
          (secondArc (Sum.inr y)))^[n] y = y' ∨
        (fun y => Sum.elim (fun _ => y) (fun z : Σ _ : Fin 3, Fin 4 => ⟨z.1, z.2 + 1⟩)
          (secondArc (Sum.inr y)))^[n] y' = y := by
  decide +kernel

/-- Every region of the slid triangle is at a corner. -/
theorem exists_secondRegion_eq : ∀ ℓ : Fin 7, ∃ y, secondRegion (Sum.inr y) = ℓ := by
  decide +kernel

/-- Every dart of a triangle is a start of a side, its other end, or opposite one of these. -/
theorem triangle_dart_cases : ∀ y : Σ _ : Fin 3, Fin 4, ∃ j, y = triangleSideStart j ∨
    y = ⟨(triangleSideStart (j + 1)).1, (triangleSideStart (j + 1)).2 - 1⟩ ∨
    y = ⟨(triangleSideStart j).1, (triangleSideStart j).2 + 2⟩ ∨
    y = ⟨(triangleSideStart (j + 1)).1, (triangleSideStart (j + 1)).2 + 1⟩ := by
  decide +kernel

/-- The change of places at the four kinds of darts. -/
theorem flip_sideStart : ∀ j,
    triangleFlip (triangleSideStart j) =
        ⟨(triangleSideStart (j + 1)).1, (triangleSideStart (j + 1)).2 + 1⟩ ∧
      triangleFlip ⟨(triangleSideStart (j + 1)).1, (triangleSideStart (j + 1)).2 - 1⟩ =
        ⟨(triangleSideStart j).1, (triangleSideStart j).2 + 2⟩ ∧
      triangleFlip ⟨(triangleSideStart j).1, (triangleSideStart j).2 + 2⟩ =
        ⟨(triangleSideStart (j + 1)).1, (triangleSideStart (j + 1)).2 - 1⟩ ∧
      triangleFlip ⟨(triangleSideStart (j + 1)).1, (triangleSideStart (j + 1)).2 + 1⟩ =
        triangleSideStart j := by
  decide +kernel

/-- **A move in the hole of a cut is a step between relabelled records.**  The tangle `L` in the
record `U` gives way to `L'` with the same crossings, and the darts of the cut go to those of `V`
along the renaming `relabel σ k` after the change of places `Φ`. -/
theorem Subtangle.exists_act_transfer {s₀ : List Bool} {U V : OrientedTangleDiagram []}
    {L L' : OrientedTangleDiagram s₀} (S : Subtangle U L) (hL : IsCutShape L)
    (Φ : L.DartTransfer L') (Φ' : L'.DartTransfer L) (ls : LocalStep L L')
    (hkind : ls.kind = .reidemeister) (keep : Fin L'.numCrossings ≃ Fin L.numCrossings)
    (hover : ∀ c, L'.oddOver c = L.oddOver (keep c))
    (hstart : ∀ y, L'.start (Sum.inr y) = L.start (Sum.inr ⟨keep y.1, y.2⟩))
    (hsame : ∀ c (p : Fin 4) c' (p' : Fin 4),
      L.toTangleDiagram.SameEnd L'.toTangleDiagram c p c' p' ↔ keep c' = c ∧ p' = p)
    {σ : Fin U.numCrossings ≃ Fin V.numCrossings} {k : Fin U.numCrossings → Fin 4}
    {π : Fin U.arcs.loops ≃ Fin V.arcs.loops}
    {ψ : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0 → ArcEnd (Fin V.numCrossings) (fun _ => 4) 0}
    {g : Fin U.regions → Fin V.regions} {γ : Fin L'.regions → Fin V.regions}
    (hflip : ∀ y, relabel σ k (S.dart ⟨keep (Φ.dart y).1, (Φ.dart y).2⟩) = ψ (S.dart y))
    (heq : ∀ c p, c ∉ Set.range S.crossing →
      ψ (Sum.inr ⟨c, p⟩) = relabel σ k (Sum.inr ⟨c, p⟩))
    (hpair : ∀ x, V.arcs.pair (ψ x) = ψ (U.arcs.pair x))
    (hstartV : ∀ x, V.start (relabel σ k x) = U.start x)
    (hoverV : ∀ c, V.oddOver (σ c) = (U.oddOver c != decide (k c = 1 ∨ k c = 3)))
    (hregion : ∀ x, ¬ S.Inner x → V.region (ψ x) = g (U.region x))
    (hbase : V.base none = g (U.base none)) (hsides : ∀ l, V.sides (π l) = (U.sides l).map g)
    (hleft : ∀ l, V.left (π l) = g (U.left l))
    (hγ : ∀ y, γ (L'.region (Sum.inr y)) =
      V.region (relabel σ k (S.dart ⟨keep y.1, y.2⟩))) :
    ∃ (Z Z' : OrientedTangleDiagram []) (e : Fin Z.numCrossings ≃ Fin U.numCrossings)
      (r : Fin Z.numCrossings → Fin 4) (π₁ : Fin Z.arcs.loops ≃ Fin U.arcs.loops)
      (h₁ : Z.IsRelabelling U e r π₁) (e' : Fin Z'.numCrossings ≃ Fin V.numCrossings)
      (r' : Fin Z'.numCrossings → Fin 4) (π₂ : Fin Z'.arcs.loops ≃ Fin V.arcs.loops)
      (h₂ : Z'.IsRelabelling V e' r' π₂) (t : MovieStep Z Z'),
      t.toKnot.kind = .reidemeister ∧
      (∀ x y, t.toKnot.dart x y ↔
        dartOf (relabel σ k (Sum.inr ⟨(h₁.mapDart x).1, (h₁.mapDart x).2⟩)) = h₂.mapDart y) ∧
      (∀ n n', t.toKnot.loop n n' ↔ π (π₁ n) = π₂ n') ∧
      (∀ n y, ¬ t.toKnot.loopDart n y) ∧ ∀ x n', ¬ t.toKnot.dartLoop x n' := by
  classical
  let D := S.code hL
  let T := S.restPieces
  -- the darts of the pieces after the move as darts of the first record
  let keeps : ∀ i, Fin (withActive L' T i).numCrossings ≃ Fin (withActive L T i).numCrossings :=
    Fin.cases (motive := fun i =>
      Fin (withActive L' T i).numCrossings ≃ Fin (withActive L T i).numCrossings)
      keep fun _ => Equiv.refl _
  let place' : ∀ i, (Σ _ : Fin (withActive L' T i).numCrossings, Fin 4) →
      ArcEnd (Fin U.numCrossings) (fun _ => 4) 0 :=
    fun i y => S.place i ⟨keeps i y.1, y.2⟩
  have hout : ∀ i (y : Σ _ : Fin (withActive L T i).numCrossings, Fin 4),
      relabel σ k (place' i (OrientedPlanarArcCode.pieceTransfer Φ T i y)) = ψ (S.place i y) := by
    intro i
    cases i using Fin.cases with
    | zero => exact fun y => hflip y
    | succ j => exact fun y => (heq _ _ (S.restCrossing j).2).symm
  -- the regions after the move
  let f' : D.PieceRegion (withActive L' T) → Fin V.regions :=
    Sum.elim (fun r => g (S.oldRegion r)) fun y =>
      Fin.cases (motive := fun i => Fin (withActive L' T i).regions → Fin V.regions)
        γ (fun j (q : Fin 4) =>
          V.region (relabel σ k (Sum.inr ⟨(S.restCrossing j).1, q + 1⟩))) y.1 y.2
  have hf' : ∀ i y, f' (Sum.inr ⟨i, (withActive L' T i).region (Sum.inr y)⟩) =
      V.region (relabel σ k (place' i y)) := by
    intro i
    cases i using Fin.cases with
    | zero => exact hγ
    | succ j =>
      rintro ⟨c', p⟩
      obtain rfl : c' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      let q : Fin 4 := (S.restPieces j).region (Sum.inr ⟨(0 : Fin 1), p⟩)
      show V.region (relabel σ k (Sum.inr ⟨(S.restCrossing j).1, q + 1⟩)) =
        V.region (relabel σ k (Sum.inr ⟨(S.restCrossing j).1, p⟩))
      dsimp only [q, Subtangle.restPieces]
      rw [(crossingPiece_region _ _ _ p).2, sub_add_cancel]
  have hseam : ∀ i p, f' (Sum.inl (D.toPlanarArcCode.region (Sum.inr ⟨i, p⟩))) =
      f' (Sum.inr ⟨i, (withActive L' T i).region
        (rotPerm (Fin (withActive L' T i).numCrossings) _ _ (Sum.inl p))⟩) := by
    intro i p
    have hl : f' (Sum.inl (D.toPlanarArcCode.region (Sum.inr ⟨i, p⟩))) =
        V.region (ψ (S.up hL (Sum.inr ⟨i, p⟩))) := by
      show g (S.oldRegion (S.endRegion hL (Sum.inr ⟨i, p⟩))) = _
      rw [S.oldRegion_endRegion]
      exact (hregion _ (S.not_inner_up hL _)).symm
    rw [hl]
    cases i using Fin.cases with
    | zero =>
      let w := Subtangle.endDart hL p
      have hp : L'.arcs.pair (Sum.inr (Φ.dart w)) = Sum.inl p :=
        (Φ.pair_map (Sum.inr w)).trans
          (congrArg (Sum.map id Φ.dart) (Subtangle.pair_endDart hL p))
      have hr := L'.isRegions.2.1 (Sum.inr (Φ.dart w))
      rw [hp] at hr
      refine ((congrArg V.region (hflip w)).symm.trans (hf' 0 (Φ.dart w)).symm).trans ?_
      exact congrArg (fun ℓ => f' (Sum.inr ⟨0, ℓ⟩)) hr.symm
    | succ j =>
      let q : Fin 4 := (S.restPieces j).region (Sum.inl ((finRotate 4).symm p))
      show V.region (ψ (Sum.inr ⟨(S.restCrossing j).1, p⟩)) =
        V.region (relabel σ k (Sum.inr ⟨(S.restCrossing j).1, q + 1⟩))
      have hq : q + 1 = (p : Fin 4) := by
        dsimp only [q, Subtangle.restPieces]
        rw [(crossingPiece_region _ _ _ _).1, ← finRotate_apply]
        exact (finRotate 4).apply_symm_apply _
      rw [hq]
      exact congrArg V.region (heq _ _ (S.restCrossing j).2)
  have hbaseI : ∀ i, f' (Sum.inl (D.toPlanarArcCode.base (some i))) =
      f' (Sum.inr ⟨i, (withActive L' T i).base none⟩) := fun i => by
    let p₀ : Fin (S.strings i).length := ⟨0, S.length_strings_pos i hL⟩
    refine (hseam i p₀).trans (congrArg (fun ℓ => f' (Sum.inr ⟨i, ℓ⟩)) ?_)
    exact (withActive L' T i).isRegions.2.2.1.1 _ (val_finRotate_symm_add_one p₀ rfl)
  obtain ⟨m, J', hJ'⟩ := D.exists_isRegionGluing (withActive L' T)
  let gR : Fin m → Fin V.regions := fun a => f' (Function.surjInv hJ'.1 a)
  have hgR : ∀ a, gR (J' a) = f' a := fun a => by
    have := hJ'.2.2.2 (fun b => decide (f' b = f' a))
      (fun i p => by simp only [hseam i p]) (fun i => by simp only [hbaseI i])
      (Function.surjInv hJ'.1 (J' a)) a (Function.surjInv_eq hJ'.1 _)
    exact of_decide_eq_true (this.trans (decide_eq_true rfl))
  -- the record after the move
  let ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T) :=
    (Fintype.equivFin _).symm
  let Z' := D.composite (withActive L' T) J' ν' hJ'
  let split : Fin Z'.numCrossings ≃ Σ i, Fin (withActive L' T i).numCrossings :=
    finSigmaFinEquiv.symm
  let e₀ : Fin Z'.numCrossings ≃ Fin U.numCrossings :=
    split.trans ((Equiv.sigmaCongrRight keeps).trans S.sigmaCrossing)
  let r' : Fin Z'.numCrossings → Fin 4 := fun n =>
    S.turn (split n).1 (keeps _ (split n).2) + k (e₀ n)
  have hrel : ∀ x : Σ i, Σ _ : Fin (withActive L' T i).numCrossings, Fin 4,
      relabel (e₀.trans σ) r' (compositeDart (k := 0) (withActive L' T) x) =
        relabel σ k (place' x.1 x.2) := by
    rintro ⟨i, c', p⟩
    have hw : split (finSigmaFinEquiv ⟨i, c'⟩) = ⟨i, c'⟩ := Equiv.symm_apply_apply _ _
    show (Sum.inr ⟨σ (S.sigmaCrossing (Equiv.sigmaCongrRight keeps
        (split (finSigmaFinEquiv ⟨i, c'⟩)))), p + r' (finSigmaFinEquiv ⟨i, c'⟩)⟩ :
      ArcEnd (Fin V.numCrossings) (fun _ => 4) 0) = relabel σ k (S.place i ⟨keeps i c', p⟩)
    dsimp only [r', e₀, Equiv.trans_apply]
    rw [hw]
    clear hw
    cases i using Fin.cases with
    | zero => exact congrArg (fun q : Fin 4 => (Sum.inr ⟨σ (S.crossing (keep c')), q⟩ :
        ArcEnd (Fin V.numCrossings) (fun _ => 4) 0)) (add_assoc _ _ _).symm
    | succ j =>
      let u : Fin U.numCrossings := (S.restCrossing j).1
      show (Sum.inr ⟨σ u, (p : Fin 4) + (0 + k u)⟩ : ArcEnd (Fin V.numCrossings) (fun _ => 4) 0) =
        Sum.inr ⟨σ u, (p : Fin 4) + k u⟩
      rw [zero_add]
  have hsurj : ∀ z : ArcEnd (Fin Z'.numCrossings) (fun _ => 4) 0,
      ∃ x, compositeDart (k := 0) (withActive L' T) x = z := by
    rintro (q | ⟨n, p⟩)
    · exact q.elim0
    · exact ⟨⟨(split n).1, (split n).2, p⟩,
        congrArg Sum.inr (Sigma.ext (finSigmaFinEquiv.apply_symm_apply n) HEq.rfl)⟩
  let lt := OrientedPlanarArcCode.loopTransfer D Φ T (J := S.fillRegion hL) (ν := S.fillOrder hL)
    (hJ := S.isRegionGluing_fillRegion hL) (J' := J') (ν' := ν') (hJ' := hJ')
  let π₂ : Fin Z'.arcs.loops ≃ Fin V.arcs.loops := lt.symm.trans ((S.recordLoop hL).symm.trans π)
  have hloopKind : ∀ u, D.loopKind (withActive L' T) ν' (lt (S.recordLoop hL u)) =
      Sum.inl (Sum.inl u) := fun u => by
    show D.loopKind _ ν' ((D.loopKind _ ν').symm _) = _
    rw [Equiv.apply_symm_apply, S.loopKind_recordLoop]
    rfl
  have h₂ : Z'.IsRelabelling V (e₀.trans σ) r' π₂ := by
    refine isRelabelling_of_map (fun z => ?_) (fun n => ?_) (fun z => ?_) gR (fun z => ?_) ?_
      (fun l => ?_) fun l => ?_
    · obtain ⟨⟨i, w⟩, rfl⟩ := hsurj z
      obtain ⟨w, rfl⟩ := (OrientedPlanarArcCode.pieceTransfer Φ T i).surjective w
      obtain ⟨i', w', hp, hU⟩ := S.pair_recordEnd hL i w
      have := OrientedPlanarArcCode.composite_pair_transfer D Φ T (J' := J') (ν' := ν')
        (hJ' := hJ') (J := S.fillRegion hL) (ν := S.fillOrder hL)
        (hJ := S.isRegionGluing_fillRegion hL) (x := ⟨i, w⟩) (y := ⟨i', w'⟩) hp
      rw [this, hrel, hrel, hout, hout, hpair, hU]
    · show V.oddOver (σ (S.sigmaCrossing (Equiv.sigmaCongrRight keeps (split n)))) =
        ((withActive L' T (split n).1).oddOver (split n).2 !=
          decide (S.turn (split n).1 (keeps _ (split n).2) +
              k (S.sigmaCrossing (Equiv.sigmaCongrRight keeps (split n))) = 1 ∨
            S.turn (split n).1 (keeps _ (split n).2) +
              k (S.sigmaCrossing (Equiv.sigmaCongrRight keeps (split n))) = 3))
      generalize split n = w
      obtain ⟨i, c'⟩ := w
      rw [hoverV]
      have key : ∀ (x : Bool) (u v : Fin 4), ((x != decide (u = 1 ∨ u = 3)) !=
          decide (v = 1 ∨ v = 3)) = (x != decide (u + v = 1 ∨ u + v = 3)) := by decide
      cases i using Fin.cases with
      | zero =>
        show (U.oddOver (S.crossing (keep c')) != _) = (L'.oddOver c' != _)
        rw [S.oddOver_eq (keep c')]
        exact (key _ _ _).trans (congrArg (fun x : Bool => x != _) (hover c').symm)
      | succ j =>
        exact congrArg (fun u : Fin 4 => U.oddOver (S.restCrossing j).1 != decide (u = 1 ∨ u = 3))
          (zero_add _).symm
    · obtain ⟨⟨i, w⟩, rfl⟩ := hsurj z
      rw [hrel, hstartV, OrientedPlanarArcCode.start_compositeDart]
      cases i using Fin.cases with
      | zero => exact (S.start_eq _).trans (hstart w).symm
      | succ j => rfl
    · obtain ⟨⟨i, w⟩, rfl⟩ := hsurj z
      rw [hrel, OrientedPlanarArcCode.region_compositeDart, hgR, hf']
    · show V.base none = gR (J' (Sum.inl (D.toPlanarArcCode.base none)))
      rw [hgR, hbase]
      exact congrArg g (S.oldRegion_cutRegion ⟨U.base none, S.base_ne⟩).symm
    · obtain ⟨u, rfl⟩ := lt.surjective l
      obtain ⟨u, rfl⟩ := (S.recordLoop hL).surjective u
      show V.sides (π ((S.recordLoop hL).symm (lt.symm (lt (S.recordLoop hL u))))) =
        Sym2.map gR (OrientedPlanarArcCode.compositeSides hJ' ν' (lt (S.recordLoop hL u)))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hsides,
        ← S.map_oldRegion_cutSides u]
      unfold OrientedPlanarArcCode.compositeSides
      rw [hloopKind]
      show _ = Sym2.map gR (Sym2.map (fun a => J' (Sum.inl a)) (S.cutSides u))
      refine (Sym2.map_map _).trans (Eq.trans (congrArg (fun F => Sym2.map F (S.cutSides u)) ?_)
        (Sym2.map_map _).symm)
      exact funext fun a => (hgR (Sum.inl a)).symm
    · obtain ⟨u, rfl⟩ := lt.surjective l
      obtain ⟨u, rfl⟩ := (S.recordLoop hL).surjective u
      show V.left (π ((S.recordLoop hL).symm (lt.symm (lt (S.recordLoop hL u))))) =
        gR (OrientedPlanarArcCode.compositeLeft hJ' ν' (lt (S.recordLoop hL u)))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hleft]
      unfold OrientedPlanarArcCode.compositeLeft
      rw [hloopKind]
      show _ = gR (J' (Sum.inl (D.left u)))
      rw [hgR]
      exact congrArg g (S.oldRegion_cutRegion ⟨U.left u,
        fun he => S.sides_ne u (show S.innerRegion ∈ U.sides u from he ▸ U.left_mem u)⟩).symm
  refine ⟨S.record hL, Z', _, _, _, S.isRelabelling_record hL, _, _, _, h₂,
    MovieStep.act D ls T (S.fillRegion hL) (S.fillOrder hL)
      (S.isRegionGluing_fillRegion hL) J' ν' hJ', hkind, fun x y => ?_, fun n n' => ?_,
    fun n y => OrientedPlanarArcCode.not_loopOnStrand D Φ T
      (hJ := S.isRegionGluing_fillRegion hL) _ _ n y,
    fun x n' => ?_⟩
  · obtain ⟨n, p⟩ := x
    obtain ⟨⟨i, c'⟩, rfl⟩ :=
        (finSigmaFinEquiv (n := fun i => (pieces L T i).numCrossings)).surjective n
    obtain ⟨n', p'⟩ := y
    obtain ⟨⟨i', c''⟩, rfl⟩ :=
      (finSigmaFinEquiv (n := fun i => (pieces L' T i).numCrossings)).surjective n'
    have hmap₁ : (S.isRelabelling_record hL).mapDart (finSigmaFinEquiv ⟨i, c'⟩, p) =
        dartOf (S.place i ⟨c', p⟩) :=
      congrArg dartOf (S.relabel_recordEnd hL i ⟨c', p⟩)
    have hmap₂ : h₂.mapDart (finSigmaFinEquiv ⟨i', c''⟩, p') =
        dartOf (relabel σ k (place' i' ⟨c'', p'⟩)) :=
      congrArg dartOf (hrel ⟨i', c'', p'⟩)
    rw [hmap₁, hmap₂, inr_dartOf]
    have hinj : ∀ {i i'} {y : Σ _ : Fin (withActive L T i).numCrossings, Fin 4}
        {y' : Σ _ : Fin (withActive L T i').numCrossings, Fin 4},
        dartOf (relabel σ k (S.place i y)) = dartOf (relabel σ k (S.place i' y')) →
          (⟨i, y⟩ : Σ i, Σ _ : Fin (withActive L T i).numCrossings, Fin 4) = ⟨i', y'⟩ := by
      intro i i' y y' he
      have h1 : relabel σ k (S.place i y) = relabel σ k (S.place i' y') := by
        rw [← inr_dartOf (relabel σ k (S.place i y)), he, inr_dartOf]
      rw [← S.relabel_recordEnd hL i y, ← S.relabel_recordEnd hL i' y'] at h1
      exact OrientedPlanarArcCode.compositeDart_injective (k := 0) (withActive L T)
        ((TangleDiagram.relabelEquiv _ _).injective
          ((TangleDiagram.relabelEquiv (k := 0) σ k).injective h1))
    constructor
    · rintro (⟨j, cj, hx, hy, hp⟩ | ⟨c₀, c₁, hx, hy, hse⟩)
      · obtain ⟨rfl, hc1⟩ := Sigma.mk.inj (finSigmaFinEquiv.injective (Fin.ext hx))
        obtain ⟨rfl, hc2⟩ := Sigma.mk.inj (finSigmaFinEquiv.injective (Fin.ext hy))
        obtain rfl := eq_of_heq hc1
        obtain rfl := eq_of_heq hc2
        obtain rfl : p' = p := hp
        rfl
      · obtain ⟨rfl, hc1⟩ := Sigma.mk.inj (finSigmaFinEquiv.injective (Fin.ext hx))
        obtain ⟨rfl, hc2⟩ := Sigma.mk.inj (finSigmaFinEquiv.injective (Fin.ext hy))
        obtain rfl := eq_of_heq hc1
        obtain rfl := eq_of_heq hc2
        obtain ⟨rfl, rfl⟩ := (hsame _ _ _ _).1 hse
        rfl
    · intro he
      obtain ⟨rfl, hy⟩ := Sigma.mk.inj (hinj (y' := ⟨keeps i' c'', p'⟩) he)
      obtain ⟨rfl, hp⟩ := Sigma.mk.inj (eq_of_heq hy)
      obtain rfl := eq_of_heq hp
      cases i using Fin.cases with
      | zero => exact .inr ⟨keep c'', c'', rfl, rfl, (hsame _ _ _ _).2 ⟨rfl, rfl⟩⟩
      | succ j => exact .inl ⟨j, c'', rfl, rfl, rfl⟩
  · refine (OrientedPlanarArcCode.actLoop_iff D Φ T _ _ (S.isRegionGluing_fillRegion hL)
      hJ' hL.loops_eq
      hL.pair_end n n').trans ?_
    show lt n = n' ↔ π ((S.recordLoop hL).symm n) = π ((S.recordLoop hL).symm (lt.symm n'))
    exact ⟨fun he => congrArg (fun z => π ((S.recordLoop hL).symm z))
        ((Equiv.eq_symm_apply lt).2 he),
      fun he => (Equiv.eq_symm_apply lt).1 ((S.recordLoop hL).symm.injective (π.injective he))⟩
  · exact OrientedPlanarArcCode.not_loopOnStrand D Φ' T (hJ := hJ') _ _ n' x

/-- **The data of a slid triangle on two records.**  The darts `s j` begin the sides, the crossings
go along `σ` with the darts turned by `k`, the closed curves along `π`, and `ψ` is the slide of
the darts followed by this renaming. -/
structure IsSlide (U V : OrientedTangleDiagram []) (s : Fin 3 → Σ _ : Fin U.numCrossings, Fin 4)
    (σ : Fin U.numCrossings ≃ Fin V.numCrossings) (k : Fin U.numCrossings → Fin 4)
    (π : Fin U.arcs.loops ≃ Fin V.arcs.loops)
    (ψ : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0 →
      ArcEnd (Fin V.numCrossings) (fun _ => 4) 0)
    (g : Fin U.regions → Fin V.regions) : Prop where
  /-- The corners are different. -/
  corner_injective : Function.Injective fun j => (s j).1
  /-- A side ends before the next begins. -/
  pair_side : ∀ j, U.arcs.pair (Sum.inr (s j)) = Sum.inr ⟨(s (j + 1)).1, (s (j + 1)).2 - 1⟩
  /-- One side is over at both ends. -/
  exists_over : ∃ j, (decide ((s j).2 = 1 ∨ (s j).2 = 3) == U.oddOver (s j).1) = true ∧
    (decide ((s (j + 1)).2 - 1 = 1 ∨ (s (j + 1)).2 - 1 = 3) == U.oddOver (s (j + 1)).1) = true
  /-- The inner region touches only the sides. -/
  region_inner : ∀ x, U.region x = U.region (Sum.inr (s 0)) → ∃ j, x = Sum.inr (s j)
  /-- The inner region is not the outer one. -/
  base_ne : U.base none ≠ U.region (Sum.inr (s 0))
  /-- No closed curve is at the inner region. -/
  sides_ne : ∀ l, U.region (Sum.inr (s 0)) ∉ U.sides l
  /-- Directions are kept. -/
  start_eq : ∀ x, V.start (relabel σ k x) = U.start x
  /-- Heights are kept. -/
  oddOver_eq : ∀ c, V.oddOver (σ c) = (U.oddOver c != decide (k c = 1 ∨ k c = 3))
  /-- The slide at the start of a side. -/
  slide_start : ∀ j, ψ (Sum.inr (s j)) =
    relabel σ k (Sum.inr ⟨(s (j + 1)).1, (s (j + 1)).2 + 1⟩)
  /-- The slide at the end of a side. -/
  slide_end : ∀ j, ψ (Sum.inr ⟨(s (j + 1)).1, (s (j + 1)).2 - 1⟩) =
    relabel σ k (Sum.inr ⟨(s j).1, (s j).2 + 2⟩)
  /-- The slide opposite the start of a side. -/
  slide_start_opp : ∀ j, ψ (Sum.inr ⟨(s j).1, (s j).2 + 2⟩) =
    relabel σ k (Sum.inr ⟨(s (j + 1)).1, (s (j + 1)).2 - 1⟩)
  /-- The slide opposite the end of a side. -/
  slide_end_opp : ∀ j, ψ (Sum.inr ⟨(s (j + 1)).1, (s (j + 1)).2 + 1⟩) =
    relabel σ k (Sum.inr (s j))
  /-- The slide keeps the other crossings. -/
  slide_eq : ∀ c p, (∀ j, c ≠ (s j).1) → ψ (Sum.inr ⟨c, p⟩) = relabel σ k (Sum.inr ⟨c, p⟩)
  /-- The arcs of the second record are the slid ones. -/
  pair_slide : ∀ x, V.arcs.pair (ψ x) = ψ (U.arcs.pair x)
  /-- Off the sides regions go to regions. -/
  region_slide : ∀ x, (∀ j, x ≠ Sum.inr (s j) ∧
      x ≠ Sum.inr ⟨(s (j + 1)).1, (s (j + 1)).2 - 1⟩) → V.region (ψ x) = g (U.region x)
  /-- The outer regions correspond. -/
  base_eq : V.base none = g (U.base none)
  /-- The sides of closed curves correspond. -/
  sides_eq : ∀ l, V.sides (π l) = (U.sides l).map g
  /-- The left sides of closed curves correspond. -/
  left_eq : ∀ l, V.left (π l) = g (U.left l)

namespace IsSlide

variable {U V : OrientedTangleDiagram []} {s : Fin 3 → Σ _ : Fin U.numCrossings, Fin 4}
  {σ : Fin U.numCrossings ≃ Fin V.numCrossings} {k : Fin U.numCrossings → Fin 4}
  {π : Fin U.arcs.loops ≃ Fin V.arcs.loops}
  {ψ : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0 → ArcEnd (Fin V.numCrossings) (fun _ => 4) 0}
  {g : Fin U.regions → Fin V.regions}

/-- **The first record contains the triangle.** -/
theorem exists_subtangle (H : IsSlide U V s σ k π ψ g) : ∃ (h : Equiv.Perm (Fin 3)) (a b c : Bool)
    (S : Subtangle U (triangle h a b c)),
    ∀ (j : Fin 3) (t : Fin 4), S.dart ⟨(triangleSideStart j).1, (triangleSideStart j).2 + t⟩ =
      Sum.inr ⟨(s j).1, (s j).2 + t⟩ := by
  classical
  let E : Fin 3 ≃ Fin 3 :=
    Equiv.ofBijective _ ⟨injective_triangleSideStart_fst,
      Finite.surjective_of_injective injective_triangleSideStart_fst⟩
  let crossing : Fin 3 → Fin U.numCrossings := fun c => (s (E.symm c)).1
  let rot : Fin 3 → Fin 4 := fun c => (s (E.symm c)).2 - (triangleSideStart (E.symm c)).2
  let dart : (Σ _ : Fin 3, Fin 4) → ArcEnd (Fin U.numCrossings) (fun _ => 4) 0 :=
    fun y => Sum.inr ⟨crossing y.1, y.2 + rot y.1⟩
  have hE : ∀ j, E.symm (triangleSideStart j).1 = j := fun j => E.symm_apply_apply j
  have hdart : ∀ j t, dart ⟨(triangleSideStart j).1, (triangleSideStart j).2 + t⟩ =
      Sum.inr ⟨(s j).1, (s j).2 + t⟩ := fun j t => by
    show (Sum.inr ⟨(s (E.symm _)).1, _ + ((s (E.symm _)).2 - _)⟩ :
      ArcEnd (Fin U.numCrossings) (fun _ => 4) 0) = _
    rw [hE]
    exact congrArg (fun p : Fin 4 => (Sum.inr ⟨(s j).1, p⟩ :
      ArcEnd (Fin U.numCrossings) (fun _ => 4) 0))
      ((by decide : ∀ p q u : Fin 4, p + u + (q - p) = q + u) _ _ _)
  have hs0 : ∀ j, dart (triangleSideStart j) = Sum.inr (s j) := fun j => by
    simpa using hdart j 0
  have hs1 : ∀ j, dart ⟨(triangleSideStart j).1, (triangleSideStart j).2 - 1⟩ =
      Sum.inr ⟨(s j).1, (s j).2 - 1⟩ := fun j => by simpa [sub_eq_add_neg] using hdart j (-1)
  -- the heights
  let f : Fin 3 → Bool := fun c => U.oddOver (crossing c) != decide (rot c = 1 ∨ rot c = 3)
  have hf : ∀ j (t : Fin 4),
      (decide ((triangleSideStart j).2 + t = 1 ∨ (triangleSideStart j).2 + t = 3) ==
        f (triangleSideStart j).1) =
      (decide ((s j).2 + t = 1 ∨ (s j).2 + t = 3) == U.oddOver (s j).1) := fun j t => by
    have key : ∀ (p q u : Fin 4) (x : Bool), (decide (p + u = 1 ∨ p + u = 3) ==
        (x != decide (q - p = 1 ∨ q - p = 3))) = (decide (q + u = 1 ∨ q + u = 3) == x) := by decide
    simp only [f, crossing, rot, hE]
    exact key _ _ _ _
  obtain ⟨h, -, hh⟩ := exists_triangle_oddOver f <| by
    obtain ⟨j, h0, h1⟩ := H.exists_over
    refine ⟨j, ?_, ?_⟩
    · have := hf j 0
      simp only [add_zero] at this
      exact this.trans h0
    · have := hf (j + 1) (-1)
      simp only [← sub_eq_add_neg] at this
      exact this.trans h1
  -- the directions
  obtain ⟨a, b, c, habc⟩ := exists_triangle_start fun j => U.start (Sum.inr (s j))
  have hstart : ∀ y, U.start (dart y) = (triangle h a b c).start (Sum.inr y) := by
    let L := triangle h a b c
    have h0 : ∀ j, U.start (dart (triangleSideStart j)) = L.start (Sum.inr (triangleSideStart j)) :=
      fun j => by rw [hs0]; exact (habc j).symm
    have h1 : ∀ j, U.start (dart ⟨(triangleSideStart (j + 1)).1,
        (triangleSideStart (j + 1)).2 - 1⟩) = L.start (Sum.inr
          ⟨(triangleSideStart (j + 1)).1, (triangleSideStart (j + 1)).2 - 1⟩) := fun j => by
      rw [hs1, ← H.pair_side j, U.start_pair, ← hs0, h0, ← L.start_pair,
        pair_triangleSideStart h a b c j]
    have hopp : ∀ y : Σ _ : Fin 3, Fin 4, U.start (dart y) = L.start (Sum.inr y) →
        U.start (dart ⟨y.1, y.2 + 2⟩) = L.start (Sum.inr ⟨y.1, y.2 + 2⟩) := by
      intro y hy
      show U.start (Sum.inr ⟨crossing y.1, y.2 + 2 + rot y.1⟩) = _
      rw [add_right_comm]
      exact (U.start_opp _ _).trans ((congrArg (! ·) hy).trans (L.start_opp y.1 y.2).symm)
    intro y
    obtain ⟨j, rfl | rfl | rfl | rfl⟩ := triangle_dart_cases y
    · exact h0 j
    · exact h1 j
    · exact hopp _ (h0 j)
    · have := hopp _ (h1 j)
      rwa [show ∀ p : Fin 4, p - 1 + 2 = p + 1 from by decide] at this
  refine ⟨h, a, b, c, ⟨crossing, rot, ?_, fun y y' hy => ?_, fun c' => ?_, hstart,
    triangleSideStart 0, ?_, fun x hx => ?_, ?_, fun l => ?_⟩, hdart⟩
  · exact fun u v huv => E.symm.injective (H.corner_injective huv)
  · show U.arcs.pair (dart y) = dart y'
    obtain ⟨i, rfl | hi⟩ := (isSide_triangle_iff h a b c y).2 ⟨y', hy⟩
    · rw [pair_triangleSideStart] at hy
      rw [← Sum.inr_injective hy, hs0, hs1, H.pair_side]
    · obtain rfl : y' = triangleSideStart i :=
        Sum.inr_injective (hy.symm.trans ((congrArg (triangle h a b c).arcs.pair hi).symm.trans
          ((triangle h a b c).arcs.pair_pair _)))
      rw [pair_triangleSideStart] at hi
      rw [← Sum.inr_injective hi, hs0, hs1, ← H.pair_side, U.arcs.pair_pair]
  · show U.oddOver (crossing c') = _
    rw [show (triangle h a b c).oddOver c' = f c' from congrFun hh c']
    show _ = ((U.oddOver (crossing c') != decide (rot c' = 1 ∨ rot c' = 3)) != _)
    cases U.oddOver (crossing c') <;> cases decide (rot c' = 1 ∨ rot c' = 3) <;> rfl
  · show ∀ q : Fin 6, firstRegion (Sum.inl q) ≠ firstRegion (Sum.inr (triangleSideStart 0))
    decide +kernel
  · show U.region x ≠ U.region (dart (triangleSideStart 0))
    rw [hs0]
    intro he
    obtain ⟨j, rfl⟩ := H.region_inner x he
    exact hx _ _ (pair_triangleSideStart h a b c j) (hs0 j).symm
  · show U.base none ≠ U.region (dart (triangleSideStart 0))
    rw [hs0]
    exact H.base_ne
  · show U.region (dart (triangleSideStart 0)) ∉ U.sides l
    rw [hs0]
    exact H.sides_ne l

/-- **A slid triangle is a third move between relabelled records.** -/
theorem exists_act (H : IsSlide U V s σ k π ψ g) :
    ∃ (Z Z' : OrientedTangleDiagram []) (e : Fin Z.numCrossings ≃ Fin U.numCrossings)
      (r : Fin Z.numCrossings → Fin 4) (π₁ : Fin Z.arcs.loops ≃ Fin U.arcs.loops)
      (h₁ : Z.IsRelabelling U e r π₁) (e' : Fin Z'.numCrossings ≃ Fin V.numCrossings)
      (r' : Fin Z'.numCrossings → Fin 4) (π₂ : Fin Z'.arcs.loops ≃ Fin V.arcs.loops)
      (h₂ : Z'.IsRelabelling V e' r' π₂) (t : MovieStep Z Z'),
      t.toKnot.kind = .reidemeister ∧
      (∀ x y, t.toKnot.dart x y ↔
        dartOf (relabel σ k (Sum.inr ⟨(h₁.mapDart x).1, (h₁.mapDart x).2⟩)) = h₂.mapDart y) ∧
      (∀ n n', t.toKnot.loop n n' ↔ π (π₁ n) = π₂ n') ∧
      (∀ n y, ¬ t.toKnot.loopDart n y) ∧ ∀ x n', ¬ t.toKnot.dartLoop x n' := by
  classical
  obtain ⟨h, a, b, c, S, hS⟩ := H.exists_subtangle
  have hL := isCutShape_triangle h a b c
  let L := triangle h a b c
  let L' := triangle' h a b c
  let Φ := triangleTransfer h a b c
  have hs0 : ∀ j, S.dart (triangleSideStart j) = Sum.inr (s j) := fun j => by
    have := hS j 0
    simp only [add_zero] at this
    exact this
  have hs1 : ∀ j, S.dart ⟨(triangleSideStart j).1, (triangleSideStart j).2 - 1⟩ =
      Sum.inr ⟨(s j).1, (s j).2 - 1⟩ := fun j => by
    have := hS j (-1)
    simp only [← sub_eq_add_neg] at this
    exact this
  -- the second triangle in the second record
  let W : (Σ _ : Fin 3, Fin 4) → ArcEnd (Fin V.numCrossings) (fun _ => 4) 0 :=
    fun y => relabel σ k (S.dart y)
  have hrot : ∀ x, relabel σ k (rotPerm (Fin U.numCrossings) (fun _ => 4) 0 x) =
      rotPerm _ _ _ (relabel σ k x) := by
    rintro (q | ⟨i, p⟩)
    · exact q.elim0
    · show (Sum.inr ⟨σ i, finRotate 4 p + k i⟩ : ArcEnd (Fin V.numCrossings) (fun _ => 4) 0) =
        Sum.inr ⟨σ i, finRotate 4 (p + k i)⟩
      rw [finRotate_apply, finRotate_apply, add_right_comm]
  have hflip : ∀ y, W (triangleFlip y) = ψ (S.dart y) := by
    intro y
    obtain ⟨j, rfl | rfl | rfl | rfl⟩ := triangle_dart_cases y
    · exact (congrArg W (flip_sideStart j).1).trans ((congrArg (relabel σ k) (hS _ _)).trans
        ((H.slide_start j).symm.trans (congrArg ψ (hs0 j)).symm))
    · exact (congrArg W (flip_sideStart j).2.1).trans ((congrArg (relabel σ k) (hS _ _)).trans
        ((H.slide_end j).symm.trans (congrArg ψ (hs1 _)).symm))
    · exact (congrArg W (flip_sideStart j).2.2.1).trans ((congrArg (relabel σ k) (hs1 _)).trans
        ((H.slide_start_opp j).symm.trans (congrArg ψ (hS _ _)).symm))
    · exact (congrArg W (flip_sideStart j).2.2.2).trans ((congrArg (relabel σ k) (hs0 _)).trans
        ((H.slide_end_opp j).symm.trans (congrArg ψ (hS _ _)).symm))
  let Γ : (Σ _ : Fin 3, Fin 4) → Fin V.regions := fun y => V.region (W y)
  have hΓ : ∀ y y', secondRegion (Sum.inr y) = secondRegion (Sum.inr y') → Γ y = Γ y' := by
    have hstep : ∀ y, Γ (Sum.elim (fun _ => y) (fun z : Σ _ : Fin 3, Fin 4 => ⟨z.1, z.2 + 1⟩)
        (secondArc (Sum.inr y))) = Γ y := by
      intro y
      rcases hy : secondArc (Sum.inr y) with q | z
      · rfl
      obtain ⟨y₀, rfl⟩ := triangleFlip.surjective y
      have h2 : Sum.map id triangleFlip (L.arcs.pair (Sum.inr y₀)) = Sum.inr z :=
        (pair_triangleFlip h a b c (Sum.inr y₀)).symm.trans hy
      rcases h0 : L.arcs.pair (Sum.inr y₀) with q | z₀
      · rw [h0] at h2
        exact absurd h2 Sum.inl_ne_inr
      rw [h0] at h2
      have hp : V.arcs.pair (W (triangleFlip y₀)) = W z := by
        rw [hflip, H.pair_slide, S.pair_eq y₀ z₀ h0, ← Sum.inr_injective h2]
        exact (hflip z₀).symm
      show V.region (W ⟨z.1, z.2 + 1⟩) = V.region (W (triangleFlip y₀))
      rw [← V.isRegions.2.1 (W (triangleFlip y₀))]
      refine congrArg V.region ?_
      show relabel σ k (S.dart ⟨z.1, z.2 + 1⟩) = rotPerm _ _ _ (V.arcs.pair (W (triangleFlip y₀)))
      rw [hp, ← finRotate_apply]
      exact (congrArg (relabel σ k) (S.rotPerm_dart z.1 z.2).symm).trans (hrot _)
    intro y y' he
    obtain ⟨n, hn | hn⟩ := secondRegion_reach y y' he
    all_goals
      rw [← hn]
      clear hn
      induction (n : ℕ) with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        first
        | exact ih.trans (hstep _).symm
        | exact (hstep _).trans ih
  choose rep hrep using exists_secondRegion_eq
  let Φ' : L'.DartTransfer L :=
    ⟨Φ.dart.symm, fun z => by
      have hid : ∀ w : Fin 6 ⊕ (Σ _ : Fin 3, Fin 4),
          Sum.map id Φ.dart.symm (Sum.map id Φ.dart w) = w := by
        rintro (q | y)
        · rfl
        · exact congrArg Sum.inr (Φ.dart.symm_apply_apply y)
      obtain ⟨z, rfl⟩ : ∃ w, Sum.map id Φ.dart w = z := ⟨Sum.map id Φ.dart.symm z, by
        rcases z with q | y
        · rfl
        · exact congrArg Sum.inr (Φ.dart.apply_symm_apply y)⟩
      exact (congrArg L.arcs.pair (hid z)).trans
        ((hid _).symm.trans (congrArg (Sum.map id Φ.dart.symm) (Φ.pair_map z).symm)),
      Φ.loops_eq.symm⟩
  refine S.exists_act_transfer hL Φ Φ' (LocalStep.r3 h a b c) rfl (Equiv.refl (Fin 3))
    (fun _ => rfl) (fun _ => rfl)
    (fun c₀ p c₁ p' => sameEnd_triangle h a b c c₀ p c₁ p')
    (γ := fun ℓ : Fin 7 => Γ (rep ℓ)) hflip
    (fun c' p hc => H.slide_eq c' p fun l hl => hc ⟨(triangleSideStart l).1, ?_⟩)
    H.pair_slide H.start_eq H.oddOver_eq (fun x hx => H.region_slide x fun j => ⟨fun he => ?_,
      fun he => ?_⟩) H.base_eq H.sides_eq H.left_eq fun y => hΓ _ y (hrep _)
  · exact (Sigma.mk.inj (Sum.inr.inj (hs0 l))).1.trans hl.symm
  · exact hx ⟨_, _, pair_triangleSideStart h a b c j, he.trans (hs0 j).symm⟩
  · refine hx ⟨⟨(triangleSideStart (j + 1)).1, (triangleSideStart (j + 1)).2 - 1⟩,
      triangleSideStart j, ?_, he.trans (hs1 _).symm⟩
    rw [← pair_triangleSideStart h a b c j, (triangle h a b c).arcs.pair_pair]

end IsSlide

end BarNatan.OrientedTangleDiagram

end
