/-
Steps of movies from planar arc codes and directions.
-/
import Canon.Lemmas.BarNatan.ActEntryEquiv
import Canon.Lemmas.BarNatan.Flip.WiredStep

/-!
# A step from its parts

A planar arc code, tangle diagrams in its holes, two numberings of the regions and of the closed
curves, an elementary string interaction in the hole `0` and directions of all arcs give a step
of a movie, whose entries and relations are those without directions.  The numbers of ends of
the holes are given, so that the same parts can be directed in several ways.

## Main definitions and results

* `BarNatan.PlanarArcCode.placeLeft`: the sides on the left in a composite.
* `BarNatan.exists_act_of_directions`: the step.
-/

open CategoryTheory

namespace BarNatan

open ArcDiagram

namespace PlanarArcCode

variable {d : ℕ} {ks : Fin d → ℕ} (D : PlanarArcCode (Fin d) ks 0)
  (P : ∀ i, TangleDiagram (ks i))

/-- The region on the left of a closed curve of a composite, for given regions on the left of the
closed arcs of `D` and of the pieces and given directions `dir` of the arcs. -/
noncomputable def placeLeft {m : ℕ} (J : (Fin D.regions ⊕ Σ i, Fin (P i).regions) → Fin m)
    (ν : Fin (Fintype.card (D.toArcDiagram.SubstLoop fun i => (P i).arcs)) ≃
      D.toArcDiagram.SubstLoop fun i => (P i).arcs)
    (leftD : Fin D.toArcDiagram.loops → Fin D.regions)
    (leftP : ∀ i, Fin (P i).arcs.loops → Fin (P i).regions)
    (dir : SubstEnd (Fin d) ks 0 (fun i => Fin (P i).numCrossings) (fun _ _ => 4) → Bool)
    (l : Fin (D.toArcDiagram.subst fun i => (P i).arcs).loops) : Fin m :=
  Sum.elim (Sum.elim (fun l₀ => J (Sum.inl (leftD l₀)))
      fun y => J (Sum.inr ⟨y.1, leftP y.1 y.2⟩))
    (fun c => if dir c.1.out
      then J (D.placeRegion P (substArc D.toArcDiagram (fun i => (P i).arcs) c.1.out))
      else J (D.placeRegion P c.1.out))
    (((finSumFinEquiv (m := D.toArcDiagram.loops + ∑ i, (P i).arcs.loops)
      (n := Fintype.card (D.toArcDiagram.SubstLoop fun i => (P i).arcs))).symm.trans
      (Equiv.sumCongr ((finSumFinEquiv (m := D.toArcDiagram.loops)
        (n := ∑ i, (P i).arcs.loops)).symm.trans
        (Equiv.sumCongr (Equiv.refl _) finSigmaFinEquiv.symm)) ν)) l)

/-- The record with the regions and sides of a composite. -/
noncomputable abbrev placeTangle {m : ℕ}
    (J : (Fin D.regions ⊕ Σ i, Fin (P i).regions) → Fin m)
    (ν : Fin (Fintype.card (D.toArcDiagram.SubstLoop fun i => (P i).arcs)) ≃
      D.toArcDiagram.SubstLoop fun i => (P i).arcs)
    (hreg : ((D.toArcDiagram.subst fun i => (P i).arcs).reindex finSigmaFinEquiv).IsRegions m
      (Sum.elim (fun q => J (Sum.inl (D.region (Sum.inl q))))
        fun y => J (Sum.inr ⟨(finSigmaFinEquiv.symm y.1).1,
          (P (finSigmaFinEquiv.symm y.1).1).region
            (Sum.inr ⟨(finSigmaFinEquiv.symm y.1).2, y.2⟩)⟩))
      (fun c => c.elim (J (Sum.inl (D.base none)))
        fun c => J (Sum.inr ⟨(finSigmaFinEquiv.symm c).1,
          (P (finSigmaFinEquiv.symm c).1).base (some (finSigmaFinEquiv.symm c).2)⟩))
      (D.placeSides P J ν)) : TangleDiagram 0 where
  numCrossings := ∑ i, (P i).numCrossings
  arcs := (D.toArcDiagram.subst fun i => (P i).arcs).reindex finSigmaFinEquiv
  oddOver := fun c => (P (finSigmaFinEquiv.symm c).1).oddOver (finSigmaFinEquiv.symm c).2
  regions := m
  region := Sum.elim (fun q => J (Sum.inl (D.region (Sum.inl q))))
    fun y => J (Sum.inr ⟨(finSigmaFinEquiv.symm y.1).1,
      (P (finSigmaFinEquiv.symm y.1).1).region
        (Sum.inr ⟨(finSigmaFinEquiv.symm y.1).2, y.2⟩)⟩)
  base := fun c => c.elim (J (Sum.inl (D.base none)))
    fun c => J (Sum.inr ⟨(finSigmaFinEquiv.symm c).1,
      (P (finSigmaFinEquiv.symm c).1).base (some (finSigmaFinEquiv.symm c).2)⟩)
  sides := D.placeSides P J ν
  isRegions := hreg

/-- The numberings that glue the regions of a composite along the seams. -/
def IsPlaceGluing {m : ℕ} (J : (Fin D.regions ⊕ Σ i, Fin (P i).regions) → Fin m) : Prop :=
  Function.Surjective J ∧
  (∀ i p, J (Sum.inl (D.region (Sum.inr ⟨i, p⟩))) =
    J (Sum.inr ⟨i, (P i).region (rotPerm (Fin (P i).numCrossings) _ (ks i) (Sum.inl p))⟩)) ∧
  (∀ i, J (Sum.inl (D.base (some i))) = J (Sum.inr ⟨i, (P i).base none⟩)) ∧
  ∀ f : (Fin D.regions ⊕ Σ i, Fin (P i).regions) → Bool,
    (∀ i p, f (Sum.inl (D.region (Sum.inr ⟨i, p⟩))) =
      f (Sum.inr ⟨i, (P i).region (rotPerm (Fin (P i).numCrossings) _ (ks i) (Sum.inl p))⟩)) →
    (∀ i, f (Sum.inl (D.base (some i))) = f (Sum.inr ⟨i, (P i).base none⟩)) →
    ∀ a b, J a = J b → f a = f b

end PlanarArcCode

/-- A tangle diagram with the sides written in another way. -/
theorem TangleDiagram.eq_of_sides {k : ℕ} (T : TangleDiagram k)
    {sides : Fin T.arcs.loops → Sym2 (Fin T.regions)} (e : T.sides = sides) (h) :
    T = { T with sides := sides, isRegions := h } := by
  subst e
  rfl

/-- Records with equal diagrams, directions and left sides are equal. -/
theorem OrientedTangleDiagram.eq_mk {s : List Bool} (X : OrientedTangleDiagram s)
    {T : TangleDiagram s.length} (h : X.toTangleDiagram = T)
    {start : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length → Bool}
    {left : Fin T.arcs.loops → Fin T.regions} (h₁ h₂ h₃ h₄)
    (hs : HEq X.start start) (hl : HEq X.left left) :
    X = OrientedTangleDiagram.mk T start h₁ h₂ h₃ left h₄ := by
  obtain ⟨T', s', a, b, c, l', e⟩ := X
  subst h
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hl
  rfl

variable {d : ℕ}

/-- **A step from its parts.**  The conditions say that `dir`, `dir'` direct all arcs of the two
composites, alike outside the hole `0`, as the strings and the interaction do. -/
theorem exists_act_of_directions {ks : Fin (d + 1) → ℕ} {s₁ : List Bool}
    {ss₁ : Fin d → List Bool} (hks : ∀ j, (withActiveString s₁ ss₁ j).length = ks j)
    (D : PlanarArcCode (Fin (d + 1)) ks 0) (P P' : ∀ j, TangleDiagram (ks j))
    (R : ∀ j : Fin d, TangleDiagram (ks j.succ)) (hR : ∀ j, P j.succ = R j)
    (hR' : ∀ j, P' j.succ = R j)
    {L₁ L₁' : OrientedTangleDiagram s₁} (σ₁ : LocalStep L₁ L₁')
    (hL : HEq L₁.toTangleDiagram (P 0)) (hL' : HEq L₁'.toTangleDiagram (P' 0))
    {f : ∀ (b : (P 0).State) (b' : (P' 0).State),
      Cob3l.of ((P 0).smoothing b) ⟶ Cob3l.of ((P' 0).smoothing b')} (hf : HEq σ₁.entry f)
    {δ : ∀ (j : Fin d) (b : (P j.succ).State) (b' : (P' j.succ).State),
      Cob3l.of ((P j.succ).smoothing b) ⟶ Cob3l.of ((P' j.succ).smoothing b')}
    (hδ : ∀ j, HEq (δ j) (cubeDelta fun u => Cob3l.of ((R j).smoothing u)))
    {m : ℕ} (J : (Fin D.regions ⊕ Σ i, Fin (P i).regions) → Fin m)
    (ν : Fin (Fintype.card (D.toArcDiagram.SubstLoop fun i => (P i).arcs)) ≃
      D.toArcDiagram.SubstLoop fun i => (P i).arcs)
    (hJ : D.IsPlaceGluing P J) (hreg)
    {m' : ℕ} (J' : (Fin D.regions ⊕ Σ i, Fin (P' i).regions) → Fin m')
    (ν' : Fin (Fintype.card (D.toArcDiagram.SubstLoop fun i => (P' i).arcs)) ≃
      D.toArcDiagram.SubstLoop fun i => (P' i).arcs)
    (hJ' : D.IsPlaceGluing P' J') (hreg')
    (leftD : Fin D.toArcDiagram.loops → Fin D.regions) (hleftD : ∀ l, leftD l ∈ D.sides l)
    (st : ∀ j, ArcEnd (Fin (R j).numCrossings) (fun _ => 4) (ks j.succ) → Bool)
    (leftR : ∀ j, Fin (R j).arcs.loops → Fin (R j).regions)
    (hleftR : ∀ j l, leftR j l ∈ (R j).sides l)
    (hst : ∀ j, (∀ x, st j ((R j).arcs.pair x) = !st j x) ∧
      ∀ c p, st j (Sum.inr ⟨c, p + 2⟩) = !st j (Sum.inr ⟨c, p⟩))
    (dir : SubstEnd (Fin (d + 1)) ks 0 (fun i => Fin (P i).numCrossings) (fun _ _ => 4) → Bool)
    (dir' : SubstEnd (Fin (d + 1)) ks 0 (fun i => Fin (P' i).numCrossings) (fun _ _ => 4) → Bool)
    (hdirD : ∀ x, dir (Sum.inl (D.toArcDiagram.pair x)) = !dir (Sum.inl x))
    (hdirI : ∀ i p, dir (Sum.inl (Sum.inr ⟨i, p⟩)) =
      !(withActiveString s₁ ss₁ i).get (Fin.cast (hks i).symm p))
    (hdir'I : ∀ i p, dir' (Sum.inl (Sum.inr ⟨i, p⟩)) =
      !(withActiveString s₁ ss₁ i).get (Fin.cast (hks i).symm p))
    (hdir0 : HEq (fun x => dir (Sum.inr ⟨0, x⟩)) L₁.start)
    (hdir'0 : HEq (fun x => dir' (Sum.inr ⟨0, x⟩)) L₁'.start)
    (hdirR : ∀ j, HEq (fun x => dir (Sum.inr ⟨j.succ, x⟩)) (st j))
    (hdir'R : ∀ j, HEq (fun x => dir' (Sum.inr ⟨j.succ, x⟩)) (st j))
    (hstI : ∀ j p, st j (Sum.inl p) = (ss₁ j).get (Fin.cast (hks j.succ).symm p))
    (leftP : ∀ i, Fin (P i).arcs.loops → Fin (P i).regions)
    (leftP' : ∀ i, Fin (P' i).arcs.loops → Fin (P' i).regions)
    (hl0 : HEq (leftP 0) L₁.left) (hl0' : HEq (leftP' 0) L₁'.left)
    (hlR : ∀ j, HEq (leftP j.succ) (leftR j)) (hlR' : ∀ j, HEq (leftP' j.succ) (leftR j))
    {startX : ArcEnd (Fin (∑ i, (P i).numCrossings)) (fun _ => 4) 0 → Bool}
    (hX₁ hX₂ hX₃ hX₄)
    (hstartX : ∀ y, startX (Sum.inr y) = dir (Sum.inr ⟨(finSigmaFinEquiv.symm y.1).1,
      Sum.inr ⟨(finSigmaFinEquiv.symm y.1).2, y.2⟩⟩))
    {startY : ArcEnd (Fin (∑ i, (P' i).numCrossings)) (fun _ => 4) 0 → Bool}
    (hY₁ hY₂ hY₃ hY₄)
    (hstartY : ∀ y, startY (Sum.inr y) = dir' (Sum.inr ⟨(finSigmaFinEquiv.symm y.1).1,
      Sum.inr ⟨(finSigmaFinEquiv.symm y.1).2, y.2⟩⟩)) :
    ∃ σ : MovieStep
      (OrientedTangleDiagram.mk (s := []) (D.placeTangle P J ν hreg) startX hX₁ hX₂ hX₃
        (D.placeLeft P J ν leftD leftP dir) hX₄)
      (OrientedTangleDiagram.mk (s := []) (D.placeTangle P' J' ν' hreg') startY hY₁ hY₂ hY₃
        (D.placeLeft P' J' ν' leftD leftP' dir') hY₄),
      (∀ a a', σ.entry a a' = D.toArcDiagram.wiredEntry P P' ν ν' D.isRegions.1 f δ
        (L₁.numNegative + L₁'.numNegative) a a') ∧
      σ.toKnot = (σ₁.kind, keptDart P P', D.toArcDiagram.keptLoop P P' ν ν',
        D.toArcDiagram.LoopOnStrand P P' ν (decide (σ₁.kind = .reidemeister)),
        fun x n' => D.toArcDiagram.LoopOnStrand P' P ν'
          (decide (σ₁.kind = .reidemeister)) n' x) ∧
      ∃ n, (OrientedTangleDiagram.mk (s := []) (D.placeTangle P J ν hreg) startX hX₁ hX₂ hX₃
          (D.placeLeft P J ν leftD leftP dir) hX₄).numNegative = L₁.numNegative + n ∧
        (OrientedTangleDiagram.mk (s := []) (D.placeTangle P' J' ν' hreg') startY hY₁ hY₂ hY₃
          (D.placeLeft P' J' ν' leftD leftP' dir') hY₄).numNegative = L₁'.numNegative + n := by
  obtain rfl : (fun j => (withActiveString s₁ ss₁ j).length) = ks := funext hks
  have hp : ∀ j x, st j ((R j).arcs.pair x) = !st j x := fun j => (hst j).1
  let T₁ : ∀ j, OrientedTangleDiagram (ss₁ j) := fun j =>
    { toTangleDiagram := R j
      start := st j
      start_pair := hp j
      start_opp := (hst j).2
      start_outer := fun q => hstI j q
      left := leftR j
      left_mem := hleftR j }
  obtain rfl : pieces L₁ T₁ = P :=
    funext (Fin.cases (eq_of_heq hL) fun j => (hR j).symm)
  obtain rfl : pieces L₁' T₁ = P' :=
    funext (Fin.cases (eq_of_heq hL') fun j => (hR' j).symm)
  obtain rfl := eq_of_heq hf
  obtain rfl : (fun j => cubeDelta fun u => Cob3l.of ((T₁ j).smoothing u)) = δ :=
    funext fun j => (eq_of_heq (hδ j)).symm
  have hor : D.toArcDiagram.IsOrientedBy (withActiveString s₁ ss₁) ([] : List Bool) := by
    have key : ∀ x, dir (Sum.inl x) = isStart (withActiveString s₁ ss₁) ([] : List Bool) x := by
      rintro (q | ⟨i, p⟩)
      · exact q.elim0
      · exact hdirI i p
    intro x
    rw [← key, ← key]
    exact hdirD x
  let D₁ : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₁ ss₁) [] :=
    OrientedPlanarArcCode.mk D leftD hleftD hor
  have hall : ∀ (L : OrientedTangleDiagram s₁)
      (g : SubstEnd (Fin (d + 1)) (fun j => (withActiveString s₁ ss₁ j).length) 0
        (fun i => Fin (pieces L T₁ i).numCrossings) (fun _ _ => 4) → Bool),
      (∀ i p, g (Sum.inl (Sum.inr ⟨i, p⟩)) = !(withActiveString s₁ ss₁ i).get p) →
      HEq (fun x => g (Sum.inr ⟨0, x⟩)) L.start →
      (∀ j, HEq (fun x => g (Sum.inr ⟨j.succ, x⟩)) (st j)) →
      g = Sum.elim (isStart (withActiveString s₁ ss₁) ([] : List Bool))
        (Sigma.uncurry fun i => (withActive L T₁ i).start) := by
    intro L g h1 h2 h3
    funext z
    rcases z with (q | ⟨i, p⟩) | ⟨i, x⟩
    · exact q.elim0
    · exact h1 i p
    · refine Fin.cases (motive := fun i => ∀ x, g (Sum.inr ⟨i, x⟩) = (withActive L T₁ i).start x)
        (congrFun (eq_of_heq h2)) (fun j => congrFun (eq_of_heq (h3 j))) i x
  have hd := hall L₁ dir hdirI hdir0 hdirR
  have hd' := hall L₁' dir' hdir'I hdir'0 hdir'R
  have hl : leftP = fun i => (withActive L₁ T₁ i).left :=
    funext (Fin.cases (eq_of_heq hl0) fun j => eq_of_heq (hlR j))
  have hl' : leftP' = fun i => (withActive L₁' T₁ i).left :=
    funext (Fin.cases (eq_of_heq hl0') fun j => eq_of_heq (hlR' j))
  have hleft : ∀ (L : OrientedTangleDiagram s₁) {m : ℕ}
      (J : D₁.PieceRegion (withActive L T₁) → Fin m)
      (ν : Fin (Fintype.card (D₁.SeamLoop (withActive L T₁))) ≃ D₁.SeamLoop (withActive L T₁))
      (h : D₁.IsRegionGluing (withActive L T₁) J),
      OrientedPlanarArcCode.compositeLeft h ν =
        D.placeLeft (pieces L T₁) J ν leftD (fun i => (withActive L T₁ i).left)
          (Sum.elim (isStart (withActiveString s₁ ss₁) ([] : List Bool))
            (Sigma.uncurry fun i => (withActive L T₁ i).start)) := by
    intro L m J ν h
    funext l
    unfold OrientedPlanarArcCode.compositeLeft PlanarArcCode.placeLeft
    change Sum.elim _ _ _ = Sum.elim _ _ (D₁.loopKind (withActive L T₁) ν l)
    rcases D₁.loopKind (withActive L T₁) ν l with (l₀ | y) | c
    · rfl
    · rfl
    · change (OrientedPlanarArcCode.seamCrossing h c).2 = _
      have hc : OrientedPlanarArcCode.seamCrossing h c = D₁.arcSides _ J c.1.out := by
        unfold OrientedPlanarArcCode.seamCrossing
        conv_lhs => rw [← Quotient.out_eq c.1]
        rfl
      rw [hc]
      exact apply_ite Prod.snd _ _ _
  have eX := OrientedTangleDiagram.eq_mk (D₁.composite (withActive L₁ T₁) J ν hJ)
    (T := D.placeTangle (pieces L₁ T₁) J ν hreg)
    (TangleDiagram.eq_of_sides (D₁.composite (withActive L₁ T₁) J ν hJ).toTangleDiagram
      (OrientedPlanarArcCode.compositeSides_eq_placeSides (D := D₁)
        (T := withActive L₁ T₁) hJ ν) hreg)
    hX₁ hX₂ hX₃ hX₄ (heq_of_eq (funext fun x => by
      rcases x with q | y
      · exact q.elim0
      · exact ((hstartX y).trans (congrFun hd _)).symm))
    (heq_of_eq ((hleft L₁ J ν hJ).trans (by rw [hd, hl])))
  have eY := OrientedTangleDiagram.eq_mk (D₁.composite (withActive L₁' T₁) J' ν' hJ')
    (T := D.placeTangle (pieces L₁' T₁) J' ν' hreg')
    (TangleDiagram.eq_of_sides (D₁.composite (withActive L₁' T₁) J' ν' hJ').toTangleDiagram
      (OrientedPlanarArcCode.compositeSides_eq_placeSides (D := D₁)
        (T := withActive L₁' T₁) hJ' ν') hreg')
    hY₁ hY₂ hY₃ hY₄ (heq_of_eq (funext fun x => by
      rcases x with q | y
      · exact q.elim0
      · exact ((hstartY y).trans (congrFun hd' _)).symm))
    (heq_of_eq ((hleft L₁' J' ν' hJ').trans (by rw [hd', hl'])))
  have key : ∀ {A B A' B' : OrientedTangleDiagram []} (σ : MovieStep A B) (hA : A = A')
      (hB : B = B') (entryGoal : ∀ (a : A'.State) (a' : B'.State),
        Cob3l.of (A'.smoothing a) ⟶ Cob3l.of (B'.smoothing a'))
      (knotGoal : Knot.MovieStep A'.toCode B'.toCode),
      HEq σ.entry entryGoal → HEq σ.toKnot knotGoal → ∀ p q : ℕ,
      (∃ n, A.numNegative = p + n ∧ B.numNegative = q + n) →
      ∃ τ : MovieStep A' B', (∀ a a', τ.entry a a' = entryGoal a a') ∧ τ.toKnot = knotGoal ∧
        ∃ n, A'.numNegative = p + n ∧ B'.numNegative = q + n := by
    rintro A B A' B' σ rfl rfl e k he hk p q hn
    exact ⟨σ, fun a a' => by rw [eq_of_heq he], eq_of_heq hk, hn⟩
  refine key (MovieStep.act D₁ σ₁ T₁ J ν hJ J' ν' hJ') eX eY _ _ (heq_of_eq ?_) (heq_of_eq ?_) _ _
    ⟨_, D₁.numNegative_composite_withActive T₁ J ν hJ,
      D₁.numNegative_composite_withActive T₁ J' ν' hJ'⟩
  · funext a a'
    exact (D₁.actEntry_eq σ₁.entry T₁ J ν hJ J' ν' hJ' a a').trans
      (congrFun (congrFun (wireActEntry_eq_wiredEntry D.toArcDiagram L₁ L₁' T₁ ν ν' D.isRegions.1
        σ₁.entry) a) a')
  · show (σ₁.kind, actDart L₁ L₁' T₁, actLoop D.toArcDiagram L₁ L₁' T₁ ν ν', _, _) = _
    rw [actDart_eq_keptDart, actLoop_eq_keptLoop]
    rfl

end BarNatan
