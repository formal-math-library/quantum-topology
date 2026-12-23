/-
The names that a Reidemeister move keeps, told by the curves that it keeps.
-/
import Canon.Lemmas.BarNatan.Assembly.StepCurves
import Canon.Lemmas.BarNatan.Flip.Outside
import Canon.Lemmas.BarNatan.PlanarMapComp
import Canon.Lemmas.Knot.Cobordism.StepReverse

/-!
# Names told by curves

A step between codes of link diagrams tells which darts and which closed curves become which.  At a
Reidemeister move that makes all crossings of its disk, or removes them, the curves with a common
part outside this disk tell all this.

## Main definitions and results

* `BarNatan.OrientedTangleDiagram.SameComponent`: two curves lie on one component.
* `BarNatan.stepOfCurves`: the step between codes that a relation of curves tells.
* `BarNatan.onStrand_true_iff`: the components of a composite diagram.
* `BarNatan.toKnot_act_eq`: the step that underlies a Reidemeister move.
-/

namespace BarNatan

open ArcDiagram

namespace OrientedTangleDiagram

variable {s : List Bool} (X : OrientedTangleDiagram s)

/-- Two curves lie on one component of the diagram: what holds for one of them holds for the other
one, if it does not change where a strand runs straight through a crossing. -/
def SameComponent (c c' : X.Strand) : Prop :=
  ∀ f : X.Strand → Prop, (∀ (q : Fin X.numCrossings) (p : Fin 4),
    f (Curves.thru (Sum.inr ⟨q, p + 2⟩)) ↔ f (Curves.thru (Sum.inr ⟨q, p⟩))) → (f c ↔ f c')

theorem not_sameComponent_closed (l : Fin X.arcs.loops) (x) :
    ¬ X.SameComponent (Curves.closed l) (Curves.thru x) := fun h =>
  Curves.closed_ne_thru l x ((h (Curves.closed l = ·) fun _ _ =>
    iff_of_false (Curves.closed_ne_thru _ _) (Curves.closed_ne_thru _ _)).1 rfl)

end OrientedTangleDiagram

/-- The step between codes of a Reidemeister move, told by the relation `K` between the curves
before and after it.  A closed curve and a dart are related if `K` relates the closed curve to a
part of the component of the dart. -/
def stepOfCurves {X Y : OrientedTangleDiagram []} (K : X.Strand → Y.Strand → Prop) :
    Knot.MovieStep X.toCode Y.toCode :=
  (.reidemeister,
    fun x y => K (Curves.thru (Sum.inr ⟨x.1, x.2⟩)) (Curves.thru (Sum.inr ⟨y.1, y.2⟩)) ∧
      Y.toCode.2.out y = X.toCode.2.out x,
    fun l l' => K (Curves.closed l) (Curves.closed l'),
    fun l y => ∃ c, K (Curves.closed l) c ∧ Y.SameComponent c (Curves.thru (Sum.inr ⟨y.1, y.2⟩)),
    fun x l' => ∃ c, K c (Curves.closed l') ∧ X.SameComponent c (Curves.thru (Sum.inr ⟨x.1, x.2⟩)))

section Strands

variable {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
  (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)

/-- The curve through a dart. -/
theorem OrientedPlanarArcCode.curveAt_dart (i : Fin d) (c : Fin (T i).numCrossings) (p : Fin 4) :
    (D.compositeJoint T J ν hJ).curveAt (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩) =
      Curves.thru (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩) :=
  (D.compositeAssembly T J ν hJ).inner_dart i c p

theorem OrientedPlanarArcCode.curveSetoid_of_curveAt_eq {z w}
    (h : (D.compositeJoint T J ν hJ).curveAt z = (D.compositeJoint T J ν hJ).curveAt w) :
    (curveSetoid (substArc_involutive D.toArcDiagram fun i => (T i).arcs)
      substSeam_involutive).r z w := by
  rcases (D.compositeJoint T J ν hJ).curveAt_cases w with ⟨y, hw, h'⟩ | ⟨γ, hw, h'⟩
  · exact Setoid.trans' _ (((D.compositeJoint T J ν hJ).curveAt_eq_thru_iff z
      (D.composite T J ν hJ).arcs.pair_pair y).1 (h.trans h')) (Setoid.symm' _ hw)
  · obtain ⟨γ', h1, hz⟩ := ((D.compositeJoint T J ν hJ).curveAt_eq_closed_iff z _).1 (h.trans h')
    obtain rfl : γ = γ' := Sum.inr_injective ((Equiv.symm_apply_apply _ _).symm.trans h1)
    exact Quotient.exact (hz.trans hw.symm)

/-- **The components of a composite diagram.** -/
theorem OrientedPlanarArcCode.onStrand_true_iff (z w) :
    D.toArcDiagram.OnStrand (fun i => (T i).toTangleDiagram) true z w ↔
      (D.composite T J ν hJ).SameComponent ((D.compositeJoint T J ν hJ).curveAt z)
        ((D.compositeJoint T J ν hJ).curveAt w) := by
  constructor
  · intro h f hf
    refine Iff.of_eq (curveSetoid_eq_of_forall _ _
      (fun z => f ((D.compositeJoint T J ν hJ).curveAt z))
      (fun z => congrArg f ((D.compositeJoint T J ν hJ).curveAt_arc z)) ?_ h)
    rintro (z | ⟨i, p | ⟨c, p⟩⟩)
    · exact congrArg f ((D.compositeJoint T J ν hJ).curveAt_seam (Sum.inl z))
    · exact congrArg f ((D.compositeJoint T J ν hJ).curveAt_seam (Sum.inr ⟨i, Sum.inl p⟩))
    · refine propext ?_
      show f ((D.compositeJoint T J ν hJ).curveAt (Sum.inr ⟨i, Sum.inr ⟨c, p + 2⟩⟩)) ↔ _
      rw [D.curveAt_dart, D.curveAt_dart]
      exact hf _ p
  · have seam : ∀ x, D.toArcDiagram.OnStrand (fun i => (T i).toTangleDiagram) true
        (strandSeam (fun i => (T i).toTangleDiagram) true x) x := fun x => curveSetoid_seam _ _ x
    have hs : ∀ {x y}, (curveSetoid (substArc_involutive D.toArcDiagram fun i => (T i).arcs)
        substSeam_involutive).r x y →
        D.toArcDiagram.OnStrand (fun i => (T i).toTangleDiagram) true x y := fun {x y} h =>
      Quotient.exact (curveSetoid_eq_of_forall _ _ (Quotient.mk (curveSetoid
        (substArc_involutive D.toArcDiagram fun i => (T i).arcs) (strandSeam_involutive _ true)))
        (fun x => Quotient.sound (curveSetoid_arc _ _ x)) (by
          rintro (z | ⟨i, p | y⟩)
          · exact Quotient.sound (seam (Sum.inl z))
          · exact Quotient.sound (seam (Sum.inr ⟨i, Sum.inl p⟩))
          · rfl) h)
    intro h
    obtain ⟨w', h1, h2⟩ := (h (fun c => ∃ w', (D.compositeJoint T J ν hJ).curveAt w' = c ∧
      D.toArcDiagram.OnStrand (fun i => (T i).toTangleDiagram) true z w') fun q p => by
        obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective q
        have key : ∀ p, (∃ w', (D.compositeJoint T J ν hJ).curveAt w' =
            Curves.thru (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩) ∧
              D.toArcDiagram.OnStrand (fun i => (T i).toTangleDiagram) true z w') ↔
            D.toArcDiagram.OnStrand (fun i => (T i).toTangleDiagram) true z
              (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩) := fun p => by
          refine ⟨?_, fun h => ⟨_, D.curveAt_dart T J ν hJ i c p, h⟩⟩
          rintro ⟨w', h1, h2⟩
          exact Setoid.trans' _ h2 (hs (D.curveSetoid_of_curveAt_eq T J ν hJ
            (h1.trans (D.curveAt_dart T J ν hJ i c p).symm)))
        have e := seam (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩)
        rw [key, key]
        exact ⟨fun h => Setoid.trans' _ h e, fun h => Setoid.trans' _ h (Setoid.symm' _ e)⟩).1
      ⟨z, rfl, Setoid.refl' _ z⟩
    exact Setoid.trans' _ h2 (hs (D.curveSetoid_of_curveAt_eq T J ν hJ h1))

end Strands

section Names

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- Common parts of curves, seen backwards. -/
theorem OrientedPlanarArcCode.share_swap {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    (D : OrientedPlanarArcCode (Fin d) ss s) {T T' : ∀ i, OrientedTangleDiagram (ss i)}
    {ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T}
    {ν' : Fin (Fintype.card (D.SeamLoop T')) ≃ D.SeamLoop T'}
    {R : ∀ i, (T i).arcs.Mark → (T' i).arcs.Mark → Prop}
    {R' : ∀ i, (T' i).arcs.Mark → (T i).arcs.Mark → Prop} (h : ∀ i c c', R' i c' c ↔ R i c c')
    (u u') : D.Share ν' ν R' u' u ↔ D.Share ν ν' R u u' :=
  or_congr (exists_congr fun _ => and_comm) (exists_congr fun i => exists_comm.trans
    (exists_congr fun c => exists_congr fun c' => and_congr (h i c c') and_comm))

/-- The closed curves that persist are those with a common part outside the hole, if the strands in
the hole end at crossings. -/
theorem share_closed_iff (hL : ∀ q, ∃ y, L.arcs.pair (Sum.inl q) = Sum.inr y)
    (n : Fin (D.toArcDiagram.subst fun i => (withActive L T i).arcs).loops)
    (n' : Fin (D.toArcDiagram.subst fun i => (withActive L' T i).arcs).loops) :
    D.Share ν ν' (Fin.cases (fun _ _ => False) fun _ => Eq) (Sum.inr n) (Sum.inr n') ↔
      actLoop D.toArcDiagram L L' T ν ν' n n' := by
  constructor
  · have through : ∀ z : ArcEnd (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) 0,
        D.Through ν (Sum.inl z) (Sum.inr n) → D.Through ν' (Sum.inl z) (Sum.inr n') →
          actLoop D.toArcDiagram L L' T ν ν' n n' := by
      rintro z ⟨γ, h, e⟩ ⟨γ', h', e'⟩
      rw [← Equiv.eq_symm_apply] at h h'
      refine Or.inr (Or.inr ⟨ν.symm γ, ν'.symm γ', z, congrArg Fin.val h, congrArg Fin.val h',
        e.trans (congrArg Subtype.val (ν.apply_symm_apply γ).symm),
        e'.trans (congrArg Subtype.val (ν'.apply_symm_apply γ').symm), fun p hp => ?_⟩)
      rw [ν.apply_symm_apply] at hp
      obtain ⟨y, hy⟩ := hL p
      have key : ∀ x, L.arcs.pair (Sum.inl p) = x → Quotient.mk (curveSetoid (substArc_involutive
          D.toArcDiagram fun i => (withActive L T i).arcs) substSeam_involutive)
            (Sum.inr ⟨0, x⟩ : ActEnd L T) = γ.1 := by
        rintro _ rfl
        exact (Quotient.sound (Setoid.trans' _
          (curveSetoid_arc _ _ (Sum.inr ⟨0, Sum.inl p⟩ : ActEnd L T))
          (curveSetoid_seam _ _ (Sum.inl (Sum.inr ⟨0, p⟩) : ActEnd L T)))).trans hp
      exact absurd rfl (γ.2 _ (key _ hy))
    rintro (⟨z | l, h, h'⟩ | ⟨i, c, c', hc, h, h'⟩)
    · exact through z h h'
    · obtain rfl := Sum.inr_injective h
      obtain rfl := Sum.inr_injective h'
      exact Or.inl ⟨l.2, rfl⟩
    · revert c c'
      refine Fin.cases (fun _ _ h => h.elim) (fun j => ?_) i
      rintro ((p | x) | l) _ rfl h h'
      · obtain ⟨γ, h, e⟩ := h
        obtain ⟨γ', h', e'⟩ := h'
        exact through (Sum.inr ⟨j.succ, p⟩)
          ⟨γ, h, (Quotient.sound (curveSetoid_seam _ _ _)).trans e⟩
          ⟨γ', h', (Quotient.sound (curveSetoid_seam _ _ _)).trans e'⟩
      · obtain ⟨γ, -, e⟩ := h
        exact absurd rfl (γ.2 _ e)
      · obtain rfl := Sum.inr_injective h
        obtain rfl := Sum.inr_injective h'
        exact Or.inr (Or.inl ⟨j, l, rfl, rfl⟩)
  · rintro (⟨h, h'⟩ | ⟨j, l, h, h'⟩ | ⟨q, q', z, h, h', e, e', -⟩)
    · exact Or.inl ⟨Sum.inr ⟨n, h⟩, rfl, congrArg Sum.inr (Fin.ext h')⟩
    · exact Or.inr ⟨j.succ, Sum.inr l, Sum.inr l, rfl, congrArg Sum.inr (Fin.ext h),
        congrArg Sum.inr (Fin.ext h')⟩
    · refine Or.inl ⟨Sum.inl z, ⟨ν q, ?_, e⟩, ν' q', ?_, e'⟩
      · rw [← Equiv.eq_symm_apply]
        exact Fin.ext (h.trans (congrArg _ (congrArg Fin.val (ν.symm_apply_apply q).symm)))
      · rw [← Equiv.eq_symm_apply]
        exact Fin.ext (h'.trans (congrArg _ (congrArg Fin.val (ν'.symm_apply_apply q').symm)))

/-- A dart that persists does so backwards. -/
theorem actDart_swap {T : ∀ j, OrientedTangleDiagram (ss j)}
    {y : Fin (∑ j, (pieces L' T j).numCrossings) × ZMod 4}
    {x : Fin (∑ j, (pieces L T j).numCrossings) × ZMod 4} (h : actDart L' L T y x) :
    actDart L L' T x y := by
  rcases h with ⟨j, c, h1, h2, h3⟩ | ⟨c, c', h1, h2, q, q', e1, e2, e3, e4⟩
  · exact Or.inl ⟨j, c, h2, h1, h3.symm⟩
  · exact Or.inr ⟨c', c, h2, h1, q, q', e2, e1, e4, e3⟩

/-- A dart persists if its curve has a part outside the hole in common with the curve of a dart of
the same direction, and with no other curve. -/
theorem share_dart_iff (hL : L.numCrossings = 0)
    (x : (D.composite (withActive L T) J ν hJ).toCode.1.Dart)
    (y : (D.composite (withActive L' T) J' ν' hJ').toCode.1.Dart)
    (hx : ∀ c c', D.Share ν ν' (Fin.cases (fun _ _ => False) fun _ => Eq)
      (Sum.inl (Sum.inr ⟨x.1, x.2⟩)) c → D.Share ν ν' (Fin.cases (fun _ _ => False) fun _ => Eq)
      (Sum.inl (Sum.inr ⟨x.1, x.2⟩)) c' → (D.composite (withActive L' T) J' ν' hJ').curve c =
        (D.composite (withActive L' T) J' ν' hJ').curve c') :
    D.Share ν ν' (Fin.cases (fun _ _ => False) fun _ => Eq) (Sum.inl (Sum.inr ⟨x.1, x.2⟩))
        (Sum.inl (Sum.inr ⟨y.1, y.2⟩)) ∧
      (D.composite (withActive L' T) J' ν' hJ').toCode.2.out y =
        (D.composite (withActive L T) J ν hJ).toCode.2.out x ↔ actDart L L' T x y := by
  have key : ∀ (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4),
      D.Share ν ν' (Fin.cases (fun _ _ => False) fun _ => Eq)
        (Sum.inl (Sum.inr ⟨finSigmaFinEquiv ⟨j.succ, c⟩, p⟩))
        (Sum.inl (Sum.inr ⟨finSigmaFinEquiv ⟨j.succ, c⟩, p⟩)) ∧
      (D.composite (withActive L' T) J' ν' hJ').start
          (Sum.inr ⟨finSigmaFinEquiv ⟨j.succ, c⟩, p⟩) =
        (D.composite (withActive L T) J ν hJ).start
          (Sum.inr ⟨finSigmaFinEquiv ⟨j.succ, c⟩, p⟩) := fun j c p =>
    ⟨Or.inr ⟨j.succ, Sum.inl (Sum.inr ⟨c, p⟩), _, rfl,
      (D.isPart_inr_iff (withActive L T) J ν hJ _ _ _).2
        ((D.compositeAssembly (withActive L T) J ν hJ).inner_dart j.succ c p),
      (D.isPart_inr_iff (withActive L' T) J' ν' hJ' _ _ _).2
        ((D.compositeAssembly (withActive L' T) J' ν' hJ').inner_dart j.succ c p)⟩,
      ((D.compositeAssembly (withActive L' T) J' ν' hJ').start_cross ⟨j.succ, c⟩ p).trans
        ((D.compositeAssembly (withActive L T) J ν hJ).start_cross ⟨j.succ, c⟩ p).symm⟩
  obtain ⟨x, p⟩ := x
  obtain ⟨y, q⟩ := y
  constructor
  · rintro ⟨h, ho⟩
    obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    induction i using Fin.cases with
    | zero => exact (Fin.cast hL c).elim0
    | succ j =>
      obtain ⟨h1, h2⟩ := key j c p
      rcases Curves.eq_or_eq_of_thru (D.composite (withActive L' T) J' ν' hJ').arcs.pair_pair
        (hx _ _ h h1) with e | e
      · cases Sum.inr_injective e
        exact Or.inl ⟨j, c, rfl, rfl, rfl⟩
      · have h3 := (congrArg (D.composite (withActive L' T) J' ν' hJ').start e).trans
          ((D.composite (withActive L' T) J' ν' hJ').start_pair (Sum.inr ⟨y, q⟩))
        exact ((Bool.eq_not_self _).1 (h3.trans (congrArg not (ho.trans h2.symm)))).elim
  · rintro (⟨j, c, h1, h2, h3⟩ | ⟨c, -⟩)
    · obtain rfl := Fin.ext h1
      obtain rfl := Fin.ext h2
      obtain rfl : q = p := h3
      exact key j c q
    · exact (Fin.cast hL c).elim0

theorem _root_.BarNatan.OrientedPlanarArcCode.curveAt_dartPoint
    (y : Fin (∑ i, (pieces L T i).numCrossings) × ZMod 4) :
    (D.compositeJoint (withActive L T) J ν hJ).curveAt (dartPoint (pieces L T) y) =
      Curves.thru (Sum.inr ⟨y.1, y.2⟩) :=
  (D.compositeJoint (withActive L T) J ν hJ).curveAt_inc (Sum.inr ⟨y.1, y.2⟩)

/-- A closed curve is tied to the darts on whose component it has come to lie. -/
theorem loopOnStrand_true_iff
    (n : Fin (D.toArcDiagram.subst fun i => (withActive L T i).arcs).loops)
    (y : Fin (∑ i, (pieces L' T i).numCrossings) × ZMod 4) :
    D.toArcDiagram.LoopOnStrand (pieces L T) (pieces L' T) ν true n y ↔
      ∃ c, D.Share ν ν' (Fin.cases (fun _ _ => False) fun _ => Eq) (Sum.inr n) c ∧
        (D.composite (withActive L' T) J' ν' hJ').SameComponent
          ((D.composite (withActive L' T) J' ν' hJ').curve c)
          (Curves.thru (Sum.inr ⟨y.1, y.2⟩)) := by
  have hon := D.onStrand_true_iff (withActive L' T) J' ν' hJ'
  constructor
  · rintro ⟨q, z, h, e, hz⟩
    obtain ⟨c, hc⟩ := (D.composite (withActive L' T) J' ν' hJ').curve_surjective
      ((D.compositeJoint (withActive L' T) J' ν' hJ').curveAt (Sum.inl z))
    refine ⟨c, Or.inl ⟨Sum.inl z, ⟨ν q, ?_, e⟩, (D.through_iff _ J' ν' hJ' _ c).2 hc.symm⟩, ?_⟩
    · rw [← Equiv.eq_symm_apply]
      exact Fin.ext (h.trans (congrArg _ (congrArg Fin.val (ν.symm_apply_apply q).symm)))
    · rw [hc, ← D.curveAt_dartPoint T J' ν' hJ' y]
      exact (hon _ _).1 hz
  · have key : ∀ z c, D.Through ν (Sum.inl z) (Sum.inr n) → D.Through ν' (Sum.inl z) c →
        (D.composite (withActive L' T) J' ν' hJ').SameComponent
          ((D.composite (withActive L' T) J' ν' hJ').curve c)
          (Curves.thru (Sum.inr ⟨y.1, y.2⟩)) →
        D.toArcDiagram.LoopOnStrand (pieces L T) (pieces L' T) ν true n y := by
      rintro z c ⟨γ, h, e⟩ h' hc
      rw [← Equiv.eq_symm_apply] at h
      refine ⟨ν.symm γ, z, congrArg Fin.val h,
        e.trans (congrArg Subtype.val (ν.apply_symm_apply γ).symm), (hon _ _).2 ?_⟩
      rw [← (D.through_iff _ J' ν' hJ' _ c).1 h', ← D.curveAt_dartPoint T J' ν' hJ' y] at hc
      exact hc
    rintro ⟨c, ⟨z | l, h, h'⟩ | ⟨i, c₁, c₂, hR, h, h'⟩, hc⟩
    · exact key z c h h' hc
    · obtain rfl : c = _ := h'
      exact absurd hc (OrientedTangleDiagram.not_sameComponent_closed _ _ _)
    · revert c₁ c₂
      refine Fin.cases (fun _ _ h => h.elim) (fun j => ?_) i
      rintro ((p | x) | l) _ rfl h h'
      · obtain ⟨γ, h, e⟩ := h
        refine key (Sum.inr ⟨j.succ, p⟩) c
          ⟨γ, h, (Quotient.sound (curveSetoid_seam _ _ _)).trans e⟩
          ((D.through_iff _ J' ν' hJ' _ c).2 (Eq.trans ?_ ((D.through_iff _ J' ν' hJ' _ c).1 h')))
          hc
        exact ((D.compositeJoint (withActive L' T) J' ν' hJ').curveAt_seam
          (Sum.inl (Sum.inr ⟨j.succ, p⟩))).symm
      · obtain ⟨γ, -, e⟩ := h
        exact absurd rfl (γ.2 _ e)
      · obtain rfl : c = _ := h'
        exact absurd hc (OrientedTangleDiagram.not_sameComponent_closed _ _ _)

variable {K : (D.composite (withActive L T) J ν hJ).Strand →
    (D.composite (withActive L' T) J' ν' hJ').Strand → Prop}

/-- The relations of a Reidemeister move that makes all crossings of its disk. -/
private theorem iff_stepOfCurves (hL : L.numCrossings = 0)
    (hL' : ∀ q, ∃ y, L'.arcs.pair (Sum.inl q) = Sum.inr y)
    (hK : ∀ u u', D.Share ν ν' (Fin.cases (fun _ _ => False) fun _ => Eq) u u' ↔
      K ((D.composite (withActive L T) J ν hJ).curve u)
        ((D.composite (withActive L' T) J' ν' hJ').curve u'))
    (hf : ∀ x c c', K (Curves.thru (Sum.inr x)) c → K (Curves.thru (Sum.inr x)) c' → c = c') :
    (∀ x y, actDart L L' T x y ↔ (stepOfCurves K).dart x y) ∧
      (∀ n n', actLoop D.toArcDiagram L L' T ν ν' n n' ↔ (stepOfCurves K).loop n n') ∧
      (∀ n y, D.toArcDiagram.LoopOnStrand (pieces L T) (pieces L' T) ν true n y ↔
        (stepOfCurves K).loopDart n y) ∧
      ∀ x n', D.toArcDiagram.LoopOnStrand (pieces L' T) (pieces L T) ν' true n' x ↔
        (stepOfCurves K).dartLoop x n' := by
  have swap : ∀ u u', D.Share ν' ν (Fin.cases (fun _ _ => False) fun _ => Eq) u' u ↔
      K ((D.composite (withActive L T) J ν hJ).curve u)
        ((D.composite (withActive L' T) J' ν' hJ').curve u') := fun u u' =>
    (D.share_swap (Fin.cases (fun _ _ => Iff.rfl) fun _ _ _ => eq_comm) u u').trans (hK u u')
  refine ⟨fun x y => ?_, fun n n' => ?_, fun n y => ?_, fun x n' => ?_⟩
  · exact (share_dart_iff D T J ν hJ J' ν' hJ' hL x y fun c c' h h' =>
      hf _ _ _ ((hK _ _).1 h) ((hK _ _).1 h')).symm.trans (and_congr_left' (hK _ _))
  · exact (Iff.intro (actLoop_swap _ ν' ν) (actLoop_swap _ ν ν')).trans
      ((share_closed_iff D T ν' ν hL' n' n).symm.trans (swap _ _))
  · refine (loopOnStrand_true_iff D T ν J' ν' hJ' n y).trans ⟨?_, ?_⟩
    · rintro ⟨c, h1, h2⟩
      exact ⟨_, (hK _ _).1 h1, h2⟩
    · rintro ⟨c, h1, h2⟩
      obtain ⟨c, rfl⟩ := OrientedTangleDiagram.curve_surjective _ c
      exact ⟨c, (hK _ _).2 h1, h2⟩
  · refine (loopOnStrand_true_iff D T ν' J ν hJ n' x).trans ⟨?_, ?_⟩
    · rintro ⟨c, h1, h2⟩
      exact ⟨_, (swap _ _).1 h1, h2⟩
    · rintro ⟨c, h1, h2⟩
      obtain ⟨c, rfl⟩ := OrientedTangleDiagram.curve_surjective _ c
      exact ⟨c, (swap _ _).2 h1, h2⟩

/-- **A Reidemeister move that makes all crossings of its disk**: the curves that it keeps tell the
step between codes. -/
theorem toKnot_act_of_made {σ : LocalStep L L'} (hσ : σ.kind = .reidemeister)
    (hL : L.numCrossings = 0) (hL' : ∀ q, ∃ y, L'.arcs.pair (Sum.inl q) = Sum.inr y)
    (hK : ∀ u u', D.Share ν ν' (Fin.cases (fun _ _ => False) fun _ => Eq) u u' ↔
      K ((D.composite (withActive L T) J ν hJ).curve u)
        ((D.composite (withActive L' T) J' ν' hJ').curve u'))
    (hf : ∀ x c c', K (Curves.thru (Sum.inr x)) c → K (Curves.thru (Sum.inr x)) c' → c = c') :
    (MovieStep.act D σ T J ν hJ J' ν' hJ').toKnot = stepOfCurves K := by
  obtain ⟨h1, h2, h3, h4⟩ := iff_stepOfCurves D T J ν hJ J' ν' hJ' hL hL' hK hf
  refine Prod.ext hσ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact funext fun x => funext fun y => propext (h1 x y)
  · exact funext fun n => funext fun n' => propext (h2 n n')
  · refine funext fun n => funext fun y => propext (Iff.trans ?_ (h3 n y))
    rw [← decide_eq_true hσ]
    rfl
  · refine funext fun x => funext fun n' => propext (Iff.trans ?_ (h4 x n'))
    rw [← decide_eq_true hσ]
    rfl

/-- **A Reidemeister move that removes all crossings of its disk**: the curves that it keeps tell
the step between codes. -/
theorem toKnot_act_of_removed {σ : LocalStep L' L} (hσ : σ.kind = .reidemeister)
    (hL : L.numCrossings = 0) (hL' : ∀ q, ∃ y, L'.arcs.pair (Sum.inl q) = Sum.inr y)
    (hK : ∀ u u', D.Share ν ν' (Fin.cases (fun _ _ => False) fun _ => Eq) u u' ↔
      K ((D.composite (withActive L T) J ν hJ).curve u)
        ((D.composite (withActive L' T) J' ν' hJ').curve u'))
    (hf : ∀ x c c', K (Curves.thru (Sum.inr x)) c → K (Curves.thru (Sum.inr x)) c' → c = c') :
    (MovieStep.act D σ T J' ν' hJ' J ν hJ).toKnot = Knot.MovieStep.reverse (stepOfCurves K) := by
  obtain ⟨h1, h2, h3, h4⟩ := iff_stepOfCurves D T J ν hJ J' ν' hJ' hL hL' hK hf
  refine Prod.ext hσ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact funext fun y => funext fun x => propext
      (Iff.trans ⟨actDart_swap, actDart_swap⟩ (h1 x y))
  · exact funext fun n' => funext fun n => propext
      (Iff.trans ⟨actLoop_swap _ ν ν', actLoop_swap _ ν' ν⟩ (h2 n n'))
  · refine funext fun n' => funext fun x => propext (Iff.trans ?_ (h4 x n'))
    rw [← decide_eq_true hσ]
    rfl
  · refine funext fun y => funext fun n => propext (Iff.trans ?_ (h3 n y))
    rw [← decide_eq_true hσ]
    rfl

end Names

end BarNatan
