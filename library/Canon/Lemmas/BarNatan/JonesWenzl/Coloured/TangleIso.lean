/-
The boxed complexes of two records of one oriented tangle diagram.
-/
import Canon.Khovanov.ColouredTangle
import Canon.Lemmas.BarNatan.BracketInvariance
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.RefineHole
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TurnedCrossing

/-!
# Coloured complexes of records of one diagram

Between two records of one diagram the crossings are renumbered and turned and the boxes are
renamed with the ends at which their arcs start, so the arcs of the coloured diagrams correspond,
and each turned grid carries the bracket of the cabled crossing of the first record.

## Main results

* `BarNatan.OrientedTangleDiagram.Iso.nonempty_homotopyEquiv_boxedTangleComplex`.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

namespace OrientedTangleDiagram

variable {s : List Bool} {T T' : OrientedTangleDiagram s}

/-- A crossing keeps its sign under a relabelling. -/
theorem sign_relabel {e : Fin T.numCrossings ≃ Fin T'.numCrossings}
    {r : Fin T.numCrossings → Fin 4}
    (ho : ∀ c, T'.oddOver (e c) = (T.oddOver c != decide (r c = 1 ∨ r c = 3)))
    (hst : ∀ x, T'.start (TangleDiagram.relabel e r x) = T.start x) (c : Fin T.numCrossings) :
    T'.sign (e c) = T.sign c := by
  have h0 : ∀ p : Fin 4, T'.start (Sum.inr ⟨e c, p⟩) = T.start (Sum.inr ⟨c, p - r c⟩) := by
    intro p
    have := hst (Sum.inr ⟨c, p - r c⟩)
    change T'.start (Sum.inr ⟨e c, p - r c + r c⟩) = _ at this
    rwa [sub_add_cancel] at this
  unfold OrientedTangleDiagram.sign
  rw [h0 0, h0 1, ho c,
    sign_rot (fun p => T.start (Sum.inr ⟨c, p⟩)) (fun p => T.start_opp c p) (r c) (T.oddOver c)]

section Relabel

variable (e : Fin T.numCrossings ≃ Fin T'.numCrossings) (r : Fin T.numCrossings → Fin 4)
  (eL : Fin T.arcs.loops ≃ Fin T'.arcs.loops)
  (hst : ∀ x, T'.start (TangleDiagram.relabel e r x) = T.start x)

/-- The boxes of a relabelled record. -/
def relabelBox : T.ArcBox ≃ T'.ArcBox :=
  ofLex.trans ((Equiv.sumCongr
    (((TangleDiagram.pointEquiv s.length T.numCrossings).symm.trans
      ((TangleDiagram.relabelEquiv e r).trans
        (TangleDiagram.pointEquiv s.length T'.numCrossings))).subtypeEquiv fun i => by
        rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
          TangleDiagram.relabelEquiv_apply, hst])
    eL).trans toLex)

/-- Renamed boxes lie on the renamed arcs. -/
theorem boxArc_relabelBox (j : T.ArcBox) :
    T'.boxArc (relabelBox e r eL hst j) =
      (T.boxArc j).map fun f p => TangleDiagram.relabel e r (f p) := by
  rcases j with i | l
  · refine congrArg some (funext fun _ => ?_)
    exact (Equiv.symm_apply_apply _ _).trans (TangleDiagram.relabelEquiv_apply e r _)
  · rfl

/-- The holes of the coloured diagram of a relabelled record. -/
def relabelHole : Fin T.numCrossings ⊕ₗ T.ArcBox ≃ Fin T'.numCrossings ⊕ₗ T'.ArcBox :=
  ofLex.trans ((Equiv.sumCongr e (relabelBox e r eL hst)).trans toLex)

/-- The points on the holes of a diagram with a box of one strand on every arc, relabelled. -/
def relabelCutPoints : ∀ c : Fin T.numCrossings ⊕ₗ T.ArcBox,
    Fin (ArcDiagram.cutSizes (fun _ => 4) (fun _ => 1) c) ≃
      Fin (ArcDiagram.cutSizes (fun _ => 4) (fun _ => 1) (relabelHole e r eL hst c))
  | Sum.inl c => (Equiv.addRight (r c) : Fin 4 ≃ Fin 4)
  | Sum.inr _ => Equiv.refl _

/-- The marked points of that diagram, relabelled. -/
def relabelCutEnd :
    ArcEnd (Fin T.numCrossings ⊕ₗ T.ArcBox) (ArcDiagram.cutSizes (fun _ => 4) fun _ => 1)
        s.length →
      ArcEnd (Fin T'.numCrossings ⊕ₗ T'.ArcBox) (ArcDiagram.cutSizes (fun _ => 4) fun _ => 1)
        s.length :=
  Sum.map id (Sigma.map (relabelHole e r eL hst) fun c => relabelCutPoints e r eL hst c)

/-- The renaming of cut ends on old ends. -/
theorem relabelCutEnd_cutOld (x : ArcEnd (Fin T.numCrossings) (fun _ => 4) s.length) :
    relabelCutEnd e r eL hst (ArcDiagram.cutOld (fun _ => 1) x) =
      ArcDiagram.cutOld (fun _ => 1) (TangleDiagram.relabel e r x) := by
  rcases x with q | ⟨c, p⟩ <;> rfl

/-- The renaming of cut ends on box points. -/
theorem relabelCutEnd_cutBox (j : T.ArcBox) (q : Fin (1 + 1)) :
    relabelCutEnd e r eL hst (ArcDiagram.cutBox (fun _ => 1) (fun _ => 4) s.length j q) =
      ArcDiagram.cutBox (fun _ => 1) (fun _ => 4) s.length (relabelBox e r eL hst j) q := rfl

variable (hp : ∀ x, T'.arcs.pair (TangleDiagram.relabel e r x) =
  TangleDiagram.relabel e r (T.arcs.pair x))

include hp in
/-- The arcs with a box of one strand on each correspond. -/
theorem cutPair_relabelCutEnd
    (y : ArcEnd (Fin T.numCrossings ⊕ₗ T.ArcBox) (ArcDiagram.cutSizes (fun _ => 4) fun _ => 1)
      s.length) :
    ArcDiagram.cutPair T'.isParallel_boxArc.isCut (relabelCutEnd e r eL hst y) =
      relabelCutEnd e r eL hst (ArcDiagram.cutPair T.isParallel_boxArc.isCut y) := by
  have hb := T.isParallel_boxArc.isCut
  have hb' := T'.isParallel_boxArc.isCut
  have hf : ∀ {j f}, T.boxArc j = some f → T'.boxArc (relabelBox e r eL hst j) =
      some fun p => TangleDiagram.relabel e r (f p) := fun {j f} h => by
    rw [boxArc_relabelBox, h]
    rfl
  induction y using ArcDiagram.cut_cases with
  | old x =>
    rcases ArcDiagram.given_or_pair_given_or_not_cut (A := T.arcs) T.boxArc x with
      ⟨j, f, h, p, rfl⟩ | ⟨j, f, h, p, rfl⟩ | ⟨h1, h2⟩
    · rw [ArcDiagram.cutPair_of_given hb h, relabelCutEnd_cutBox, relabelCutEnd_cutOld]
      exact ArcDiagram.cutPair_of_given hb' (hf h) p
    · rw [ArcDiagram.cutPair_of_pair_given hb h, relabelCutEnd_cutBox, relabelCutEnd_cutOld, ← hp]
      exact ArcDiagram.cutPair_of_pair_given hb' (hf h) p
    · have not_cut : ∀ {x}, (∀ z, ArcDiagram.cutPoint T.boxArc z ≠ some x) →
          ∀ z, ArcDiagram.cutPoint T'.boxArc z ≠ some (TangleDiagram.relabel e r x) := by
        rintro x hx ⟨j', p⟩ hz
        obtain ⟨j, rfl⟩ := (relabelBox e r eL hst).surjective j'
        obtain ⟨f', hf', e'⟩ := ArcDiagram.cutPoint_eq_some_iff.1 hz
        rw [boxArc_relabelBox] at hf'
        obtain ⟨f, hf₀, rfl⟩ := Option.map_eq_some_iff.1 hf'
        refine hx ⟨j, p⟩ (ArcDiagram.cutPoint_eq_some_iff.2 ⟨f, hf₀, ?_⟩)
        exact (TangleDiagram.relabelEquiv e r).injective
          ((TangleDiagram.relabelEquiv_apply e r _).trans
            (e'.trans (TangleDiagram.relabelEquiv_apply e r _).symm))
      rw [ArcDiagram.cutPair_of_not_cut hb h1 h2, relabelCutEnd_cutOld, relabelCutEnd_cutOld,
        ← hp]
      refine ArcDiagram.cutPair_of_not_cut hb' (not_cut h1) ?_
      rw [hp]
      exact not_cut h2
  | box j q =>
    rcases hj : T.boxArc j with - | f
    · rw [ArcDiagram.cutPair_cutBox_none hb hj, relabelCutEnd_cutBox, relabelCutEnd_cutBox]
      refine ArcDiagram.cutPair_cutBox_none hb' ?_ q
      rw [boxArc_relabelBox, hj]
      rfl
    · rcases ArcDiagram.boxBottom_or_boxTop q with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · rw [ArcDiagram.cutPair_boxBottom hb hj, relabelCutEnd_cutBox, relabelCutEnd_cutOld]
        exact ArcDiagram.cutPair_boxBottom hb' (hf hj) p
      · rw [ArcDiagram.cutPair_boxTop hb hj, relabelCutEnd_cutBox, relabelCutEnd_cutOld, ← hp]
        exact ArcDiagram.cutPair_boxTop hb' (hf hj) p

variable (m : ℕ)

/-- The points on the holes of the coloured diagram, relabelled. -/
def relabelColouredPoints : ∀ c : Fin T.numCrossings ⊕ₗ T.ArcBox,
    Fin (T.colouredSizes m c) ≃ Fin (T'.colouredSizes m (relabelHole e r eL hst c))
  | Sum.inl c => turnPoints m (r c)
  | Sum.inr _ => Equiv.refl _

/-- The marked points of the coloured diagram, relabelled. -/
def relabelColouredEnd :
    ArcEnd (Fin T.numCrossings ⊕ₗ T.ArcBox) (T.colouredSizes m) (s.length * m) →
      ArcEnd (Fin T'.numCrossings ⊕ₗ T'.ArcBox) (T'.colouredSizes m) (s.length * m) :=
  Sum.map id (Sigma.map (relabelHole e r eL hst) fun c => relabelColouredPoints e r eL hst m c)

/-- Relabelling commutes with cabling the marked points. -/
theorem relabelColouredEnd_cableEnd
    (x : ArcEnd (Fin T.numCrossings ⊕ₗ T.ArcBox) (ArcDiagram.cutSizes (fun _ => 4) fun _ => 1)
      s.length) (p : Fin m) :
    relabelColouredEnd e r eL hst m (ArcDiagram.cableEnd m (T.colouredSizes_eq m) (x, p)) =
      ArcDiagram.cableEnd m (T'.colouredSizes_eq m) (relabelCutEnd e r eL hst x, p) := by
  rcases x with q | ⟨c, d⟩
  · rfl
  rcases c with c | j
  · exact congrArg (fun q => (Sum.inr ⟨toLex (Sum.inl (e c)), q⟩ :
      ArcEnd (Fin T'.numCrossings ⊕ₗ T'.ArcBox) (T'.colouredSizes m) (s.length * m)))
      (turnPoints_finProdFinEquiv m (r c) d p)
  · rfl

include hp in
/-- The coloured arcs correspond. -/
theorem colouredArcs_pair_relabelColouredEnd
    (y : ArcEnd (Fin T.numCrossings ⊕ₗ T.ArcBox) (T.colouredSizes m) (s.length * m)) :
    (T'.colouredArcs m).pair (relabelColouredEnd e r eL hst m y) =
      relabelColouredEnd e r eL hst m ((T.colouredArcs m).pair y) := by
  obtain ⟨⟨x, p⟩, rfl⟩ := (ArcDiagram.cableEnd m (T.colouredSizes_eq m)).surjective y
  rw [relabelColouredEnd_cableEnd]
  refine (ArcDiagram.cable_pair_cableEnd m (T'.colouredSizes_eq m) _ _ p).trans ?_
  refine Eq.trans ?_ (congrArg (relabelColouredEnd e r eL hst m)
    (ArcDiagram.cable_pair_cableEnd m (T.colouredSizes_eq m) _ x p)).symm
  rw [relabelColouredEnd_cableEnd]
  exact congrArg (fun w => ArcDiagram.cableEnd m (T'.colouredSizes_eq m) (w, p.rev))
    (cutPair_relabelCutEnd e r eL hst hp x)

/-- The turnings of the coloured points are drawable. -/
theorem isDrawable_turnedRadial_relabelColouredPoints :
    ∀ c, (ArcDiagram.turnedRadial (relabelColouredPoints e r eL hst m c)).IsDrawable
  | Sum.inl c => isDrawable_turnedRadial_turnPoints m (r c)
  | Sum.inr _ => ArcDiagram.isDrawable_radial _

include eL hst hp in
/-- **The complexes before the shifts correspond.** -/
theorem nonempty_boxedBracket_relabel (R : Type) [CommRing R]
    (ho : ∀ c, T'.oddOver (e c) = (T.oddOver c != decide (r c = 1 ∨ r c = 3)))
    (C : CochainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ) (hC : boundedAbove C) :
    Nonempty (T'.boxedBracket R m C hC ≅ T.boxedBracket R m C hC) := by
  obtain ⟨i⟩ := ArcDiagram.nonempty_boundedAboveOperation_turnHoles (R := R)
    (k := s.length * m) (ks := T.colouredSizes m) (ks' := T'.colouredSizes m)
    (relabelHole e r eL hst) (relabelColouredPoints e r eL hst m)
    (isDrawable_turnedRadial_relabelColouredPoints e r eL hst m) (T.colouredArcs m)
    (T.isDrawable_colouredArcs m) (T'.colouredArcs m) (T'.isDrawable_colouredArcs m)
    (colouredArcs_pair_relabelColouredEnd e r eL hst hp m) rfl
    (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) (T'.colouredSlots R m C)
    (T'.boundedAbove_colouredSlots R m C hC)
  refine ⟨i ≪≫ boundedAboveMapIso _ _ _ (Or.inl rfl) fun c => Nonempty.some ?_⟩
  rcases c with c | j
  · exact nonempty_turnedRadial_cabledCrossing R m (r c) (T.oddOver c) (T'.oddOver (e c)) (ho c)
  · exact ArcDiagram.nonempty_boundedAboveOperation_radial (ArcDiagram.isDrawable_radial (m + m))
      (Or.inl rfl) C hC

end Relabel

/-- **Records of one diagram have equivalent boxed complexes**, whatever is in the boxes. -/
theorem Iso.nonempty_homotopyEquiv_boxedTangleComplex (h : T.Iso T') (R : Type) [CommRing R]
    (m : ℕ) (C : CochainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ) (hC : boundedAbove C) :
    Nonempty (HomotopyEquiv (T.boxedTangleComplex R m C hC)
      (T'.boxedTangleComplex R m C hC)) := by
  obtain ⟨e, r, eL, -, hp, ho, hst, -⟩ := h
  obtain ⟨i⟩ := nonempty_boxedBracket_relabel e r eL hst hp m R ho C hC
  have hN : T'.numNegative = T.numNegative := (Finset.card_equiv e fun c => by
    simp [sign_relabel ho hst c]).symm
  have hP : T'.numPositive = T.numPositive := (Finset.card_equiv e fun c => by
    simp [sign_relabel ho hst c]).symm
  have key : ∀ a b a' b' : ℤ, a = a' → b = b' → Nonempty (HomotopyEquiv
      (shiftedComplex (ShiftedDotted.shiftBy R (s.length * m) a) b
        (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) (T.boxedBracket R m C hC))
      (shiftedComplex (ShiftedDotted.shiftBy R (s.length * m) a') b'
        (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) (T'.boxedBracket R m C hC))) := by
    rintro a b _ _ rfl rfl
    exact ⟨HomotopyEquiv.ofIso (shiftedComplexMapIso _ _ _ i.symm)⟩
  exact key _ _ _ _ (by rw [hN, hP]) (by rw [hN])

end OrientedTangleDiagram

end BarNatan
