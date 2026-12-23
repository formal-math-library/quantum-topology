/-
Cut bands whose boxes hold identity tangles.
-/
import Canon.Khovanov.ColouredHomology
import Canon.Lemmas.BarNatan.JonesWenzl.AboveAssoc
import Canon.Lemmas.BarNatan.JonesWenzl.AboveFunctoriality
import Canon.Lemmas.BarNatan.JonesWenzl.AboveUnits
import Canon.Lemmas.BarNatan.JonesWenzl.StackComplexUnits
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ArcComposites
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlPow
import Canon.Lemmas.FurtherNotions.CutCable.CutBands

/-!
# Boxes holding identity tangles

A band of arcs that is cut by a box and closed again by the identity tangle in this box is the
band that was there, and a box without a band then holds one circle for each of its strands.  So
the operation of the cut diagram, with identity tangles in the boxes, is the operation of the
diagram.  For a cut cable this compares the coloured complex with the complex of the cable.

## Main results

* `BarNatan.ArcDiagram.subst_loops_boxParts`: the circles in the boxes without bands.
* `BarNatan.nonempty_boundedAboveOperation_fillBoxes`: identity tangles in some holes.
* `BarNatan.nonempty_boundedAboveOperation_cutBands_id`: identity tangles in the boxes.
* `Diagram.PD.nonempty_cutCableComplex_identityBoxes`,
  `Diagram.PD.nonempty_colouredHomology_identityBoxes`: the coloured complex and homology with
  identity tangles in the boxes.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)

variable {ι κ : Type} [LinearOrder ι] [Fintype κ] [LinearOrder κ] {ks : ι → ℕ} {k : ℕ}
  {n : κ → ℕ}

/-- The identity tangle joins each point to the point opposite to it in the boundary order. -/
theorem ofDiagram_id_pair_eq_rev (m : ℕ) (q : Fin (m + m)) :
    (Smoothing.ofDiagram (Diagram.id m)).pair q = q.rev := by
  obtain ⟨s, rfl⟩ := (boundaryEquiv m m).surjective q
  rw [ofDiagram_id_pair]
  refine Fin.ext ?_
  rcases s with u | u <;>
    simp [val_boundaryEquiv, TemperleyLiebB.boundaryPos, Fin.val_rev] <;> omega

namespace ArcDiagram

/-- The number of holes left in a hole or box after filling the boxes. -/
abbrev holeCount (ι κ : Type) (i : ι ⊕ₗ κ) : ℕ := Sum.elim (fun _ => 1) (fun _ => 0) (ofLex i)

/-- The sizes of these holes. -/
def holeSizes (ks : ι → ℕ) : ∀ i : ι ⊕ₗ κ, Fin (holeCount ι κ i) → ℕ
  | Sum.inl c, _ => ks c
  | Sum.inr _, p => p.elim0

/-- A radial diagram in every hole and an identity tangle in every box. -/
def boxParts (ks : ι → ℕ) (n : κ → ℕ) :
    ∀ i : ι ⊕ₗ κ, ArcDiagram (Fin (holeCount ι κ i)) (holeSizes ks i) (cutSizes ks n i)
  | Sum.inl c => radial (ks c)
  | Sum.inr j => (Smoothing.ofDiagram (Diagram.id (n j))).toArcDiagram

omit [LinearOrder ι] [Fintype κ] [LinearOrder κ] in
/-- These diagrams can be drawn. -/
theorem isDrawable_boxParts : ∀ i, (boxParts ks n i).IsDrawable
  | Sum.inl c => isDrawable_radial (ks c)
  | Sum.inr _ => Smoothing.toArcDiagram_isDrawable _

/-- The holes left are those of the diagram. -/
def boxSlot (ι κ : Type) : (Σ i : ι ⊕ₗ κ, Fin (holeCount ι κ i)) ≃ ι where
  toFun
    | ⟨Sum.inl c, _⟩ => c
    | ⟨Sum.inr _, p⟩ => p.elim0
  invFun c := ⟨toLex (Sum.inl c), ⟨0, Nat.one_pos⟩⟩
  left_inv := fun
    | ⟨Sum.inl c, p⟩ =>
      congrArg (Sigma.mk (β := fun i => Fin (holeCount ι κ i)) (toLex (Sum.inl c)))
        (Subsingleton.elim (α := Fin 1) _ p)
    | ⟨Sum.inr _, p⟩ => p.elim0
  right_inv _ := rfl

omit [LinearOrder ι] [Fintype κ] [LinearOrder κ] in
/-- The holes left have the sizes of those of the diagram. -/
theorem boxSlot_sizes (c : ι) :
    holeSizes ks ((boxSlot ι κ).symm c).1 ((boxSlot ι κ).symm c).2 = ks c :=
  rfl

/-- A marked point of the diagram, among the marked points of the filled diagram. -/
def boxLift : ArcEnd ι ks k →
    ArcEnd (Σ i : ι ⊕ₗ κ, Fin (holeCount ι κ i)) (fun x => holeSizes ks x.1 x.2) k
  | Sum.inl q => Sum.inl q
  | Sum.inr ⟨c, p⟩ => Sum.inr ⟨⟨toLex (Sum.inl c), (⟨0, Nat.one_pos⟩ : Fin 1)⟩, p⟩

omit [LinearOrder ι] [Fintype κ] [LinearOrder κ] in
/-- A marked point of the diagram keeps its name. -/
theorem joinEnd_boxLift (u : ArcEnd ι ks k) :
    joinEnd (boxSlot ι κ) (boxSlot_sizes (κ := κ)) (boxLift (κ := κ) u) = u := by
  rcases u with q | ⟨c, p⟩ <;> rfl

omit [LinearOrder ι] [Fintype κ] [LinearOrder κ] in
/-- Every marked point of the filled diagram comes from the diagram. -/
theorem boxLift_surjective : Function.Surjective (boxLift (κ := κ) (ks := ks) (k := k))
  | Sum.inl q => ⟨Sum.inl q, rfl⟩
  | Sum.inr ⟨⟨Sum.inl c, (⟨0, _⟩ : Fin 1)⟩, p⟩ => ⟨Sum.inr ⟨c, p⟩, rfl⟩
  | Sum.inr ⟨⟨Sum.inr _, j⟩, _⟩ => j.elim0

variable [Fintype ι] {A : ArcDiagram ι ks k} {b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k)}
  {hb : IsCut A b}

omit [LinearOrder κ] [Fintype ι] in
/-- A marked point of the diagram lies on the curve of its copy in the cut diagram. -/
theorem substRel_boxLift : ∀ u : ArcEnd ι ks k,
    SubstRel (cutBands A b hb) (boxParts ks n) (substIncl (boxLift u)) (Sum.inl (cutOld n u))
  | Sum.inl _ => (curveSetoid _ _).refl' _
  | Sum.inr ⟨c, p⟩ =>
    (substRel_arc (toLex (Sum.inl c)) (z := Sum.inr ⟨(⟨0, Nat.one_pos⟩ : Fin 1), p⟩)
      (w := Sum.inl p)
      rfl).trans
      (curveSetoid_apply_seam (substArc_involutive _ (boxParts ks n)) substSeam_involutive _)

omit [LinearOrder κ] [Fintype ι] in
/-- The two ends of an arc of the cut diagram lie on one curve. -/
theorem substRel_cutArc (y : ArcEnd (ι ⊕ₗ κ) (cutSizes ks n) k) :
    SubstRel (cutBands A b hb) (boxParts ks n) (Sum.inl y) (Sum.inl (cutPair hb y)) :=
  curveSetoid_apply_arc (substArc_involutive (cutBands A b hb) (boxParts ks n))
    substSeam_involutive (Sum.inl y)

omit [LinearOrder κ] [Fintype ι] in
/-- Opposite points of a box lie on one curve. -/
theorem substRel_box_rev (j : κ) (q : Fin (n j + n j)) :
    SubstRel (cutBands A b hb) (boxParts ks n) (Sum.inl (cutBox n ks k j q))
      (Sum.inl (cutBox n ks k j q.rev)) :=
  (show SubstRel (cutBands A b hb) (boxParts ks n) (Sum.inl (cutBox n ks k j q))
      (Sum.inr ⟨toLex (Sum.inr j), Sum.inl q⟩) from
    curveSetoid_apply_seam (substArc_involutive _ (boxParts ks n)) substSeam_involutive _).trans
    ((substRel_arc (toLex (Sum.inr j)) (z := Sum.inl q) (w := Sum.inl q.rev)
      (congrArg Sum.inl (ofDiagram_id_pair_eq_rev _ q))).trans
      (curveSetoid_apply_seam (substArc_involutive _ (boxParts ks n)) substSeam_involutive _))

omit [LinearOrder κ] [Fintype ι] in
/-- A cut arc and the strand of the identity tangle form the arc. -/
theorem substRel_given {j : κ} {f} (hf : b j = some f) (p : Fin (n j)) :
    SubstRel (cutBands A b hb) (boxParts ks n) (substIncl (boxLift (f p)))
      (substIncl (boxLift (A.pair (f p)))) := by
  refine (substRel_boxLift _).trans (((substRel_cutArc _).trans ?_).trans
    (substRel_boxLift _).symm)
  rw [cutPair_of_given hb hf p]
  refine (substRel_box_rev j _).trans ?_
  have h : (boxBottom p).rev = boxTop p := by
    refine Fin.ext ?_
    simp [boxBottom, boxTop, Fin.val_rev]
    omega
  rw [h]
  have ht := substRel_cutArc (hb := hb) (cutBox n ks k j (boxTop p))
  rwa [cutPair_boxTop hb hf] at ht

omit [LinearOrder κ] [Fintype ι] in
/-- The ends of every arc of the diagram lie on one curve of the filled diagram. -/
theorem substRel_pair (u : ArcEnd ι ks k) :
    SubstRel (cutBands A b hb) (boxParts ks n) (substIncl (boxLift u))
      (substIncl (boxLift (A.pair u))) := by
  rcases given_or_pair_given_or_not_cut (A := A) b u with
    ⟨j, f, hf, p, rfl⟩ | ⟨j, f, hf, p, rfl⟩ | ⟨h1, h2⟩
  · exact substRel_given hf p
  · rw [A.pair_pair]
    exact (substRel_given hf p).symm
  · refine (substRel_boxLift _).trans (((substRel_cutArc _).trans ?_).trans
      (substRel_boxLift _).symm)
    rw [cutPair_of_not_cut hb h1 h2]

/-- **The filled diagram has the arcs of the diagram.** -/
theorem joinEnd_pair_boxParts :
    ∀ x, A.pair (joinEnd (boxSlot ι κ) (boxSlot_sizes (κ := κ)) x) =
      joinEnd (boxSlot ι κ) (boxSlot_sizes (κ := κ))
        (((cutBands A b hb).subst (boxParts ks n)).pair x) :=
  joinEnd_pair_of_rel fun x => by
    obtain ⟨u, rfl⟩ := boxLift_surjective x
    exact ⟨boxLift u, boxLift (A.pair u), Or.inl rfl, substRel_pair u,
      by rw [joinEnd_boxLift, joinEnd_boxLift]⟩

/-- The strand of a box through one of its points. -/
def boxStrand {m : ℕ} (q : Fin (m + m)) : Fin m := Fin.addCases id Fin.rev q

/-- The two ends of a strand name the same strand. -/
theorem boxStrand_rev {m : ℕ} (q : Fin (m + m)) : boxStrand q.rev = boxStrand q := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) q
  · rw [show (Fin.castAdd m i).rev = Fin.natAdd m i.rev from Fin.ext (by simp; omega)]
    rw [boxStrand, boxStrand, Fin.addCases_left, Fin.addCases_right, Fin.rev_rev]
    rfl
  · rw [show (Fin.natAdd m i).rev = Fin.castAdd m i.rev from Fin.ext (by simp; omega)]
    rw [boxStrand, boxStrand, Fin.addCases_left, Fin.addCases_right]
    rfl

/-- The bandless box and strand at a marked point of the cut diagram, if it is on one. -/
def boxCircle (b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k)) :
    ∀ i : ι ⊕ₗ κ, Fin (cutSizes ks n i) → Option {z : Σ j, Fin (n j) // b z.1 = none}
  | Sum.inl _, _ => none
  | Sum.inr j, q => if h : b j = none then some ⟨⟨j, boxStrand q⟩, h⟩ else none

omit [LinearOrder ι] [Fintype κ] [LinearOrder κ] [Fintype ι] in
/-- Opposite points of a box are on one circle. -/
theorem boxCircle_rev (b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k)) (j : κ)
    (q : Fin (n j + n j)) :
    boxCircle b (toLex (Sum.inr j)) q.rev = boxCircle b (toLex (Sum.inr j)) q := by
  change dite (b j = none) (fun h => some (⟨⟨j, boxStrand q.rev⟩, h⟩ :
      {z : Σ j, Fin (n j) // b z.1 = none})) (fun _ => none) =
    dite (b j = none) (fun h => some (⟨⟨j, boxStrand q⟩, h⟩ :
      {z : Σ j, Fin (n j) // b z.1 = none})) (fun _ => none)
  rw [boxStrand_rev]

/-- The circle of the filled diagram at a point. -/
def circleIndex (b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k)) :
    SubstEnd (ι ⊕ₗ κ) (cutSizes ks n) k (fun i => Fin (holeCount ι κ i)) (holeSizes ks) →
      Option {z : Σ j, Fin (n j) // b z.1 = none}
  | Sum.inl (Sum.inr ⟨i, q⟩) => boxCircle b i q
  | Sum.inr ⟨i, Sum.inl q⟩ => boxCircle b i q
  | _ => none

omit [LinearOrder κ] in
/-- The circle is the same along each curve. -/
theorem circleIndex_eq_of_rel {z w} (h : SubstRel (cutBands A b hb) (boxParts ks n) z w) :
    circleIndex b z = circleIndex b w := by
  refine curveSetoid_eq_of_forall (substArc_involutive (cutBands A b hb) (boxParts ks n))
    substSeam_involutive (circleIndex b) ?_ ?_ h
  · rintro (y | ⟨i, y⟩)
    · change circleIndex b (Sum.inl (cutPair hb y)) = circleIndex b (Sum.inl y)
      induction y using cut_cases with
      | old u =>
        have hn : ∀ u : ArcEnd ι ks k, circleIndex b (Sum.inl (cutOld n u)) = none := by
          rintro (q | ⟨c, p⟩) <;> rfl
        rw [hn]
        rcases given_or_pair_given_or_not_cut (A := A) b u with
          ⟨j, f, hf, p, rfl⟩ | ⟨j, f, hf, p, rfl⟩ | ⟨h1, h2⟩
        · rw [cutPair_of_given hb hf]
          exact dif_neg (by simp [hf])
        · rw [cutPair_of_pair_given hb hf]
          exact dif_neg (by simp [hf])
        · rw [cutPair_of_not_cut hb h1 h2, hn]
      | box j q =>
        rcases hj : b j with - | f
        · rw [cutPair_cutBox_none hb hj]
          exact boxCircle_rev b j q
        · have hr : circleIndex b (Sum.inl (cutBox n ks k j q)) = none := dif_neg (by simp [hj])
          rw [hr]
          rcases boxBottom_or_boxTop q with ⟨p, rfl⟩ | ⟨p, rfl⟩
          · rw [cutPair_boxBottom hb hj]
            rcases f p with r | ⟨c, r⟩ <;> rfl
          · rw [cutPair_boxTop hb hj]
            rcases A.pair (f p) with r | ⟨c, r⟩ <;> rfl
    · match i, y with
      | Sum.inl _, Sum.inl _ => rfl
      | Sum.inl _, Sum.inr _ => rfl
      | Sum.inr j, Sum.inr z => exact z.1.elim0
      | Sum.inr j, Sum.inl q =>
        have hq : (Smoothing.ofDiagram (Diagram.id (n j))).pair q =
            Fin.rev (q : Fin (n j + n j)) :=
          ofDiagram_id_pair_eq_rev (n j) q
        exact (congrArg (boxCircle b (toLex (Sum.inr j))) hq).trans (boxCircle_rev b j q)
  · rintro ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩) <;> rfl

omit [LinearOrder κ] [Fintype ι] in
/-- A point off the circles lies on the curve of a marked point. -/
theorem exists_substRel_of_circleIndex : ∀ y : ArcEnd (ι ⊕ₗ κ) (cutSizes ks n) k,
    (∃ u, SubstRel (cutBands A b hb) (boxParts ks n) (Sum.inl y) (substIncl (boxLift u))) ∨
      ∃ z : {z : Σ j, Fin (n j) // b z.1 = none}, SubstRel (cutBands A b hb) (boxParts ks n)
        (Sum.inl (cutBox n ks k z.1.1 (Fin.castAdd _ z.1.2))) (Sum.inl y) := by
  refine cut_cases (fun u => Or.inl ⟨u, (substRel_boxLift u).symm⟩) fun j q => ?_
  rcases hj : b j with - | f
  · refine Or.inr ?_
    refine Fin.addCases (fun i => ⟨⟨⟨j, i⟩, hj⟩, (curveSetoid _ _).refl' _⟩) (fun i => ?_) q
    refine ⟨⟨⟨j, i.rev⟩, hj⟩, ?_⟩
    have h := substRel_box_rev (hb := hb) j (Fin.castAdd (n j) i.rev)
    rwa [show (Fin.castAdd (n j) i.rev).rev = Fin.natAdd (n j) i from
      Fin.ext (by simp; omega)] at h
  · refine Or.inl ?_
    have h := substRel_cutArc (hb := hb) (cutBox n ks k j q)
    rcases boxBottom_or_boxTop q with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [cutPair_boxBottom hb hj] at h
      exact ⟨_, h.trans (substRel_boxLift _).symm⟩
    · rw [cutPair_boxTop hb hj] at h
      exact ⟨_, h.trans (substRel_boxLift _).symm⟩

omit [LinearOrder ι] [Fintype κ] [LinearOrder κ] [Fintype ι] in
/-- A strand of a bandless box is on its own circle. -/
theorem circleIndex_strand (z : {z : Σ j, Fin (n j) // b z.1 = none}) :
    circleIndex b (Sum.inl (cutBox n ks k z.1.1 (Fin.castAdd _ z.1.2))) = some z :=
  (dif_pos z.2).trans (congrArg some (Subtype.ext
    (congrArg (Sigma.mk z.1.1) (Fin.addCases_left _))))

/-- The circle of a strand of a bandless box. -/
def boxLoop (z : {z : Σ j, Fin (n j) // b z.1 = none}) :
    (cutBands A b hb).SubstLoop (boxParts ks n) :=
  ClosedCurve.ofPoint _ _ (Sum.inl (cutBox n ks k z.1.1 (Fin.castAdd _ z.1.2))) fun x hx => by
    have h := circleIndex_eq_of_rel hx
    rw [circleIndex_strand] at h
    rcases x with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
    · cases h
    · exact Sum.inr_ne_inl
    · exact Sum.inl_ne_inr
    · cases h

omit [LinearOrder κ] in
/-- The circles are those of the strands of the bandless boxes. -/
theorem boxLoop_bijective :
    Function.Bijective (boxLoop (A := A) (b := b) (hb := hb)) := by
  refine ⟨fun z w h => ?_, fun c => ?_⟩
  · have h' := circleIndex_eq_of_rel
      ((ClosedCurve.ofPoint_eq_iff _ _ _ _).1 h)
    rw [circleIndex_strand, circleIndex_strand] at h'
    exact Option.some_inj.1 h'
  · obtain ⟨z, hz, rfl⟩ := ClosedCurve.exists_ofPoint _ _ c
    obtain ⟨y, hy⟩ : ∃ y, SubstRel (cutBands A b hb) (boxParts ks n) z (Sum.inl y) := by
      rcases z with y | ⟨i, (p | w)⟩
      · exact ⟨y, (curveSetoid _ _).refl' _⟩
      · exact ⟨Sum.inr ⟨i, p⟩, curveSetoid_apply_seam
          (substArc_involutive (cutBands A b hb) (boxParts ks n)) substSeam_involutive _⟩
      · exact absurd rfl (hz (Sum.inr ⟨i, Sum.inr w⟩) ((curveSetoid _ _).refl' _))
    rcases exists_substRel_of_circleIndex (hb := hb) y with ⟨u, hu⟩ | ⟨w, hw⟩
    · exact absurd (substSeam_substIncl (boxLift u)) (hz _ (hy.trans hu))
    · exact ⟨w, (ClosedCurve.ofPoint_eq_iff _ _ _ _).2 (hw.trans hy.symm)⟩

/-- **The circles of the filled diagram**: one for each strand of a box without a band. -/
theorem subst_loops_boxParts :
    ((cutBands A b hb).subst (boxParts ks n)).loops =
      ∑ j, if b j = none then n j else 0 := by
  have h0 : ∀ i, (boxParts ks n i).loops = 0 := fun
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl
  change 0 + ∑ i, (boxParts ks n i).loops +
    Fintype.card ((cutBands A b hb).SubstLoop (boxParts ks n)) = _
  rw [Finset.sum_eq_zero fun i _ => h0 i, Nat.add_zero, Nat.zero_add,
    ← Fintype.card_of_bijective (boxLoop_bijective (A := A) (b := b) (hb := hb)),
    Fintype.card_congr (Equiv.subtypeSigmaEquiv (fun j => Fin (n j)) fun j => b j = none),
    Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← Finset.sum_subtype (Finset.univ.filter fun j => b j = none) (fun j => by simp) n,
    Finset.sum_filter]

end ArcDiagram

variable {R : Type} [CommRing R] [Fintype ι] {sh : ComplexShape ℤ}

attribute [local instance] additive_mapMat

/-- The complexes put into the filled holes. -/
def holeComplexes (K : ∀ c, HomologicalComplex (Mat_ (ShiftedDotted R (ks c))) sh) :
    ∀ x : Σ i : ι ⊕ₗ κ, Fin (ArcDiagram.holeCount ι κ i),
      HomologicalComplex (Mat_ (ShiftedDotted R (ArcDiagram.holeSizes ks x.1 x.2))) sh
  | ⟨Sum.inl c, _⟩ => K c
  | ⟨Sum.inr _, p⟩ => p.elim0

/-- **Identity tangles in some holes**: the operation is that of the diagram obtained by filling
them. -/
theorem nonempty_boundedAboveOperation_fillBoxes (hc : StepsByOne sh)
    {D : ArcDiagram (ι ⊕ₗ κ) (ArcDiagram.cutSizes ks n) k} (hD : D.IsDrawable)
    {A : ArcDiagram ι ks k} (hA : A.IsDrawable)
    (hp : ∀ x, A.pair (ArcDiagram.joinEnd (ArcDiagram.boxSlot ι κ)
        (ArcDiagram.boxSlot_sizes (κ := κ)) x) =
      ArcDiagram.joinEnd (ArcDiagram.boxSlot ι κ) (ArcDiagram.boxSlot_sizes (κ := κ))
        ((D.subst (ArcDiagram.boxParts ks n)).pair x))
    (hl : A.loops = (D.subst (ArcDiagram.boxParts ks n)).loops)
    (Ω : ∀ i, HomologicalComplex
      (Mat_ (ShiftedDotted R (ArcDiagram.cutSizes ks n i))) sh)
    (hΩ : ∀ i, boundedAbove (Ω i))
    (hbox : ∀ j, Ω (toLex (Sum.inr j)) =
      diagramComplex R sh (Smoothing.ofDiagram (Diagram.id (n j)))) :
    Nonempty (boundedAboveOperation (D.shiftedDotOp hD)
        (ArcDiagram.isSlotAdditive_shiftedDotOp R _ hD) hc Ω hΩ ≅
      boundedAboveOperation (A.shiftedDotOp hA) (ArcDiagram.isSlotAdditive_shiftedDotOp R _ hA) hc
        (fun c => Ω (toLex (Sum.inl c))) fun c => hΩ (toLex (Sum.inl c))) := by
  classical
  let lo : LinearOrder (Σ i : ι ⊕ₗ κ, Fin (ArcDiagram.holeCount ι κ i)) :=
    sigmaLexOrder fun i => (inferInstance : LinearOrder (Fin (ArcDiagram.holeCount ι κ i)))
  let K := holeComplexes (κ := κ) fun c => Ω (toLex (Sum.inl c))
  have hK : ∀ x, boundedAbove (K x) := fun
    | ⟨Sum.inl c, _⟩ => hΩ (toLex (Sum.inl c))
    | ⟨Sum.inr _, p⟩ => p.elim0
  let F := fun i => (ArcDiagram.boxParts ks n i).shiftedDotOp (R := R)
    (ArcDiagram.isDrawable_boxParts i)
  let G := D.shiftedDotOp (R := R) hD
  have hF := fun i => ArcDiagram.isSlotAdditive_shiftedDotOp R (ArcDiagram.boxParts ks n i)
    (ArcDiagram.isDrawable_boxParts i)
  have hG := ArcDiagram.isSlotAdditive_shiftedDotOp R _ hD
  have α : ∀ i, Nonempty (Ω i ≅ boundedAboveOperation (F i) (hF i) hc (fun p => K ⟨i, p⟩)
      fun p => hK ⟨i, p⟩) := fun
    | Sum.inl c => by
      have : (Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDotted R (ks c))) ⋙
          (ArcDiagram.radial (ks c)).shiftedDotOp (R := R)
            (ArcDiagram.isDrawable_radial (ks c))).Additive :=
        oneHoleOp_additive (ArcDiagram.radial (ks c)) _
      obtain ⟨φ⟩ := nonempty_boundedAboveOperation_unique (ι := Fin 1)
        (A := ShiftedDotted R (ks c))
        (H := (ArcDiagram.radial (ks c)).shiftedDotOp (ArcDiagram.isDrawable_radial (ks c)))
        (ArcDiagram.isSlotAdditive_shiftedDotOp R _ _) hc
        (Ω (toLex (Sum.inl c))) (hΩ (toLex (Sum.inl c)))
      exact ⟨(mapSummandsIdIso _).symm ≪≫
        mapSummandsIso
          (oneHoleRadialIso (R := R) (ks c) (ArcDiagram.isDrawable_radial _)).symm _ ≪≫
          φ.symm⟩
    | Sum.inr j => by
      obtain ⟨φ⟩ := nonempty_boundedAboveOperation_isEmpty (ι := Fin 0)
        (C := fun i => ShiftedDotted R (i.elim0 : ℕ))
        (H := ((Smoothing.ofDiagram (Diagram.id (n j))).toArcDiagram).shiftedDotOp
          (Smoothing.toArcDiagram_isDrawable _))
        (ArcDiagram.isSlotAdditive_shiftedDotOp R _ _) hc (fun p => p.elim0) fun p => p.elim0
      exact ⟨eqToIso (hbox j) ≪≫ diagramIsoOneSummand _ ≪≫
        oneSummandMapIso 0 (closedObjIso _ _).symm ≪≫ φ.symm ≪≫
          eqToIso (by congr 1)⟩
  replace α := fun i => Classical.choice (α i)
  obtain ⟨σ⟩ := nonempty_boundedAboveOperation_sigma
    (C := fun x : Σ i : ι ⊕ₗ κ, Fin (ArcDiagram.holeCount ι κ i) =>
      ShiftedDotted R (ArcDiagram.holeSizes ks x.1 x.2))
    (e := Equiv.refl _) (F := F) (G := G) (Ω := K)
    (fun i i' p p' h => sigmaLexOrder_lt_of_lt
      (fun i => (inferInstance : LinearOrder (Fin (ArcDiagram.holeCount ι κ i)))) i i' p p' h)
    (fun i p p' h => (sigmaLexOrder_lt_iff
      (fun i => (inferInstance : LinearOrder (Fin (ArcDiagram.holeCount ι κ i)))) i p p').2 h)
    hF hG hc hK
  obtain ⟨ρ⟩ := nonempty_boundedAboveOperation_relist
    (C := fun x : Σ i : ι ⊕ₗ κ, Fin (ArcDiagram.holeCount ι κ i) =>
      ShiftedDotted R (ArcDiagram.holeSizes ks x.1 x.2))
    (ArcDiagram.boxSlot ι κ).symm (H := A.shiftedDotOp (R := R) hA)
    (ArcDiagram.shiftedDotOpComposeIso R (ls := ArcDiagram.holeSizes ks)
        D hD (ArcDiagram.boxParts ks n) ArcDiagram.isDrawable_boxParts
        (ArcDiagram.boxSlot ι κ) ArcDiagram.boxSlot_sizes A hA hp hl ≪≫
      NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    (isSlotAdditive_sigmaComp _ hF hG) (ArcDiagram.isSlotAdditive_shiftedDotOp R _ hA) hc K hK
  exact ⟨boundedAboveMapIso (hF := hG) (hc := hc) hΩ
    (fun i => boundedAbove_boundedAboveOperation _ _ _ _ _) α ≪≫
    σ.symm ≪≫ ρ⟩

/-- **Identity tangles in the boxes of cut bands** give the operation of the diagram, when its
closed arcs are the strands of the boxes without bands. -/
theorem nonempty_boundedAboveOperation_cutBands_id (hc : StepsByOne sh)
    {A : ArcDiagram ι ks k} (hA : A.IsDrawable)
    {b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k)} (hb : ArcDiagram.IsCut A b)
    (hD : (ArcDiagram.cutBands A b hb).IsDrawable)
    (hl : A.loops = ∑ j, if b j = none then n j else 0)
    (Ω : ∀ i, HomologicalComplex
      (Mat_ (ShiftedDotted R (ArcDiagram.cutSizes ks n i))) sh)
    (hΩ : ∀ i, boundedAbove (Ω i))
    (hbox : ∀ j, Ω (toLex (Sum.inr j)) =
      diagramComplex R sh (Smoothing.ofDiagram (Diagram.id (n j)))) :
    Nonempty (boundedAboveOperation ((ArcDiagram.cutBands A b hb).shiftedDotOp hD)
        (ArcDiagram.isSlotAdditive_shiftedDotOp R _ hD) hc Ω hΩ ≅
      boundedAboveOperation (A.shiftedDotOp hA) (ArcDiagram.isSlotAdditive_shiftedDotOp R _ hA) hc
        (fun c => Ω (toLex (Sum.inl c))) fun c => hΩ (toLex (Sum.inl c))) :=
  nonempty_boundedAboveOperation_fillBoxes hc hD hA ArcDiagram.joinEnd_pair_boxParts
    (hl.trans ArcDiagram.subst_loops_boxParts.symm) Ω hΩ hbox

end BarNatan

open BarNatan

namespace Diagram

namespace PD

variable {R : Type} [CommRing R] {P : PD} {k : ℕ} {o : P.Orientation}
  (e : P.Component ≃ Fin k) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)

/-- The closed arcs of a cable are the strands of the boxes without bands. -/
theorem cable_loops_eq_sum_cutBand :
    (P.cable (colourMult e n)).loops = ∑ j, if cutBand e n hn cut j = none then n j else 0 := by
  classical
  refine Fintype.sum_equiv e _ _ fun c => ?_
  have hsymm : (e.symm (e c) : Quotient P.componentSetoid ⊕ Fin P.loops) = c :=
    e.symm_apply_apply c
  rcases c with q | l
  · have h1 : ¬ ∀ d : P.Dart, P.componentOf d = Sum.inl q → ¬ P.InCable (colourMult e n) d.1 :=
      fun h => h (cut.dart q) (congrArg Sum.inl (cut.mk_dart q)) (inCable_colourMult e n hn _)
    have h2 : cutBand e n hn cut (e (Sum.inl q)) ≠ none := by
      unfold cutBand
      split
      · exact Option.some_ne_none _
      · next l h => exact absurd (hsymm.symm.trans h) Sum.inl_ne_inr
    rw [if_neg h1, if_neg h2]
  · have h1 : ∀ d : P.Dart, P.componentOf d = Sum.inr l → ¬ P.InCable (colourMult e n) d.1 :=
      fun d h => absurd h Sum.inl_ne_inr
    have h2 : cutBand e n hn cut (e (Sum.inr l)) = none := by
      unfold cutBand
      split
      · next q h => exact absurd (hsymm.symm.trans h) Sum.inr_ne_inl
      · rfl
    rw [if_pos h1, if_pos h2]

/-- **Identity tangles in the boxes** give the complex of the cable. -/
theorem nonempty_cutCableComplex_identityBoxes :
    Nonempty (cutCableComplex e n hn cut (fun j => curlPow R (n j) 0)
        (fun j => boundedAbove_curlPow R (n j) 0) ≅
      boundedAboveOperation
        ((ArcDiagram.ofPD (P.cable (colourMult e n))).shiftedDotOp
          (ArcDiagram.isDrawable_ofPD _))
        (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (ArcDiagram.isDrawable_ofPD _)) (Or.inl rfl)
        (fun c => crossingBracket R ((P.cable (colourMult e n)).oddOver c))
        (fun c => boundedAbove_crossingBracket R ((P.cable (colourMult e n)).oddOver c))) := by
  simp only [cutCableComplex, cableBoxComplex, ArcDiagram.aboveComplexOp,
    FurtherNotions.CutCable.cutCable_eq]
  exact nonempty_boundedAboveOperation_cutBands_id (Or.inl rfl) _
    (isParallel_cutBand e n hn cut).isCut _ (cable_loops_eq_sum_cutBand e n hn cut)
    (cutSlots R _ n fun j => curlPow R (n j) 0) _ fun j => curlPow_zero R (n j)

/-- **Coloured homology with identity tangles in the boxes** is the homology of the cable. -/
theorem nonempty_colouredHomology_identityBoxes (i j : ℤ) :
    haveI : Limits.HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
    Nonempty (boxedHomology e n hn cut (fun l => curlPow R (n l) 0)
        (fun l => boundedAbove_curlPow R (n l) 0) i j ≅
      (((Mat_.lift (ShiftedDotted.tqftPart R ⋙ GradedObject.eval
        (j - cableNumPositive P o (colourMult e n) + 2 * cableNumNegative P o (colourMult e n)))
      ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (boundedAboveOperation
          ((ArcDiagram.ofPD (P.cable (colourMult e n))).shiftedDotOp
            (ArcDiagram.isDrawable_ofPD _))
          (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (ArcDiagram.isDrawable_ofPD _)) (Or.inl rfl)
          (fun c => crossingBracket R ((P.cable (colourMult e n)).oddOver c))
          (fun c => boundedAbove_crossingBracket R ((P.cable (colourMult e n)).oddOver c))
        )).homology (i + cableNumNegative P o (colourMult e n))) := by
  have : Limits.HasFiniteBiproducts (ModuleCat.{0} R) := Abelian.hasFiniteBiproducts
  obtain ⟨φ⟩ := nonempty_cutCableComplex_identityBoxes (R := R) e n hn cut
  exact ⟨(HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℤ)
    (i + cableNumNegative P o (colourMult e n))).mapIso
      (((Mat_.lift (ShiftedDotted.tqftPart R ⋙ GradedObject.eval
        (j - cableNumPositive P o (colourMult e n) + 2 * cableNumNegative P o (colourMult e n)))
      ).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso φ)⟩

end PD

end Diagram

end
