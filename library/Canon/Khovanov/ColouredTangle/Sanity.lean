/-
Tests for the coloured complex of a tangle diagram.
-/
import Canon.BarNatan.DottedOperationAbove.Sanity
import Canon.BarNatan.DottedShifted.Sanity
import Canon.BarNatan.Movie
import Canon.BarNatan.OrientedTangle
import Canon.Khovanov.ColouredTangle
import Canon.Khovanov.JonesWenzlProjector.Projector
import Canon.Khovanov.ColouredHomology.CrossingComplex.Sanity
import Canon.Khovanov.ColouredHomology.Sanity
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector.Sanity
import Canon.Lemmas.BarNatan.ComplexSummands
import Canon.Lemmas.BarNatan.JonesWenzl.AboveCompose
import Canon.Lemmas.BarNatan.JonesWenzl.AboveFunctoriality
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.IdentityBoxes
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.RefineHole
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ShiftedEquiv
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TurnedCrossing
import Canon.Lemmas.BarNatan.JonesWenzl.TwoStrandTrace
import Canon.Lemmas.Homology.CochainReading
import Canon.Models.FurtherTheory.ColouredLink.FramedMove

/-!
# Tests for the coloured complex of a tangle diagram

With crossingless tangles in the boxes the summands of the complex are the states of the small
crossings, in the degree and with the shift of their number of `1`-smoothings.  Their smoothings
are then computed: a strand carries the tangle of its box, turned when the strand is, the grid
turns all bands the same way, and a circle is the trace of its box, as in the cut cable of a
circle.  For one strand the complex of a crossing is Cooper and Krushkal's skein relation, and zero
boxes kill the complex.  The complex of a circle is that of the coloured link, with the homology
that the source computes, and no additive functor of flat diagrams has these values.
-/

namespace BarNatan

namespace ColouredTangleSanity

open CategoryTheory Diagram.PD.ColouredHomologySanity

/-- The small crossings of the cabled grid of one crossing. -/
abbrev Cell (m : ℕ) : Type := Fin m ×ₗ Fin m

/-- The smoothing of the grid by a state of its small crossings. -/
def gridState (m : ℕ) (oddOver : Bool) (σ : Cell m → Bool) : Smoothing (4 * m) :=
  (gridArcs m).smoothing fun c => crossingSmoothing oddOver (σ c)

/-- The number of `1`-smoothings of a state of a grid. -/
def ones {m : ℕ} (σ : Cell m → Bool) : ℕ := (Finset.univ.filter fun c => σ c = true).card

/-- The summands of the complex of a grid are its states: the one of `σ` has as degree and as
shift the number of `1`-smoothings. -/
theorem exists_cabledCrossing_summands (m : ℕ) (oddOver : Bool) :
    ∃ f : (Cell m → Bool) → ComplexSummand (cabledCrossing ℚ m oddOver),
      Function.Bijective f ∧ ∀ σ, ((f σ).1 : ℤ) = ones σ ∧
        ((cabledCrossing ℚ m oddOver).X (f σ).1).X (f σ).2 =
          ShiftedDotted.of ℚ (gridState m oddOver σ) (ones σ) := by
  obtain ⟨f, hf, hf'⟩ := exists_aboveComplexOp_summands (gridArcs m) (isDrawable_gridArcs m)
    (fun _ => crossingBracket ℚ oddOver) (fun _ => boundedAbove_crossingBracket ℚ oddOver)
    (fun _ => Bool) (fun _ b => if b then 1 else 0) (fun _ b => crossingSmoothing oddOver b)
    fun _ => exists_crossingBracket_summands oddOver
  have e : ∀ σ : Cell m → Bool, ∑ c, (if σ c then 1 else 0 : ℤ) = ones σ := fun σ => by
    rw [ones, Finset.natCast_card_filter]
  exact ⟨f, hf, fun σ => ⟨(hf' σ).1.trans (e σ),
    (hf' σ).2.trans (congrArg (ShiftedDotted.of ℚ _) (e σ))⟩⟩

/-- **The underlined terms.**  Bar-Natan puts in degree `0` the `0`-smoothing of a positive
crossing and the `1`-smoothing of a negative one.  In a grid of crossings of one sign that term is
in degree and shift `0`, or `m * m` if they are negative: one shift by the number of negative
crossings, as in `BarNatan.OrientedTangleDiagram.boxedTangleComplex`, gives that normalisation. -/
theorem exists_cabledCrossing_underlined (m : ℕ) (oddOver negative : Bool) :
    ∃ z : ComplexSummand (cabledCrossing ℚ m oddOver),
      (z.1 : ℤ) - (if negative then (m * m : ℤ) else 0) = 0 ∧
        ((cabledCrossing ℚ m oddOver).X z.1).X z.2 =
          ShiftedDotted.of ℚ (gridState m oddOver fun _ => negative)
            (if negative then (m * m : ℤ) else 0) := by
  obtain ⟨f, -, hf⟩ := exists_cabledCrossing_summands m oddOver
  have e : (ones (fun _ : Cell m => negative) : ℤ) = if negative then (m * m : ℤ) else 0 := by
    cases negative <;> simp [ones]
  exact ⟨f fun _ => negative, sub_eq_zero.2 ((hf _).1.trans e),
    (hf _).2.trans (congrArg (ShiftedDotted.of ℚ _) e)⟩

/-- The grid of one crossing is the radial disk substituted into itself. -/
theorem gridArcs_one_eq :
    let f : (Σ _ : Fin 1, Fin 1) ≃ Cell 1 :=
      ⟨fun _ => toLex (0, 0), fun _ => ⟨0, 0⟩, fun ⟨i, j⟩ => by fin_cases i; fin_cases j; rfl,
        fun c => Subsingleton.elim (α := Fin 1 × Fin 1) _ c⟩
    (∀ x, (gridArcs 1).pair
        (ArcDiagram.joinEnd (ls := fun _ _ => 4) (ks' := fun _ : Cell 1 => 4) f (fun _ => rfl) x) =
        ArcDiagram.joinEnd (ls := fun _ _ => 4) (ks' := fun _ : Cell 1 => 4) f (fun _ => rfl)
          (((ArcDiagram.radial 4).subst fun _ => ArcDiagram.radial 4).pair x)) ∧
      (gridArcs 1).loops = ((ArcDiagram.radial 4).subst fun _ => ArcDiagram.radial 4).loops := by
  decide +kernel

/-- **One strand gives back the complex of the crossing**, differential included. -/
theorem nonempty_cabledCrossing_one_iso (R : Type) [CommRing R] (oddOver : Bool) :
    Nonempty (cabledCrossing R 1 oddOver ≅ crossingBracket R oddOver) := by
  let hb := boundedAbove_crossingBracket R oddOver
  obtain ⟨e⟩ := ArcDiagram.nonempty_boundedAboveOperation_compose (R := R) (ArcDiagram.radial 4)
    (ArcDiagram.isDrawable_radial 4) (fun _ => ArcDiagram.radial 4)
    (fun _ => ArcDiagram.isDrawable_radial 4) _ (fun _ => rfl) (gridArcs 1) (isDrawable_gridArcs 1)
    gridArcs_one_eq.1 gridArcs_one_eq.2 (Or.inl rfl) (fun _ _ => crossingBracket R oddOver)
    (fun _ _ => hb) (fun _ => crossingBracket R oddOver) (fun _ => hb) fun _ => HEq.rfl
  obtain ⟨e₁⟩ := ArcDiagram.nonempty_boundedAboveOperation_radial (R := R)
    (ArcDiagram.isDrawable_radial 4) (Or.inl rfl) (crossingBracket R oddOver) hb
  obtain ⟨e₂⟩ := ArcDiagram.nonempty_boundedAboveOperation_radial (R := R)
    (ArcDiagram.isDrawable_radial 4) (Or.inl rfl)
    (boundedAboveOperation ((ArcDiagram.radial 4).shiftedDotOp (ArcDiagram.isDrawable_radial 4))
      (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (ArcDiagram.isDrawable_radial 4)) (Or.inl rfl)
      (fun _ : Fin 1 => crossingBracket R oddOver) fun _ => hb)
    (boundedAbove_boundedAboveOperation _ _ _ _ _)
  exact ⟨e ≪≫ e₂ ≪≫ e₁⟩

/-- **The differential of the grid**: between two states that differ in the cell `c` it is the
gluing of the saddle there with identities in the other cells, its sign `-1` to the number of
`1`-smoothings in the cells before `c`; between states that differ in two cells it is zero. -/
theorem cabledCrossing_d (R : Type) [CommRing R] (m : ℕ) (oddOver : Bool) (r : ℤ)
    (z : ((cabledCrossing R m oddOver).X r).ι) (w : ((cabledCrossing R m oddOver).X (r + 1)).ι)
    (c : Cell m) (hc : z.1 c ≠ w.1 c) :
    (cabledCrossing R m oddOver).d r (r + 1) z w =
        (-1 : ℤ) ^ (Finset.univ.filter fun l => l < c ∧ ((z.1 l).1 : ℤ) = 1).card •
          ((gridArcs m).shiftedDotOp (isDrawable_gridArcs m)).map (fun l => if l = c then
            summandD (crossingBracket R oddOver) (z.1 l) (w.1 l)
            else summandId (crossingBracket R oddOver) (z.1 l) (w.1 l)) ∧
      ∀ c', c' ≠ c → z.1 c' ≠ w.1 c' → (cabledCrossing R m oddOver).d r (r + 1) z w = 0 := by
  refine ⟨(DottedOperationAboveSanity.d_apply_of_eq_off (hc := Or.inl rfl) (by simp) z w c hc).trans
    (congrArg (· • _) ?_), fun c' h h' => DottedOperationAboveSanity.d_apply_of_two_ne
      (hc := Or.inl rfl) (by simp) z w c c' h.symm hc h'⟩
  have h01 : ∀ x : ComplexSummand (crossingBracket R oddOver), (x.1 : ℤ) = 0 ∨ (x.1 : ℤ) = 1 :=
    fun x => by
      by_contra h
      exact x.1.2 (HomologicalComplex.isZero_double_X _ _ _ (fun e => h (Or.inl e))
        fun e => h (Or.inr e))
  rw [show (∑ l ∈ Finset.univ.filter (· < c), ((z.1 l).1 : ℤ)) =
      ((Finset.univ.filter fun l => l < c ∧ ((z.1 l).1 : ℤ) = 1).card : ℤ) by
    rw [← Finset.filter_filter, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases h01 (z.1 l) with h | h <;> simp [h]]
  rw [Int.negOnePow_def]
  simp

/-- **The differential of one crossing is not zero.** -/
theorem cabledCrossing_one_d_ne_zero (oddOver : Bool) :
    (cabledCrossing ℚ 1 oddOver).d 0 1 ≠ 0 := by
  obtain ⟨e⟩ := nonempty_cabledCrossing_one_iso ℚ oddOver
  intro h
  have h1 := e.inv.comm 0 1
  rw [h, Limits.comp_zero, ← cancel_mono (e.hom.f 1)] at h1
  refine CrossingBracketSanity.crossingBracket_d_ne_zero oddOver ?_
  simpa using h1.symm

variable {s : List Bool}

/-- The tangles in the holes given by a state of every grid and a tangle for the boxes. -/
def slots (T : OrientedTangleDiagram s) (m : ℕ) (σ : T.Crossing → Cell m → Bool)
    (O : Smoothing (m + m)) : ∀ c, Smoothing (T.colouredSizes m c)
  | Sum.inl c => gridState m (T.oddOver c) (σ c)
  | Sum.inr _ => O

/-- The cable of a diagram smoothed by a state, with the tangle `O` in every box. -/
def stateSmoothing (T : OrientedTangleDiagram s) (m : ℕ) (σ : T.Crossing → Cell m → Bool)
    (O : Smoothing (m + m)) : Smoothing (s.length * m) :=
  (T.colouredArcs m).smoothing (slots T m σ O)

/-- The number of `1`-smoothings of a state of all grids. -/
def allOnes {T : OrientedTangleDiagram s} {m : ℕ} (σ : T.Crossing → Cell m → Bool) : ℕ :=
  ∑ c, ones (σ c)

/-- **The states.**  With a tangle in every box the complex before the shifts has one summand for
every state of all small crossings, in the degree of its number of `1`-smoothings and shifted by
the same number: the smoothing of the cable. -/
theorem exists_boxedBracket_summands (T : OrientedTangleDiagram s) (m : ℕ)
    (O : Smoothing (m + m)) :
    ∃ f : (T.Crossing → Cell m → Bool) → ComplexSummand (T.boxedBracket ℚ m
        (diagramComplex ℚ (ComplexShape.up ℤ) O)
        (BarNatan.boundedAbove_diagramComplex ℚ (ComplexShape.up ℤ) O)),
      Function.Bijective f ∧ ∀ σ, ((f σ).1 : ℤ) = allOnes σ ∧
        ((T.boxedBracket ℚ m (diagramComplex ℚ (ComplexShape.up ℤ) O)
            (BarNatan.boundedAbove_diagramComplex ℚ (ComplexShape.up ℤ) O)).X (f σ).1).X (f σ).2 =
          ShiftedDotted.of ℚ (stateSmoothing T m σ O) (allOnes σ) := by
  let S : Fin T.numCrossings ⊕ₗ T.ArcBox → Type := fun c =>
    Sum.elim (fun _ => Cell m → Bool) (fun _ => Unit) (ofLex c)
  let d : ∀ c, S c → ℤ := fun
    | Sum.inl _ => fun σ => (ones σ : ℤ)
    | Sum.inr _ => fun _ => 0
  let Q : ∀ c, S c → Smoothing (T.colouredSizes m c) := fun
    | Sum.inl c => fun σ => gridState m (T.oddOver c) σ
    | Sum.inr _ => fun _ => O
  obtain ⟨f, hf, hf'⟩ := exists_aboveComplexOp_summands (T.colouredArcs m)
    (T.isDrawable_colouredArcs m) (T.colouredSlots ℚ m (diagramComplex ℚ (ComplexShape.up ℤ) O))
    (T.boundedAbove_colouredSlots ℚ m _
      (BarNatan.boundedAbove_diagramComplex ℚ (ComplexShape.up ℤ) O)) S d Q (by
      rintro (c | j)
      · exact exists_cabledCrossing_summands m (T.oddOver c)
      · obtain ⟨z, hz, hz', hzu⟩ := exists_diagramComplex_summands O
        exact ⟨fun _ => z, ⟨fun _ _ _ => rfl, fun y => ⟨(), (hzu y).symm⟩⟩,
          fun _ => ⟨hz, hz'⟩⟩)
  let ext : (T.Crossing → Cell m → Bool) → ∀ c, S c := fun σ => fun
    | Sum.inl c => σ c
    | Sum.inr _ => ()
  have hext : Function.Bijective ext := by
    refine ⟨fun σ τ h => funext fun c => congrFun h (toLex (Sum.inl c)), fun x => ?_⟩
    refine ⟨fun c => x (toLex (Sum.inl c)), funext ?_⟩
    rintro (c | j) <;> rfl
  have hsum : ∀ σ, ∑ c, d c (ext σ c) = (allOnes σ : ℤ) := fun σ => by
    refine ((Equiv.sum_comp toLex fun c => d c (ext σ c)).symm.trans
      (Fintype.sum_sum_type _)).trans ?_
    rw [allOnes, Nat.cast_sum]
    exact add_eq_left.2 (Finset.sum_eq_zero fun j _ => rfl)
  have hQ : ∀ σ, (fun c => Q c (ext σ c)) = slots T m σ O := fun σ => by
    funext c
    rcases c with c | j <;> rfl
  refine ⟨f ∘ ext, hf.comp hext, fun σ => ⟨(hf' (ext σ)).1.trans (hsum σ), ?_⟩⟩
  refine (hf' (ext σ)).2.trans ?_
  rw [hQ, hsum]
  rfl

/-- In the shifted complex a summand of degree `r` is shifted by `r + m² (n₊ - n₋)`, as in
Bar-Natan's complex of the cable, and `r` runs from `-m² n₋` to `m² n₊`. -/
theorem shift_boxedTangleComplex (T : OrientedTangleDiagram s) (m : ℕ) (O : Smoothing (m + m))
    (x : ComplexSummand (T.boxedTangleComplex ℚ m (diagramComplex ℚ (ComplexShape.up ℤ) O)
      (BarNatan.boundedAbove_diagramComplex ℚ (ComplexShape.up ℤ) O))) :
    (((T.boxedTangleComplex ℚ m (diagramComplex ℚ (ComplexShape.up ℤ) O)
        (BarNatan.boundedAbove_diagramComplex ℚ (ComplexShape.up ℤ) O)).X x.1).X x.2).shift =
        (x.1 : ℤ) + (m * m : ℤ) * (T.numPositive - T.numNegative) ∧
      -((m * m : ℤ) * T.numNegative) ≤ x.1 ∧
      (x.1 : ℤ) ≤ (m * m : ℤ) * (T.numCrossings - T.numNegative) := by
  obtain ⟨f, hf, hf'⟩ := exists_boxedBracket_summands T m O
  obtain ⟨σ, hσ⟩ := hf.2 (unshiftSummand x)
  obtain ⟨h1, h2⟩ := hf' σ
  rw [hσ] at h1 h2
  have hle : allOnes σ ≤ T.numCrossings * (m * m) := by
    refine (Finset.sum_le_card_nsmul _ _ (m * m) fun c _ => ?_).trans ?_
    · refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ, Fintype.card_lex, Fintype.card_prod, Fintype.card_fin]
    · simp
  have hle' : (allOnes σ : ℤ) ≤ (T.numCrossings : ℤ) * (m * m) := by exact_mod_cast hle
  change (x.1 : ℤ) - -((m * m : ℤ) * T.numNegative) = allOnes σ at h1
  have h3 := congrArg ShiftedDotted.shift h2
  change _ = (allOnes σ : ℤ) at h3
  refine ⟨?_, by linarith [Int.natCast_nonneg (allOnes σ)], by linarith⟩
  change ShiftedDotted.shift (((T.boxedBracket ℚ m _
    (BarNatan.boundedAbove_diagramComplex ℚ (ComplexShape.up ℤ) O)).X
    (unshiftSummand x).1).X (unshiftSummand x).2) + _ = _
  rw [h3]
  linarith

/-- A complex with zero complexes in the boxes has no summand, when there is a box. -/
theorem isEmpty_boxedBracket {T : OrientedTangleDiagram s} (b : T.ArcBox) {m : ℕ}
    (C : CochainComplex (Mat_ (ShiftedDotted ℚ (m + m))) ℤ) (hC : boundedAbove C)
    (h : ∀ p, Limits.IsZero (C.X p)) (r : ℤ) :
    IsEmpty ((T.boxedBracket ℚ m C hC).X r).ι :=
  ⟨fun (x : AboveIndex (T.colouredSlots ℚ m C) r) => (x.1 (toLex (Sum.inr b))).1.2 (h _)⟩

/-- Homotopy equivalent complexes in the boxes give homotopy equivalent complexes. -/
theorem nonempty_homotopyEquiv_boxedBracket (T : OrientedTangleDiagram s) (m : ℕ)
    (C C' : CochainComplex (Mat_ (ShiftedDotted ℚ (m + m))) ℤ) (hC : boundedAbove C)
    (hC' : boundedAbove C') (h : Nonempty (HomotopyEquiv C C')) :
    Nonempty (HomotopyEquiv (T.boxedBracket ℚ m C hC) (T.boxedBracket ℚ m C' hC')) :=
  nonempty_homotopyEquiv_boundedAboveOperation _ _
    (ArcDiagram.isSlotAdditive_shiftedDotOp ℚ _ (T.isDrawable_colouredArcs m)) (Or.inl rfl) fun
    | Sum.inl _ => ⟨HomotopyEquiv.refl _⟩
    | Sum.inr _ => h

/-- The two linked copies: for rising differentials a crossing gets its cabled crossing. -/
theorem colouredSlots_crossing (T : OrientedTangleDiagram s) (m : ℕ)
    (C : CochainComplex (Mat_ (ShiftedDotted ℚ (m + m))) ℤ) (x : T.Crossing) :
    T.colouredSlots ℚ m C (toLex (Sum.inl x)) = cabledCrossing ℚ m (T.oddOver x) :=
  rfl

/-- A complex with falling differentials in the opposite degrees, where they rise. -/
noncomputable abbrev rising {V : Type*} [Category V] [Preadditive V] (K : ChainComplex V ℤ) :
    CochainComplex V ℤ :=
  (ChainComplex.cochainComplexEquivalence V).functor.obj K

/-- Cooper and Krushkal's projector, with falling differentials. -/
noncomputable abbrev fallingProjector (R : Type) [CommRing R] (m : ℕ) :
    ChainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ :=
  categorifiedProjector R (Or.inr rfl) m

/-- The holes of a cabled diagram with the grids at the crossings and the projector in the boxes,
for falling differentials. -/
noncomputable abbrev fallingHoles (R : Type) [CommRing R] (T : OrientedTangleDiagram s) (m : ℕ) :=
  T.colouredHoles R m (fun ov => readAlong (Or.inr rfl) (cabledCrossing R m ov))
    (fallingProjector R m)

theorem next_down : (ComplexShape.down ℤ).next 0 = -1 :=
  (ComplexShape.down ℤ).next_eq' (by simp)

/-- In these holes every degree is at most `0`. -/
theorem fallingHoles_degree_le (T : OrientedTangleDiagram s) (m : ℕ) :
    ∀ c (z : ComplexSummand (fallingHoles ℚ T m c)), (z.1 : ℤ) ≤ 0
  | Sum.inl v, z => by
    by_contra h
    refine z.1.2 (isZero_cabledCrossing_of_neg ℚ m (T.oddOver v) ?_)
    rw [next_down]
    omega
  | Sum.inr _, z => by
    by_contra h
    exact z.1.2 ((isCategorifiedProjector_categorifiedProjector ℚ _ m).isZero_of_pos _ (by omega))

/-- **The complex is one of Cooper and Krushkal's complexes**: it is bounded below, by the degree
`-m² n₋`. -/
theorem isZero_colouredTangleComplex (T : OrientedTangleDiagram s) (m : ℕ) {p : ℤ}
    (hp : p < -((m * m : ℤ) * T.numNegative)) : Limits.IsZero ((T.colouredTangleComplex ℚ m).X p) :=
  haveI : IsEmpty ((T.colouredTangleComplex ℚ m).X p).ι :=
    ⟨fun (w : AboveIndex (fallingHoles ℚ T m)
        (-p - (ComplexShape.down ℤ).next 0 * -((m * m : ℤ) * T.numNegative))) => by
      have h := Finset.sum_nonpos fun c (_ : c ∈ Finset.univ) =>
        fallingHoles_degree_le T m c (w.1 c)
      rw [w.2, next_down] at h
      omega⟩
  isZero_mat_of_isEmpty _

/-- **Which model of the projector is in the boxes does not matter**: any complex that is a
projector up to homotopy equivalence, put into the boxes, gives a complex equivalent to the coloured
one. -/
theorem nonempty_homotopyEquiv_colouredTangleComplex {R : Type} [CommRing R]
    (T : OrientedTangleDiagram s) (m : ℕ)
    (C : ChainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ) (hb : boundedAbove C)
    (hP : ∃ Q, IsCategorifiedProjector (Or.inr rfl) Q ∧ Nonempty (HomotopyEquiv C Q)) :
    Nonempty (HomotopyEquiv (rising (T.boxedTangleComplexAlong R m (Or.inr rfl) C hb))
      (T.colouredTangleComplex R m)) := by
  obtain ⟨Q, hQ, ⟨f⟩⟩ := hP
  obtain ⟨g⟩ := hQ.nonempty_homotopyEquiv (isCategorifiedProjector_categorifiedProjector R _ m)
  have hG := boundedAbove_readAlong_cabledCrossing R (Or.inr rfl : StepsByOne (ComplexShape.down ℤ))
  obtain ⟨φ⟩ := nonempty_homotopyEquiv_shiftedComplex
    (ShiftedDotted.shiftBy R (s.length * m) ((m * m : ℤ) * (T.numPositive - 2 * T.numNegative)))
    ((ComplexShape.down ℤ).next 0 * -((m * m : ℤ) * T.numNegative)) (Or.inr rfl)
    (nonempty_homotopyEquiv_boundedAboveOperation
      (T.boundedAbove_colouredHoles R m _ C (hG m) hb)
      (T.boundedAbove_colouredHoles R m _ (fallingProjector R m) (hG m)
        (boundedAbove_categorifiedProjector R _ m))
      (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (T.isDrawable_colouredArcs m)) (Or.inr rfl) fun
      | Sum.inl _ => ⟨HomotopyEquiv.refl _⟩
      | Sum.inr _ => ⟨f.trans g⟩)
  exact ⟨φ.cochainReading⟩

/-- **A diagram without crossings**: no shift is added and the coloured complex is the planar
composition, along the cable of the diagram, of the projector on every strand, whatever would be
put at a crossing.  So on crossingless tangles it replaces each strand by `m` parallel strands
composed with the projector and does nothing else. -/
theorem nonempty_colouredTangleComplex_iso_flat {R : Type} [CommRing R]
    (T : OrientedTangleDiagram s) (hT : T.numCrossings = 0) (m : ℕ)
    (G : Bool → ChainComplex (Mat_ (ShiftedDotted R (4 * m))) ℤ) (hG : ∀ ov, boundedAbove (G ov)) :
    Nonempty (T.colouredTangleComplex R m ≅ rising (T.boxedBracketAlong R m G
      (fallingProjector R m) (Or.inr rfl) hG (boundedAbove_categorifiedProjector R _ m))) := by
  let C := fallingProjector R m
  let hd : StepsByOne (ComplexShape.down ℤ) := Or.inr rfl
  let hb := boundedAbove_categorifiedProjector R hd m
  have : IsEmpty (Fin T.numCrossings) := by rw [hT]; infer_instance
  have hneg : T.numNegative = 0 := by simp [OrientedTangleDiagram.numNegative]
  have hpos : T.numPositive = 0 := by simp [OrientedTangleDiagram.numPositive]
  have hholes : T.colouredHoles R m (fun ov => readAlong hd (cabledCrossing R m ov)) C =
      T.colouredHoles R m G C := funext fun
    | Sum.inl x => isEmptyElim x
    | Sum.inr _ => rfl
  have e : T.boxedBracketAlong R m (fun ov => readAlong hd (cabledCrossing R m ov)) C hd
      (boundedAbove_readAlong_cabledCrossing R hd m) hb = T.boxedBracketAlong R m G C hd hG hb := by
    simp only [OrientedTangleDiagram.boxedBracketAlong]
    congr 1
  have key : ∀ a b : ℤ, a = 0 → b = 0 → Nonempty (shiftedComplex
      (ShiftedDotted.shiftBy R (s.length * m) a) b hd (T.boxedBracketAlong R m G C hd hG hb) ≅
        T.boxedBracketAlong R m G C hd hG hb) := by
    rintro _ _ rfl rfl
    exact nonempty_shiftedComplex_zero _ hd _
  obtain ⟨i⟩ := key ((m * m : ℤ) * (T.numPositive - 2 * T.numNegative))
    ((ComplexShape.down ℤ).next 0 * -((m * m : ℤ) * T.numNegative)) (by simp [hneg, hpos])
    (by simp [hneg])
  exact ⟨(ChainComplex.cochainComplexEquivalence _).functor.mapIso
    (eqToIso (congrArg (shiftedComplex _ _ hd) e) ≪≫ i)⟩

/-! ### Smoothings of examples -/

/-- Two strands that cross, from the ends `0` and `1` to the ends `2` and `3`; the crossing is
positive when the strand from `0` is on top. -/
def crossing (oddOver : Bool) : OrientedTangleDiagram [true, true, false, false] where
  toTangleDiagram := TangleDiagram.ofTable 4 1 ![4, 5, 6, 7, 0, 1, 2, 3] (fun _ => oddOver) 4
    ![1, 2, 3, 0, 0, 1, 2, 3] 0
  start := OrientedTangleDiagram.tableStart 4 1
    ![true, true, false, false, false, false, true, true]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- A circle without crossings. -/
def circle : OrientedTangleDiagram [] where
  numCrossings := 0
  arcs :=
    { pair := fun x => x
      pair_pair := fun _ => rfl
      pair_ne := fun x => x.elim (fun q => q.elim0) fun y => y.1.elim0
      loops := 1 }
  oddOver := Fin.elim0
  regions := 2
  region := fun x => x.elim (fun q => q.elim0) fun y => y.1.elim0
  base := fun _ => 0
  sides := fun _ => s(0, 1)
  isRegions := by unfold ArcDiagram.IsRegions; decide +kernel
  start := fun x => x.elim (fun q => q.elim0) fun y => y.1.elim0
  start_pair := fun x => x.elim (fun q => q.elim0) fun y => y.1.elim0
  start_opp := fun c => c.elim0
  start_outer := fun q => q.elim0
  left := fun _ => 0
  left_mem := fun _ => Sym2.mem_mk_left 0 1

/-- The tangle `e₁` on three strands. -/
def hook : Smoothing (3 + 3) :=
  Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap 0 (by decide))

/-- The three straight strands. -/
def straight (m : ℕ) : Smoothing (m + m) := Smoothing.ofDiagram (TemperleyLiebB.Diagram.id m)

/-- The crossings are signed as in the diagram. -/
theorem numPositive_crossing :
    (crossing false).numPositive = 1 ∧ (crossing false).numNegative = 0 ∧
      (crossing true).numPositive = 0 ∧ (crossing true).numNegative = 1 := by decide +kernel

/-- One box on each of the four arcs of a crossing, three on a kink, one on a circle. -/
theorem card_arcBox :
    Nat.card (crossing false).ArcBox = 4 ∧ Nat.card circle.ArcBox = 1 ∧
      Nat.card (OrientedTangleDiagram.kink true false).ArcBox = 3 := by
  simp only [Nat.card_eq_fintype_card]; decide +kernel

/-- A strand carries the tangle of its box, bottom first along the strand, and so turned by half a
turn when the strand is turned.  In the coloured complex the box holds the projector. -/
theorem stateSmoothing_strand :
    (∀ a : Bool, (OrientedTangleDiagram.strand a).colouredTangleComplex ℚ 3 =
      rising ((OrientedTangleDiagram.strand a).boxedTangleComplexAlong ℚ 3 (Or.inr rfl)
        (fallingProjector ℚ 3) (boundedAbove_categorifiedProjector ℚ _ 3))) ∧
      ((stateSmoothing (OrientedTangleDiagram.strand true) 3 (fun c => c.elim0) hook).pair =
        hook.pair) ∧
      ((stateSmoothing (OrientedTangleDiagram.strand false) 3 (fun c => c.elim0) hook).pair =
        fun q => hook.pair (q + 3) + 3) ∧
      hook.pair ≠ fun q => hook.pair (q + 3) + 3 :=
  ⟨fun _ => rfl, by decide +kernel⟩

/-- All small crossings of a grid smoothed alike turn the band at each side into the band at the
next side, nested, without circles, in the direction of the smoothing of one crossing. -/
theorem gridState_two :
    ∀ oddOver b : Bool,
      (gridState 2 oddOver fun _ => b).loopCount = 0 ∧
        ∀ q : Fin 4, ∀ p : Fin 2,
          (gridState 2 oddOver fun _ => b).pair (finProdFinEquiv (q, p)) =
            finProdFinEquiv ((crossingSmoothing oddOver b).pair q, p.rev) := by decide +kernel

/-- With one strand and straight boxes a crossing has its own two smoothings. -/
theorem stateSmoothing_crossing_one :
    ∀ oddOver b : Bool,
      (stateSmoothing (crossing oddOver) 1 (fun _ _ => b) (straight 1)).pair =
          (crossingSmoothing oddOver b).pair ∧
        (stateSmoothing (crossing oddOver) 1 (fun _ _ => b) (straight 1)).loopCount = 0 := by
  decide +kernel

/-- With straight boxes a crossing of two bands is its grid. -/
theorem stateSmoothing_crossing_two :
    ∀ oddOver : Bool, ∀ σ ∈ [fun _ => false, fun _ => true,
        fun c : Cell 2 => decide ((ofLex c).1 = 0)],
      (stateSmoothing (crossing oddOver) 2 (fun _ => σ) (straight 2)).pair =
        (gridState 2 oddOver σ).pair := by
  decide +kernel

/-- A hook in the boxes of two crossing bands turns each band back at its ends, whatever the
state. -/
theorem stateSmoothing_crossing_hook :
    ∀ q : Fin 4, (stateSmoothing (crossing false) 2 (fun _ _ => false)
        (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap 0 (by decide)))).pair
          (finProdFinEquiv (q, 0)) = finProdFinEquiv (q, 1) := by decide +kernel

open Diagram.Example in
/-- A circle is the trace of its box, as in the cut cable of the circle. -/
theorem stateSmoothing_circle :
    (stateSmoothing circle 2 (fun c => c.elim0) (straight 2)).loopCount = 2 ∧
      (stateSmoothing circle 3 (fun c => c.elim0) hook).loopCount = 2 ∧
      ((Diagram.PD.cutCable circleComponents (fun _ => 3) (fun _ => Nat.succ_pos 2)
          circleCut).smoothing (Diagram.PD.ColouredHomologySanity.slots _
            (fun _ => false) (fun _ => hook))).loopCount =
        (stateSmoothing circle 3 (fun c => c.elim0) hook).loopCount := by decide +kernel

/-- **The values of the grid of two doubled strands**: the two pairings of the smoothing of degree
`0`, and one of degree `1`, listed by the eight points counterclockwise from the bottom left, all
without circles. -/
theorem cabledCrossing_two_values (oddOver : Bool) :
    ∀ r ∈ [((0 : ℤ), if oddOver then ![3, 2, 1, 0, 7, 6, 5, 4] else ![7, 6, 5, 4, 3, 2, 1, 0]),
      (1, if oddOver then ![1, 0, 3, 2, 7, 6, 5, 4] else ![1, 0, 5, 4, 3, 2, 7, 6])],
      ∃ x : ComplexSummand (cabledCrossing ℚ 2 oddOver), (x.1 : ℤ) = r.1 ∧
        (((cabledCrossing ℚ 2 oddOver).X x.1).X x.2).shift = r.1 ∧
        (ShiftedDotted.smoothing (((cabledCrossing ℚ 2 oddOver).X x.1).X x.2)).pair =
          (r.2 : Fin 8 → Fin 8) ∧
        (ShiftedDotted.smoothing (((cabledCrossing ℚ 2 oddOver).X x.1).X x.2)).loopCount = 0 := by
  obtain ⟨f, -, hf⟩ := exists_cabledCrossing_summands 2 oddOver
  have key : ∀ (σ : Cell 2 → Bool) (d : ℤ) (P : Fin 8 → Fin 8), (ones σ : ℤ) = d →
      (gridState 2 oddOver σ).pair = P → (gridState 2 oddOver σ).loopCount = 0 →
      ∃ x : ComplexSummand (cabledCrossing ℚ 2 oddOver), (x.1 : ℤ) = d ∧
        (((cabledCrossing ℚ 2 oddOver).X x.1).X x.2).shift = d ∧
        (ShiftedDotted.smoothing (((cabledCrossing ℚ 2 oddOver).X x.1).X x.2)).pair = P ∧
        (ShiftedDotted.smoothing (((cabledCrossing ℚ 2 oddOver).X x.1).X x.2)).loopCount = 0 :=
    fun σ d P hd hp hl => ⟨f σ, (hf σ).1.trans hd, by rw [(hf σ).2]; exact hd,
      by rw [(hf σ).2]; exact hp, by rw [(hf σ).2]; exact hl⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, forall_const, and_true]
  refine ⟨key (fun _ => false) _ _ (by simp [ones]) ?_ ?_,
    key (fun x => decide (ofLex x = (if oddOver then 1 else 0, 0))) _ _ ?_ ?_ ?_⟩ <;>
    (cases oddOver <;> decide +kernel)

/-- With one strand the grid is the crossing: one summand for each of its two smoothings, in
the degree and with the shift of its number of `1`-smoothings. -/
theorem cabledCrossing_one (oddOver : Bool) :
    ∃ f : Bool → ComplexSummand (cabledCrossing ℚ 1 oddOver), Function.Bijective f ∧
      ∀ b, ((f b).1 : ℤ) = (if b then 1 else 0) ∧
        (((cabledCrossing ℚ 1 oddOver).X (f b).1).X (f b).2).shift = (if b then 1 else 0) ∧
        (ShiftedDotted.smoothing (((cabledCrossing ℚ 1 oddOver).X (f b).1).X (f b).2)).pair =
          (crossingSmoothing oddOver b).pair ∧
        (ShiftedDotted.smoothing
          (((cabledCrossing ℚ 1 oddOver).X (f b).1).X (f b).2)).loopCount = 0 := by
  obtain ⟨f, hb, hf⟩ := exists_cabledCrossing_summands 1 oddOver
  let c : Bool → Cell 1 → Bool := fun b _ => b
  have hc : Function.Bijective c := by decide +kernel
  refine ⟨f ∘ c, hb.comp hc, fun b => ?_⟩
  simp only [Function.comp_apply]
  have h1 : (ones (c b) : ℤ) = if b then 1 else 0 := by cases b <;> decide +kernel
  rw [(hf (c b)).2]
  refine ⟨(hf (c b)).1.trans h1, ?_, ?_, ?_⟩
  · exact h1
  · exact (show ∀ o b : Bool, (gridState 1 o (c b)).pair = (crossingSmoothing o b).pair by
      decide +kernel) oddOver b
  · exact (show ∀ o b : Bool, (gridState 1 o (c b)).loopCount = 0 by decide +kernel) oddOver b

section Pair

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {D : ArcDiagram ι ks k}

open ArcDiagram in
/-- A point joined to a hole, to the tangle there and back to the rim is joined to that rim
point. -/
theorem smoothing_pair_of_hole (hD : D.IsDrawable) (O : ∀ i, Smoothing (ks i)) {q q' : Fin k}
    {c : ι} {p p' : Fin (ks c)} (hp : (O c).pair p = p')
    (h : D.pair (Sum.inl q) = Sum.inr ⟨c, p⟩) (h' : D.pair (Sum.inl q') = Sum.inr ⟨c, p'⟩) :
    (D.smoothing O).pair q = q' := by
  have : IsEmpty (Σ _ : ι, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
  rw [hD.smoothing_pair]
  refine Sum.inl_injective (β := Σ y : Σ _ : ι, Fin 0, Fin y.2.elim0) ?_
  refine ((D.subst fun i => (O i).toArcDiagram).inl_outerPair _).trans
    (subst_pair_eq_of_rel (fun e => ?_) ?_)
  · obtain rfl := Sum.inl_injective e
    obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr_injective (h.symm.trans h'))).2
    exact (O c).pair_ne p hp
  · exact (substRel_rim_out (p := p) (by rw [← h, D.pair_pair])).symm.trans
      ((substRel_arc c (congrArg Sum.inl hp)).trans
        (substRel_rim_out (p := p') (by rw [← h', D.pair_pair])))

open ArcDiagram in
/-- The arcs of a composite depend only on the arcs in the holes. -/
theorem smoothing_pair_congr {O O' : ∀ i, Smoothing (ks i)} (h : ∀ i, (O i).pair = (O' i).pair) :
    (D.smoothing O).pair = (D.smoothing O').pair := by
  have : IsEmpty (Σ _ : ι, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
  have e : substArc D (fun i => (O i).toArcDiagram) =
      substArc D (fun i => (O' i).toArcDiagram) := by
    funext z
    rcases z with x | ⟨i, x⟩
    · rfl
    · simp only [substArc, Smoothing.toArcDiagram, Sum.map_inr, Sigma.map, h i]
  have e' : D.smoothingPair O = D.smoothingPair O' := funext fun q => by
    refine Sum.inl_injective (β := Σ y : Σ _ : ι, Fin 0, Fin y.2.elim0) ?_
    refine ((D.subst fun i => (O i).toArcDiagram).inl_outerPair q).trans
      (Eq.trans ?_ ((D.subst fun i => (O' i).toArcDiagram).inl_outerPair q).symm)
    simp only [ArcDiagram.subst, e]
  funext q
  simp only [ArcDiagram.smoothing, e']

end Pair

/-- **A strand carries the projector**: the summands are those of the projector with falling
differentials, in the opposite degrees, with the same shifts and with the same arcs, read with the
bottom of the box at the end at which the strand starts, so turned by half a turn on the reversed
strand. -/
theorem colouredTangleComplex_strand (a : Bool) (m : ℕ) :
    ∃ f : ComplexSummand (fallingProjector ℚ m) →
        ComplexSummand ((OrientedTangleDiagram.strand a).colouredTangleComplex ℚ m),
      Function.Bijective f ∧ ∀ y,
        ((f y).1 : ℤ) = -y.1 ∧
        ((((OrientedTangleDiagram.strand a).colouredTangleComplex ℚ m).X (f y).1).X (f y).2).shift =
          (((fallingProjector ℚ m).X y.1).X y.2).shift ∧
        let θ : Fin 2 × Fin m → Fin (m + m) := fun q =>
          Fin.cast (two_mul m) (finProdFinEquiv (if a then q.1 else q.1.rev, q.2))
        ∀ q q', (ShiftedDotted.smoothing (((fallingProjector ℚ m).X y.1).X y.2)).pair (θ q) = θ q' →
          (ShiftedDotted.smoothing
            ((((OrientedTangleDiagram.strand a).colouredTangleComplex ℚ m).X (f y).1).X
              (f y).2)).pair (finProdFinEquiv q) = finProdFinEquiv q' := by
  let C := fallingProjector ℚ m
  let T := OrientedTangleDiagram.strand a
  let Ω := fallingHoles ℚ T m
  have hcard : Fintype.card T.ArcBox = 1 := by revert T; cases a <;> decide +kernel
  obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.1 hcard
  have hall : ∀ c : Fin T.numCrossings ⊕ₗ T.ArcBox, c = toLex (Sum.inr j) := by
    rintro (c | i)
    · exact Fin.elim0 c
    · exact congrArg (toLex ∘ Sum.inr) (hj i)
  have hneg : T.numNegative = 0 := by revert T; cases a <;> decide +kernel
  have hpos : T.numPositive = 0 := by revert T; cases a <;> decide +kernel
  let N : ℤ := (ComplexShape.down ℤ).next 0 * -((m * m : ℤ) * T.numNegative)
  have hN : N = 0 := by simp [N, hneg]
  let w : ComplexSummand C → ∀ c, ComplexSummand (Ω c) := fun y => fun
    | Sum.inl c => Fin.elim0 c
    | Sum.inr _ => y
  have hw : ∀ y, ∑ c, ((w y c).1 : ℤ) = -(-(y.1 : ℤ)) - N := fun y => by
    rw [hN, neg_neg, sub_zero]
    exact Fintype.sum_eq_single (toLex (Sum.inr j)) (f := fun c => ((w y c).1 : ℤ))
      fun c h => absurd (hall c) h
  let f : ComplexSummand C → ComplexSummand (T.colouredTangleComplex ℚ m) := fun y =>
    let u : ((T.colouredTangleComplex ℚ m).X (-(y.1 : ℤ))).ι :=
      (⟨w y, hw y⟩ : AboveIndex Ω (-(-(y.1 : ℤ)) - N))
    ⟨⟨_, not_isZero_of_summand u⟩, u⟩
  refine ⟨f, ⟨fun y y' e => ?_, fun x => ?_⟩, fun y => ⟨rfl, ?_, ?_⟩⟩
  · exact congrFun (congrArg (fun x : ComplexSummand (T.colouredTangleComplex ℚ m) =>
      (x.2 : AboveIndex Ω (-(x.1 : ℤ) - N)).1) e) (toLex (Sum.inr j))
  · let v : AboveIndex Ω (-(x.1 : ℤ) - N) := x.2
    refine ⟨v.1 (toLex (Sum.inr j)), ?_⟩
    have hv : w (v.1 (toLex (Sum.inr j))) = v.1 := funext fun c => by
      obtain rfl := hall c
      rfl
    have hd : -((v.1 (toLex (Sum.inr j))).1 : ℤ) = x.1 := by
      have h := (hw _).symm.trans ((congrArg (fun g => ∑ c, ((g c).1 : ℤ)) hv).trans v.2)
      omega
    refine Sigma.ext (Subtype.ext hd) ?_
    exact Subtype.heq_iff_coe_eq (fun (g : ∀ c, ComplexSummand (Ω c)) =>
      iff_of_eq (congrArg (fun d : ℤ => ∑ i, ((g i).1 : ℤ) = -d - N) hd)) |>.2 hv
  · change (∑ c, (((Ω c).X (w y c).1).X (w y c).2).shift) +
      (m * m : ℤ) * (T.numPositive - 2 * T.numNegative) = _
    rw [hneg, hpos, Fintype.sum_eq_single (toLex (Sum.inr j))
      (f := fun c => (((Ω c).X (w y c).1).X (w y c).2).shift) fun c h => absurd (hall c) h]
    simp [w]
    rfl
  · intro θ q q' hq
    have hcut : ∀ (j : T.ArcBox) (e : Fin 2),
        (ArcDiagram.cutBands T.arcs T.boxArc T.isParallel_boxArc.isCut).pair (Sum.inl e) =
          Sum.inr ⟨toLex (Sum.inr j), if a then e else e.rev⟩ :=
      (show ∀ (b : Bool) (j : (OrientedTangleDiagram.strand b).ArcBox) (e : Fin 2),
        (ArcDiagram.cutBands (OrientedTangleDiagram.strand b).arcs
          (OrientedTangleDiagram.strand b).boxArc
          (OrientedTangleDiagram.strand b).isParallel_boxArc.isCut).pair (Sum.inl e) =
            Sum.inr ⟨toLex (Sum.inr j), if b then e else e.rev⟩ by
          intro b
          cases b <;> intro j e <;> fin_cases j <;> fin_cases e <;> rfl) a
    have hpair : ∀ r : Fin 2 × Fin m, (T.colouredArcs m).pair (Sum.inl (finProdFinEquiv r)) =
        Sum.inr ⟨toLex (Sum.inr j), θ r⟩ := fun ⟨e, r⟩ => by
      have h := ArcDiagram.cable_pair_cableEnd m (T.colouredSizes_eq m)
        (ArcDiagram.cutBands T.arcs T.boxArc T.isParallel_boxArc.isCut) (Sum.inl e) r.rev
      rw [ArcDiagram.cableEnd_inl_val, hcut j, ArcDiagram.cableEnd_inr_val, Fin.rev_rev] at h
      exact h
    exact smoothing_pair_of_hole (c := toLex (Sum.inr j)) (T.isDrawable_colouredArcs m)
      (fun c => ShiftedDotted.smoothing (((Ω c).X (w y c).1).X (w y c).2)) hq (hpair q) (hpair q')

/-- A moved complex, read in the opposite degrees and back, is the moved complex. -/
theorem nonempty_rising_shiftedComplex_iso {R : Type} [CommRing R] {k : ℕ} (q a : ℤ)
    (K : CochainComplex (Mat_ (ShiftedDotted R k)) ℤ) :
    Nonempty (rising (shiftedComplex (ShiftedDotted.shiftBy R k q)
        ((ComplexShape.down ℤ).next 0 * a) (Or.inr rfl) (readAlong (Or.inr rfl) K)) ≅
      shiftedComplex (ShiftedDotted.shiftBy R k q) a (Or.inl rfl) K) := by
  have e : ∀ p : ℤ, (ComplexShape.down ℤ).next 0 *
      (-p - (ComplexShape.down ℤ).next 0 * a) = p - a := fun p => by
    rw [next_down]
    ring
  let F := (ShiftedDotted.shiftBy R k q).mapMat_
  exact ⟨HomologicalComplex.Hom.isoOfComponents (fun p => F.mapIso (K.XIsoOfEq (e p)))
    fun p q _ => (F.map_comp _ _).symm.trans
      ((congrArg _ (show (K.XIsoOfEq (e p)).hom ≫ K.d (p - a) (q - a) =
        K.d _ _ ≫ (K.XIsoOfEq (e q)).hom by simp)).trans (F.map_comp _ _))⟩

/-- The cable with one strand of a crossing, its boxes filled, is the radial disk. -/
theorem fillBoxes_crossing (oddOver : Bool) :
    (∀ x, (ArcDiagram.radial 4).pair (ArcDiagram.joinEnd
        (ls := ArcDiagram.holeSizes (κ := (crossing oddOver).ArcBox) fun _ : Fin 1 => 4)
        (ArcDiagram.boxSlot (Fin 1) (crossing oddOver).ArcBox)
        (ArcDiagram.boxSlot_sizes (κ := (crossing oddOver).ArcBox)) x) =
      ArcDiagram.joinEnd (ArcDiagram.boxSlot (Fin 1) (crossing oddOver).ArcBox)
        (ArcDiagram.boxSlot_sizes (κ := (crossing oddOver).ArcBox))
        ((((crossing oddOver).colouredArcs 1).subst
          (ArcDiagram.boxParts (fun _ : Fin 1 => 4) fun _ => 1)).pair x)) ∧
      (ArcDiagram.radial 4).loops = (((crossing oddOver).colouredArcs 1).subst
        (ArcDiagram.boxParts (fun _ : Fin 1 => 4) fun _ => 1)).loops := by
  cases oddOver <;> decide +kernel

/-- **Cooper and Krushkal's skein relation.**  For one strand, which needs no projector, the
coloured complex of a positive crossing is its `0`-smoothing with shift `1` in degree `0`, its
`1`-smoothing with shift `2` in degree `1` and the saddle between them; for a negative crossing the
degrees are `-1` and `0` and the shifts `-2` and `-1`. -/
theorem colouredTangleComplex_crossing_one (oddOver : Bool) :
    Nonempty (HomotopyEquiv ((crossing oddOver).colouredTangleComplex ℚ 1)
      (shiftedComplex (ShiftedDotted.shiftBy ℚ 4 (if oddOver then -2 else 1))
        (if oddOver then -1 else 0) (Or.inl rfl) (crossingBracket ℚ oddOver))) := by
  let T := crossing oddOver
  let hd : StepsByOne (ComplexShape.down ℤ) := Or.inr rfl
  let I := diagramComplex ℚ (ComplexShape.down ℤ) (straight 1)
  have hI : boundedAbove I := BarNatan.boundedAbove_diagramComplex ℚ _ _
  obtain ⟨φ⟩ := nonempty_homotopyEquiv_colouredTangleComplex T 1 I hI
    ⟨I, strand_projector hd 0, ⟨.refl I⟩⟩
  have hG := boundedAbove_readAlong_cabledCrossing ℚ hd 1
  let G := fun ov => readAlong hd (cabledCrossing ℚ 1 ov)
  obtain ⟨e₁⟩ := nonempty_boundedAboveOperation_fillBoxes hd (T.isDrawable_colouredArcs 1)
    (ArcDiagram.isDrawable_radial 4) (fillBoxes_crossing oddOver).1 (fillBoxes_crossing oddOver).2
    (T.colouredHoles ℚ 1 G I) (T.boundedAbove_colouredHoles ℚ 1 G I hG hI) fun _ => rfl
  obtain ⟨e₂⟩ := ArcDiagram.nonempty_boundedAboveOperation_radial (ArcDiagram.isDrawable_radial 4)
    hd (G oddOver) (hG oddOver)
  obtain ⟨e₃⟩ := nonempty_cabledCrossing_one_iso ℚ oddOver
  let e₄ : G oddOver ≅ readAlong hd (crossingBracket ℚ oddOver) :=
    HomologicalComplex.Hom.isoOfComponents
      (fun p => (HomologicalComplex.eval _ _ _).mapIso e₃) fun p q _ => e₃.hom.comm _ _
  have key : ∀ q a q' a' : ℤ, q = q' → a = a' → Nonempty (rising (shiftedComplex
      (ShiftedDotted.shiftBy ℚ 4 q) ((ComplexShape.down ℤ).next 0 * a) hd
        (T.boxedBracketAlong ℚ 1 G I hd hG hI)) ≅
      shiftedComplex (ShiftedDotted.shiftBy ℚ 4 q') a' (Or.inl rfl)
        (crossingBracket ℚ oddOver)) := by
    rintro q a _ _ rfl rfl
    obtain ⟨e₅⟩ := nonempty_rising_shiftedComplex_iso q a (crossingBracket ℚ oddOver)
    exact ⟨(ChainComplex.cochainComplexEquivalence _).functor.mapIso
      (shiftedComplexMapIso _ _ _ (e₁ ≪≫ e₂ ≪≫ e₄)) ≪≫ e₅⟩
  obtain ⟨ψ⟩ := key _ _ (if oddOver then -2 else 1) (if oddOver then -1 else 0)
    ((show ∀ b : Bool, (1 * 1 : ℤ) * ((crossing b).numPositive - 2 * (crossing b).numNegative) =
      if b then -2 else 1 by decide +kernel) oddOver)
    ((show ∀ b : Bool, -((1 * 1 : ℤ) * (crossing b).numNegative) =
      if b then -1 else 0 by decide +kernel) oddOver)
  exact ⟨φ.symm.trans (.ofIso ψ)⟩

/-- **Projectors in the boxes**: on two strands the coloured complex of a positive crossing has a
summand in degree `0` with shift `4`, that of a negative one a summand in degree `-4` with shift
`-8`: all small crossings `0`-smoothed and the identity in every box, moved by the four small
crossings; its arcs are those of the grid. -/
theorem colouredTangleComplex_crossing_two (oddOver : Bool) :
    ∃ x : (((crossing oddOver).colouredTangleComplex ℚ 2).X (if oddOver then -4 else 0)).ι,
      ((((crossing oddOver).colouredTangleComplex ℚ 2).X (if oddOver then -4 else 0)).X x).shift =
          (if oddOver then -8 else 4) ∧
        (ShiftedDotted.smoothing ((((crossing oddOver).colouredTangleComplex ℚ 2).X
          (if oddOver then -4 else 0)).X x)).pair =
          ((if oddOver then ![3, 2, 1, 0, 7, 6, 5, 4] else ![7, 6, 5, 4, 3, 2, 1, 0]) :
            Fin 8 → Fin 8) := by
  let C := fallingProjector ℚ 2
  have hC : IsCategorifiedProjector _ C := isCategorifiedProjector_categorifiedProjector ℚ _ 2
  obtain ⟨⟨p₀, z⟩, hp₀, hzs, ⟨hzd, -⟩, -⟩ := hC.exists_identity
  let T := crossing oddOver
  let Ω := fallingHoles ℚ T 2
  have hz : (ShiftedDotted.smoothing ((C.X p₀).X z)).pair = (straight 2).pair := funext fun q => by
    have h := congrArg (fun D : TemperleyLiebB.Diagram 2 2 =>
      boundaryEquiv 2 2 (D.1 ((boundaryEquiv 2 2).symm q))) hzd
    simp only [Smoothing.toDiagram, Equiv.apply_symm_apply] at h
    exact h
  have hx : ∀ i, ∃ x : ComplexSummand (Ω i), (x.1 : ℤ) = 0 ∧ (((Ω i).X x.1).X x.2).shift = 0 ∧
      (ShiftedDotted.smoothing (((Ω i).X x.1).X x.2)).pair =
        (slots T 2 (fun _ _ => false) (straight 2) i).pair := by
    rintro (v | j)
    · obtain ⟨f, -, hf⟩ := exists_cabledCrossing_summands 2 (T.oddOver v)
      obtain ⟨h1, h2⟩ := hf fun _ => false
      have key : ∀ r : ℤ, r = (f fun _ => false).1 →
          ∃ y : ((cabledCrossing ℚ 2 (T.oddOver v)).X r).ι,
            ((cabledCrossing ℚ 2 (T.oddOver v)).X r).X y =
              ShiftedDotted.of ℚ (gridState 2 (T.oddOver v) fun _ => false)
                (ones fun _ : Cell 2 => false) := by
        rintro _ rfl
        exact ⟨(f fun _ => false).2, h2⟩
      obtain ⟨y, hy⟩ := key ((ComplexShape.down ℤ).next 0 * 0)
        ((mul_zero _).trans (h1.trans (by simp [ones])).symm)
      let yι : ((Ω (toLex (Sum.inl v))).X 0).ι := y
      refine ⟨⟨⟨0, not_isZero_of_summand yι⟩, yι⟩, rfl,
        (congrArg ShiftedDotted.shift hy).trans ?_,
        (congrArg (fun X => (ShiftedDotted.smoothing X).pair) hy).trans rfl⟩
      simp [ones]
      rfl
    · exact ⟨⟨⟨p₀, not_isZero_of_summand z⟩, z⟩, hp₀, hzs, hz⟩
  choose x hx hxs hxp using hx
  have hN : ∀ b : Bool, (0 : ℤ) = -(if b then -4 else 0) - (ComplexShape.down ℤ).next 0 *
      -((2 * 2 : ℤ) * (crossing b).numNegative) := by
    rw [next_down]
    decide +kernel
  refine ⟨(⟨x, (Finset.sum_eq_zero fun i _ => hx i).trans (hN oddOver)⟩ :
    AboveIndex Ω (-(if oddOver then -4 else 0) - _)), ?_, ?_⟩
  · change (∑ i, (((Ω i).X (x i).1).X (x i).2).shift) +
      (2 * 2 : ℤ) * (T.numPositive - 2 * T.numNegative) = _
    rw [Finset.sum_eq_zero fun i _ => hxs i]
    exact (show ∀ b : Bool, (0 : ℤ) + (2 * 2 : ℤ) *
      ((crossing b).numPositive - 2 * (crossing b).numNegative : ℤ) =
        if b then -8 else 4 by decide +kernel) oddOver
  · refine (smoothing_pair_congr (D := T.colouredArcs 2) hxp).trans ?_
    exact (show ∀ b : Bool,
      (stateSmoothing (crossing b) 2 (fun _ _ => false) (straight 2)).pair =
        ((if b then ![3, 2, 1, 0, 7, 6, 5, 4] else ![7, 6, 5, 4, 3, 2, 1, 0]) :
          Fin 8 → Fin 8) by decide +kernel) oddOver

/-! ### The category `Kom_m` -/

/-- The category for tangles with four ends and two strands. -/
abbrev CrossingCategory : Type :=
  OrientedTangleDiagram.ColouredTangleCategory [true, true, false, false] ℚ 2

/-- The negative crossing of two doubled strands as an object of that category. -/
def crossingObj : CrossingCategory :=
  crossing true

/-- **The morphisms live on the shifted complexes**: the complex of which the morphisms from the
negative crossing of two doubled strands are chain maps has a summand in degree `-4` with shift
`-8`. -/
theorem colouredTangleCategory_crossing_two :
    ∃ x : ((OrientedTangleDiagram.ColouredTangleCategory.forget.obj crossingObj).X (-4)).ι,
      (((OrientedTangleDiagram.ColouredTangleCategory.forget.obj crossingObj).X (-4)).X x).shift =
        -8 :=
  (colouredTangleComplex_crossing_two true).imp fun _ h => h.1

/-- **The morphisms from a crossing to itself are not all equal**: the identity is not the zero
map, the complex having a summand. -/
theorem colouredTangleCategory_id_ne_zero :
    ¬ Subsingleton (crossingObj ⟶ crossingObj) := by
  intro h
  obtain ⟨x, -⟩ := colouredTangleCategory_crossing_two
  refine not_isZero_of_summand x ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
  have h0 := congrArg InducedCategory.Hom.hom
    (h.elim (𝟙 crossingObj) (InducedCategory.homMk 0))
  exact congrArg (fun f : _ ⟶ _ => HomologicalComplex.Hom.f f (-4)) h0

open ArcDiagram in
/-- **A quarter turn of the grid exchanges over and under**: turned by `ρ` quarter turns the
cabled crossing is the one with the band on top in the turned numbering of the sides. -/
theorem cabledCrossing_turn {R : Type} [CommRing R] {m : ℕ} (ρ : Fin 4) (ov ov' : Bool)
    (ho : ov' = (ov != decide (ρ = 1 ∨ ρ = 3))) :
    Nonempty (boundedAboveOperation
        ((turnedRadial (turnPoints m ρ)).shiftedDotOp (isDrawable_turnedRadial_turnPoints m ρ))
        (isSlotAdditive_shiftedDotOp R (turnedRadial (turnPoints m ρ))
          (isDrawable_turnedRadial_turnPoints m ρ))
        (Or.inl rfl : StepsByOne (ComplexShape.up ℤ))
        (fun _ => cabledCrossing R m ov') (fun _ => boundedAbove_cabledCrossing R m ov') ≅
      cabledCrossing R m ov) :=
  nonempty_turnedRadial_cabledCrossing R m ρ ov ov' ho

/-! ### Framed tangles and links -/

section Framed

open FurtherTheory.ColouredLink OrientedTangleDiagram

/-- **The coloured complex is an invariant of framed tangles**: it is the same, up to homotopy, for
two records of one diagram and for two diagrams that differ by Reidemeister moves in a disk and have
the same writhe. -/
theorem nonempty_homotopyEquiv_of_framed_move {s : List Bool} (R : Type) [CommRing R] (m : ℕ)
    (T T' : OrientedTangleDiagram s) (h : T.Iso T' ∨ RMove T T' ∧
      (T.numPositive : ℤ) - T.numNegative = T'.numPositive - T'.numNegative) :
    Nonempty (HomotopyEquiv (T.colouredTangleComplex R m) (T'.colouredTangleComplex R m)) :=
  (nonempty_homotopyEquiv_projectorComplex_of_step R m (Or.inr rfl) h).map
    HomotopyEquiv.cochainReading

/-- **A tangle without ends is a link**: its coloured complex, with a projector on every arc, is the
coloured complex of the link diagram, with one projector on every component and the shifts of its
cable, wherever the projectors stand. -/
theorem nonempty_homotopyEquiv_link (R : Type) [CommRing R] {m : ℕ} (hm : 0 < m)
    (T : OrientedTangleDiagram []) {k : ℕ} (e : (toPD T).Component ≃ Fin k)
    (cut : (toPD T).CutPoints (toOrientation T)) :
    Nonempty (HomotopyEquiv
      (Nat.zero_mul m ▸ T.colouredTangleComplex R m : CochainComplex (Mat_ (ShiftedDotted R 0)) ℤ)
      (rising (shiftedLinkComplex R e hm cut (Or.inr rfl)))) :=
  (Diagram.PD.ColouredHomologySanity.nonempty_homotopyEquiv_forget_obj R hm T e cut).map
    HomotopyEquiv.symm

end Framed

/-! ### The circle, and complexes of flat diagrams -/

section Circle

open TwoStrand ArcDiagram Diagram Diagram.PD Limits

/-- One circle as a flat diagram. -/
abbrev loop : OrientedTangleDiagram [] := OrientedTangleDiagram.circles 1 fun _ => true

/-- The holes of its cable: one box. -/
abbrev LoopHole : Type := Fin loop.numCrossings ⊕ₗ loop.ArcBox

/-- The box. -/
def loopBox : LoopHole := toLex (Sum.inr (toLex (Sum.inr (0 : Fin 1))))

theorem eq_loopBox : ∀ i : LoopHole, i = loopBox := by decide +kernel

/-- The box of the tangle is the box of the link. -/
def loopHoleEquiv : (Σ _ : TraceHole, Fin 1) ≃ LoopHole where
  toFun _ := loopBox
  invFun _ := ⟨toLex (Sum.inr 0), 0⟩
  left_inv := fun ⟨i, j⟩ => by
    obtain rfl := eq_box i
    obtain rfl := Subsingleton.elim j 0
    rfl
  right_inv i := (eq_loopBox i).symm

theorem loopSizes (c : LoopHole) :
    cutSizes (fun _ => 4) colourTwo (loopHoleEquiv.symm c).1 = loop.colouredSizes 2 c := by
  rw [eq_loopBox c]
  rfl

/-- The marked points of the cable of the circle. -/
abbrev LoopEnd : Type := ArcEnd LoopHole (loop.colouredSizes 2) (([] : List Bool).length * 2)

instance : DecidableEq LoopEnd := fun a b => instDecidableEqSum a b

/-- The marked points of the cut cable of the link, as marked points of the cable of the tangle. -/
abbrev loopEnd (x : ArcEnd (Σ _ : TraceHole, Fin 1)
    (fun x => cutSizes (fun _ => 4) colourTwo x.1) 0) : LoopEnd :=
  joinEnd (ls := fun (i : TraceHole) (_ : Fin 1) => cutSizes (fun _ => 4) colourTwo i)
    loopHoleEquiv loopSizes x

/-- The radial disk in the hole of the cut cable. -/
abbrev loopUnits (i : TraceHole) := radial (cutSizes (fun _ => 4) colourTwo i)

theorem colouredArcs_loop :
    (∀ x, (loop.colouredArcs 2).pair (loopEnd x) =
      loopEnd ((traceDiagram.subst loopUnits).pair x)) ∧
      (loop.colouredArcs 2).loops = (traceDiagram.subst loopUnits).loops := by
  refine ⟨?_, by decide +kernel⟩
  rintro (q | ⟨⟨i, j⟩, p⟩)
  · exact q.elim0
  · obtain rfl := eq_box i
    obtain rfl := Subsingleton.elim j 0
    exact (show ∀ p : Fin 4, (loop.colouredArcs 2).pair
      (loopEnd (Sum.inr ⟨⟨toLex (Sum.inr 0), 0⟩, p⟩)) = loopEnd ((traceDiagram.subst loopUnits).pair
        (Sum.inr ⟨⟨toLex (Sum.inr 0), 0⟩, p⟩)) by decide +kernel) p

/-- **The circle as a tangle and as a link**: its coloured complex for the colour two is the
complex of the link with that colour, the closed projector. -/
theorem nonempty_colouredTangleComplex_loop_iso (R : Type) [CommRing R] :
    Nonempty (loop.colouredTangleComplex R 2 ≅ rising
      (colouredComplex R loopComponent colourTwo (fun _ => Nat.two_pos) loopCut (Or.inr rfl))) := by
  let hd : StepsByOne (ComplexShape.down ℤ) := Or.inr rfl
  let Ω := cableHoles R doubleCircle colourTwo (rel_next_of_stepsByOne hd 0)
    fun j => categorifiedProjector R hd (colourTwo j)
  have hΩ : ∀ i, boundedAbove (Ω i) :=
    boundedAbove_cableHoles R _ _ _ fun j => boundedAbove_categorifiedProjector R hd (colourTwo j)
  have hG := boundedAbove_readAlong_cabledCrossing R hd 2
  obtain ⟨e₁⟩ := nonempty_colouredTangleComplex_iso_flat loop rfl 2 _ hG
  obtain ⟨e₂⟩ := nonempty_boundedAboveOperation_compose (R := R) traceDiagram
    (isDrawable_cutCable _ _ _ _) loopUnits (fun i => isDrawable_radial _) loopHoleEquiv loopSizes
    (loop.colouredArcs 2) (loop.isDrawable_colouredArcs 2) colouredArcs_loop.1 colouredArcs_loop.2
    hd (fun i _ => Ω i) (fun i _ => hΩ i)
    (loop.colouredHoles R 2 _ (categorifiedProjector R hd 2))
    (loop.boundedAbove_colouredHoles R 2 _ _ hG (boundedAbove_categorifiedProjector R hd 2))
    fun c => by rw [eq_loopBox c]; exact HEq.rfl
  exact ⟨e₁ ≪≫ (ChainComplex.cochainComplexEquivalence _).functor.mapIso
    (e₂ ≪≫ boundedAboveMapIso _ _ _ hd fun i =>
      (nonempty_boundedAboveOperation_radial (isDrawable_radial _) hd (Ω i) (hΩ i)).some)⟩

/-- Khovanov's field theory in the quantum degree `q`. -/
noncomputable abbrev fieldTheory (q : ℤ) : Mat_ (ShiftedDotted ℚ 0) ⥤ ModuleCat.{0} ℚ :=
  haveI : HasFiniteBiproducts (ModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
  Mat_.lift (ShiftedDotted.tqftPart ℚ ⋙ GradedObject.eval q)

/-- The homology in degree `i` and quantum degree `q` of a complex of circles up to homotopy. -/
noncomputable abbrev homologyAt (q i : ℤ) :
    HomotopyCategory (Mat_ (ShiftedDotted ℚ 0)) (ComplexShape.up ℤ) ⥤ ModuleCat.{0} ℚ :=
  (fieldTheory q).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ HomotopyCategory.homologyFunctor _ _ i

/-- It is the homology of the complex. -/
noncomputable def homologyAtIso (q i : ℤ) (K : CochainComplex (Mat_ (ShiftedDotted ℚ 0)) ℤ) :
    (homologyAt q i).obj ((HomotopyCategory.quotient _ _).obj K) ≅
      (((fieldTheory q).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology i :=
  (HomotopyCategory.homologyFunctorFactors _ _ i).app _

/-- The homology of a moved complex is that of the complex, moved. -/
theorem nonempty_homologyAt_shiftedComplex (a b q i : ℤ)
    (K : CochainComplex (Mat_ (ShiftedDotted ℚ 0)) ℤ) :
    Nonempty ((homologyAt q i).obj ((HomotopyCategory.quotient _ _).obj
        (shiftedComplex (ShiftedDotted.shiftBy ℚ 0 a) b (Or.inl rfl) K)) ≅
      (homologyAt (q - a) (i - b)).obj ((HomotopyCategory.quotient _ _).obj K)) := by
  have : HasFiniteBiproducts (ModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
  have := additive_mapMat (ShiftedDotted.shiftBy ℚ 0 a)
  let β : (ShiftedDotted.shiftBy ℚ 0 a).mapMat_ ⋙ fieldTheory q ≅ fieldTheory (q - a) :=
    Mat_.liftUnique (ShiftedDotted.tqftPart ℚ ⋙ GradedObject.eval (q - a))
      ((ShiftedDotted.shiftBy ℚ 0 a).mapMat_ ⋙ fieldTheory q)
      (NatIso.ofComponents (fun X => Iso.refl _) (fun f => (Category.comp_id _).trans
          (Category.id_comp _).symm) ≪≫
        Functor.isoWhiskerLeft (ShiftedDotted.shiftBy ℚ 0 a)
          (Mat_.embeddingLiftIso (ShiftedDotted.tqftPart ℚ ⋙ GradedObject.eval q)) ≪≫
        ShiftedDotted.tqftPartShiftIso a q)
  exact ⟨homologyAtIso q i _ ≪≫
    HomologicalComplex.homologyIsoSc' _ (i - 1) i (i + 1) (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso (ShortComplex.isoMk (β.app _) (β.app _) (β.app _)
      (β.hom.naturality (K.d (i - 1 - b) (i - b))).symm
      (β.hom.naturality (K.d (i - b) (i + 1 - b))).symm) ≪≫
    (HomologicalComplex.homologyIsoSc'
      (((fieldTheory (q - a)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (i - 1 - b) (i - b) (i + 1 - b) (by simp; omega) (by simp; omega)).symm ≪≫
    (homologyAtIso (q - a) (i - b) K).symm⟩

/-- **The homology of the circle of colour two** has infinite rank, as the source computes it: rank
one in the degrees `k + 2` and `2 k + 2` for every even `k`. -/
theorem finrank_colouredTangleComplex_loop {k : ℕ} (hk : Even k) :
    Module.finrank ℚ ((((fieldTheory (2 * (k : ℤ) + 2)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (loop.colouredTangleComplex ℚ 2)).homology ((k : ℤ) + 2)) = 1 := by
  have : HasFiniteBiproducts (ModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
  let C := fun j : Fin 1 =>
    categorifiedProjector ℚ (c := ComplexShape.down ℤ) (Or.inr rfl) (colourTwo j)
  have hb : ∀ j, boundedAbove (C j) := fun j => boundedAbove_categorifiedProjector ℚ _ _
  have hP : ∀ j, ∃ Q, IsCategorifiedProjector (Or.inr rfl) Q ∧ Nonempty (HomotopyEquiv (C j) Q) :=
    fun j => ⟨_, isCategorifiedProjector_categorifiedProjector ℚ _ _, ⟨HomotopyEquiv.refl _⟩⟩
  obtain ⟨e⟩ := nonempty_colouredTangleComplex_loop_iso ℚ
  obtain ⟨E⟩ := nonempty_homotopyEquiv_traceComplex C hb hP
  let F := fieldTheory (2 * (k : ℤ) + 2)
  let K := (F.mapHomologicalComplex (ComplexShape.down ℤ)).obj (TwoStrand.traceComplex ℚ)
  let i₁ := (F.mapHomotopyEquiv
    ((HomotopyEquiv.ofIso e).trans E.cochainReading)).toHomologyIso ((k : ℤ) + 2)
  let i₂ := K.restrictionHomologyIso ComplexShape.embeddingUpIntDownInt ((k : ℤ) + 1) ((k : ℤ) + 2)
    ((k : ℤ) + 3) (by simp; omega) (by simp; omega) rfl rfl rfl (by simp; omega) (by simp; omega)
  refine (i₁ ≪≫ i₂).toLinearEquiv.finrank_eq.trans ?_
  exact (finrank_homologyPart loopComponent loopCut C hb hP).symm.trans
    (finrank_homologyPart_next loopComponent loopCut C hb hP hk)

/-- The coloured complex of the empty diagram lives in degree `0`. -/
theorem isZero_colouredTangleComplex_empty {p : ℤ} (hp : p ≠ 0) :
    IsZero (((OrientedTangleDiagram.circles 0 fun _ => true).colouredTangleComplex ℚ 2).X p) := by
  let T := OrientedTangleDiagram.circles 0 fun _ => true
  let hd : StepsByOne (ComplexShape.down ℤ) := Or.inr rfl
  have hG := boundedAbove_readAlong_cabledCrossing ℚ hd 2
  have : IsEmpty (Fin T.numCrossings ⊕ₗ T.ArcBox) :=
    ⟨(by decide +kernel : ∀ x : Fin T.numCrossings ⊕ₗ T.ArcBox, False)⟩
  obtain ⟨e₁⟩ := nonempty_colouredTangleComplex_iso_flat (R := ℚ) T rfl 2 _ hG
  obtain ⟨e₂⟩ := nonempty_boundedAboveOperation_isEmpty
    (isSlotAdditive_shiftedDotOp ℚ _ (T.isDrawable_colouredArcs 2)) hd _
    (T.boundedAbove_colouredHoles ℚ 2 _ _ hG (boundedAbove_categorifiedProjector ℚ hd 2))
  exact (isZero_oneSummand (c := ComplexShape.down ℤ) _ (neg_ne_zero.2 hp)).of_iso
    ((HomologicalComplex.eval _ _ p).mapIso e₁ ≪≫ (HomologicalComplex.eval _ _ (-p)).mapIso e₂)

/-- **Cabling has no value on complexes of flat diagrams.**  To replace every diagram of a complex
by its coloured complex one needs an additive functor from flat diagrams, with their cobordisms, to
complexes, if only up to homotopy.  For closed diagrams and the colour two there is none, whatever
it does with the shifts: a circle is the sum of two shifts of the empty diagram, and its coloured
complex is not.  So the assignment is made for diagrams. -/
theorem not_exists_additive_colouring :
    ¬ ∃ G : ShiftedDotted ℚ 0 ⥤ HomotopyCategory (Mat_ (ShiftedDotted ℚ 0)) (ComplexShape.up ℤ),
      G.Additive ∧ ∀ (n : ℕ) (j : ℤ), ∃ a b : ℤ,
        Nonempty (G.obj (ShiftedDotted.of ℚ (Smoothing.circles n) j) ≅
          (HomotopyCategory.quotient _ _).obj
            (shiftedComplex (ShiftedDotted.shiftBy ℚ 0 a) b (Or.inl rfl)
              ((OrientedTangleDiagram.circles n fun _ => true).colouredTangleComplex ℚ 2))) := by
  rintro ⟨G, hG, h⟩
  have : HasFiniteBiproducts (ModuleCat.{0} ℚ) := Abelian.hasFiniteBiproducts
  have hz : ∀ j : ℤ, ∃ b : ℤ, ∀ q i : ℤ, i ≠ b →
      IsZero ((homologyAt q i).obj (G.obj (ShiftedDotted.of ℚ (Smoothing.circles 0) j))) :=
    fun j => by
      obtain ⟨a, b, ⟨e⟩⟩ := h 0 j
      refine ⟨b, fun q i hi => IsZero.of_iso ?_ ((homologyAt q i).mapIso e ≪≫
        (nonempty_homologyAt_shiftedComplex a b q i _).some ≪≫ homologyAtIso _ _ _)⟩
      exact ShortComplex.isZero_homology_of_isZero_X₂ _
        ((fieldTheory (q - a)).map_isZero (isZero_colouredTangleComplex_empty (sub_ne_zero.2 hi)))
  obtain ⟨b₁, h₁⟩ := hz (0 + 1)
  obtain ⟨b₂, h₂⟩ := hz (0 - 1)
  have hc : ∀ q i : ℤ, i ≠ b₁ → i ≠ b₂ →
      IsZero ((homologyAt q i).obj (G.obj (ShiftedDotted.of ℚ (Smoothing.circles 1) 0))) :=
    fun q i hi₁ hi₂ => by
      obtain ⟨x, y, z, w, -, -, -, -, -, e⟩ := DottedShiftedSanity.exists_delooping ℚ 0
      let H := G ⋙ homologyAt q i
      have : H.Additive := inferInstance
      refine (IsZero.iff_id_eq_zero (H.obj _)).2 ?_
      rw [← CategoryTheory.Functor.map_id, ← e, H.map_add, H.map_comp, H.map_comp,
        (h₁ q i hi₁).eq_of_tgt (H.map x) 0, (h₂ q i hi₂).eq_of_tgt (H.map y) 0, zero_comp,
        zero_comp, add_zero]
  obtain ⟨a, b, ⟨e⟩⟩ := h 1 0
  let k : ℕ := 2 * ((b₁ - b).natAbs + (b₂ - b).natAbs)
  have hk := (homologyAtIso _ _ _).toLinearEquiv.finrank_eq.trans
    (finrank_colouredTangleComplex_loop (k := k) (even_two_mul _))
  obtain ⟨f⟩ := nonempty_homologyAt_shiftedComplex a b (2 * (k : ℤ) + 2 + a) ((k : ℤ) + 2 + b)
    (loop.colouredTangleComplex ℚ 2)
  rw [add_sub_cancel_right, add_sub_cancel_right] at f
  have := ModuleCat.isZero_iff_subsingleton.1
    ((hc (2 * (k : ℤ) + 2 + a) ((k : ℤ) + 2 + b) (by omega) (by omega)).of_iso
      (f.symm ≪≫ (homologyAt _ _).mapIso e.symm))
  exact zero_ne_one (Module.finrank_zero_of_subsingleton.symm.trans hk)

end Circle

end ColouredTangleSanity

end BarNatan
