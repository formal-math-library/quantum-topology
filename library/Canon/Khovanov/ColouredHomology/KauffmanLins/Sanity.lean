/-
Tests for the Kauffman–Lins evaluation.
-/
import Canon.Khovanov.ColouredHomology.KauffmanLins
import Canon.Diagram.Circle.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.EvaluationInvariance
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.IdentityBoxes
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.Invariance
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.KhovanovLoops
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.FurtherTheory.ColouredHomology.Chebyshev
import Canon.Lemmas.FurtherTheory.ColouredHomology.ColourZero
import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.TLBasic
import Canon.LinkPoly.MultiBracket.Sanity
import Canon.LinkPoly.MultiColoredJones.Sanity
import Canon.LinkPoly.ReducedColoredJones.Sanity
import Canon.LinkPoly.UnnormalizedJones.Sanity
import Canon.Models.FurtherNotions.CurveCount

/-!
# Tests for the Kauffman–Lins evaluation

In colour one it is the unnormalized Jones polynomial of the diagram: for the circle, for both
kinks and for the unknot with one crossing of each sign `q + q⁻¹`, for the right-handed trefoil
`q + q ^ 3 + q ^ 5 - q ^ 9`; the two oriented Hopf links have mirror values.  In all colours it is
the bracket in Chebyshev colours, for a knot the coloured Jones polynomial
`LinkPoly.multiColoredJones`; there a component of colour zero is left out.  The circle of colour
`n` has the quantum integer `n + 1`, so the evaluation is unreduced: divided by the value of the
circle, that of a knot is the reduced polynomial `LinkPoly.reducedColoredJones`.  The positive kink
of colour two has `q ^ 2` times the value of the circle: the framing is kept.  The positive Hopf
link with the colours one and two has `q ^ 6` times the quantum integer six.  The evaluation
depends on the framed link alone, and not on the diagram or the cut points, and it is the graded
Euler characteristic of the coloured homology, the homology of the link's complex with categorified
projectors in the boxes.
-/

namespace BarNatan

namespace ArcDiagram

section Fill

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- The closed arcs of a diagram filled with smoothings are the loops of the smoothing. -/
theorem subst_loops_toArcDiagram (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) :
    (D.subst fun i => (O i).toArcDiagram).loops = (D.smoothing O).loopCount := by
  change D.loops + ∑ i, (O i).toArcDiagram.loops +
      Fintype.card (D.SubstLoop fun i => (O i).toArcDiagram) =
    Fintype.card (D.SmoothingLoop O)
  simp only [← Nat.card_eq_fintype_card]
  change D.loops + ∑ i, Fintype.card (O i).Loop + _ = _
  rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_sigma, Nat.add_assoc]
  simp only [Nat.card_eq_fintype_card]

end Fill

/-- A radial diagram filled with a smoothing is that smoothing. -/
theorem subst_reindex_radial (O : Smoothing 4) (f : (Σ _ : Fin 1, Fin 0) ≃ Fin 0) :
    ((radial 4).subst fun _ => O.toArcDiagram).reindex f = O.toArcDiagram := by
  refine eq_of_pair_eq (fun x => ?_) ?_
  · rcases x with q | ⟨i, _⟩
    · change reindexEnd f (((radial 4).subst fun _ => O.toArcDiagram).pair (Sum.inl q)) = _
      have : IsEmpty (Σ _ : Fin 1, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
      rw [← inl_outerPair]
      exact congrArg Sum.inl (smoothingPair_radial O q)
    · exact i.elim0
  · change 0 + ∑ _i : Fin 1, O.toArcDiagram.loops +
        Fintype.card ((radial 4).SubstLoop fun _ => O.toArcDiagram) = O.toArcDiagram.loops
    simp [Fintype.card_eq_zero]

/-- A smoothing has no hole to fill. -/
theorem subst_reindex_closed {m : ℕ} (O : Smoothing m)
    (F : ∀ p : Fin 0, ArcDiagram (Fin 0) (fun i => i.elim0) (p.elim0 : ℕ))
    (f : (Σ _ : Fin 0, Fin 0) ≃ Fin 0) :
    (O.toArcDiagram.subst F).reindex f = O.toArcDiagram := by
  refine eq_of_pair_eq (fun x => ?_) ?_
  · rcases x with q | ⟨i, _⟩
    · change reindexEnd f ((O.toArcDiagram.subst F).pair (Sum.inl q)) = _
      rw [subst_pair_eq_of_iterate _ _ (Sum.inl q) (Sum.inl (O.pair q)) 0 rfl]
      rfl
    · exact i.elim0
  · have : IsEmpty (O.toArcDiagram.SubstLoop F) := by
      refine ⟨fun γ => ?_⟩
      obtain ⟨c, hc⟩ := γ
      induction c using Quotient.inductionOn with
      | _ z =>
        rcases z with (q | ⟨i, _⟩) | ⟨i, _⟩
        · exact hc _ rfl rfl
        · exact i.elim0
        · exact i.elim0
    change O.toArcDiagram.loops + ∑ p, (F p).loops + Fintype.card (O.toArcDiagram.SubstLoop F) = _
    simp [Fintype.card_eq_zero]

end ArcDiagram

end BarNatan

namespace Diagram

namespace PD

namespace KauffmanLinsSanity

open BarNatan Example FurtherNotions.CurveCount TemperleyLiebB

theorem X_add_inv_ne_zero : (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℚ) ≠ 0 := by
  intro h
  have h1 : (RatFunc.X : RatFunc ℚ) ^ 2 + 1 = 0 := by
    rw [pow_two]
    calc RatFunc.X * RatFunc.X + 1 = RatFunc.X * (RatFunc.X + RatFunc.X⁻¹) := by
          rw [mul_add, mul_inv_cancel₀ RatFunc.X_ne_zero]
      _ = 0 := by rw [h, mul_zero]
  have h2 : (algebraMap (Polynomial ℚ) (RatFunc ℚ)) (Polynomial.X ^ 2 + Polynomial.C 1) = 0 := by
    simpa using h1
  exact Polynomial.X_pow_add_C_ne_zero (by norm_num) (1 : ℚ)
    ((map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).1 h2)

variable {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k) (cut : P.CutPoints o)

/-- One strand in every box. -/
def strands (k : ℕ) : ∀ _ : Fin k, TemperleyLiebB.Diagram 1 1 :=
  fun _ => TemperleyLiebB.Diagram.id 1

/-- **In colour one the evaluation is the shifted bracket**: a sum over the states, with one
strand in every box. -/
theorem kauffmanLins_colour_one :
    kauffmanLins e (fun _ => 1) (fun _ => Nat.one_pos) cut =
      (-1) ^ cableNumNegative P o (colourMult e fun _ => 1) *
          RatFunc.X ^ ((cableNumPositive P o (colourMult e fun _ => 1) : ℤ) -
            2 * cableNumNegative P o (colourMult e fun _ => 1)) *
        ∑ s : (P.cable (colourMult e fun _ => 1)).State,
          (-RatFunc.X) ^ (Finset.univ.filter fun c => s c = true).card *
            (RatFunc.X + RatFunc.X⁻¹) ^
              stateLoops e (fun _ => 1) (fun _ => Nat.one_pos) cut s (strands k) := by
  rw [kauffmanLins]
  refine congrArg₂ (· * ·) rfl (Fintype.sum_congr _ _ fun s => ?_)
  have hu : ∀ D : TemperleyLiebB.Diagram 1 1, D = TemperleyLiebB.Diagram.id 1 := by decide
  rw [Fintype.sum_eq_single (strands k) fun E hE => absurd (funext fun j => hu (E j)) hE]
  have h1 : ∏ j : Fin k, (TL.basis (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) 1).repr
      (jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) 1) (strands k j) = 1 :=
    Finset.prod_eq_one fun j _ => by
      rw [jonesWenzl_one, ← TL.basis_id, Module.Basis.repr_self]
      exact Finsupp.single_eq_same
  rw [h1, mul_one]

/-- The smoothings of a state in the holes left by filled boxes. -/
def strandParts (Q : PD) (s : Q.State) :
    ∀ (i : Fin Q.numCrossings ⊕ₗ Fin k) (p : Fin (ArcDiagram.holeCount _ _ i)),
      ArcDiagram (Fin 0) (fun i => i.elim0)
        (ArcDiagram.holeSizes (fun _ : Fin Q.numCrossings => 4) i p)
  | Sum.inl c, _ => (crossingSmoothing (Q.oddOver c) (s c)).toArcDiagram
  | Sum.inr _, p => p.elim0

/-- Holes without holes, counted. -/
def emptyHoles (m : ℕ) : (Σ _ : Fin m, Fin 0) ≃ Fin 0 :=
  ⟨fun x => x.2, fun x => x.elim0, fun x => x.2.elim0, fun x => x.elim0⟩

/-- Each hole, once filled, holds the smoothing that the state puts there. -/
theorem exists_fill (Q : PD) (s : Q.State) : ∀ i : Fin Q.numCrossings ⊕ₗ Fin k,
    ∃ f : (Σ _ : Fin (ArcDiagram.holeCount _ _ i), Fin 0) ≃ Fin 0,
      ((ArcDiagram.boxParts (fun _ => 4) (fun _ : Fin k => 1) i).subst
        (strandParts Q s i)).reindex f =
          (stateSlots Q s (strands k) i).toArcDiagram
  | Sum.inl _ => ⟨emptyHoles 1, ArcDiagram.subst_reindex_radial _ _⟩
  | Sum.inr _ => ⟨emptyHoles 0, ArcDiagram.subst_reindex_closed _ _ _⟩

/-- **With one strand in every box the circles are those of the state of the cable.** -/
theorem stateLoops_strands (s : (P.cable (colourMult e fun _ => 1)).State) :
    stateLoops e (fun _ => 1) (fun _ => Nat.one_pos) cut s (strands k) =
      (P.cable (colourMult e fun _ => 1)).numCircles s := by
  let Q := P.cable (colourMult e fun _ => 1)
  let D := ArcDiagram.cutBands _ _ (isParallel_cutBand e (fun _ => 1) (fun _ => Nat.one_pos) cut).isCut
  let E := ArcDiagram.boxParts (fun _ : Fin Q.numCrossings => 4) (fun _ : Fin k => 1)
  let G := strandParts (k := k) Q s
  choose f hf using exists_fill (k := k) Q s
  have h1 : stateLoops e (fun _ => 1) (fun _ => Nat.one_pos) cut s (strands k) =
      ((D.subst E).subst fun x => G x.1 x.2).loops := by
    rw [stateLoops, FurtherNotions.CutCable.cutCable_eq, ← ArcDiagram.subst_loops_toArcDiagram]
    rw [show (fun i => (stateSlots Q s (strands k) i).toArcDiagram) =
      fun i => ((E i).subst (G i)).reindex (f i) from funext fun i => (hf i).symm]
    exact (congrArg ArcDiagram.loops
        (ArcDiagram.subst_reindex f D fun i => (E i).subst (G i))).trans
      (congrArg ArcDiagram.loops (ArcDiagram.subst_assoc D E G)).symm
  have h2 : (D.subst E).reindex (ArcDiagram.boxSlot _ _) = ArcDiagram.ofPD Q :=
    ArcDiagram.eq_reindex_subst_of_joinEnd D E _ _ ArcDiagram.joinEnd_pair_boxParts
      ((cable_loops_eq_sum_cutBand e _ _ cut).trans ArcDiagram.subst_loops_boxParts.symm)
  have h3 : ((ArcDiagram.ofPD Q).subst fun c =>
      (ArcDiagram.stateSmoothings Q s c).toArcDiagram).loops =
        ((D.subst E).subst fun x => G x.1 x.2).loops := by
    rw [← h2]
    exact congrArg ArcDiagram.loops
      (ArcDiagram.reindex_subst (ArcDiagram.boxSlot _ _) (D.subst E) fun x => G x.1 x.2)
  rw [h1, ← h3, ArcDiagram.subst_loops_toArcDiagram, ← CircleSanity.card_circle]
  exact (Fintype.card_congr (ArcDiagram.circleLoopEquiv Q s)).symm

/-- **In colour one the evaluation is the Kauffman bracket of the cable**: a Laurent polynomial,
put at `q`, with the shift by the signs, and at `q = -A ^ (-2)` the bracket in `A` up to the unit
`A ^ N`, where `N` counts the crossings. -/
theorem kauffmanLins_colour_one_eq_bracket :
    ∃ p : LaurentPolynomial ℤ,
      kauffmanLins e (fun _ => 1) (fun _ => Nat.one_pos) cut =
        (-1) ^ cableNumNegative P o (colourMult e fun _ => 1) *
            RatFunc.X ^ ((cableNumPositive P o (colourMult e fun _ => 1) : ℤ) -
              2 * cableNumNegative P o (colourMult e fun _ => 1)) *
          LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
            (Units.mk0 RatFunc.X RatFunc.X_ne_zero) p ∧
      ∀ v : (LaurentPolynomial ℤ)ˣ, (v : LaurentPolynomial ℤ) = -LaurentPolynomial.T (-2) →
        LaurentPolynomial.T (P.cable (colourMult e fun _ => 1)).numCrossings *
            LaurentPolynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) v p =
          LinkPoly.kauffmanBracket (P.cable (colourMult e fun _ => 1)) := by
  refine ⟨LinkPoly.qBracket _, ?_, LinkPoly.UnnormalizedJonesSanity.pow_mul_eval₂_qBracket _⟩
  rw [kauffmanLins_colour_one, LinkPoly.UnnormalizedJonesSanity.eval₂_qBracket,
    LinkPoly.qBracketAt]
  simp [stateLoops_strands]

/-- **In colour one the evaluation is the unnormalized Jones polynomial of the diagram.** -/
theorem kauffmanLins_colour_one_eq_unnormalizedJones :
    kauffmanLins e (fun _ => 1) (fun _ => Nat.one_pos) cut =
      LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (LinkPoly.unnormalizedJones P o) := by
  have hp : cableNumPositive P o (colourMult e fun _ => 1) =
      (Finset.univ.filter fun c => P.sign o c = 1).card := by
    rw [cableNumPositive, card_filter_sign_cableTriple, Finset.card_filter]
    exact Finset.sum_congr rfl fun c _ => rfl
  have hm : cableNumNegative P o (colourMult e fun _ => 1) =
      (Finset.univ.filter fun c => P.sign o c = -1).card := by
    rw [cableNumNegative, card_filter_sign_cableTriple, Finset.card_filter]
    exact Finset.sum_congr rfl fun c _ => rfl
  have hb : ∑ s : (P.cable (colourMult e fun _ => 1)).State,
      (-RatFunc.X) ^ (Finset.univ.filter fun c => s c = true).card *
        (RatFunc.X + RatFunc.X⁻¹) ^
          stateLoops e (fun _ => 1) (fun _ => Nat.one_pos) cut s (strands k) =
      LinkPoly.qBracketAt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) P := by
    rw [← LinkPoly.UnnormalizedJonesSanity.eval₂_qBracket,
      ← LinkPoly.UnnormalizedJonesSanity.qBracket_eq_of_iso (cable_one_iso P),
      LinkPoly.UnnormalizedJonesSanity.eval₂_qBracket, LinkPoly.qBracketAt]
    simp [stateLoops_strands]
  rw [kauffmanLins_colour_one, hb, hp, hm, LinkPoly.UnnormalizedJonesSanity.eval₂_unnormalizedJones,
    LinkPoly.unnormalizedJonesAt]
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hz : ∀ a b : ℕ, (RatFunc.X : RatFunc ℚ) ^ ((a : ℤ) - 2 * (b : ℤ)) =
      RatFunc.X ^ a * RatFunc.X⁻¹ ^ (2 * b) := fun a b => by
    rw [zpow_sub₀ hX, zpow_natCast, inv_pow, div_eq_mul_inv, ← Nat.cast_ofNat, ← Nat.cast_mul,
      zpow_natCast]
  rw [hz, ← mul_assoc ((-1 : RatFunc ℚ) ^ _), Units.val_inv_eq_inv_val, Units.val_mk0]

/-- The circle. -/
def circleComponents : (unlink 1).Component ≃ Fin 1 where
  toFun _ := 0
  invFun _ := Sum.inr ⟨0, Nat.one_pos⟩
  left_inv
    | Sum.inl q => Quotient.inductionOn q fun d => d.1.elim0
    | Sum.inr i => congrArg Sum.inr (Fin.ext (Nat.lt_one_iff.1 i.isLt).symm)
  right_inv _ := Subsingleton.elim _ _

/-- Nothing to choose on the circle. -/
def circleCut : (unlink 1).CutPoints (unlinkOrientation 1 fun _ => true) where
  dart q := (Quotient.inductionOn q fun d => d.1.elim0 : False).elim
  mk_dart q := (Quotient.inductionOn q fun d => d.1.elim0 : False).elim
  out_dart q := (Quotient.inductionOn q fun d => d.1.elim0 : False).elim

/-- The numbering of the component of a diagram whose component through a dart is the only one. -/
def oneComponent (P : PD) (d₀ : P.Dart) (h : ∀ d, P.componentOf d = P.componentOf d₀)
    (hl : P.loops = 0) : P.Component ≃ Fin 1 where
  toFun _ := 0
  invFun _ := P.componentOf d₀
  left_inv
    | Sum.inl q => Quotient.inductionOn q fun d => (h d).symm
    | Sum.inr i => (Fin.cast hl i).elim0
  right_inv _ := Subsingleton.elim _ _

/-- A cut at a dart of such a diagram. -/
def oneCut (P : PD) (o : P.Orientation) (d₀ : P.Dart)
    (h : ∀ d, P.componentOf d = P.componentOf d₀) (ho : o.out d₀ = true) : P.CutPoints o where
  dart _ := d₀
  mk_dart q := Quotient.inductionOn q fun d => (Sum.inl_injective (h d)).symm
  out_dart _ := ho

/-- The positive kink numbered. -/
def kinkEquiv : kink.Component ≃ Fin 1 :=
  oneComponent kink (⟨0, Nat.one_pos⟩, 1) (by decide +kernel) rfl

/-- The cut of the positive kink. -/
def kinkCut : kink.CutPoints Example.kinkOrientation :=
  oneCut kink Example.kinkOrientation (⟨0, Nat.one_pos⟩, 1) (by decide +kernel) (by decide)

/-- The negative kink numbered. -/
def kinkNegEquiv : kinkNeg.Component ≃ Fin 1 :=
  oneComponent kinkNeg (⟨0, Nat.one_pos⟩, 1) (by decide +kernel) rfl

/-- The cut of the negative kink. -/
def kinkNegCut : kinkNeg.CutPoints kinkNegOrientation :=
  oneCut kinkNeg kinkNegOrientation (⟨0, Nat.one_pos⟩, 1) (by decide +kernel) (by decide)

/-- The circle of colour one: `q + q⁻¹`. -/
theorem kauffmanLins_circle :
    kauffmanLins circleComponents (fun _ => 1) (fun _ => Nat.one_pos) circleCut =
      RatFunc.X + RatFunc.X⁻¹ := by
  rw [kauffmanLins_colour_one,
    show cableNumPositive (unlink 1) (unlinkOrientation 1 fun _ => true)
      (colourMult circleComponents fun _ => 1) = 0 by decide +kernel,
    show cableNumNegative (unlink 1) (unlinkOrientation 1 fun _ => true)
      (colourMult circleComponents fun _ => 1) = 0 by decide +kernel,
    show (Finset.univ : Finset ((unlink 1).cable (colourMult circleComponents fun _ => 1)).State) =
      {fun _ => false} by decide +kernel, Finset.sum_singleton,
    show stateLoops circleComponents (fun _ => 1) (fun _ => Nat.one_pos) circleCut
      (fun _ => false) (strands 1) = 1 by decide +kernel]
  simp

/-- The positive kink of colour one: `q + q⁻¹`. -/
theorem kauffmanLins_kink :
    kauffmanLins kinkEquiv (fun _ => 1) (fun _ => Nat.one_pos) kinkCut =
      RatFunc.X + RatFunc.X⁻¹ := by
  rw [kauffmanLins_colour_one,
    show cableNumPositive kink Example.kinkOrientation (colourMult kinkEquiv fun _ => 1) = 1 by
      decide +kernel,
    show cableNumNegative kink Example.kinkOrientation (colourMult kinkEquiv fun _ => 1) = 0 by
      decide +kernel,
    show (Finset.univ : Finset (kink.cable (colourMult kinkEquiv fun _ => 1)).State) =
      {fun _ => false, fun _ => true} by decide +kernel,
    Finset.sum_pair (by decide +kernel),
    show stateLoops kinkEquiv (fun _ => 1) (fun _ => Nat.one_pos) kinkCut
      (fun _ => false) (strands 1) = 2 by decide +kernel,
    show stateLoops kinkEquiv (fun _ => 1) (fun _ => Nat.one_pos) kinkCut
      (fun _ => true) (strands 1) = 1 by decide +kernel]
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [show (Finset.univ.filter fun c :
        Fin (kink.cable (colourMult kinkEquiv fun _ => 1)).numCrossings =>
        (fun _ => false) c = true).card = 0 by decide +kernel,
    show (Finset.univ.filter fun c :
        Fin (kink.cable (colourMult kinkEquiv fun _ => 1)).numCrossings =>
        (fun _ => true) c = true).card = 1 by decide +kernel]
  norm_num
  field_simp
  ring

/-- The negative kink of colour one: `q + q⁻¹`. -/
theorem kauffmanLins_kinkNeg :
    kauffmanLins kinkNegEquiv (fun _ => 1) (fun _ => Nat.one_pos) kinkNegCut =
      RatFunc.X + RatFunc.X⁻¹ := by
  rw [kauffmanLins_colour_one,
    show cableNumPositive kinkNeg kinkNegOrientation (colourMult kinkNegEquiv fun _ => 1) = 0 by
      decide +kernel,
    show cableNumNegative kinkNeg kinkNegOrientation (colourMult kinkNegEquiv fun _ => 1) = 1 by
      decide +kernel,
    show (Finset.univ : Finset (kinkNeg.cable (colourMult kinkNegEquiv fun _ => 1)).State) =
      {fun _ => false, fun _ => true} by decide +kernel,
    Finset.sum_pair (by decide +kernel),
    show stateLoops kinkNegEquiv (fun _ => 1) (fun _ => Nat.one_pos) kinkNegCut
      (fun _ => false) (strands 1) = 1 by decide +kernel,
    show stateLoops kinkNegEquiv (fun _ => 1) (fun _ => Nat.one_pos) kinkNegCut
      (fun _ => true) (strands 1) = 2 by decide +kernel]
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [show (Finset.univ.filter fun c :
        Fin (kinkNeg.cable (colourMult kinkNegEquiv fun _ => 1)).numCrossings =>
        (fun _ => false) c = true).card = 0 by decide +kernel,
    show (Finset.univ.filter fun c :
        Fin (kinkNeg.cable (colourMult kinkNegEquiv fun _ => 1)).numCrossings =>
        (fun _ => true) c = true).card = 1 by decide +kernel]
  norm_num
  field_simp
  ring

/-- The unknot with one crossing of each sign numbered. -/
def bigonEquiv : twoCrossingUnknot.Component ≃ Fin 1 :=
  oneComponent twoCrossingUnknot (⟨0, Nat.two_pos⟩, 1) (by decide +kernel) rfl

/-- The cut of that unknot. -/
def bigonCut :
    twoCrossingUnknot.CutPoints LinkPoly.UnnormalizedJonesSanity.twoCrossingUnknotOrientation :=
  oneCut twoCrossingUnknot _ (⟨0, Nat.two_pos⟩, 1) (by decide +kernel) (by decide)

/-- **The sign of a negative crossing.**  The unknot with one crossing of each sign, which a second
Reidemeister move makes round, has the value `q + q⁻¹` of the circle.  With the other overall sign
for negative crossings it would be `-(q + q⁻¹)`. -/
theorem kauffmanLins_bigon :
    cableNumPositive _ LinkPoly.UnnormalizedJonesSanity.twoCrossingUnknotOrientation
        (colourMult bigonEquiv fun _ => 1) = 1 ∧
      cableNumNegative _ LinkPoly.UnnormalizedJonesSanity.twoCrossingUnknotOrientation
        (colourMult bigonEquiv fun _ => 1) = 1 ∧
      kauffmanLins bigonEquiv (fun _ => 1) (fun _ => Nat.one_pos) bigonCut =
        RatFunc.X + RatFunc.X⁻¹ := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [kauffmanLins_colour_one_eq_unnormalizedJones,
    LinkPoly.UnnormalizedJonesSanity.unnormalizedJones_twoCrossingUnknot]
  simp

/-- The right-handed trefoil numbered. -/
def trefoilEquiv : trefoilRight.Component ≃ Fin 1 :=
  oneComponent trefoilRight (⟨0, by decide⟩, 2) (by decide +kernel) rfl

/-- The cut of the right-handed trefoil. -/
def trefoilCut :
    trefoilRight.CutPoints LinkPoly.UnnormalizedJonesSanity.trefoilRightOrientation :=
  oneCut trefoilRight _ (⟨0, by decide⟩, 2) (by decide +kernel) (by decide)

/-- The right-handed trefoil of colour one: `q + q ^ 3 + q ^ 5 - q ^ 9`. -/
theorem kauffmanLins_trefoil :
    kauffmanLins trefoilEquiv (fun _ => 1) (fun _ => Nat.one_pos) trefoilCut =
      RatFunc.X + RatFunc.X ^ 3 + RatFunc.X ^ 5 - RatFunc.X ^ 9 := by
  rw [kauffmanLins_colour_one_eq_unnormalizedJones,
    LinkPoly.UnnormalizedJonesSanity.unnormalizedJones_trefoilRight]
  simp

/-! ### The other coloured Jones polynomials of the library -/

section Chebyshev

open LaurentPolynomial Polynomial

/-- **The evaluation is the bracket in Chebyshev colours** `LinkPoly.multiBracket` at `q = -A⁻²`,
for every diagram and all colours, with the power of `-A ^ 3` that the writhe of the cable asks
for. -/
theorem exists_kauffmanLins_eq_multiBracket {P : PD} {o : P.Orientation} {k : ℕ}
    (e : P.Component ≃ Fin k) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o) :
    ∃ p : ℤ[T;T⁻¹],
      kauffmanLins e n hn cut =
        eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) p ∧
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 2) p =
        (((-(isUnit_T (R := ℤ) 1).unit ^ 3) ^
            (-∑ a, ∑ b, (n (e a) : ℤ) * n (e b) * P.linking o a b) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
          LinkPoly.multiBracket P fun a => Chebyshev.S ℤ[T;T⁻¹] (n (e a)) :=
  FurtherTheory.exists_kauffmanLins_eq_multiBracket e n hn cut

/-- **Colour zero.**  In Chebyshev colours a component may have the colour `0`, as `S 0 = 1`.  The
bracket is then the evaluation of the sublink `L'` of the components of positive colour: a
component of colour zero is left out. -/
theorem exists_kauffmanLins_sublink_eq_multiBracket {j k : ℕ}
    {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k}
    {L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) j} {P P' : PD} {o : P.Orientation}
    {o' : P'.Orientation} {e : P.Component ≃ Fin k} {e' : P'.Component ≃ Fin j}
    (hP : P.IsBlackboardDiagramOf o L e) (hP' : P'.IsBlackboardDiagramOf o' L' e')
    (f : Fin j ↪ Fin k) (hL : ∀ i t, L'.toFun i t = L.toFun (f i) t)
    (hF : ∀ i t, L'.framing i t = L.framing (f i) t) (n : Fin k → ℕ)
    (h0 : ∀ i ∉ Set.range f, n i = 0) (hn : ∀ i, 0 < n (f i)) (cut : P'.CutPoints o') :
    ∃ p : ℤ[T;T⁻¹],
      kauffmanLins e' (fun i => n (f i)) hn cut =
        eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) p ∧
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 2) p =
        (((-(isUnit_T (R := ℤ) 1).unit ^ 3) ^
            (-∑ a, ∑ b, (n (e a) : ℤ) * n (e b) * P.linking o a b) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
          LinkPoly.multiBracket P fun a => Chebyshev.S ℤ[T;T⁻¹] (n (e a)) :=
  FurtherTheory.exists_kauffmanLins_sublink_eq_multiBracket hP hP' f hL hF n h0 hn cut

/-- If all components have colour zero, no component is left, and the evaluation is `1`. -/
theorem kauffmanLins_empty {P : PD} {o : P.Orientation} (e : P.Component ≃ Fin 0) (n : Fin 0 → ℕ)
    (hn : ∀ i, 0 < n i) (cut : P.CutPoints o) : kauffmanLins e n hn cut = 1 := by
  have h0 : P.numCrossings = 0 := Nat.eq_zero_of_not_pos fun h =>
    (e (P.componentOf (⟨0, h⟩, 0))).elim0
  have hl : P.loops = 0 := Nat.eq_zero_of_not_pos fun h => (e (Sum.inr ⟨0, h⟩)).elim0
  have : IsEmpty P.Crossing := ⟨fun c => (Fin.cast h0 c).elim0⟩
  obtain rfl : n = fun _ => 1 := Subsingleton.elim _ _
  have hq : LinkPoly.qBracketAt (isUnit_T (R := ℤ) 1).unit P = 1 :=
    (LinkPoly.UnnormalizedJonesSanity.qBracket_of_numCrossings_eq_zero P h0).trans (by simp [hl])
  rw [kauffmanLins_colour_one_eq_unnormalizedJones, LinkPoly.unnormalizedJones,
    LinkPoly.unnormalizedJonesAt, hq]
  simp

/-- **For a knot the evaluation is the coloured Jones polynomial** `LinkPoly.multiColoredJones` at
`q = -A⁻²`, with the factor of the blackboard framing: `q ^ (n (n - 1))` for each turn. -/
theorem exists_kauffmanLins_eq_multiColoredJones {P : PD} {o : P.Orientation}
    (e : P.Component ≃ Fin 1) (cut : P.CutPoints o) (n : ℕ) (hn : 0 < n) :
    ∃ p : ℤ[T;T⁻¹],
      kauffmanLins e (fun _ => n) (fun _ => hn) cut =
        eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) p ∧
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 2) p =
        T (-2 * (n * (n - 1)) * P.writhe o) * LinkPoly.multiColoredJones P o fun _ => n := by
  obtain ⟨p, h1, h2⟩ := exists_kauffmanLins_eq_multiBracket e (fun _ => n) (fun _ => hn) cut
  refine ⟨p, h1, h2.trans ?_⟩
  have hc : Fintype.card P.Component = 1 := by simp [Fintype.card_congr e]
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hc
  rw [LinkPoly.MultiColoredJonesSanity.multiColoredJones_of_card_component_eq_one P o hc,
    ← mul_assoc, Fintype.sum_unique, Fintype.sum_unique, linking_eq_writhe_of_subsingleton]
  congr 1
  have h3 : -(isUnit_T (R := ℤ) 1).unit ^ 3 = (-1) ^ 1 * (isUnit_T (R := ℤ) 1).unit ^ 3 := by
    rw [pow_one, neg_one_mul]
  rw [h3, LinkPoly.val_neg_one_pow_mul_unit_T_pow_zpow,
    LinkPoly.val_neg_one_pow_mul_unit_T_pow_zpow, mul_left_comm, ← T_add]
  congr 1
  · rw [one_mul, Int.natAbs_neg, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
    rcases n.even_or_odd with h | h <;> simp [pow_mul, h.neg_one_pow]
  · congr 1
    push_cast
    ring

/-- A Laurent polynomial in `q` is determined by its value at `q = -A ^ (-2)`. -/
theorem eval₂_neg_inv_sq_injective : Function.Injective (LaurentPolynomial.eval₂
    (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 2)) := fun f g h => by
  refine LaurentPolynomial.ext fun j => ?_
  have e := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff (-2 * j)) h
  simp only [LinkPoly.coeff_eval₂_neg_inv_sq _ rfl] at e
  exact mul_left_cancel₀ (Units.ne_zero _) e

/-- **The circle of colour `n` is the quantum integer `n + 1`**,
`q ^ n + q ^ (n - 2) + ⋯ + q ^ (-n)`, without a sign. -/
theorem kauffmanLins_circle_colour (n : ℕ) (hn : 0 < n) :
    kauffmanLins circleComponents (fun _ => n) (fun _ => hn) circleCut =
      ∑ i ∈ Finset.range (n + 1), RatFunc.X ^ ((n : ℤ) - 2 * i) := by
  obtain ⟨p, h1, h2⟩ := exists_kauffmanLins_eq_multiColoredJones circleComponents circleCut n hn
  have h3 : p = ∑ i ∈ Finset.range (n + 1), T ((n : ℤ) - 2 * i) := by
    have hw : (unlink 1).writhe (unlinkOrientation 1 fun _ => true) = 0 := rfl
    refine eval₂_neg_inv_sq_injective (h2.trans ?_)
    rw [hw, mul_zero, T_zero, one_mul,
      LinkPoly.MultiColoredJonesSanity.multiColoredJones_of_numCrossings_eq_zero _ _ rfl,
      Finset.prod_const, Finset.card_univ, Fintype.card_congr circleComponents, Fintype.card_fin,
      pow_one, map_sum, Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hu : -(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 2 =
        ((-1) ^ 1 * (isUnit_T (R := ℤ) 1).unit ^ 2)⁻¹ := by
      rw [pow_one, neg_one_mul, inv_neg, inv_pow]
    rw [eval₂_T, hu, inv_zpow', LinkPoly.val_neg_one_pow_mul_unit_T_pow_zpow, one_mul]
    congr 1
    · have h : Even (-((n : ℤ) - 2 * i)).natAbs ↔ Even n := by
        simp [Int.natAbs_even, Int.even_sub]
      rcases n.even_or_odd with h' | h'
      · rw [h'.neg_one_pow, (h.2 h').neg_one_pow]
      · rw [h'.neg_one_pow, (Nat.not_even_iff_odd.1 fun he =>
          Nat.not_even_iff_odd.2 h' (h.1 he)).neg_one_pow]
    · congr 1
      omega
  rw [h1, h3, map_sum]
  simp

end Chebyshev

/-! ### The reduced polynomial -/

/-- The coloured Jones polynomial of a knot divided by that of the circle is the reduced one. -/
theorem toRatFunc_multiColoredJones_div {P : PD} (o : P.Orientation)
    (h : Fintype.card P.Component = 1) (n : ℕ) (o' : (unlink 1).Orientation) :
    LinkPoly.toRatFunc (LinkPoly.multiColoredJones P o fun _ => n) /
        LinkPoly.toRatFunc (LinkPoly.multiColoredJones (unlink 1) o' fun _ => n) =
      LinkPoly.reducedColoredJones P o n := by
  have h1 : Fintype.card (unlink 1).Component = 1 := by decide
  have hs : LinkPoly.toRatFunc ((-1) ^ n) ≠ 0 := by simp
  have h2 : LinkPoly.coloredJones (unlink 1) o' (n + 1) =
      LinkPoly.coloredJones LinkPoly.roundCircle LinkPoly.roundCircleOrientation (n + 1) :=
    (LinkPoly.ColoredJonesSanity.coloredJones_of_numCrossings_eq_zero _ _ rfl _).trans
      (LinkPoly.ColoredJonesSanity.coloredJones_of_numCrossings_eq_zero _ _ rfl _).symm
  rw [LinkPoly.MultiColoredJonesSanity.multiColoredJones_eq_mul_coloredJones P o h n,
    LinkPoly.MultiColoredJonesSanity.multiColoredJones_eq_mul_coloredJones _ o' h1 n, map_mul,
    map_mul, mul_div_mul_left _ _ hs, h2]
  exact (LinkPoly.ReducedColoredJonesSanity.reducedColoredJones_eq_coloredJonesRatio P o h n).symm

section Reduced

open LaurentPolynomial

/-- **The evaluation is unreduced.**  For a knot, its value divided by that of the circle is the
reduced coloured Jones polynomial `LinkPoly.reducedColoredJones`, a function of
`A ^ (-4) = q ^ 2`, with the factor `q ^ (n (n - 1))` for each turn of the blackboard framing. -/
theorem exists_kauffmanLins_div_eq_reducedColoredJones {P : PD} {o : P.Orientation}
    (e : P.Component ≃ Fin 1) (cut : P.CutPoints o) (n : ℕ) (hn : 0 < n) :
    ∃ p c : ℤ[T;T⁻¹],
      kauffmanLins e (fun _ => n) (fun _ => hn) cut =
        eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) p ∧
      kauffmanLins circleComponents (fun _ => n) (fun _ => hn) circleCut =
        eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) c ∧
      LinkPoly.toRatFunc
            (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 2) p) /
          LinkPoly.toRatFunc
            (eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 2) c) =
        RatFunc.X ^ (-2 * (n * (n - 1)) * P.writhe o : ℤ) *
          LinkPoly.reducedColoredJones P o n := by
  obtain ⟨p, h1, h2⟩ := exists_kauffmanLins_eq_multiColoredJones e cut n hn
  obtain ⟨c, h3, h4⟩ := exists_kauffmanLins_eq_multiColoredJones circleComponents circleCut n hn
  refine ⟨p, c, h1, h3, ?_⟩
  have hc : Fintype.card P.Component = 1 := by simp [Fintype.card_congr e]
  have h5 := h4.trans (show _ = LinkPoly.multiColoredJones (unlink 1)
      (unlinkOrientation 1 fun _ => true) fun _ => n by
    rw [show (unlink 1).writhe (unlinkOrientation 1 fun _ => true) = 0 from rfl, mul_zero, T_zero,
      one_mul])
  rw [h2, h5, map_mul, LinkPoly.toRatFunc_T, mul_div_assoc]
  exact congrArg _ (toRatFunc_multiColoredJones_div o hc n _)

end Reduced

/-- Two strands. -/
abbrev two : Fin 1 → ℕ := fun _ => 2

/-- The circle of colour two: the quantum integer three, `q ^ 2 + 1 + q ^ (-2)`. -/
theorem kauffmanLins_circle_two :
    kauffmanLins circleComponents two (fun _ => Nat.two_pos) circleCut =
      RatFunc.X ^ 2 + 1 + (RatFunc.X⁻¹) ^ 2 := by
  have hE : (Finset.univ : Finset (∀ j : Fin 1, TemperleyLiebB.Diagram (two j) (two j))) =
      {fun _ => TemperleyLiebB.Diagram.id 2,
        fun _ => TemperleyLiebB.Diagram.cupCap 0 (Nat.lt_succ_self 1)} := by decide +kernel
  unfold kauffmanLins
  rw [show cableNumPositive (unlink 1) (unlinkOrientation 1 fun _ => true)
      (colourMult circleComponents two) = 0 by decide +kernel,
    show cableNumNegative (unlink 1) (unlinkOrientation 1 fun _ => true)
      (colourMult circleComponents two) = 0 by decide +kernel,
    show (Finset.univ : Finset ((unlink 1).cable (colourMult circleComponents two)).State) =
      {fun _ => false} by decide +kernel, Finset.sum_singleton, hE,
    Finset.sum_pair (by decide +kernel),
    show stateLoops circleComponents two (fun _ => Nat.two_pos) circleCut (fun _ => false)
      (fun _ => TemperleyLiebB.Diagram.id 2) = 2 by decide +kernel,
    show stateLoops circleComponents two (fun _ => Nat.two_pos) circleCut (fun _ => false)
      (fun _ => TemperleyLiebB.Diagram.cupCap 0 (Nat.lt_succ_self 1)) = 1 by decide +kernel,
    Fin.prod_univ_one, Fin.prod_univ_one]
  have hJ : jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) 2 =
      1 - ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹)⁻¹ •
        TL.gen (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) 0 (Nat.lt_succ_self 1) := by
    rw [jonesWenzl_add_two, jonesWenzl_one, TL.addStrand_one]
    simp
  have hne : TemperleyLiebB.Diagram.id 2 ≠
      TemperleyLiebB.Diagram.cupCap 0 (Nat.lt_succ_self 1) := by decide
  simp only [two, hJ, ← TL.basis_id, TL.gen, map_sub, map_smul, Module.Basis.repr_self,
    Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finsupp.single_eq_same, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne,
    Finsupp.single_eq_of_ne hne.symm]
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hd := X_add_inv_ne_zero
  simp
  rw [inv_mul_cancel₀ hd]
  field_simp
  ring

/-! ### The Hopf link -/

section HopfLink

variable {P : PD} {o : P.Orientation} {k : ℕ} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
  (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)

/-- The evaluation from a table of the weights, circle numbers and coefficient classes of the
terms of its double sum. -/
theorem eval_of_table {α : Type} [DecidableEq α]
    (cls : (∀ j, TemperleyLiebB.Diagram (n j) (n j)) → α) (c : α → RatFunc ℚ)
    (hc : ∀ E, (∏ j, (TL.basis (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) (n j)).repr
      (jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) (n j)) (E j)) = c (cls E))
    (p m : ℕ) (hp : cableNumPositive P o (colourMult e n) = p)
    (hm : cableNumNegative P o (colourMult e n) = m)
    (T : Multiset (ℕ × ℕ × α))
    (hT : ((Finset.univ ×ˢ Finset.univ :
        Finset ((P.cable (colourMult e n)).State × ∀ j, TemperleyLiebB.Diagram (n j) (n j))).val.map
        fun z => ((Finset.univ.filter fun i => z.1 i = true).card,
          stateLoops e n hn cut z.1 z.2, cls z.2)) = T) :
    kauffmanLins e n hn cut = (-1) ^ m * RatFunc.X ^ ((p : ℤ) - 2 * m) *
      (T.map fun x => (-RatFunc.X) ^ x.1 * c x.2.2 * (RatFunc.X + RatFunc.X⁻¹) ^ x.2.1).sum := by
  subst hp hm hT
  rw [kauffmanLins, Multiset.map_map, ← Finset.sum_product']
  refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
  simp only [Function.comp_apply]
  rw [← hc]

theorem coeff_strand (D : TemperleyLiebB.Diagram 1 1) :
    (TL.basis (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) 1).repr
      (jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) 1) D = 1 := by
  rw [(show ∀ D : TemperleyLiebB.Diagram 1 1, D = TemperleyLiebB.Diagram.id 1 by decide) D,
    jonesWenzl_one, ← TL.basis_id, Module.Basis.repr_self]
  exact Finsupp.single_eq_same

/-- The dart `i` of the first crossing of the Hopf link. -/
def hopfDart (i : ZMod 4) : hopf.Dart := (⟨0, Nat.two_pos⟩, i)

theorem hopf_two_components : ∀ d : hopf.Dart, hopf.componentOf d = hopf.componentOf (hopfDart 1) ∨
    hopf.componentOf d = hopf.componentOf (hopfDart 2) := by decide +kernel

theorem hopf_ne : hopf.componentOf (hopfDart 2) ≠ hopf.componentOf (hopfDart 1) := by
  decide +kernel

/-- The numbering of the Hopf link. -/
def hopfEquiv : hopf.Component ≃ Fin 2 where
  toFun x := if x = hopf.componentOf (hopfDart 1) then 0 else 1
  invFun i := if i = 0 then hopf.componentOf (hopfDart 1) else hopf.componentOf (hopfDart 2)
  left_inv
    | Sum.inl q => Quotient.inductionOn q fun d => by
      change (if (if hopf.componentOf d = _ then (0 : Fin 2) else 1) = 0 then _ else _) =
        hopf.componentOf d
      rcases hopf_two_components d with h | h <;> simp [h, hopf_ne]
    | Sum.inr i => i.elim0
  right_inv i := by
    fin_cases i
    · simp
    · simp [hopf_ne]

/-- A cut of the Hopf link with two outgoing darts. -/
def hopfCut (o : hopf.Orientation) (a b : hopf.Dart) (ha : o.out a = true) (hb : o.out b = true)
    (ha' : hopf.componentOf a = hopf.componentOf (hopfDart 1))
    (hb' : hopf.componentOf b = hopf.componentOf (hopfDart 2)) : hopf.CutPoints o where
  dart q := if hopfEquiv (Sum.inl q) = 0 then a else b
  mk_dart q := Quotient.inductionOn q fun d => Sum.inl_injective (by
    change hopf.componentOf (if hopfEquiv (hopf.componentOf d) = 0 then a else b) =
      hopf.componentOf d
    rcases hopf_two_components d with h | h <;> simp [hopfEquiv, h, hopf_ne, ha', hb'])
  out_dart q := by split <;> assumption

/-- The cut of the positive Hopf link. -/
def hopfPosCut : hopf.CutPoints hopfOrientation :=
  hopfCut _ (hopfDart 1) (hopfDart 2) (by decide) (by decide) rfl rfl

/-- The cut of the negative Hopf link. -/
def hopfNegCut : hopf.CutPoints hopfOrientationNeg :=
  hopfCut _ (hopfDart 3) (hopfDart 2) (by decide) (by decide) (by decide +kernel) rfl

/-- The positive Hopf link of colour one. -/
theorem hopf_pos :
    kauffmanLins hopfEquiv (fun _ => 1) (fun _ => Nat.one_pos) hopfPosCut =
      RatFunc.X ^ 6 + RatFunc.X ^ 4 + RatFunc.X ^ 2 + 1 := by
  rw [eval_of_table _ _ _ _ (fun _ => ()) (fun _ => 1)
    (fun E => Finset.prod_eq_one fun j _ => coeff_strand (E j)) 2 0 (by decide +kernel)
    (by decide +kernel)
    {(0, 2, ()), (1, 1, ()), (1, 1, ()), (2, 2, ())} (by
      simp only [stateLoops, loopCount_cut]
      decide +kernel)]
  have := RatFunc.X_ne_zero (K := ℚ)
  simp
  field_simp
  ring

/-- The negative Hopf link of colour one is the mirror image of the positive one. -/
theorem hopf_neg :
    kauffmanLins hopfEquiv (fun _ => 1) (fun _ => Nat.one_pos) hopfNegCut =
      RatFunc.X⁻¹ ^ 6 + RatFunc.X⁻¹ ^ 4 + RatFunc.X⁻¹ ^ 2 + 1 := by
  rw [eval_of_table _ _ _ _ (fun _ => ()) (fun _ => 1)
    (fun E => Finset.prod_eq_one fun j _ => coeff_strand (E j)) 0 2 (by decide +kernel)
    (by decide +kernel)
    {(0, 2, ()), (1, 1, ()), (1, 1, ()), (2, 2, ())} (by
      simp only [stateLoops, loopCount_cut]
      decide +kernel)]
  have := RatFunc.X_ne_zero (K := ℚ)
  simp
  field_simp
  ring

open LaurentPolynomial in
/-- The bracket of the Hopf link with the colours one and two. -/
theorem multiBracket_hopf_one_two :
    (LinkPoly.multiBracket hopf fun a =>
        Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((![1, 2] : Fin 2 → ℕ) (hopfEquiv a))) =
      -(T 10 + T 6 + T 2 + T (-2) + T (-6) + T (-10)) := by
  rw [← LinkPoly.MultiBracketSanity.multiBracket_hopf_chebyshev]
  refine congrArg _ (funext fun a => ?_)
  obtain ⟨i, rfl⟩ := hopfEquiv.symm.surjective a
  rw [Equiv.apply_symm_apply]
  have h : hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) = hopfEquiv.symm 1 := by decide +kernel
  simp only [h, hopfEquiv.symm.injective.eq_iff]
  fin_cases i <;> simp [Polynomial.Chebyshev.S_two]

open LaurentPolynomial in
/-- **Two colours**: the positive Hopf link with the colours one and two has
`q + q ^ 3 + q ^ 5 + q ^ 7 + q ^ 9 + q ^ 11`, that is `q ^ 6` times the quantum integer six. -/
theorem hopf_one_two :
    kauffmanLins hopfEquiv ![1, 2] (by decide) hopfPosCut =
      ∑ i ∈ Finset.range 6, RatFunc.X ^ (2 * i + 1) := by
  obtain ⟨p, h1, h2⟩ := exists_kauffmanLins_eq_multiBracket hopfEquiv ![1, 2] (by decide) hopfPosCut
  rw [multiBracket_hopf_one_two, show ∑ a, ∑ b, ((![1, 2] : Fin 2 → ℕ) (hopfEquiv a) : ℤ) *
    (![1, 2] : Fin 2 → ℕ) (hopfEquiv b) * hopf.linking hopfOrientation a b = 4 by
      decide +kernel] at h2
  have h3 : p = ∑ i ∈ Finset.range 6, T (2 * i + 1) := eval₂_neg_inv_sq_injective (h2.trans (by
    have hu : -(isUnit_T (R := ℤ) 1).unit⁻¹ ^ 2 =
        ((-1) ^ 1 * (isUnit_T (R := ℤ) 1).unit ^ 2)⁻¹ := by
      rw [pow_one, neg_one_mul, inv_neg, inv_pow]
    have h4 : -(isUnit_T (R := ℤ) 1).unit ^ 3 = (-1) ^ 1 * (isUnit_T (R := ℤ) 1).unit ^ 3 := by
      rw [pow_one, neg_one_mul]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, eval₂_T, hu, h4, inv_zpow',
      LinkPoly.val_neg_one_pow_mul_unit_T_pow_zpow, mul_neg, mul_add, neg_add, mul_assoc, ← T_add]
    norm_num))
  rw [h1, h3, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0, ← zpow_natCast, Nat.cast_succ,
    Nat.cast_mul, Nat.cast_two]

end HopfLink

/-- The coefficient of a diagram in the idempotent of two strands. -/
theorem coeff_two (E : TemperleyLiebB.Diagram 2 2) :
    (TL.basis (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) 2).repr
      (jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) 2) E =
        if decide (E = TemperleyLiebB.Diagram.id 2) then 1 else -(RatFunc.X + RatFunc.X⁻¹)⁻¹ := by
  have hJ : jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) 2 =
      1 - ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹)⁻¹ •
        TL.gen (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) 0 (Nat.lt_succ_self 1) := by
    rw [jonesWenzl_add_two, jonesWenzl_one, TL.addStrand_one]
    simp
  have hne : TemperleyLiebB.Diagram.id 2 ≠
      TemperleyLiebB.Diagram.cupCap 0 (Nat.lt_succ_self 1) := by decide
  rcases (show ∀ D : TemperleyLiebB.Diagram 2 2, D = TemperleyLiebB.Diagram.id 2 ∨
      D = TemperleyLiebB.Diagram.cupCap 0 (Nat.lt_succ_self 1) by decide +kernel) E with rfl | rfl
  · simp [hJ, ← TL.basis_id, TL.gen, Finsupp.single_eq_of_ne hne]
  · simp [hJ, ← TL.basis_id, TL.gen, hne.symm, Finsupp.single_eq_of_ne hne.symm]

/-- The ends of the cut cable of the positive kink of colour two, in order. -/
def kinkEnds : List (ArcEnd (Fin (kink.cable (colourMult kinkEquiv two)).numCrossings ⊕ₗ Fin 1)
    (ArcDiagram.cutSizes (fun _ => 4) two) 0) :=
  ((List.finRange (kink.cable (colourMult kinkEquiv two)).numCrossings).map Sum.inlₗ ++
    [Sum.inrₗ (0 : Fin 1)]).flatMap fun i =>
      (List.finRange (ArcDiagram.cutSizes (fun _ => 4) two i)).map fun p => Sum.inr ⟨i, p⟩

/-- The cut cable of the positive kink of colour two, as a table. -/
def kinkTable : ArcDiagram (Fin (kink.cable (colourMult kinkEquiv two)).numCrossings ⊕ₗ Fin 1)
    (ArcDiagram.cutSizes (fun _ => 4) two) 0 where
  pair x := kinkEnds.getD
    ([19, 7, 8, 14, 18, 17, 12, 1, 2, 15, 11, 10, 6, 16, 3, 9, 13, 5, 4, 0].getD
      (kinkEnds.idxOf x) 0) x
  pair_pair := by decide +kernel
  pair_ne := by decide +kernel
  loops := 0

theorem cutCable_kink_two :
    cutCable kinkEquiv two (fun _ => Nat.two_pos) kinkCut = kinkTable := by
  have hp : ∀ x, (cutCable kinkEquiv two (fun _ => Nat.two_pos) kinkCut).pair x =
      kinkTable.pair x := by decide +kernel
  have hl : (cutCable kinkEquiv two (fun _ => Nat.two_pos) kinkCut).loops = 0 := by
    decide +kernel
  generalize cutCable kinkEquiv two (fun _ => Nat.two_pos) kinkCut = A at hp hl
  obtain ⟨pair, h1, h2, loops⟩ := A
  obtain rfl : pair = kinkTable.pair := funext hp
  obtain rfl : loops = 0 := hl
  rfl

/-- The number of a state of the cable. -/
def stateCode (s : (kink.cable (colourMult kinkEquiv two)).State) : ℕ :=
  ∑ i, if s i then 2 ^ i.val else 0

/-- The circles of the states with two strands in the box. -/
theorem stateLoops_id : ∀ s : (kink.cable (colourMult kinkEquiv two)).State,
    (kinkTable.smoothing (stateSlots _ s fun _ => TemperleyLiebB.Diagram.id 2)).loopCount =
      [4, 3, 3, 2, 3, 2, 2, 1, 3, 4, 2, 3, 2, 3, 1, 2].getD (stateCode s) 0 := by
  simp only [loopCount_cut]
  decide +kernel

/-- The circles of the states with a cap and a cup in the box. -/
theorem stateLoops_cupCap : ∀ s : (kink.cable (colourMult kinkEquiv two)).State,
    (kinkTable.smoothing (stateSlots _ s fun _ =>
      TemperleyLiebB.Diagram.cupCap 0 (Nat.lt_succ_self 1))).loopCount =
      [3, 2, 4, 3, 2, 1, 3, 2, 2, 3, 3, 2, 1, 2, 2, 1].getD (stateCode s) 0 := by
  simp only [loopCount_cut]
  decide +kernel

set_option maxHeartbeats 1000000 in
/-- The terms of the double sum of the kink of colour two. -/
theorem table_kink_two :
    ((Finset.univ ×ˢ Finset.univ : Finset ((kink.cable (colourMult kinkEquiv two)).State ×
        ∀ j, TemperleyLiebB.Diagram (two j) (two j))).val.map fun z =>
      ((Finset.univ.filter fun i => z.1 i = true).card,
        stateLoops kinkEquiv two (fun _ => Nat.two_pos) kinkCut z.1 z.2,
        decide (z.2 0 = TemperleyLiebB.Diagram.id 2))) =
    {(4, 1, false), (4, 2, true), (3, 2, false), (3, 1, true), (3, 2, false), (3, 3, true),
      (2, 3, false), (2, 2, true), (3, 2, false), (3, 3, true), (2, 1, false), (2, 2, true),
      (2, 3, false), (2, 4, true), (1, 2, false), (1, 3, true), (3, 2, false), (3, 1, true),
      (2, 3, false), (2, 2, true), (2, 3, false), (2, 2, true), (1, 4, false), (1, 3, true),
      (2, 1, false), (2, 2, true), (1, 2, false), (1, 3, true), (1, 2, false), (1, 3, true),
      (0, 3, false), (0, 4, true)} := by
  have hE : ∀ E : ∀ j, TemperleyLiebB.Diagram (two j) (two j),
      E = (fun _ => TemperleyLiebB.Diagram.id 2) ∨
        E = (fun _ => TemperleyLiebB.Diagram.cupCap 0 (Nat.lt_succ_self 1)) := by decide +kernel
  refine (Multiset.map_congr rfl (g := fun z => ((Finset.univ.filter fun i => z.1 i = true).card,
    if decide (z.2 0 = TemperleyLiebB.Diagram.id 2) then
      [4, 3, 3, 2, 3, 2, 2, 1, 3, 4, 2, 3, 2, 3, 1, 2].getD (stateCode z.1) 0
    else [3, 2, 4, 3, 2, 1, 3, 2, 2, 3, 3, 2, 1, 2, 2, 1].getD (stateCode z.1) 0,
    decide (z.2 0 = TemperleyLiebB.Diagram.id 2))) fun z _ => ?_).trans (by decide +kernel)
  have hne : TemperleyLiebB.Diagram.cupCap 0 (Nat.lt_succ_self 1) ≠
      TemperleyLiebB.Diagram.id 2 := by decide
  rw [stateLoops, cutCable_kink_two]
  rcases hE z.2 with h | h <;> simp [h, hne, stateLoops_id, stateLoops_cupCap]

set_option maxHeartbeats 2000000 in
/-- The positive kink of colour two is `q ^ 2` times the circle: the shift counts the four
crossings of the cable, and the evaluation keeps the framing. -/
theorem kauffmanLins_kink_two :
    kauffmanLins kinkEquiv two (fun _ => Nat.two_pos) kinkCut =
      RatFunc.X ^ 2 * (RatFunc.X ^ 2 + 1 + (RatFunc.X⁻¹) ^ 2) := by
  rw [eval_of_table kinkEquiv two (fun _ => Nat.two_pos) kinkCut
    (fun E => decide (E 0 = TemperleyLiebB.Diagram.id 2))
    (fun b => if b then 1 else -(RatFunc.X + RatFunc.X⁻¹)⁻¹)
    (fun E => by rw [Fin.prod_univ_one]; exact coeff_two (E 0)) 4 0 (by decide +kernel)
    (by decide +kernel)
    _ table_kink_two]
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hd := X_add_inv_ne_zero
  rw [show ((4 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_zero,
    one_mul]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, if_true, Bool.false_eq_true, if_false]
  have h2 : (RatFunc.X : RatFunc ℚ) ^ 2 + 1 ≠ 0 := fun h => hd (by
    field_simp
    linear_combination h)
  field_simp
  ring

/-- **The evaluation does not depend on where the components are cut.** -/
theorem kauffmanLins_eq_of_cutPoints {P : PD} {o : P.Orientation} {k : ℕ}
    (e : P.Component ≃ Fin k) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut cut' : P.CutPoints o) :
    kauffmanLins e n hn cut = kauffmanLins e n hn cut' := by
  obtain ⟨L, hP⟩ := FurtherTheory.exists_isBlackboardDiagramOf o e
  exact hP.kauffmanLins_eq cut hP cut' (Knot.FramedLink.IsotopicB.refl L)

/-- **The evaluation is one of the framed link**: two blackboard diagrams of isotopic framed
links, with any cut points, have the same one. -/
theorem kauffmanLins_diagram_independent {k : ℕ}
    {L L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k}
    {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} {e : P.Component ≃ Fin k}
    {e' : P'.Component ≃ Fin k} (hP : P.IsBlackboardDiagramOf o L e)
    (hP' : P'.IsBlackboardDiagramOf o' L' e') (hL : L.IsotopicB L')
    (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o) (cut' : P'.CutPoints o') :
    kauffmanLins e n hn cut = kauffmanLins e' n hn cut' :=
  hP.kauffmanLins_eq cut hP' cut' hL

/-- **The complex of the coloured link**: the evaluation is the graded Euler characteristic of the
coloured homology.  It is a Laurent polynomial in `q`, whose coefficient at `q ^ j` is the
alternating sum of the dimensions in the quantum degree `j`. -/
theorem exists_kauffmanLins_eq_eulerChar {k : ℕ} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k}
    {P : PD} {o : P.Orientation} {e : P.Component ≃ Fin k} (hP : P.IsBlackboardDiagramOf o L e)
    (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o) :
    ∃ p : LaurentPolynomial ℤ,
      (p.coeff.sum fun j a => (a : RatFunc ℚ) * RatFunc.X ^ j) = kauffmanLins e n hn cut ∧
        ∀ j, p.coeff j = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank ℚ
          (colouredHomology ℚ e n hn cut (c := ComplexShape.up ℤ) (Or.inl rfl) i j) := by
  obtain ⟨p, hp, hq⟩ := exists_eulerChar_colouredHomology_projector (hn := hn) hP cut _
    fun l => isCategorifiedProjector_categorifiedProjector ℚ (Or.inl rfl) (n l)
  exact ⟨p, hp, fun j => (hq j).trans (finsum_congr fun i => congrArg (fun M : ModuleCat ℚ =>
    (i.negOnePow : ℤ) * (Module.finrank ℚ M : ℤ)) (colouredHomology_up e n hn cut _ i j).symm)⟩

end KauffmanLinsSanity

end PD

end Diagram
