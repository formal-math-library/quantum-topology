/-
The summands of the complex of a crossing, of a smoothing and of an operation on complexes.
-/
import Canon.BarNatan.DottedOperationAbove
import Canon.Khovanov.ColouredHomology.CrossingComplex
import Canon.Khovanov.JonesWenzlProjector.Stacking
import Canon.Lemmas.BarNatan.JonesWenzl.AboveFunctoriality
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands

/-!
# Summands of formal complexes

## Main results

* `BarNatan.exists_crossingBracket_summands`: the two summands of the complex of a crossing.
* `BarNatan.exists_diagramComplex_summands`: the summand of the complex of a smoothing.
* `BarNatan.exists_aboveComplexOp_summands`: the summands of an operation on complexes.
-/

namespace BarNatan

open CategoryTheory

/-- The summands of the complex of a crossing. -/
theorem exists_crossingBracket_summands (ov : Bool) :
    ∃ f : Bool → ComplexSummand (crossingBracket ℚ ov), Function.Bijective f ∧
      ∀ b, ((f b).1 : ℤ) = (if b then 1 else 0) ∧
        ((crossingBracket ℚ ov).X (f b).1).X (f b).2 =
          ShiftedDotted.of ℚ (crossingSmoothing ov b) (if b then 1 else 0) := by
  have hX : ∀ b : Bool, (crossingBracket ℚ ov).X (if b then 1 else 0) =
      (Mat_.embedding (ShiftedDotted ℚ 4)).obj
        (ShiftedDotted.of ℚ (crossingSmoothing ov b) (if b then 1 else 0)) := by
    intro b
    cases b
    · exact dif_pos rfl
    · simp [crossingBracket, HomologicalComplex.double]
  have key : ∀ (M : Mat_ (ShiftedDotted ℚ 4)) (Y : ShiftedDotted ℚ 4),
      M = (Mat_.embedding (ShiftedDotted ℚ 4)).obj Y →
        ∃ i : M.ι, M.X i = Y ∧ ∀ i', i' = i := by
    rintro M Y rfl
    exact ⟨PUnit.unit, rfl, fun _ => rfl⟩
  choose g hg hu using fun b => key _ _ (hX b)
  refine ⟨fun b => ⟨⟨_, not_isZero_of_summand (g b)⟩, g b⟩, ⟨fun b b' h => ?_, ?_⟩,
    fun b => ⟨rfl, hg b⟩⟩
  · have h' := congrArg (fun x : ComplexSummand (crossingBracket ℚ ov) => (x.1 : ℤ)) h
    cases b <;> cases b' <;> simp_all
  · rintro ⟨⟨p, hp⟩, i⟩
    have h01 : p = 0 ∨ p = 1 := by
      by_contra h
      exact hp (HomologicalComplex.isZero_double_X _ _ p (fun h' => h (Or.inl h'))
        fun h' => h (Or.inr h'))
    rcases h01 with rfl | rfl
    · exact ⟨false, congrArg (Sigma.mk _) (hu false i).symm⟩
    · exact ⟨true, congrArg (Sigma.mk _) (hu true i).symm⟩

/-- The summand of the complex of a smoothing. -/
theorem exists_diagramComplex_summands {k : ℕ} (O : Smoothing k) :
    ∃ z : ComplexSummand (diagramComplex ℚ (ComplexShape.up ℤ) O), (z.1 : ℤ) = 0 ∧
      ((diagramComplex ℚ (ComplexShape.up ℤ) O).X z.1).X z.2 = ShiftedDotted.of ℚ O 0 ∧
      ∀ y, y = z := by
  obtain ⟨⟨p, i⟩, hp, hX, hu⟩ := diagramComplex_summands (R := ℚ) (ComplexShape.up ℤ) O
  refine ⟨⟨⟨p, not_isZero_of_summand i⟩, i⟩, hp, hX, ?_⟩
  rintro ⟨⟨q, hq⟩, i'⟩
  have h := hu ⟨q, i'⟩
  rw [Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  rw [eq_of_heq h]

/-- The summands of an operation, given those of the complexes in its holes. -/
theorem exists_aboveComplexOp_summands {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ} {k : ℕ}
    (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (Ω : ∀ i, CochainComplex (Mat_ (ShiftedDotted ℚ (ks i))) ℤ) (hΩ : ∀ i, boundedAbove (Ω i))
    (S : ι → Type) (d : ∀ i, S i → ℤ) (O : ∀ i, S i → Smoothing (ks i))
    (h : ∀ i, ∃ f : S i → ComplexSummand (Ω i), Function.Bijective f ∧
      ∀ s, ((f s).1 : ℤ) = d i s ∧
        ((Ω i).X (f s).1).X (f s).2 = ShiftedDotted.of ℚ (O i s) (d i s)) :
    ∃ f : (∀ i, S i) → ComplexSummand (boundedAboveOperation (D.shiftedDotOp hD)
        (ArcDiagram.isSlotAdditive_shiftedDotOp ℚ D hD) (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) Ω hΩ),
      Function.Bijective f ∧ ∀ s, ((f s).1 : ℤ) = ∑ i, d i (s i) ∧
        ((boundedAboveOperation (D.shiftedDotOp hD) (ArcDiagram.isSlotAdditive_shiftedDotOp ℚ D hD)
            (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) Ω hΩ).X (f s).1).X (f s).2 =
          ShiftedDotted.of ℚ (D.smoothing fun i => O i (s i)) (∑ i, d i (s i)) := by
  classical
  choose g hg hg' using h
  let K := boundedAboveOperation (D.shiftedDotOp hD)
    (ArcDiagram.isSlotAdditive_shiftedDotOp ℚ D hD) (Or.inl rfl : StepsByOne (ComplexShape.up ℤ))
    Ω hΩ
  let idx : ∀ s : ∀ i, S i, (K.X (∑ i, d i (s i))).ι := fun s =>
    (⟨fun i => g i (s i), Finset.sum_congr rfl fun i _ => (hg' i (s i)).1⟩ :
      AboveIndex Ω (∑ i, d i (s i)))
  refine ⟨fun s => ⟨⟨_, not_isZero_of_summand (idx s)⟩, idx s⟩, ⟨fun s t e => ?_, ?_⟩,
    fun s => ⟨rfl, ?_⟩⟩
  · have h' := congrArg (fun x : ComplexSummand K => (x.2 : AboveIndex Ω x.1.1).1) e
    exact funext fun i => (hg i).1 (congrFun h' i)
  · rintro ⟨⟨p, hp⟩, (x : AboveIndex Ω p)⟩
    choose s hs using fun i => (hg i).2 (x.1 i)
    have hsum : ∑ i, d i (s i) = p :=
      (Finset.sum_congr rfl fun i _ => by rw [← hs i, (hg' i (s i)).1]).trans x.2
    subst hsum
    exact ⟨s, congrArg (Sigma.mk _) (Subtype.ext (funext hs))⟩
  · change (D.shiftedDotOp hD).obj (fun i => ((Ω i).X (g i (s i)).1).X (g i (s i)).2) = _
    rw [show (fun i => ((Ω i).X (g i (s i)).1).X (g i (s i)).2) =
      fun i => ShiftedDotted.of ℚ (O i (s i)) (d i (s i)) from funext fun i => (hg' i (s i)).2]
    rfl

end BarNatan
