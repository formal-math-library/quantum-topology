/-
The complex of a coloured diagram as a function of the complexes in its boxes.
-/
import Canon.Khovanov.ColouredHomology
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.DegreeHomology
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.OperationBound
import Canon.Lemmas.BarNatan.JonesWenzl.Model
import Canon.Lemmas.BarNatan.JonesWenzl.SlotColumns
import Canon.Lemmas.BarNatan.JonesWenzl.SlotSplitting

/-!
# Changing the boxes of a coloured diagram

Homotopy equivalences and split extensions in the boxes give the same for the complex of the
diagram, and so do bounds on the degrees, the shifts and the circles.

## Main results

* `Diagram.PD.nonempty_homotopyEquiv_cutCableComplex`: homotopy equivalent boxes.
* `Diagram.PD.nonempty_splitting_cutCableComplex`: a split extension in one box.
* `Diagram.PD.exists_isContractibleOn_cutCableComplex`: a box contractible in high degrees.
* `Diagram.PD.exists_within_cutCableComplex`: bounds on the summands.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

variable {R : Type} [CommRing R]

/-- A complex with finitely many summands is within some bounds. -/
theorem exists_within_of_finite {sh : ComplexShape ℤ} (σ : ℤ) {k : ℕ}
    {K : HomologicalComplex (Mat_ (ShiftedDotted R k)) sh} [Finite (ComplexSummand K)] :
    ∃ A B : ℤ, ∀ x : ComplexSummand K, Within σ A B x.1 ((K.X x.1).X x.2) := by
  obtain ⟨a, ha⟩ := (Set.finite_range fun x : ComplexSummand K => -(x.1 : ℤ)).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range fun x : ComplexSummand K =>
    σ * ((K.X x.1).X x.2).shift - ((K.X x.1).X x.2).smoothing.loopCount).bddBelow
  exact ⟨a, b, fun x => ⟨le_neg.1 (ha ⟨x, rfl⟩), hb ⟨x, rfl⟩⟩⟩

/-- The complex of a crossing is zero outside degrees `0` and `1`. -/
theorem isZero_crossingBracket_X (b : Bool) {p : ℤ} (hp : p ≠ 0 ∧ p ≠ 1) :
    IsZero ((crossingBracket R b).X p) :=
  HomologicalComplex.isZero_double_X _ _ p hp.1 hp.2

/-- The complex of a crossing has finitely many summands. -/
instance finite_complexSummand_crossingBracket (b : Bool) :
    Finite (ComplexSummand (crossingBracket R b)) := by
  have hs : ∀ p : {p : ℤ // ¬ IsZero ((crossingBracket R b).X p)}, (p : ℤ) = 0 ∨ (p : ℤ) = 1 :=
    fun p => by
      by_contra h
      exact p.2 (isZero_crossingBracket_X b (not_or.1 h))
  have : Finite {p : ℤ // ¬ IsZero ((crossingBracket R b).X p)} :=
    Finite.of_injective (fun p => decide ((p : ℤ) = 0)) fun p q h => Subtype.ext (by
      rcases hs p with hp | hp <;> rcases hs q with hq | hq <;> simp_all)
  exact inferInstance

end BarNatan

open BarNatan

namespace Diagram

namespace PD

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R] {P : PD} {k : ℕ} {o : P.Orientation}
  (e : P.Component ≃ Fin k) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)
  {X X' XA XB : ∀ j, CochainComplex (Mat_ (ShiftedDotted R (n j + n j))) ℤ}

/-- **Homotopy equivalent boxes give homotopy equivalent complexes.** -/
theorem nonempty_homotopyEquiv_cutCableComplex (hX : ∀ j, boundedAbove (X j))
    (hX' : ∀ j, boundedAbove (X' j)) (h : ∀ j, Nonempty (HomotopyEquiv (X j) (X' j))) :
    Nonempty (HomotopyEquiv (cutCableComplex e n hn cut X hX)
      (cutCableComplex e n hn cut X' hX')) :=
  nonempty_homotopyEquiv_boundedAboveOperation _ _
    (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_cutCable e n hn cut))
    (Or.inl rfl) fun
    | Sum.inl _ => ⟨HomotopyEquiv.refl _⟩
    | Sum.inr j => h j

/-- **A split extension in one box gives a split extension of the complexes.** -/
theorem nonempty_splitting_cutCableComplex (hA : ∀ l, boundedAbove (XA l))
    (hB : ∀ l, boundedAbove (XB l)) (hX : ∀ l, boundedAbove (X l)) (j : Fin k)
    (s : TwistedSum.Splitting (XA j) (XB j) (X j)) (eA : ∀ l, l ≠ j → (X l ≅ XA l))
    (eB : ∀ l, l ≠ j → (X l ≅ XB l)) :
    Nonempty (TwistedSum.Splitting (cutCableComplex e n hn cut XA hA)
      (cutCableComplex e n hn cut XB hB) (cutCableComplex e n hn cut X hX)) := by
  classical
  let incl : ∀ l, XA l ⟶ X l := fun l => if h : l = j then h ▸ s.incl else (eA l h).inv
  let proj : ∀ l, X l ⟶ XB l := fun l => if h : l = j then h ▸ s.proj else (eB l h).hom
  let ret : ∀ l p, (X l).X p ⟶ (XA l).X p := fun l =>
    if h : l = j then h ▸ s.ret else (eA l h).hom.f
  let sec : ∀ l p, (XB l).X p ⟶ (X l).X p := fun l =>
    if h : l = j then h ▸ s.sec else (eB l h).inv.f
  have hi : incl j = s.incl := dif_pos rfl
  have hp : proj j = s.proj := dif_pos rfl
  have hr : ret j = s.ret := dif_pos rfl
  have hs : sec j = s.sec := dif_pos rfl
  have hi' : ∀ l (h : l ≠ j), incl l = (eA l h).inv := fun l h => dif_neg h
  have hp' : ∀ l (h : l ≠ j), proj l = (eB l h).hom := fun l h => dif_neg h
  have hr' : ∀ l (h : l ≠ j), ret l = (eA l h).hom.f := fun l h => dif_neg h
  have hs' : ∀ l (h : l ≠ j), sec l = (eB l h).inv.f := fun l h => dif_neg h
  refine ⟨boundedAboveSplitting
    (ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_cutCable e n hn cut))
    (Or.inl rfl) _ _ _
    (fun i => match i with | Sum.inl _ => 𝟙 _ | Sum.inr l => incl l)
    (fun i => match i with | Sum.inl _ => 𝟙 _ | Sum.inr l => proj l)
    (fun i => match i with | Sum.inl _ => fun _ => 𝟙 _ | Sum.inr l => ret l)
    (fun i => match i with | Sum.inl _ => fun _ => 𝟙 _ | Sum.inr l => sec l)
    (fun i p => ?_) (fun i p => ?_) (Sum.inr j) (fun p => ?_) (fun p => ?_)
    (fun i hi p => ?_) (fun i hi p => ?_)⟩
  · match i with
    | Sum.inl _ => exact Category.id_comp _
    | Sum.inr l =>
      show (incl l).f p ≫ ret l p = 𝟙 _
      by_cases h : l = j
      · subst h; rw [hi, hr]; exact s.incl_ret p
      · rw [hi' l h, hr' l h]; exact (HomologicalComplex.Hom.isoApp (eA l h) p).inv_hom_id
  · match i with
    | Sum.inl _ => exact Category.id_comp _
    | Sum.inr l =>
      show sec l p ≫ (proj l).f p = 𝟙 _
      by_cases h : l = j
      · subst h; rw [hs, hp]; exact s.sec_proj p
      · rw [hs' l h, hp' l h]; exact (HomologicalComplex.Hom.isoApp (eB l h) p).inv_hom_id
  · show ret j p ≫ (incl j).f p + (proj j).f p ≫ sec j p = 𝟙 _
    rw [hi, hr, hs, hp]; exact s.total p
  · show (incl j).f p ≫ (proj j).f p = 0
    rw [hi, hp]; exact s.incl_proj p
  · match i, hi with
    | Sum.inl _, _ => exact Category.id_comp _
    | Sum.inr l, hl =>
      have h : l ≠ j := fun h => hl (h ▸ rfl)
      show ret l p ≫ (incl l).f p = 𝟙 _
      rw [hi' l h, hr' l h]; exact (HomologicalComplex.Hom.isoApp (eA l h) p).hom_inv_id
  · match i, hi with
    | Sum.inl _, _ => exact Category.id_comp _
    | Sum.inr l, hl =>
      have h : l ≠ j := fun h => hl (h ▸ rfl)
      show (proj l).f p ≫ sec l p = 𝟙 _
      rw [hp' l h, hs' l h]; exact (HomologicalComplex.Hom.isoApp (eB l h) p).hom_inv_id

/-- **A box contractible in high degrees**, the other boxes being zero in high degrees. -/
theorem exists_isContractibleOn_cutCableComplex (a : Fin k → ℤ) :
    ∃ D : ℤ, ∀ (X : ∀ j, CochainComplex (Mat_ (ShiftedDotted R (n j + n j))) ℤ)
      (hX : ∀ j, boundedAbove (X j)) (j : Fin k) (T : ℤ),
      (∀ l, l ≠ j → ∀ p, a l < p → IsZero ((X l).X p)) → (X j).IsContractibleOn (Set.Ioi T) →
        (cutCableComplex e n hn cut X hX).IsContractibleOn (Set.Ioi (T + D)) := by
  classical
  let β : Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin k → ℤ := fun i => match i with
    | Sum.inl _ => 1
    | Sum.inr l => max (a l) 0
  have hβ : ∀ i, 0 ≤ β i := fun i => match i with
    | Sum.inl _ => zero_le_one
    | Sum.inr _ => le_max_right _ _
  refine ⟨∑ i, β i, fun X hX j T hz hj => ?_⟩
  have hF := ArcDiagram.isSlotAdditive_shiftedDotOp R _ (isDrawable_cutCable e n hn cut)
  refine isContractibleOn_boundedAboveOperation hF (Or.inl rfl) (Sum.inr j)
    (fun p q hpq hp => by
      simp only [ComplexShape.up_Rel] at hpq
      simp only [Set.mem_Ioi] at hp ⊢
      omega) fun x => ?_
  have := hF.additive_slotFunctor (Sum.inr j) (chosenObj (cutSlots R _ n X) x)
  have := additive_mapMat (slotFunctor
    ((cutCable e n hn cut).shiftedDotOp (isDrawable_cutCable e n hn cut))
    (Sum.inr j) (chosenObj (cutSlots R _ n X) x))
  have hj' : (cutSlots R (P.cable (colourMult e n)) n X (Sum.inr j)).IsContractibleOn (Set.Ioi T) :=
    hj
  refine (hj'.map (slotFunctor
    ((cutCable e n hn cut).shiftedDotOp (isDrawable_cutCable e n hn cut))
    (Sum.inr j) (chosenObj (cutSlots R _ n X) x)).mapMat_).mono fun p hp => ?_
  have hle : ∀ (i : Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin k), i ≠ Sum.inr j →
      ((x i).1 : ℤ) ≤ β i := fun i => match i with
    | Sum.inl c => fun _ => by
      by_contra h
      exact (x (Sum.inl c)).1.2
        (isZero_crossingBracket_X _ ⟨fun e => h (e.trans_le zero_le_one), fun e => h e.le⟩)
    | Sum.inr l => fun hl => by
      by_contra h
      exact (x (Sum.inr l)).1.2
        (hz l (fun e => hl (e ▸ rfl)) _ ((le_max_left _ _).trans_lt (not_le.1 h)))
  have hrest : restDegree (cutSlots R _ n X) (Sum.inr j)
      (slotRest (cutSlots R _ n X) (Sum.inr j) x) ≤ ∑ i, β i := by
    refine (Finset.sum_le_sum (g := fun l => β (l : {l // l ≠ Sum.inr j}).1)
      fun l _ => hle l.1 l.2).trans ?_
    refine le_of_eq_of_le (Finset.sum_subtype (Finset.univ.filter (· ≠ Sum.inr j))
      (fun l => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ
          l, h⟩⟩)
      β).symm ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hβ i
  simp only [cutSlots, Set.mem_ofPred_eq, Set.mem_Ioi] at hp hrest ⊢
  omega

/-- **Bounds on the summands** from bounds in the boxes. -/
theorem exists_within_cutCableComplex :
    ∃ c : ℤ, ∀ (X : ∀ j, CochainComplex (Mat_ (ShiftedDotted R (n j + n j))) ℤ)
      (hX : ∀ j, boundedAbove (X j)) (A B : Fin k → ℤ),
      (∀ j p x, Within (-1) (A j) (B j) p (((X j).X p).X x)) →
        ∀ r z, (((cutCableComplex e n hn cut X hX).X r).X z).shift +
          (((cutCableComplex e n hn cut X hX).X r).X z).smoothing.loopCount ≤ c - ∑ j, B j := by
  classical
  obtain ⟨c, hc⟩ := (cutCable e n hn cut).exists_within_operation (R := R)
    (isDrawable_cutCable e n hn cut) (-1) (Or.inl rfl)
  choose A₀ B₀ hAB using fun c : Fin (P.cable (colourMult e n)).numCrossings =>
    exists_within_of_finite (-1) (K := crossingBracket R ((P.cable (colourMult e n)).oddOver c))
  refine ⟨c - ∑ c', B₀ c', fun X hX A B hX' r z => ?_⟩
  have h := (hc _ (boundedAbove_cutSlots R _ n hX)
    (fun i => match i with | Sum.inl c => A₀ c | Sum.inr l => A l)
    (fun i => match i with | Sum.inl c => B₀ c | Sum.inr l => B l)
    (fun i => match i with
      | Sum.inl c => hAB c
      | Sum.inr l => fun x => hX' l _ _) r z).2
  have hsum : (∑ i : Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin k,
      (match i with | Sum.inl c => B₀ c | Sum.inr l => B l : ℤ)) = (∑ c, B₀ c) + ∑ l, B l :=
    Fintype.sum_sum_type _
  rw [hsum] at h
  change _ ≤ -1 * (((cutCableComplex e n hn cut X hX).X r).X z).shift -
    ((((cutCableComplex e n hn cut X hX).X r).X z).smoothing.loopCount : ℤ) at h
  linarith

end PD

end Diagram

end
