/-
Floer homology as the homology of morphisms of type D structures, from its classes.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.EndSidesInvariance
import Canon.Lemmas.BorderedFloer.CurveFloer.LinkedAxes
import Canon.Lemmas.BorderedFloer.CurvePairing.FloerSum
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Merge

/-!
# Floer homology and morphisms

Suppose that for two decorated curves each class without period has the homology of the product of
the ranks when the ends are linked and none otherwise, and each class with a period twice the
kernel of one plus its transport.  Then the bigons of the two curves have the homology of the
morphisms between the type D structures of their words, the first with the contragredient local
system, whether the words have axes or turn.  For two collections this adds up to the homology of
morphisms of type D structures of the contragredient of the first and of the second.

## Main statements

* `BorderedFloer.CurvePairing.finrank_homology_bigonMatrix_eq_morphismHomology`: one pair.
* `BorderedFloer.CurvePairing.finrank_floerHomology_eq_morphismHomology`: two collections.
-/

noncomputable section

namespace BorderedFloer.CurvePairing

open CurvePosition CurveUniqueness PuncturedTorus CurveFloer

open Classical in
/-- A pair of lifted curves has the two kinds of classes with the expected homology. -/
def HasClassHomology {c c' : DecoratedCurve} (L : LiftedPair c.curve c'.curve)
    [Fintype (intersectionParameters c.curve c'.curve)] : Prop :=
  (∀ g, L.fixer g = ⊥ →
    Module.finrank (ZMod 2) (homology (L.classMatrix g).vecMulLinear) =
      if LinkedEnds L.period₁ L.period₂ g then c'.rank * c.rank else 0) ∧
  ∀ g (a : ℤ × ℤ), L.fixer g = AddSubgroup.zmultiples a → 0 < a.1 → a.2 ≠ 0 →
    Module.finrank (ZMod 2) (homology (L.classMatrix g).vecMulLinear) =
      2 * Module.finrank (ZMod 2) (LinearMap.ker (1 + transport c c' a).vecMulLinear)

variable {k k' : ℕ} {w : Fin (k + 1) → ZMod 4} {w' : Fin (k' + 1) → ZMod 4}

/-- The pairing of two words as the homology of the bigons of two curves with homotopic lifts, the
first word with the contragredient local system. -/
theorem finrank_homology_bigonMatrix_eq_morphismHomology {c c' : DecoratedCurve}
    (L : LiftedPair c.curve c'.curve) [Fintype (intersectionParameters c.curve c'.curve)]
    (hL : HasClassHomology L) (hw : IsReducedWord w) (hw' : IsReducedWord w')
    (h : IsFreelyHomotopic c.curve (wordCurve w)) (h' : IsFreelyHomotopic c'.curve (wordCurve w'))
    (N : TypeD (Fin (k + 1) × Fin c.rank))
    (hidem : ∀ x, N.idem x = ((w x.1).val : ZMod 2) + 1) (hδ : N.δ = wordArrows w (contragredient c).monodromy)
    (N' : TypeD (Fin (k' + 1) × Fin c'.rank))
    (hidem' : ∀ x, N'.idem x = ((w' x.1).val : ZMod 2) + 1)
    (hδ' : N'.δ = wordArrows w' c'.monodromy) :
    Module.finrank (ZMod 2) (homology (bigonMatrix c c').vecMulLinear) =
      Module.finrank (ZMod 2) (homology (morphismDiff N N')) := by
  classical
  obtain ⟨u, hu⟩ := exists_period₁_eq_conj L h
  obtain ⟨v, hv⟩ := exists_period₂_eq_conj L h'
  have hlink : ∀ g, LinkedEnds L.period₁ L.period₂ g ↔
      LinkedEnds (periodWord w) (periodWord w') (u⁻¹ * g * v) := fun g => by
    rw [linkedEnds_congr (W := periodWord w) (W' := periodWord w') (g := u⁻¹ * g * v)
      (Or.inl hu) (Or.inl hv), show u * (u⁻¹ * g * v) * v⁻¹ = g by group]
  rcases isTurning_or_nonempty_axis hw, isTurning_or_nonempty_axis hw' with
    ⟨ht | ⟨⟨A⟩⟩, ht' | ⟨⟨A'⟩⟩⟩
  case inr.inr =>
    rw [finrank_morphismHomology_eq_finsum hw hw' _ _ A A' N hidem hδ N' hidem' hδ']
    refine finrank_homology_bigonMatrix_eq_classRank L hw hw' hu hv
      (fun _ _ => crosses_of_periodClass_eq A A') (fun g hg => ?_) hL.2
    rw [hL.1 g hg]
    exact if_congr ((hlink g).trans (linkedEnds_iff_crosses A A' _)) rfl rfl
  all_goals
    have hturn : IsTurning w ∨ IsTurning w' := by
      first
        | exact Or.inl ht
        | exact Or.inr ht'
    rw [finrank_morphismHomology_eq_finsum_of_isTurning hw hw' _ _ hturn N hidem hδ N' hidem' hδ']
    refine finrank_homology_bigonMatrix_eq_classRank L hw hw' hu hv
      (Linked := fun _ => False) (fun _ _ _ e => e) (fun g hg => ?_) hL.2
    rw [hL.1 g hg, if_neg fun e => not_linkedEnds_of_isTurning hw hw' hturn _ ((hlink g).1 e),
      if_neg id]

/-- Floer homology of two collections is the homology of the morphisms from a type D structure of
the contragredient of the first to one of the second, when each pair of components has classes with
the expected homology. -/
theorem finrank_floerHomology_eq_morphismHomology {r r' : ℕ} {C : Fin r → DecoratedCurve}
    {C' : Fin r' → DecoratedCurve} (h : IsAdmissiblePair C C')
    [∀ i : Fin r × Fin r', Fintype (intersectionParameters (C i.1).curve (C' i.2).curve)]
    (L : ∀ i : Fin r × Fin r', LiftedPair (C i.1).curve (C' i.2).curve)
    (hL : ∀ i, HasClassHomology (L i))
    {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']
    {N : TypeD G} {N' : TypeD G'} (hN : IsTypeDOfCurves N (fun a => contragredient (C a)) (Homeomorph.refl (ℝ × ℝ)))
    (hN' : IsTypeDOfCurves N' C' (Homeomorph.refl (ℝ × ℝ))) :
    Module.finrank (ZMod 2) (bigonHomology C C' h) =
      Module.finrank (ZMod 2) (homology (morphismDiff N N')) := by
  obtain ⟨-, k, w, M, hw, hidem, hδ, heq⟩ := hN
  obtain ⟨-, k', w', M', hw', hidem', hδ', heq'⟩ := hN'
  let P : ∀ i, TypeD (Fin (k i + 1) × Fin (C i).rank) := fun i =>
    { idem := fun x => ((w i x.1).val : ZMod 2) + 1
      δ := wordArrows (w i) (contragredient (C i)).monodromy
      idem_mul_δ_mul_idem := fun x y => by
        have e := M.idem_mul_δ_mul_idem ⟨i, x⟩ ⟨i, y⟩
        rwa [hidem, hidem, hδ, Matrix.blockDiagonal'_apply_eq] at e
      δ_mul_δ := wordArrows_mul_self (hw i).1 _ }
  let P' : ∀ i, TypeD (Fin (k' i + 1) × Fin (C' i).rank) := fun i =>
    { idem := fun x => ((w' i x.1).val : ZMod 2) + 1
      δ := wordArrows (w' i) (C' i).monodromy
      idem_mul_δ_mul_idem := fun x y => by
        have e := M'.idem_mul_δ_mul_idem ⟨i, x⟩ ⟨i, y⟩
        rwa [hidem', hidem', hδ', Matrix.blockDiagonal'_apply_eq] at e
      δ_mul_δ := wordArrows_mul_self (hw' i).1 _ }
  rw [CurveFloer.finrank_floerHomology C C' h, finrank_morphismHomology_eq heq heq',
    finrank_morphismHomology_blocks M P M' P' hidem hidem' hδ hδ']
  refine Finset.sum_congr rfl fun i _ => ?_
  exact finrank_homology_bigonMatrix_eq_morphismHomology (L i) (hL i) (hw i.1).1 (hw' i.2).1
    (hw i.1).2 (hw' i.2).2 (P i.1) (fun _ => rfl) rfl (P' i.2) (fun _ => rfl) rfl

end BorderedFloer.CurvePairing
