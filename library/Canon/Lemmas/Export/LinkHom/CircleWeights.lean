/-
Weights of colours of a link diagram: complementary colours and the closed curl.
-/
import Canon.Export.LinkHom.ScalarLift
import Canon.Lemmas.Export.LinkHom.CirclePoints
import Canon.Lemmas.Export.LinkHom.ClosedCurl

/-!
# Weights of colours

The weights of a colour and of the opposite colour add up to the number of circles of the oriented
resolution exactly if the colour is one on each circle.  On the closed curl, whose oriented
resolution is two circles, the alternating colour has weight one.

## Main results

* `Export.colourWeight_add_not_eq_iff`
* `Export.ClosedCurl.colourWeight_colour`
-/

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 65536

namespace Export

open BarNatan ClarkMorrisonWalker Sum

variable {X : OrientedTangleDiagram []}

/-- A circle has the colour `true` if all its points have it. -/
theorem loopColour_eq_true_iff {s : X.State} {k : CodePoint X.toCode → Bool}
    {l : (X.smoothing s).Loop} :
    loopColour X s k l = true ↔ ∀ p, loopThrough X s p = l → k p = true := by
  simp [loopColour]

/-- The weights of a colour and of the opposite colour add up to at most the number of circles of
the oriented resolution, and to this number exactly if the colour is one on each circle. -/
theorem colourWeight_add_not_eq_iff (k : CodePoint X.toCode → Bool) :
    colourWeight X k + colourWeight X (fun p => !k p) =
        Nat.card (X.smoothing (X.toCode.1.orientedState X.toCode.2)).Loop ↔
      ∀ p q, loopThrough X (X.toCode.1.orientedState X.toCode.2) p =
        loopThrough X (X.toCode.1.orientedState X.toCode.2) q → k p = k q := by
  classical
  set s := X.toCode.1.orientedState X.toCode.2
  have hdisj : Disjoint (Finset.univ.filter fun l => loopColour X s k l = true)
      (Finset.univ.filter fun l => loopColour X s (fun p => !k p) l = true) := by
    refine Finset.disjoint_left.2 fun l hl hl' => ?_
    obtain ⟨p, rfl⟩ := loopThrough_surjective s l
    have h := loopColour_eq_true_iff.1 (Finset.mem_filter.1 hl).2 p rfl
    have h' := loopColour_eq_true_iff.1 (Finset.mem_filter.1 hl').2 p rfl
    simp [h] at h'
  rw [colourWeight, colourWeight, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype,
    ← Finset.card_union_of_disjoint hdisj, Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
  refine ⟨fun H p q h => ?_, fun H l => ?_⟩
  · rcases Finset.mem_union.1 (H (loopThrough X s q)) with hl | hl
    · have hl := loopColour_eq_true_iff.1 (Finset.mem_filter.1 hl).2
      rw [hl p h, hl q rfl]
    · have hl := loopColour_eq_true_iff.1 (Finset.mem_filter.1 hl).2
      exact Bool.not_inj ((hl p h).trans (hl q rfl).symm)
  · obtain ⟨q, rfl⟩ := loopThrough_surjective s l
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hq : k q
    · exact Or.inr (loopColour_eq_true_iff.2 fun p h => by rw [H p q h, hq]; rfl)
    · exact Or.inl (loopColour_eq_true_iff.2 fun p h => by rw [H p q h, hq])

namespace ClosedCurl

/-- The circle of the oriented resolution of the closed curl through a dart. -/
private abbrev dartCircle (b : Bool) (i : ZMod 4) :
    ((diagram b).smoothing ((diagram b).toCode.1.orientedState (diagram b).toCode.2)).Loop :=
  loopThrough (diagram b) _ (inl ((0 : Fin 1), i))

/-- The closed curl, its crossing of either kind, has two circles in the oriented resolution, the
outer one through the darts `0` and `3` and the inner one through `1` and `2`. -/
theorem orientedResolution_circles (b : Bool) :
    Nat.card ((diagram b).smoothing
        ((diagram b).toCode.1.orientedState (diagram b).toCode.2)).Loop = 2 ∧
      dartCircle b 0 ≠ dartCircle b 1 ∧ dartCircle b 3 = dartCircle b 0 ∧
      dartCircle b 2 = dartCircle b 1 := by
  have hs : (diagram b).toCode.1.orientedState (diagram b).toCode.2 = fun _ => b := by
    revert b
    decide +kernel
  have he : ∀ i j : ZMod 4, (diagram b).toCode.1.edge ((0 : Fin 1), i) = ((0 : Fin 1), j) →
      loopThrough (diagram b) (fun _ => b) (inl ((0 : Fin 1), j)) =
        loopThrough (diagram b) (fun _ => b) (inl ((0 : Fin 1), i)) := fun i j e =>
    e ▸ (loopThrough_inl_eq (X := diagram b) (s := fun _ => b) ((0 : Fin 1), i)).1
  unfold dartCircle
  rw [hs]
  refine ⟨?_, ?_, he 0 3 ?_, he 1 2 ?_⟩
  · rw [Nat.card_eq_fintype_card]
    clear hs he
    revert b
    decide +kernel
  all_goals clear hs he; revert b; decide +kernel

/-- **The unknot with one crossing.** Each of the two circles of the oriented resolution of the
closed curl counts exactly if both of its darts have the colour `true`. -/
theorem colourWeight_diagram (b : Bool) (k : CodePoint (diagram b).toCode → Bool) :
    colourWeight (diagram b) k =
      (k (inl ((0 : Fin 1), (0 : ZMod 4))) && k (inl ((0 : Fin 1), (3 : ZMod 4)))).toNat +
        (k (inl ((0 : Fin 1), (1 : ZMod 4))) && k (inl ((0 : Fin 1), (2 : ZMod 4)))).toNat := by
  obtain ⟨hcard, hne, h3, h2⟩ := orientedResolution_circles b
  have huniv : Finset.univ = {dartCircle b 0, dartCircle b 1} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard, Finset.card_pair hne])).symm
  have hp : ∀ p, (p = inl ((0 : Fin 1), (0 : ZMod 4)) ∨ p = inl ((0 : Fin 1), (3 : ZMod 4))) ∧
      loopThrough (diagram b) _ p = dartCircle b 0 ∨
      (p = inl ((0 : Fin 1), (1 : ZMod 4)) ∨ p = inl ((0 : Fin 1), (2 : ZMod 4))) ∧
      loopThrough (diagram b) _ p = dartCircle b 1 := by
    rintro (⟨⟨c, hc⟩, i⟩ | l)
    · obtain rfl : c = 0 := Nat.lt_one_iff.1 hc
      change Fin 4 at i
      fin_cases i
      exacts [.inl ⟨.inl rfl, rfl⟩, .inr ⟨.inl rfl, rfl⟩, .inr ⟨.inr rfl, h2⟩,
        .inl ⟨.inr rfl, h3⟩]
    · exact l.elim0
  have h0 : loopColour (diagram b) _ k (dartCircle b 0) =
      (k (inl ((0 : Fin 1), (0 : ZMod 4))) && k (inl ((0 : Fin 1), (3 : ZMod 4)))) := by
    rw [Bool.eq_iff_iff, loopColour_eq_true_iff, Bool.and_eq_true]
    refine ⟨fun h => ⟨h _ rfl, h _ h3⟩, fun h p e => ?_⟩
    obtain ⟨rfl | rfl, -⟩ | ⟨-, e'⟩ := hp p
    exacts [h.1, h.2, (hne (e.symm.trans e')).elim]
  have h1 : loopColour (diagram b) _ k (dartCircle b 1) =
      (k (inl ((0 : Fin 1), (1 : ZMod 4))) && k (inl ((0 : Fin 1), (2 : ZMod 4)))) := by
    rw [Bool.eq_iff_iff, loopColour_eq_true_iff, Bool.and_eq_true]
    refine ⟨fun h => ⟨h _ rfl, h _ h2⟩, fun h p e => ?_⟩
    obtain ⟨-, e'⟩ | ⟨rfl | rfl, -⟩ := hp p
    exacts [(hne (e'.symm.trans e)).elim, h.1, h.2]
  rw [colourWeight, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine (congrArg (fun s => (Finset.filter _ s).card) huniv).trans ?_
  rw [Finset.filter_insert, Finset.filter_singleton, h0, h1]
  generalize (k _ && k _) = x, (k _ && k _) = y
  cases x <;> cases y <;> simp [hne]

/-- The colour of the closed curl that differs at the crossing has weight one. -/
theorem colourWeight_colour (b : Bool) : colourWeight (diagram b) (colour b) = 1 := by
  rw [colourWeight_diagram]
  revert b
  decide

end ClosedCurl

end Export
