import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Reverse
import Canon.Lemmas.Jacobi.Wheeling.SiteEmb
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.CircleFunctional
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SlideDirections

/-!
# Renumbering and reversing the circles below a map of Jacobi diagrams

The class on circles of a framed chord diagram follows a renumbering and a reversal of its circles.
So a linear map of Jacobi diagrams on circles that is symmetric in the circles beside the circle
`1`, and that a reversal changes only through that circle, gives a function of series of the same
sort.

## Main results

* `SkeinStructure.NullType.circleClass_mapCircles`, `SkeinStructure.NullType.circleClass_reverse`.
* `SkeinStructure.NullType.isSymmetricBeside_seriesValue`.
* `SkeinStructure.NullType.isReversalCompatible_seriesValue`.
-/

noncomputable section

namespace SkeinStructure.NullType

open Jacobi
open Canon.FiniteType (Skeleton ChordWord FramedChordSpace)
open Canon.Kontsevich (reversedCircles)

/-- The inverse of a renumbering of the sites, as a partial inverse of it. -/
theorem isPartialInv_perm {S T : Type} (π : S ≃ T) :
    Function.IsPartialInv π (some ∘ π.symm) := fun s t => by
  simp only [Function.comp_apply, Option.some.injEq]
  exact π.symm_apply_eq.trans eq_comm

variable {R : Type} [CommRing R] {n d : ℕ}

/-- The class on circles of a renumbered chord diagram has the legs at the renumbered sites. -/
theorem circleClass_mapCircles (π : Equiv.Perm (Fin n))
    (u : ChordWord (Skeleton.circles n) (Fin d)) :
    LoopExpansion.circleClass R n (ChordDiagram.Space.ofFramed n d R
        (FramedChordSpace.mapCircles π
          (FramedChordSpace.ofDiagram R (Canon.FiniteType.ChordDiagram.mk u)))) =
      TangleSpace.of R _ ((codeTangle _ (ChordDiagram.isCode_otherWords u)).embedSites
        (isPartialInv_perm π)) := by
  set hu := ChordDiagram.isCode_otherWords u
  set E := (codeTangle _ hu).embedSites (isPartialInv_perm π)
  have hwords : (fun s => (E.legs s).map (placeLetter (ChordDiagram.otherWords u))) =
      ChordDiagram.otherWords (u.mapCircles π) :=
    funext fun s => (map_placeLetter_codePlaces _ (π.symm s)).trans rfl
  have : IsEmpty E.V := inferInstanceAs (IsEmpty (Fin 0))
  have hv : ChordDiagram.IsCode fun s => (E.legs s).map (placeLetter (ChordDiagram.otherWords u)) :=
    hwords.symm ▸ ChordDiagram.isCode_otherWords _
  rw [FramedChordSpace.mapCircles_ofDiagram, Canon.FiniteType.ChordDiagram.mapCircles_mk,
    ← Canon.FiniteType.ChordWord.classOf_word_fin,
    ChordDiagram.Space.ofFramed_classOf n d R (Fintype.card_fin d)
      (fun a => (u.mapCircles π).count_eq_two a) Fin.val_injective]
  change LoopExpansion.circleClass R n (ChordDiagram.Space.ofWords R
    (ChordDiagram.otherWords (u.mapCircles π))) = _
  rw [← hwords]
  exact LoopExpansion.circleClass_ofWords_map_legs R E _ (fun l l' hl =>
    ⟨fun h => congrArg Sum.inr ((codePartner_spec hu l l').2 ⟨hl.symm, h.symm⟩),
      fun h => ((codePartner_spec hu l l').1 (Sum.inr_injective h)).2.symm⟩) hv

/-- The class on circles of a chord diagram with circles read backwards has the legs there in the
opposite order, with a sign for each. -/
theorem circleClass_reverse (r : Fin n → Bool) (u : ChordWord (Skeleton.circles n) (Fin d)) :
    LoopExpansion.circleClass R n (ChordDiagram.Space.ofFramed n d R
        (FramedChordSpace.reverse (reversedCircles r)
          (FramedChordSpace.ofDiagram R (Canon.FiniteType.ChordDiagram.mk u)))) =
      ((-1 : R) ^ LoopExpansion.reversedLegs r (codeTangle _ (ChordDiagram.isCode_otherWords u))) •
        TangleSpace.of R _ (LoopExpansion.reverseDiagram r
          (codeTangle _ (ChordDiagram.isCode_otherWords u))) := by
  set hu := ChordDiagram.isCode_otherWords u
  set E := LoopExpansion.reverseDiagram r (codeTangle _ hu)
  have hwords : (fun s => (E.legs s).map (placeLetter (ChordDiagram.otherWords u))) =
      ChordDiagram.otherWords (u.reverseAt (reversedCircles r)) := funext fun s => by
    show (if r s then (codePlaces _ s).reverse else codePlaces _ s).map _ =
      (if r s then (u.word (Sum.inl s)).reverse else u.word (Sum.inl s)).map Fin.val
    by_cases hs : r s = true
    · rw [if_pos hs, if_pos hs, List.map_reverse, map_placeLetter_codePlaces, List.map_reverse]
      rfl
    · rw [if_neg hs, if_neg hs, map_placeLetter_codePlaces]
      rfl
  have hsign : ChordWord.endsSign R (reversedCircles r) u.word =
      (-1 : R) ^ LoopExpansion.reversedLegs r (codeTangle _ hu) := by
    rw [ChordWord.endsSign, LoopExpansion.reversedLegs, ← Finset.prod_pow_eq_pow_sum,
      Fintype.prod_sum_type]
    rw [Finset.prod_eq_one (s := (Finset.univ : Finset (Fin (Skeleton.circles n).numIntervals)))
      fun j _ => j.elim0, mul_one]
    refine Finset.prod_congr rfl fun s _ => ?_
    have hlen : ((codeTangle _ hu).legs s).length = (u.word (Sum.inl s)).length := by
      show (codePlaces _ s).length = _
      simp [codePlaces, ChordDiagram.otherWords]
    show (if r s then _ else _) = _
    split_ifs <;> simp [hlen]
  have : IsEmpty E.V := inferInstanceAs (IsEmpty (Fin 0))
  have hv : ChordDiagram.IsCode fun s => (E.legs s).map (placeLetter (ChordDiagram.otherWords u)) :=
    hwords.symm ▸ ChordDiagram.isCode_otherWords _
  rw [FramedChordSpace.reverse_ofDiagram, map_smul, map_smul, hsign,
    ← Canon.FiniteType.ChordWord.classOf_word_fin,
    ChordDiagram.Space.ofFramed_classOf n d R (Fintype.card_fin d)
      (fun a => (u.reverseAt (reversedCircles r)).count_eq_two a) Fin.val_injective]
  refine congrArg (_ • ·) ?_
  change LoopExpansion.circleClass R n (ChordDiagram.Space.ofWords R
    (ChordDiagram.otherWords (u.reverseAt (reversedCircles r)))) = _
  rw [← hwords]
  exact LoopExpansion.circleClass_ofWords_map_legs R E _ (fun l l' hl =>
    ⟨fun h => congrArg Sum.inr ((codePartner_spec hu l l').2 ⟨hl.symm, h.symm⟩),
      fun h => ((codePartner_spec hu l l').1 (Sum.inr_injective h)).2.symm⟩) hv

/-- The class on circles of a chord diagram. -/
theorem circleClass_ofFramed_mk (u : ChordWord (Skeleton.circles n) (Fin d)) :
    LoopExpansion.circleClass R n (ChordDiagram.Space.ofFramed n d R
        (FramedChordSpace.ofDiagram R (Canon.FiniteType.ChordDiagram.mk u))) =
      TangleSpace.of R _ (codeTangle _ (ChordDiagram.isCode_otherWords u)) := by
  rw [← Canon.FiniteType.ChordWord.classOf_word_fin,
    ChordDiagram.Space.ofFramed_classOf n d R (Fintype.card_fin d)
      (fun a => u.count_eq_two a) Fin.val_injective,
    show (fun c => (u.word (Sum.inl c)).map Fin.val) = ChordDiagram.otherWords u from rfl,
    ChordDiagram.Space.ofWords_of_isCode R (ChordDiagram.isCode_otherWords u),
    LoopExpansion.circleClass_of_mk]

variable {k : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  {F : TangleSpace ℂ (fun _ : Fin (k + 2) => SiteKind.circle) →ₗ[ℂ] M}

/-- A map symmetric in the sites beside the site `1` gives a function of series symmetric in the
circles beside the circle `1`. -/
theorem isSymmetricBeside_seriesValue
    (hperm : ∀ π : Equiv.Perm (Fin (k + 2)), π 1 = 1 → ∀ D : TangleDiagram (Fin (k + 2)),
      F (TangleSpace.of ℂ _ (D.embedSites (isPartialInv_perm π))) = F (TangleSpace.of ℂ _ D)) :
    IsSymmetricBeside (seriesValue F) := by
  intro π hπ J
  funext d
  simp only [seriesValue]
  induction J d using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨u, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
    rw [circleClass_mapCircles, hperm π hπ, circleClass_ofFramed_mk]
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul c x hx => simp only [map_smul, hx]

/-- A map that a reversal changes only through the site `1` gives a function of series with the
same property. -/
theorem isReversalCompatible_seriesValue {ρ : M →ₗ[ℂ] M}
    (hrev : ∀ (r : Fin (k + 2) → Bool) (D : TangleDiagram (Fin (k + 2))),
      F (((-1 : ℂ) ^ LoopExpansion.reversedLegs r D) •
          TangleSpace.of ℂ _ (LoopExpansion.reverseDiagram r D)) =
        if r 1 then ρ (F (TangleSpace.of ℂ _ D)) else F (TangleSpace.of ℂ _ D)) :
    IsReversalCompatible (seriesValue F) fun v d => ρ (v d) := by
  intro r J
  have key : ∀ (d : ℕ) (x : FramedChordSpace ℂ (Skeleton.circles (k + 2)) d),
      F (LoopExpansion.circleClass ℂ _ (ChordDiagram.Space.ofFramed (k + 2) d ℂ
        (FramedChordSpace.reverse (reversedCircles r) x))) =
      (if r 1 then ρ else LinearMap.id)
        (F (LoopExpansion.circleClass ℂ _ (ChordDiagram.Space.ofFramed (k + 2) d ℂ x))) := by
    intro d x
    induction x using FramedChordSpace.induction_on with
    | diagram D =>
      obtain ⟨u, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
      rw [circleClass_reverse, hrev, circleClass_ofFramed_mk]
      split_ifs <;> rfl
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul c x hx => simp only [map_smul, hx]
  funext d
  refine (key d (J d)).trans ?_
  split_ifs <;> rfl

end SkeinStructure.NullType

end
