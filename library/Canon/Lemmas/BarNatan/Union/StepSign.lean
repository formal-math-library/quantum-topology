/-
The signs of the states of a composite with a still record in one more hole.
-/
import Canon.Lemmas.BarNatan.ActEntryEquiv
import Canon.Lemmas.BarNatan.OperationLaws
import Canon.Lemmas.BarNatan.Union.AddHole
import Canon.Lemmas.BarNatan.Union.Smoothing

/-!
# Signs beside a still record

When the numbering of a union keeps the order within each part, the sign of a state counts the
pairs of ones in which a crossing of the second part is numbered before one of the first.  In a
composite with a still record in the second hole these are the pairs of a crossing of the still
record and a crossing outside the hole `0`.

## Main results

* `BarNatan.OrientedPlanarArcCode.stateSign_addHoleUnion`: the sign of a state.
* `BarNatan.OrientedPlanarArcCode.stateSign_addHoleUnion_mul`: it does not see the hole `0`.
* `BarNatan.OrientedPlanarArcCode.neg_one_pow_numNegative_composite`: the parity of the negative
  crossings before and after a change in the hole `0`.
-/

noncomputable section

namespace BarNatan

namespace OrientedTangleDiagram.Union

variable {X Y Z : OrientedTangleDiagram []} (u : Union X Y Z)

/-- When the numbering keeps the order within each part, the sign of a state counts the pairs of
ones out of order. -/
theorem stateSign_eq_pow (hl : StrictMono fun c => u.crossing (Sum.inl c))
    (hr : StrictMono fun c => u.crossing (Sum.inr c)) (s : X.State) (t : Y.State) :
    u.stateSign s t = (-1) ^ Set.ncard {p : Fin X.numCrossings × Fin Y.numCrossings |
      s p.1 = true ∧ t p.2 = true ∧ u.crossing (Sum.inr p.2) < u.crossing (Sum.inl p.1)} := by
  unfold stateSign cubeInvSign cubeInv
  congr 1
  have h : {p : Fin Z.numCrossings × Fin Z.numCrossings | u.state s t p.1 = true ∧
        u.state s t p.2 = true ∧ u.crossingOrder.lt p.1 p.2 ∧ Fin.instLinearOrder.lt p.2 p.1} =
      (fun p : Fin X.numCrossings × Fin Y.numCrossings =>
          (u.crossing (Sum.inl p.1), u.crossing (Sum.inr p.2))) ''
        {p | s p.1 = true ∧ t p.2 = true ∧
          u.crossing (Sum.inr p.2) < u.crossing (Sum.inl p.1)} := by
    ext ⟨p, q⟩
    constructor
    · obtain ⟨a | b, rfl⟩ := u.crossing.surjective p <;>
        obtain ⟨a' | b', rfl⟩ := u.crossing.surjective q <;>
        rintro ⟨hp, hq, h1, h2⟩
      · exact absurd h2 (lt_asymm (hl ((u.crossingOrder_lt_inl (Sum.inl a) a').1 h1)))
      · exact ⟨(a, b'), ⟨by simpa using hp, by simpa using hq, h2⟩, rfl⟩
      · exact ((u.crossingOrder_lt_inl (Sum.inr b) a').1 h1).elim
      · exact absurd h2 (lt_asymm (hr ((u.crossingOrder_lt_inr (Sum.inr b) b').1 h1)))
    · rintro ⟨⟨a, b⟩, ⟨ha, hb, hlt⟩, e⟩
      cases e
      exact ⟨by simpa using ha, by simpa using hb,
        (u.crossingOrder_lt_inr (Sum.inl a) b).2 trivial, hlt⟩
  rw [h, Set.ncard_image_of_injective _ fun p q e => Prod.ext
    (Sum.inl_injective (u.crossing.injective (Prod.mk.inj e).1))
    (Sum.inr_injective (u.crossing.injective (Prod.mk.inj e).2))]

end OrientedTangleDiagram.Union

namespace OrientedPlanarArcCode

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {Y : OrientedTangleDiagram []} {m m₂ m' m₂' : ℕ}
  {J : D.PieceRegion (withActive L T) → Fin m}
  {J₂ : D.addHole.PieceRegion (withActive L (withStill Y T)) → Fin m₂}
  {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {J₂' : D.addHole.PieceRegion (withActive L' (withStill Y T)) → Fin m₂'}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {ν₂ : Fin (Fintype.card (D.addHole.SeamLoop (withActive L (withStill Y T)))) ≃
    D.addHole.SeamLoop (withActive L (withStill Y T))}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {ν₂' : Fin (Fintype.card (D.addHole.SeamLoop (withActive L' (withStill Y T)))) ≃
    D.addHole.SeamLoop (withActive L' (withStill Y T))}
  (hJ : D.IsRegionGluing (withActive L T) J)
  (hJ₂ : D.addHole.IsRegionGluing (withActive L (withStill Y T)) J₂)
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (hJ₂' : D.addHole.IsRegionGluing (withActive L' (withStill Y T)) J₂')

theorem strictMono_stillNumber_inl :
    StrictMono fun c => stillNumber ν ν₂ hJ hJ₂ (.inl c) := by
  intro x y h
  obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective x
  obtain ⟨⟨i', c'⟩, rfl⟩ := finSigmaFinEquiv.surjective y
  beta_reduce
  rw [stillNumber_inl, stillNumber_inl]
  rcases lt_trichotomy i i' with hi | hi | hi
  · refine finSigmaFinEquiv_lt_of_fst_lt _ _ _ _ ?_
    cases i using Fin.cases with
    | zero =>
      cases i' using Fin.cases with
      | zero => exact absurd hi (lt_irrefl _)
      | succ j' =>
        show (0 : Fin (d + 2)) < j'.succ.succ
        exact Fin.succ_pos _
    | succ j =>
      cases i' using Fin.cases with
      | zero => exact absurd hi (Fin.not_lt_zero _)
      | succ j' =>
        show j.succ.succ < j'.succ.succ
        exact Fin.succ_lt_succ_iff.2 hi
  · subst hi
    rcases lt_trichotomy c c' with hc | hc | hc
    · cases i using Fin.cases with
      | zero => exact finSigmaFinEquiv_lt_of_snd_lt _ _ _ hc
      | succ j => exact finSigmaFinEquiv_lt_of_snd_lt _ _ _ hc
    · exact absurd h (hc ▸ lt_irrefl _)
    · exact absurd h (lt_asymm (finSigmaFinEquiv_lt_of_snd_lt _ _ _ hc))
  · exact absurd h (lt_asymm (finSigmaFinEquiv_lt_of_fst_lt _ _ _ _ hi))

theorem strictMono_stillNumber_inr :
    StrictMono fun c => stillNumber ν ν₂ hJ hJ₂ (.inr c) := by
  intro c c' h
  beta_reduce
  rw [stillNumber_inr, stillNumber_inr]
  exact finSigmaFinEquiv_lt_of_snd_lt _ _ _ h

theorem stillNumber_inr_lt_inl_iff (y : Σ i, Fin (withActive L T i).numCrossings)
    (c : Fin Y.numCrossings) :
    stillNumber ν ν₂ hJ hJ₂ (.inr c) < stillNumber ν ν₂ hJ hJ₂ (.inl (finSigmaFinEquiv y)) ↔
      y.1 ≠ 0 := by
  rw [stillNumber_inl, stillNumber_inr]
  obtain ⟨i, e⟩ := y
  cases i using Fin.cases with
  | zero =>
    exact iff_of_false (lt_asymm (finSigmaFinEquiv_lt_of_fst_lt _ _ _ _ (Fin.succ_pos _)))
      fun h => h rfl
  | succ j =>
    exact iff_of_true (finSigmaFinEquiv_lt_of_fst_lt _ _ _ _
      (Fin.succ_lt_succ_iff.2 (Fin.succ_pos _))) (Fin.succ_ne_zero j)

/-- **The sign of a state beside a still record.** -/
theorem stateSign_addHoleUnion (a : (D.composite (withActive L T) J ν hJ).State) (t : Y.State) :
    (addHoleUnion ν ν₂ hJ hJ₂).stateSign a t =
      (-1) ^ (cubeHeight t * ∑ j : Fin d, cubeHeight (pieceState (withActive L T) a j.succ)) := by
  rw [OrientedTangleDiagram.Union.stateSign_eq_pow _ (strictMono_stillNumber_inl hJ hJ₂)
    (strictMono_stillNumber_inr hJ hJ₂)]
  congr 1
  have h : {p : Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin Y.numCrossings |
      a p.1 = true ∧ t p.2 = true ∧
        stillNumber ν ν₂ hJ hJ₂ (.inr p.2) < stillNumber ν ν₂ hJ hJ₂ (.inl p.1)} =
      {c | a c = true ∧ (finSigmaFinEquiv.symm c).1 ≠ 0} ×ˢ {c | t c = true} := by
    ext ⟨x, c⟩
    obtain ⟨y, rfl⟩ := finSigmaFinEquiv.surjective x
    simp only [Set.mem_prod, Set.mem_ofPred_eq]
    rw [stillNumber_inr_lt_inl_iff]
    have e : (finSigmaFinEquiv.symm (finSigmaFinEquiv y)).1 = y.1 :=
      congrArg Sigma.fst (finSigmaFinEquiv.symm_apply_apply y)
    exact ⟨fun ⟨h, h', h''⟩ => ⟨⟨h, fun h₀ => h'' (e.symm.trans h₀)⟩, h'⟩,
      fun ⟨⟨h, h''⟩, h'⟩ => ⟨h, h', fun h₀ => h'' (e.trans h₀)⟩⟩
  refine (congrArg Set.ncard h).trans ?_
  rw [Set.ncard_prod, mul_comm]
  congr 1
  · rw [cubeHeight, card_filter_univ_eq_ncard]
  · rw [← card_filter_univ_eq_ncard, Finset.card_filter]
    change ∑ c : Fin (∑ i, (withActive L T i).numCrossings), _ = _
    rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma, Fin.sum_univ_succ]
    refine (add_eq_right.2 (Finset.sum_eq_zero fun c _ => if_neg ?_)).trans
      (Finset.sum_congr rfl fun j _ => ?_)
    · exact fun h => h.2 (congrArg Sigma.fst (finSigmaFinEquiv.symm_apply_apply _))
    · rw [cubeHeight, Finset.card_filter]
      refine Finset.sum_congr rfl fun c _ => if_congr (and_iff_left ?_) rfl rfl
      rw [Equiv.symm_apply_apply]
      exact Fin.succ_ne_zero j

/-- States that agree outside the hole `0` get one sign beside a still record. -/
theorem stateSign_addHoleUnion_mul (a : (D.composite (withActive L T) J ν hJ).State)
    (a' : (D.composite (withActive L' T) J' ν' hJ').State) (t : Y.State)
    (h : ∀ j : Fin d, (pieceState (withActive L T) a j.succ : (T j).State) =
      pieceState (withActive L' T) a' j.succ) :
    (addHoleUnion ν ν₂ hJ hJ₂).stateSign a t * (addHoleUnion ν' ν₂' hJ' hJ₂').stateSign a' t =
      1 := by
  rw [stateSign_addHoleUnion, stateSign_addHoleUnion, ← pow_add]
  refine Even.neg_one_pow ⟨cubeHeight t * ∑ j : Fin d,
    cubeHeight (pieceState (withActive L T) a j.succ), congrArg _ (congrArg _ ?_)⟩
  exact Finset.sum_congr rfl fun j _ =>
    (congrArg (cubeHeight (ι := Fin (T j).numCrossings)) (h j)).symm

/-- The negative crossings before and after have the parity of those of the two diagrams in the
hole `0`. -/
theorem neg_one_pow_numNegative_composite (k : ℕ) :
    (-1 : ℤ) ^ (((D.composite (withActive L T) J ν hJ).numNegative +
        (D.composite (withActive L' T) J' ν' hJ').numNegative) * k) =
      (-1) ^ ((L.numNegative + L'.numNegative) * k) := by
  rw [numNegative_composite_withActive, numNegative_composite_withActive, pow_mul, pow_mul,
    add_add_add_comm, pow_add, Even.neg_one_pow ⟨∑ l, (T l).numNegative, rfl⟩, mul_one]

end OrientedPlanarArcCode

end BarNatan

end
