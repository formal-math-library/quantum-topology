/-
Projectors on stacks of cabled curls.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlDepth
import Canon.Lemmas.BarNatan.JonesWenzl.Uniqueness

/-!
# Projectors absorb cabled curls

A cabled curl is the identity up to finitely many turnbacks, so a categorified projector on top of
it is homotopy equivalent to the projector.  The part of the projector other than the identity
becomes deep on a stack of many curls, so in a fixed range of degrees the projector looks like
the stack.

## Main results

* `BarNatan.IsCategorifiedProjector.nonempty_stack_curlPow`: the absorption.
* `BarNatan.IsCategorifiedProjector.exists_curlPow_splitting`: the comparison with the stack.
-/

open CategoryTheory Limits HomologicalComplex

noncomputable section

namespace BarNatan

open TwistedSum

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R] {n : ℕ}
  {C : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ}
  (hunit : ∀ n, ∃ (Q : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ)
    (t : Twist (idSummand R n) Q), {i | Nonempty (Q.X i).ι}.Finite ∧
      (∀ i x, HasTurnback ((Q.X i).X x).smoothing.toDiagram) ∧
      Nonempty (HomotopyEquiv (curlComplex R n) (twistedSum t)))
  (hslide : ∀ (n i : ℕ) (hi : i + 1 < n) (r t : ℤ),
    Nonempty (HomotopyEquiv
      (stackComplex (Or.inl rfl) (capSummand R n i hi r t) (curlComplex R n)
        (boundedAbove_oneSummand r _) (boundedAbove_curlComplex R n))
      (stackComplex (Or.inl rfl) (curlComplex R (n - 2))
        (capSummand R n i hi (r - (2 * n - 2)) (t - 2 * n))
        (boundedAbove_curlComplex R (n - 2)) (boundedAbove_oneSummand _ _))))

/-- The identity in degree `0` is a unit below. -/
theorem nonempty_stack_idSummand_right {a b : ℕ}
    (K : CochainComplex (Mat_ (ShiftedDotted R (a + b))) ℤ) (hK : boundedAbove K) :
    Nonempty (stackComplex (Or.inl rfl) K (idSummand R a) hK (boundedAbove_oneSummand 0 _) ≅
      K) := by
  obtain ⟨e⟩ := nonempty_stackComplex_id_right (Or.inl rfl) K hK
    (boundedAbove_diagramComplex R _ _)
  exact ⟨stackComplexMapIso (Or.inl rfl) hK (boundedAbove_oneSummand 0 _) hK
    (boundedAbove_diagramComplex R _ _) (Iso.refl _) (diagramIsoOneSummand _).symm ≪≫ e⟩

/-- A split extension with contractible quotient is homotopy equivalent to the subcomplex. -/
theorem TwistedSum.Splitting.nonempty_homotopyEquiv_sub {k : ℕ}
    {A B K : CochainComplex (Mat_ (ShiftedDotted R k)) ℤ} (s : Splitting A B K)
    (h : B.IsContractibleOn Set.univ) : Nonempty (HomotopyEquiv A K) := by
  obtain ⟨H⟩ := h.nonempty_homotopy
  obtain ⟨e, -⟩ := nonempty_homotopyEquiv_of_quotient s.incl s.proj s.ret s.sec s.incl_ret
    s.sec_proj s.incl_proj s.total H
  exact ⟨e⟩

/-- A projector is killed by turnbacks stacked below it, summand by summand. -/
theorem IsCategorifiedProjector.isContractibleOn_stack_turnbacks
    (hC : IsCategorifiedProjector (Or.inl rfl) C)
    {Q : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ} (hQ : BarNatan.boundedAbove Q)
    (ht : ∀ i x, HasTurnback ((Q.X i).X x).smoothing.toDiagram) :
    (stackComplex (Or.inl rfl) C Q hC.boundedAbove hQ).IsContractibleOn Set.univ :=
  isContractibleOn_boundedAboveOperation isSlotAdditive_stackOp (Or.inl rfl) 0
    (fun _ _ _ _ => Set.mem_univ _) fun x => by
      obtain ⟨e⟩ := nonempty_slotZero_complexIso (a := n) (b := n) (d := n) C
        (chosenObj (stackFamily C Q) x) _ rfl
      exact ((isContractibleOn_stackBot_of_topArc (Or.inl rfl) hC.boundedAbove hC.cup_contractible
        _ (ht _ (x 1).2).both.2).of_homotopyEquiv (HomotopyEquiv.ofIso e.symm)).mono
          (Set.subset_univ _)

include hunit in
/-- **A projector absorbs a stack of cabled curls below it.** -/
theorem IsCategorifiedProjector.nonempty_stack_curlPow
    (hC : IsCategorifiedProjector (Or.inl rfl) C) : ∀ m : ℕ,
    Nonempty (HomotopyEquiv (stackComplex (Or.inl rfl) C (curlPow R n m) hC.boundedAbove
      (boundedAbove_curlPow R n m)) C)
  | 0 => by
    obtain ⟨e⟩ := nonempty_stackComplex_id_right (Or.inl rfl) C hC.boundedAbove
      (boundedAbove_diagramComplex R _ _)
    exact ⟨HomotopyEquiv.ofIso e⟩
  | m + 1 => by
    obtain ⟨E⟩ := IsCategorifiedProjector.nonempty_stack_curlPow hC m
    obtain ⟨Q, t, hf, ht, ⟨U⟩⟩ := hunit n
    have hQ := boundedAbove_of_finite_support hf
    have hA : BarNatan.boundedAbove (idSummand R n) := boundedAbove_oneSummand 0 _
    have hT : BarNatan.boundedAbove (twistedSum t) := boundedAbove_of_finite_support
      (((finite_support_oneSummand (c := ComplexShape.up ℤ) 0 _).union hf).subset fun i hi => by
        obtain ⟨x | x⟩ := hi
        exacts [Or.inl ⟨x⟩, Or.inr ⟨x⟩])
    obtain ⟨α⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl) hC.boundedAbove
      (boundedAbove_curlPow R n m) (boundedAbove_curlComplex R n)
    obtain ⟨E'⟩ := nonempty_homotopyEquiv_stackComplex (Or.inl rfl)
      (boundedAbove_stackComplex _ _ _) (boundedAbove_curlComplex R n) hC.boundedAbove hT ⟨E⟩ ⟨U⟩
    obtain ⟨u⟩ := nonempty_stack_idSummand_right C hC.boundedAbove
    obtain ⟨F⟩ := (stackSplittingBot (Or.inl rfl) (twistedSumSplitting t) hA hQ hT
      hC.boundedAbove).nonempty_homotopyEquiv_sub (hC.isContractibleOn_stack_turnbacks hQ ht)
    exact ⟨(HomotopyEquiv.ofIso α.symm).trans (E'.trans (F.symm.trans (HomotopyEquiv.ofIso u)))⟩

include hunit hslide in
/-- **A projector is a stack of cabled curls and a deep part**: up to homotopy it is an extension
of a quotient, contractible in degrees above a bound that goes down linearly in the height, by the
stack.  For fewer than two strands the quotient is contractible in all degrees. -/
theorem exists_curlPow_splitting (n : ℕ) :
    ∃ A : ℤ, ∀ C : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ,
      IsCategorifiedProjector (Or.inl rfl) C → ∀ m : ℕ,
        ∃ S Q K : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ,
          Nonempty (Splitting S Q K) ∧ boundedAbove S ∧ boundedAbove Q ∧ boundedAbove K ∧
          Nonempty (HomotopyEquiv (curlPow R n m) S) ∧ Nonempty (HomotopyEquiv C K) ∧
          ∀ T : ℤ, (2 ≤ n → -A - m * (2 * n - 2) ≤ T) → Q.IsContractibleOn (Set.Ioi T) := by
  obtain ⟨A, B, hd⟩ := exists_hasModel_turnback_curlPow hunit hslide n
  refine ⟨A, fun C hC m => ?_⟩
  obtain ⟨z, hs, hz, hy⟩ := hC.exists_identity_zero
  obtain ⟨iz⟩ := nonempty_iso_id hz hs
  obtain ⟨S₀, Q₀, s, e, φ, hφ, hφz, hX, -⟩ := exists_topSplitting C 0 z fun j b => by
    by_cases hj : (ComplexShape.up ℤ).Rel 0 j
    · have hj' : (0 : ℤ) < j := by simp only [ComplexShape.up_Rel] at hj; omega
      exact congrFun (congrFun ((hC.isZero_of_pos j hj').eq_of_tgt (C.d 0 j) 0) z) b
    · rw [C.shape 0 j hj]; rfl
  have hpos : ∀ i, 0 < i → IsZero (Q₀.X i) := fun i hi => (IsZero.iff_id_eq_zero _).2 (by
    rw [← s.sec_proj i, (hC.isZero_of_pos i hi).eq_of_tgt (s.sec i) 0, zero_comp])
  have hS₀ : boundedAbove S₀ := by
    obtain ⟨a, ha⟩ := boundedAbove_oneSummand (c := ComplexShape.up ℤ) 0 ((C.X 0).X z)
    exact ⟨a, fun i hi => (ha i hi).of_iso ((HomologicalComplex.eval _ _ i).mapIso e)⟩
  have hY := boundedAbove_curlPow R n m
  obtain ⟨E⟩ := hC.nonempty_stack_curlPow hunit m
  obtain ⟨u⟩ := nonempty_stack_idSummand_left (curlPow R n m) hY
  refine ⟨stackComplex (Or.inl rfl) S₀ (curlPow R n m) hS₀ hY,
    stackComplex (Or.inl rfl) Q₀ (curlPow R n m) ⟨0, hpos⟩ hY,
    stackComplex (Or.inl rfl) C (curlPow R n m) hC.boundedAbove hY,
    ⟨stackSplittingTop (Or.inl rfl) s hS₀ ⟨0, hpos⟩ hC.boundedAbove hY⟩,
    boundedAbove_stackComplex _ _ _, boundedAbove_stackComplex _ _ _,
    boundedAbove_stackComplex _ _ _,
    ⟨HomotopyEquiv.ofIso (u.symm ≪≫ stackComplexMapIso (Or.inl rfl) (boundedAbove_oneSummand 0 _)
      hY hS₀ hY (oneSummandMapIso 0 iz.symm ≪≫ e.symm) (Iso.refl _))⟩, ⟨E.symm⟩, fun T hT => ?_⟩
  refine isContractibleOn_boundedAboveOperation isSlotAdditive_stackOp (Or.inl rfl) 1
    (fun p q hpq hp => by
      simp only [ComplexShape.up_Rel] at hpq
      simp only [Set.mem_Ioi] at hp ⊢
      omega) fun x => ?_
  obtain ⟨e₁⟩ := nonempty_slotOne_complexIso (a := n) (b := n) (d := n) (curlPow R n m)
    (chosenObj (stackFamily Q₀ (curlPow R n m)) x) _ rfl
  obtain ⟨e₂⟩ := nonempty_stackComplex_oneSummand_top (Or.inl rfl)
    (chosenObj (stackFamily Q₀ (curlPow R n m)) x 0) (curlPow R n m)
    (boundedAbove_oneSummand 0 _) hY
  have hx : (((x 0).1 : ℤ)) ≤ 0 := not_lt.1 fun h0 => (x 0).1.2 (hpos _ h0)
  have hturn : HasTurnback ((Q₀.X (x 0).1).X (x 0).2).smoothing.toDiagram := by
    refine (congrArg (fun X : ShiftedDotted R (n + n) =>
      HasTurnback (Smoothing.toDiagram (m := n) (n := n) X.smoothing)) (hX _ _)).mpr
        (hy ⟨_, _⟩ fun h => ?_)
    obtain ⟨h1, h2⟩ := Sigma.mk.inj h
    have key : ∀ (p : ℤ) (w : (Q₀.X p).ι), p = 0 → ¬ HEq (φ p w) z := by
      rintro p w rfl h
      exact hφz w (eq_of_heq h)
    exact key _ _ h1 h2
  have hn2 : 2 ≤ n := by
    obtain ⟨a, b, hab⟩ := hturn.both.1
    have : a ≠ b := fun h => (Smoothing.toDiagram (m := n) (n := n)
      ((Q₀.X (x 0).1).X (x 0).2).smoothing).2.2.1 _ (h ▸ hab)
    have := Fin.val_ne_of_ne this
    omega
  have hT' := hT hn2
  obtain ⟨M, ⟨eM⟩, -, hM⟩ := hd m 0 (chosenObj (stackFamily Q₀ (curlPow R n m)) x 0) hturn
  have hrest : restDegree (stackFamily Q₀ (curlPow R n m)) 1
      (slotRest (stackFamily Q₀ (curlPow R n m)) 1 x) = ((x 0).1 : ℤ) :=
    Finset.sum_eq_single_of_mem (⟨0, by decide⟩ : {l : Fin 2 // l ≠ 1}) (Finset.mem_univ _)
      fun l _ hne => absurd (Subtype.ext ((Fin.exists_fin_two.1 ⟨l.1, rfl⟩).resolve_right
        fun h => l.2 h)) hne
  refine ((IsContractibleOn.of_isZero fun p hp => ?_).of_homotopyEquiv
    eM.symm).of_homotopyEquiv (HomotopyEquiv.ofIso (e₂ ≪≫ e₁.symm))
  have : IsEmpty (M.X p).ι := ⟨fun w => by
    have h1 := (hM p w).1
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, hrest] at hp
    omega⟩
  exact isZero_mat_of_isEmpty _

end BarNatan

end
