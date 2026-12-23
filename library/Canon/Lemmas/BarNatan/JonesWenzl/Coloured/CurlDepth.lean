/-
Turnbacks on stacks of cabled curls lie deep, in both degrees.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlPow
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.SummandSplitting
import Canon.Lemmas.BarNatan.JonesWenzl.Depth

/-!
# Depth of stacks of cabled curls

A cap slides through a cabled curl on `n` strands losing `2 n - 2` in the homological and `2 n`
in the quantum degree, and a cabled curl is the identity up to finitely many turnbacks.  So a
turnback on `m` cabled curls is within bounds that grow linearly in `m`, and the stacks
themselves are within bounds that do not depend on `m`.

## Main results

* `BarNatan.exists_hasModel_curlPow`: bounds independent of the height of the stack.
* `BarNatan.exists_hasModel_turnback_curlPow`: bounds for turnbacks on a stack.
* `BarNatan.exists_curlPow_step`: one curl more adds a deep part.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

open TwistedSum

section Stack

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {a b c : ℕ} (hc : StepsByOne sh)

/-- The stack of complexes with models has a model with the bounds added, less the seam. -/
theorem HasModel.stack {σ A A' B B' : ℤ}
    {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX : boundedAbove X)
    (hY : boundedAbove Y) (h : HasModel (Within σ A B) X) (h' : HasModel (Within σ A' B') Y) :
    HasModel (Within σ (A + A') (B + B' - b)) (stackComplex hc X Y hX hY) := by
  obtain ⟨X', eX, hfX, hbX⟩ := h
  obtain ⟨Y', eY, hfY, hbY⟩ := h'
  have hX' := boundedAbove_of_finite_support hfX
  have hY' := boundedAbove_of_finite_support hfY
  obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex hc hX hY hX' hY' eX eY
  exact (HasModel.self (finite_support_stackComplex hc hX' hY' hfX hfY)
    (within_stackComplex hc hX' hY' hbX hbY)).of_homotopyEquiv E.symm

end Stack

variable (R : Type) [CommRing R]

/-- The cap at `i` in degree `r` with shift `t`, as a complex of one summand. -/
abbrev capSummand (n i : ℕ) (hi : i + 1 < n) (r t : ℤ) :
    CochainComplex (Mat_ (ShiftedDotted R (n + (n - 2)))) ℤ :=
  oneSummand (ComplexShape.up ℤ) r
    (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram n i hi)) t)

/-- The unshifted identity in degree `0`. -/
abbrev idSummand (n : ℕ) : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ :=
  oneSummand (ComplexShape.up ℤ) 0
    (ShiftedDotted.of R (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) 0)

variable {R}

/-- The identity in degree `0` is a unit on top. -/
theorem nonempty_stack_idSummand_left {a b : ℕ}
    (K : CochainComplex (Mat_ (ShiftedDotted R (a + b))) ℤ) (hK : boundedAbove K) :
    Nonempty (stackComplex (Or.inl rfl) (idSummand R b) K (boundedAbove_oneSummand 0 _) hK ≅
      K) := by
  obtain ⟨e⟩ := nonempty_stackComplex_id_left (Or.inl rfl) K
    (boundedAbove_diagramComplex R _ _) hK
  exact ⟨stackComplexMapIso (Or.inl rfl) (boundedAbove_oneSummand 0 _) hK
    (boundedAbove_diagramComplex R _ _) hK (diagramIsoOneSummand _).symm (Iso.refl _) ≪≫ e⟩

/-- One curl more on top is one curl more at the bottom. -/
theorem nonempty_curlPow_succ_top (n : ℕ) : ∀ m : ℕ,
    Nonempty (curlPow R n (m + 1) ≅ stackComplex (Or.inl rfl) (curlComplex R n) (curlPow R n m)
      (boundedAbove_curlComplex R n) (boundedAbove_curlPow R n m))
  | 0 => by
    obtain ⟨e⟩ := nonempty_stackComplex_id_left (Or.inl rfl) (curlComplex R n)
      (boundedAbove_diagramComplex R _ _) (boundedAbove_curlComplex R n)
    obtain ⟨e'⟩ := nonempty_stackComplex_id_right (Or.inl rfl) (curlComplex R n)
      (boundedAbove_curlComplex R n) (boundedAbove_diagramComplex R _ _)
    exact ⟨e ≪≫ e'.symm⟩
  | m + 1 => by
    obtain ⟨e⟩ := nonempty_curlPow_succ_top n m
    obtain ⟨α⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl) (boundedAbove_curlComplex R n)
      (boundedAbove_curlPow R n m) (boundedAbove_curlComplex R n)
    exact ⟨stackComplexMapIso (Or.inl rfl) (boundedAbove_curlPow R n (m + 1))
      (boundedAbove_curlComplex R n) (boundedAbove_stackComplex _ _ _)
      (boundedAbove_curlComplex R n) e (Iso.refl _) ≪≫ α⟩

variable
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

include hslide in
/-- A cap slides through a stack of cabled curls. -/
theorem nonempty_cap_curlPow (n i : ℕ) (hi : i + 1 < n) : ∀ (m : ℕ) (r t : ℤ),
    Nonempty (HomotopyEquiv
      (stackComplex (Or.inl rfl) (capSummand R n i hi r t) (curlPow R n m)
        (boundedAbove_oneSummand r _) (boundedAbove_curlPow R n m))
      (stackComplex (Or.inl rfl) (curlPow R (n - 2) m)
        (capSummand R n i hi (r - m * (2 * n - 2)) (t - m * (2 * n)))
        (boundedAbove_curlPow R (n - 2) m) (boundedAbove_oneSummand _ _)))
  | 0, r, t => by
    obtain ⟨e⟩ := nonempty_stackComplex_id_right (Or.inl rfl) (capSummand R n i hi r t)
      (boundedAbove_oneSummand r _) (boundedAbove_diagramComplex R _ _)
    obtain ⟨e'⟩ := nonempty_stackComplex_id_left (Or.inl rfl) (capSummand R n i hi r t)
      (boundedAbove_diagramComplex R _ _) (boundedAbove_oneSummand r _)
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    exact ⟨HomotopyEquiv.ofIso (e ≪≫ e'.symm)⟩
  | m + 1, r, t => by
    obtain ⟨E⟩ := nonempty_cap_curlPow n i hi m r t
    obtain ⟨α⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl) (boundedAbove_oneSummand r
      (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram n i hi)) t))
      (boundedAbove_curlPow R n m) (boundedAbove_curlComplex R n)
    obtain ⟨E₁⟩ := nonempty_homotopyEquiv_stackComplex (Or.inl rfl)
      (boundedAbove_stackComplex _ _ _) (boundedAbove_curlComplex R n)
      (boundedAbove_stackComplex _ _ _) (boundedAbove_curlComplex R n) ⟨E⟩
      ⟨HomotopyEquiv.refl _⟩
    obtain ⟨β⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl)
      (boundedAbove_curlPow R (n - 2) m)
      (boundedAbove_oneSummand (r - m * (2 * n - 2))
        (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram n i hi)) (t - m * (2 * n))))
      (boundedAbove_curlComplex R n)
    obtain ⟨F⟩ := hslide n i hi (r - m * (2 * n - 2)) (t - m * (2 * n))
    obtain ⟨E₂⟩ := nonempty_homotopyEquiv_stackComplex (Or.inl rfl)
      (boundedAbove_curlPow R (n - 2) m) (boundedAbove_stackComplex _ _ _)
      (boundedAbove_curlPow R (n - 2) m) (boundedAbove_stackComplex _ _ _)
      ⟨HomotopyEquiv.refl _⟩ ⟨F⟩
    obtain ⟨γ⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl)
      (boundedAbove_curlPow R (n - 2) m) (boundedAbove_curlComplex R (n - 2))
      (boundedAbove_oneSummand (r - m * (2 * n - 2) - (2 * n - 2))
        (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram n i hi))
          (t - m * (2 * n) - 2 * n)))
    rw [show r - ((m + 1 : ℕ) : ℤ) * (2 * n - 2) = r - m * (2 * n - 2) - (2 * n - 2) by
        push_cast; ring,
      show t - ((m + 1 : ℕ) : ℤ) * (2 * n) = t - m * (2 * n) - 2 * n by push_cast; ring]
    exact ⟨(HomotopyEquiv.ofIso α.symm).trans (E₁.trans ((HomotopyEquiv.ofIso β).trans
      (E₂.trans (HomotopyEquiv.ofIso γ.symm))))⟩

include hslide in
/-- A turnback on a stack of cabled curls is deep, given bounds for two strands fewer. -/
theorem exists_hasModel_turnback_of_two_less (n : ℕ)
    (h : ∃ A B : ℤ, ∀ m, HasModel (Within (-1) A B) (curlPow R (n - 2) m)) :
    ∃ A B : ℤ, ∀ (m : ℕ) (r : ℤ) (X : ShiftedDotted R (n + n)),
      HasTurnback (Smoothing.toDiagram (m := n) (n := n) X.smoothing) →
        HasModel (Within (-1) (A + m * (2 * n - 2) - r)
            (B + m * (2 * n) - X.shift - X.smoothing.loopCount))
          (stackComplex (Or.inl rfl) (oneSummand (ComplexShape.up ℤ) r X) (curlPow R n m)
            (boundedAbove_oneSummand r X) (boundedAbove_curlPow R n m)) := by
  obtain ⟨A, B, hAB⟩ := h
  refine ⟨A, B - (2 * (n - 2 : ℕ) : ℤ), fun m r X hX => ?_⟩
  obtain ⟨i, hi, Z, hs, hl, ⟨e⟩⟩ := exists_iso_stack_capDiagram X hX.both.1
  obtain ⟨f⟩ := nonempty_stack_oneSummand (Or.inl rfl) r 0 Z
    (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram n i hi)) 0)
  let f' := f ≪≫
    (eqToIso (by rw [add_zero]) : _ ≅ oneSummand (ComplexShape.up ℤ) r _) ≪≫ oneSummandMapIso r e
  obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex (Or.inl rfl) (boundedAbove_stackComplex _
      (boundedAbove_oneSummand r Z) (boundedAbove_oneSummand 0 _)) (boundedAbove_curlPow R n m)
    (boundedAbove_oneSummand r X) (boundedAbove_curlPow R n m) ⟨(HomotopyEquiv.ofIso f')⟩
    ⟨HomotopyEquiv.refl _⟩
  obtain ⟨α⟩ := nonempty_stackComplex_assoc (hc := Or.inl rfl) (boundedAbove_oneSummand r Z)
    (boundedAbove_oneSummand 0 (ShiftedDotted.of R (Smoothing.ofDiagram (capDiagram n i hi)) 0))
    (boundedAbove_curlPow R n m)
  obtain ⟨F⟩ := nonempty_cap_curlPow hslide n i hi m 0 0
  have hcap : HasModel (Within (-1) (m * (2 * n - 2)) (m * (2 * n)))
      (capSummand R n i hi (0 - m * (2 * n - 2)) (0 - m * (2 * n))) :=
    HasModel.self (finite_support_oneSummand _ _) (within_oneSummand ⟨by omega, le_of_eq (by
      rw [ShiftedDotted.shift_of, ShiftedDotted.smoothing_of, Smoothing.loopCount_ofDiagram]
      simp)⟩)
  have hZ : HasModel (Within (-1) (-r) (-X.shift - X.smoothing.loopCount))
      (oneSummand (ComplexShape.up ℤ) r Z) :=
    HasModel.self (finite_support_oneSummand _ _) (within_oneSummand ⟨le_of_eq (neg_neg r).symm,
      le_of_eq (by rw [hs, hl]; ring)⟩)
  have hlow := (HasModel.stack (Or.inl rfl) (boundedAbove_curlPow R (n - 2) m)
    (boundedAbove_oneSummand _ _) (hAB m) hcap).of_homotopyEquiv F.symm
  refine ((((HasModel.stack (Or.inl rfl) (boundedAbove_oneSummand r Z)
    (boundedAbove_stackComplex _ _ _) hZ hlow).of_homotopyEquiv
      (HomotopyEquiv.ofIso α.symm)).of_homotopyEquiv E).mono fun p Y hY => hY.mono ?_ ?_)
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)

/-- A finite complex of turnbacks on a stack of cabled curls is deep. -/
theorem exists_hasModel_finite_curlPow {n : ℕ}
    (h : ∃ A B : ℤ, ∀ (m : ℕ) (r : ℤ) (X : ShiftedDotted R (n + n)),
      HasTurnback (Smoothing.toDiagram (m := n) (n := n) X.smoothing) →
        HasModel (Within (-1) (A + m * (2 * n - 2) - r)
            (B + m * (2 * n) - X.shift - X.smoothing.loopCount))
          (stackComplex (Or.inl rfl) (oneSummand (ComplexShape.up ℤ) r X) (curlPow R n m)
            (boundedAbove_oneSummand r X) (boundedAbove_curlPow R n m)))
    (Q : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ) (hQ : boundedAbove Q)
    (hf : {i | Nonempty (Q.X i).ι}.Finite)
    (ht : ∀ i x, HasTurnback ((Q.X i).X x).smoothing.toDiagram) :
    ∃ A B : ℤ, ∀ m : ℕ, HasModel (Within (-1) (A + m * (2 * n - 2)) (B + m * (2 * n)))
      (stackComplex (Or.inl rfl) Q (curlPow R n m) hQ (boundedAbove_curlPow R n m)) := by
  obtain ⟨A, B, hAB⟩ := h
  revert hQ
  refine finite_summand_induction (G := fun _ X => HasTurnback X.smoothing.toDiagram)
    (P := fun Q => ∀ hQ : boundedAbove Q, ∃ A B : ℤ, ∀ m : ℕ,
      HasModel (Within (-1) (A + m * (2 * n - 2)) (B + m * (2 * n)))
        (stackComplex (Or.inl rfl) Q (curlPow R n m) hQ (boundedAbove_curlPow R n m)))
    (fun Q hQ0 hQ => ⟨0, 0, fun m => ?_⟩)
    (fun r X A' B' K hX ih hfB _ s e hK => ?_) Q hf ht
  · have he : ∀ i, IsEmpty ((stackComplex (Or.inl rfl) Q (curlPow R n m) hQ
        (boundedAbove_curlPow R n m)).X i).ι := fun i => ⟨fun z => by
      obtain ⟨p, x, -⟩ := exists_summand_stackComplex _ hQ (boundedAbove_curlPow R n m) i z
      exact (hQ0 p).false x⟩
    exact HasModel.self (Set.finite_empty.subset fun i ⟨z⟩ => ((he i).false z).elim)
      fun i z => (he i).elim z
  · obtain ⟨A₂, B₂, h₂⟩ := ih (boundedAbove_of_finite_support hfB)
    have hA' : boundedAbove A' := by
      obtain ⟨a, ha⟩ := boundedAbove_oneSummand (c := ComplexShape.up ℤ) r X
      exact ⟨a, fun i hi => (ha i hi).of_iso ((HomologicalComplex.eval _ _ i).mapIso e)⟩
    refine ⟨min (A - r) A₂, min (B - X.shift - X.smoothing.loopCount) B₂, fun m => ?_⟩
    refine HasModel.of_splitting (stackSplittingTop (Or.inl rfl) s hA'
      (boundedAbove_of_finite_support hfB) hK (boundedAbove_curlPow R n m)) ?_ ?_
    · refine ((hAB m r X hX).of_homotopyEquiv (HomotopyEquiv.ofIso
        (stackComplexMapIso _ (boundedAbove_oneSummand r X) (boundedAbove_curlPow R n m) hA'
          (boundedAbove_curlPow R n m) e.symm (Iso.refl _)))).mono fun p Y hY => hY.mono ?_ ?_
      · linarith [min_le_left (A - r) A₂]
      · linarith [min_le_left (B - X.shift - X.smoothing.loopCount) B₂]
    · refine (h₂ m).mono fun p Y hY => hY.mono ?_ ?_
      · linarith [min_le_right (A - r) A₂]
      · linarith [min_le_right (B - X.shift - X.smoothing.loopCount) B₂]

include hunit hslide in
/-- The stacks of cabled curls are within bounds independent of their height. -/
theorem exists_hasModel_curlPow (n : ℕ) :
    ∃ A B : ℤ, ∀ m, HasModel (Within (-1) A B) (curlPow R n m) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨Q, t, hf, ht, ⟨E⟩⟩ := hunit n
    have hQ := boundedAbove_of_finite_support hf
    have hid : Within (-1) (0 : ℤ) (0 : ℤ) (0 : ℤ)
        (ShiftedDotted.of R (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) 0) :=
      ⟨by simp, by
        rw [ShiftedDotted.shift_of, ShiftedDotted.smoothing_of, Smoothing.loopCount_ofDiagram]
        simp⟩
    obtain ⟨A, B, hd⟩ : ∃ A B : ℤ, ∀ m : ℕ,
        HasModel (Within (-1) A B)
          (stackComplex (Or.inl rfl) Q (curlPow R n m) hQ (boundedAbove_curlPow R n m)) := by
      rcases Nat.lt_or_ge n 2 with hn | hn
      · refine ⟨0, 0, fun m => ?_⟩
        have he : ∀ i, IsEmpty ((stackComplex (Or.inl rfl) Q (curlPow R n m) hQ
            (boundedAbove_curlPow R n m)).X i).ι := fun i => ⟨fun z => by
          obtain ⟨p, x, -⟩ := exists_summand_stackComplex _ hQ (boundedAbove_curlPow R n m) i z
          obtain ⟨a, b, hab⟩ := (ht p x).both.1
          obtain rfl : a = b := Fin.ext (by omega)
          exact (((Q.X p).X x).smoothing.toDiagram.2.2.1 _) hab⟩
        exact HasModel.self (Set.finite_empty.subset fun i ⟨z⟩ => ((he i).false z).elim)
          fun i z => (he i).elim z
      · obtain ⟨A, B, h⟩ := exists_hasModel_finite_curlPow
          (exists_hasModel_turnback_of_two_less hslide n (ih (n - 2) (by omega))) Q hQ hf ht
        exact ⟨A, B, fun m => (h m).mono fun p Y hY => hY.mono
          (le_add_of_nonneg_right (mul_nonneg (by positivity) (by omega)))
          (le_add_of_nonneg_right (by positivity))⟩
    refine ⟨min 0 A, min 0 B, fun m => ?_⟩
    induction m with
    | zero =>
      exact (HasModel.self (finite_support_oneSummand 0 _) (within_oneSummand
        (hid.mono (min_le_left _ _) (min_le_left _ _)))).of_homotopyEquiv
          (HomotopyEquiv.ofIso (diagramIsoOneSummand _).symm)
    | succ m ihm =>
      obtain ⟨e⟩ := nonempty_curlPow_succ_top (R := R) n m
      have hA : boundedAbove (idSummand R n) := boundedAbove_oneSummand 0 _
      have hT : boundedAbove (twistedSum t) := boundedAbove_of_finite_support
        (((finite_support_oneSummand (c := ComplexShape.up ℤ) 0 _).union hf).subset fun i hi => by
          obtain ⟨x | x⟩ := hi
          exacts [Or.inl ⟨x⟩, Or.inr ⟨x⟩])
      obtain ⟨E'⟩ := nonempty_homotopyEquiv_stackComplex (Or.inl rfl)
        (boundedAbove_curlComplex R n) (boundedAbove_curlPow R n m) hT
        (boundedAbove_curlPow R n m) ⟨E⟩ ⟨HomotopyEquiv.refl _⟩
      obtain ⟨u⟩ := nonempty_stack_idSummand_left (curlPow R n m) (boundedAbove_curlPow R n m)
      refine (HasModel.of_splitting (stackSplittingTop (Or.inl rfl) (twistedSumSplitting t) hA hQ
        hT (boundedAbove_curlPow R n m)) (ihm.of_homotopyEquiv (HomotopyEquiv.ofIso u.symm))
          ((hd m).mono fun p Y hY => hY.mono (min_le_right _ _) (min_le_right _ _))).of_homotopyEquiv
            ((HomotopyEquiv.ofIso e).trans E').symm

include hunit hslide in
/-- **Turnbacks on stacks of cabled curls are deep.** -/
theorem exists_hasModel_turnback_curlPow (n : ℕ) :
    ∃ A B : ℤ, ∀ (m : ℕ) (r : ℤ) (X : ShiftedDotted R (n + n)),
      HasTurnback (Smoothing.toDiagram (m := n) (n := n) X.smoothing) →
        HasModel (Within (-1) (A + m * (2 * n - 2) - r)
            (B + m * (2 * n) - X.shift - X.smoothing.loopCount))
          (stackComplex (Or.inl rfl) (oneSummand (ComplexShape.up ℤ) r X) (curlPow R n m)
            (boundedAbove_oneSummand r X) (boundedAbove_curlPow R n m)) :=
  exists_hasModel_turnback_of_two_less hslide n (exists_hasModel_curlPow hunit hslide (n - 2))

include hunit hslide in
/-- **One curl more adds a deep part**: up to homotopy the stack of `m + 1` cabled curls is an
extension of finite complexes, the subcomplex the stack of `m`, the quotient deep. -/
theorem exists_curlPow_step (n : ℕ) :
    ∃ A B A' B' : ℤ, ∀ m : ℕ, ∃ (S Q : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ)
      (t : Twist S Q), {i | Nonempty (S.X i).ι}.Finite ∧ {i | Nonempty (Q.X i).ι}.Finite ∧
        (∀ i x, Within (-1) A B i ((S.X i).X x)) ∧
        (∀ i x, Within (-1) (A' + m * (2 * n - 2)) (B' + m * (2 * n)) i ((Q.X i).X x)) ∧
        Nonempty (HomotopyEquiv (curlPow R n m) S) ∧
        Nonempty (HomotopyEquiv (curlPow R n (m + 1)) (twistedSum t)) := by
  obtain ⟨A, B, hY⟩ := exists_hasModel_curlPow hunit hslide n
  obtain ⟨Q₀, t, hf, ht, ⟨E⟩⟩ := hunit n
  have hQ := boundedAbove_of_finite_support hf
  obtain ⟨A', B', hd⟩ := exists_hasModel_finite_curlPow
    (exists_hasModel_turnback_curlPow hunit hslide n) Q₀ hQ hf ht
  refine ⟨A, B, A', B', fun m => ?_⟩
  obtain ⟨S, ⟨eS⟩, hfS, hbS⟩ := hY m
  obtain ⟨Q, ⟨eQ⟩, hfQ, hbQ⟩ := hd m
  obtain ⟨e⟩ := nonempty_curlPow_succ_top (R := R) n m
  have hA : boundedAbove (idSummand R n) := boundedAbove_oneSummand 0 _
  have hT : boundedAbove (twistedSum t) := boundedAbove_of_finite_support
    (((finite_support_oneSummand (c := ComplexShape.up ℤ) 0 _).union hf).subset fun i hi => by
      obtain ⟨x | x⟩ := hi
      exacts [Or.inl ⟨x⟩, Or.inr ⟨x⟩])
  obtain ⟨E'⟩ := nonempty_homotopyEquiv_stackComplex (Or.inl rfl)
    (boundedAbove_curlComplex R n) (boundedAbove_curlPow R n m) hT
    (boundedAbove_curlPow R n m) ⟨E⟩ ⟨HomotopyEquiv.refl _⟩
  obtain ⟨u⟩ := nonempty_stack_idSummand_left (curlPow R n m) (boundedAbove_curlPow R n m)
  obtain ⟨t', ⟨F⟩⟩ := (stackSplittingTop (Or.inl rfl) (twistedSumSplitting t) hA hQ hT
    (boundedAbove_curlPow R n m)).exists_replace ((HomotopyEquiv.ofIso u).trans eS) eQ
  exact ⟨S, Q, t', hfS, hfQ, hbS, hbQ, ⟨eS⟩, ⟨((HomotopyEquiv.ofIso e).trans E').trans F⟩⟩

end BarNatan

end
