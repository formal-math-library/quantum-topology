/-
Models of the stacks of cabled curls, for the Euler characteristics of coloured diagrams.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlDepth
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.EulerCharacteristic
import Canon.Lemmas.BarNatan.JonesWenzl.TwistSummands

/-!
# Models of stacks of cabled curls

The stack of cabled curls is a complex of finite length, equivalent to one with the unshifted
identity in degree `0` and turnbacks, and a turnback on `m` curls has a model with shift plus
circles at most a constant less `m`.  So a Laurent polynomial to which the Euler characteristics
with curls in the boxes tend is the Kauffman–Lins evaluation.

## Main results

* `BarNatan.exists_identityModel_curlPow`: the identity and turnbacks.
* `BarNatan.exists_turnbackBound_curlPow`: the bound for turnbacks.
* `Diagram.PD.kauffmanLins_eq_of_eventually_eulerChar_curlPow`: the limit is the evaluation.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open TwistedSum

variable {R : Type} [CommRing R] [Nontrivial R]

/-- The partial trace of the complex of a word has summands in finitely many degrees. -/
theorem finite_support_traceWord (a l : ℕ) (w : List ℕ) :
    {i | Nonempty ((traceWord R a l w).X i).ι}.Finite :=
  (finite_support_braidWordComplex (R := R) (finWord (a + l - 1) w)).subset fun _ ⟨x⟩ => ⟨x⟩

/-- The complex of a cabled curl has summands in finitely many degrees. -/
theorem finite_support_curlComplex (n : ℕ) :
    {i | Nonempty ((curlComplex R n).X i).ι}.Finite :=
  finite_support_stackComplex (hc := Or.inl rfl) (boundedAbove_oneSummand 0 _)
    (boundedAbove_traceWord R n n _) (finite_support_oneSummand 0 _)
    (finite_support_traceWord n n _)

/-- A stack of cabled curls has summands in finitely many degrees. -/
theorem finite_support_curlPow (n : ℕ) : ∀ m : ℕ,
    {i | Nonempty ((curlPow R n m).X i).ι}.Finite
  | 0 => (Set.finite_singleton 0).subset fun p ⟨x⟩ => by_contra fun hp =>
      not_isZero_of_summand x (HomologicalComplex.isZero_single_obj_X _ 0 _ p hp)
  | m + 1 => finite_support_stackComplex (hc := Or.inl rfl) (boundedAbove_curlPow R n m)
      (boundedAbove_curlComplex R n) (finite_support_curlPow n m) (finite_support_curlComplex n)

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

include hunit in
omit [Nontrivial R] in
/-- **A stack of cabled curls is the identity and turnbacks** up to homotopy. -/
theorem exists_identityModel_curlPow (n : ℕ) : ∀ m : ℕ,
    ∃ K, Nonempty (HomotopyEquiv (curlPow R n m) K) ∧ {i | Nonempty (K.X i).ι}.Finite ∧
      ∃ x : Σ p, (K.X p).ι, x.1 = 0 ∧ ((K.X x.1).X x.2).shift = 0 ∧
        IsIdentityTangle ((K.X x.1).X x.2) ∧
        ∀ y, y ≠ x → HasTurnback ((K.X y.1).X y.2).smoothing.toDiagram
  | 0 => by
    refine ⟨idSummand R n, ⟨HomotopyEquiv.ofIso (diagramIsoOneSummand _)⟩,
      finite_support_oneSummand 0 _, ⟨0, ⟨rfl⟩⟩, rfl, rfl,
      ⟨Smoothing.toDiagram_ofDiagram _, Smoothing.loopCount_ofDiagram _⟩, fun y hy => (hy ?_).elim⟩
    obtain ⟨i, ⟨rfl⟩⟩ := y
    rfl
  | m + 1 => by
    obtain ⟨Q, t, hf, ht, ⟨E⟩⟩ := hunit n
    obtain ⟨K, ⟨eK⟩, hfK, x, hx0, hxs, hxI, hxU⟩ := exists_identityModel_curlPow n m
    obtain ⟨e⟩ := nonempty_curlPow_succ_top (R := R) n m
    have hA : boundedAbove (idSummand R n) := boundedAbove_oneSummand 0 _
    have hQ := boundedAbove_of_finite_support hf
    have hK := boundedAbove_of_finite_support hfK
    have hT : boundedAbove (twistedSum t) := boundedAbove_of_finite_support
      (((finite_support_oneSummand (c := ComplexShape.up ℤ) 0 _).union hf).subset fun i hi => by
        obtain ⟨z | z⟩ := hi
        exacts [Or.inl ⟨z⟩, Or.inr ⟨z⟩])
    obtain ⟨E'⟩ := nonempty_homotopyEquiv_stackComplex (Or.inl rfl)
      (boundedAbove_curlComplex R n) (boundedAbove_curlPow R n m) hT
      (boundedAbove_curlPow R n m) ⟨E⟩ ⟨HomotopyEquiv.refl _⟩
    obtain ⟨u⟩ := nonempty_stack_idSummand_left (curlPow R n m) (boundedAbove_curlPow R n m)
    obtain ⟨EQ⟩ := nonempty_homotopyEquiv_stackComplex (Or.inl rfl) hQ
      (boundedAbove_curlPow R n m) hQ hK ⟨HomotopyEquiv.refl _⟩ ⟨eK⟩
    obtain ⟨t', ⟨F⟩⟩ := (stackSplittingTop (Or.inl rfl) (twistedSumSplitting t) hA hQ hT
      (boundedAbove_curlPow R n m)).exists_replace ((HomotopyEquiv.ofIso u).trans eK) EQ
    refine ⟨twistedSum t', ⟨((HomotopyEquiv.ofIso e).trans E').trans F⟩,
      (hfK.union (finite_support_stackComplex (hc := Or.inl rfl) hQ hK hf hfK)).subset
        fun i hi => ?_, ⟨x.1, Sum.inl x.2⟩, hx0, hxs, hxI, fun y hy => ?_⟩
    · obtain ⟨z | z⟩ := hi
      exacts [Or.inl ⟨z⟩, Or.inr ⟨z⟩]
    · obtain ⟨p, z | z⟩ := y
      · exact hxU ⟨p, z⟩ fun h => hy (by subst h; rfl)
      · obtain ⟨q, a, r, b, -, hz⟩ := exists_summand_stackComplex (Or.inl rfl) hQ hK p z
        show HasTurnback (Smoothing.toDiagram (m := n) (n := n) (((stackComplex (Or.inl rfl) Q K hQ
          hK).X p).X z).smoothing)
        rw [hz]
        exact hasTurnback_stackObj_of_left _ _ (ht q a)

end BarNatan

namespace Diagram

namespace PD

open BarNatan TwistedSum

variable {k : ℕ}
  (hunit : ∀ n, ∃ (Q : CochainComplex (Mat_ (ShiftedDotted ℚ (n + n))) ℤ)
    (t : Twist (idSummand ℚ n) Q), {i | Nonempty (Q.X i).ι}.Finite ∧
      (∀ i x, HasTurnback ((Q.X i).X x).smoothing.toDiagram) ∧
      Nonempty (HomotopyEquiv (curlComplex ℚ n) (twistedSum t)))
  (hslide : ∀ (n i : ℕ) (hi : i + 1 < n) (r t : ℤ),
    Nonempty (HomotopyEquiv
      (stackComplex (Or.inl rfl) (capSummand ℚ n i hi r t) (curlComplex ℚ n)
        (boundedAbove_oneSummand r _) (boundedAbove_curlComplex ℚ n))
      (stackComplex (Or.inl rfl) (curlComplex ℚ (n - 2))
        (capSummand ℚ n i hi (r - (2 * n - 2)) (t - 2 * n))
        (boundedAbove_curlComplex ℚ (n - 2)) (boundedAbove_oneSummand _ _))))

include hunit hslide

/-- A turnback on `m` cabled curls of any of finitely many colours has a model with shift plus
circles at most a constant less `m`. -/
theorem exists_turnbackBound_curlPow (n : Fin k → ℕ) :
    ∃ c : ℤ, ∀ (m : ℕ) j i (hi : i + 1 < n j),
      HasModel (fun _ X => X.shift + X.smoothing.loopCount ≤ c - m)
        (stackComplex (Or.inl rfl) (turnbackComplex ℚ _ i hi) (curlPow ℚ (n j) m)
          (boundedAbove_turnbackComplex _ i hi) (boundedAbove_curlPow ℚ (n j) m)) := by
  choose A B hAB using fun j => exists_hasModel_turnback_curlPow hunit hslide (n j)
  obtain ⟨c, hc⟩ := (Set.finite_range B).bddBelow
  refine ⟨-c, fun m j i hi => ?_⟩
  have hX := hAB j m 0
    (ShiftedDotted.of ℚ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap i hi)) 0)
    (by
      rw [ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram]
      exact hasTurnback_cupCap i hi)
  refine (hX.of_homotopyEquiv (HomotopyEquiv.ofIso (stackComplexMapIso (Or.inl rfl)
    (boundedAbove_oneSummand 0 _) (boundedAbove_curlPow ℚ (n j) m)
    (boundedAbove_turnbackComplex _ i hi) (boundedAbove_curlPow ℚ (n j) m)
    (diagramIsoOneSummand _).symm (CategoryTheory.Iso.refl _)))).mono fun p X hp => ?_
  have h := hp.2
  have hB := hc ⟨j, rfl⟩
  rw [ShiftedDotted.shift_of, ShiftedDotted.smoothing_of, Smoothing.loopCount_ofDiagram] at h
  have : (m : ℤ) ≤ m * (2 * n j) := le_mul_of_one_le_right (by omega) (by omega)
  push_cast at h
  omega

/-- **A Laurent polynomial to which the Euler characteristics with stacks of curls in the boxes
tend is the evaluation.** -/
theorem kauffmanLins_eq_of_eventually_eulerChar_curlPow {P : PD} {o : P.Orientation}
    (e : P.Component ≃ Fin k) (n : Fin k → ℕ) (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)
    (p : LaurentPolynomial ℤ)
    (hp : ∀ q : ℤ, ∃ N : ℕ, ∀ m, N ≤ m → p.coeff q = ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
      Module.finrank ℚ (boxedHomology e n hn cut (fun j => curlPow ℚ (n j) m)
        (fun j => boundedAbove_curlPow ℚ (n j) m) i q)) :
    (p.coeff.sum fun j a => (a : RatFunc ℚ) * RatFunc.X ^ j) = kauffmanLins e n hn cut := by
  obtain ⟨c, hc⟩ := exists_turnbackBound_curlPow hunit hslide n
  exact kauffmanLins_eq_of_eventually_eulerChar e n hn cut (fun m j => curlPow ℚ (n j) m)
    (fun m j => boundedAbove_curlPow ℚ (n j) m) (fun m j => finite_support_curlPow (n j) m)
    (fun m j => exists_identityModel_curlPow hunit (n j) m) c hc p hp

end PD

end Diagram
