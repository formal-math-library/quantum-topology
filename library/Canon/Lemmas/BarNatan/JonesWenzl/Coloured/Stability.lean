/-
Coloured homology with projectors and with stacks of cabled curls in the boxes.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.Boxes
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ProjectorCurls

/-!
# Projectors against stacks of cabled curls

In a fixed homological degree projectors and high stacks of cabled curls give the same homology,
and in a fixed quantum degree the homology of high stacks does not depend on the height.  So the
homology with projectors is finite in every quantum degree, vanishes in the high ones and does
not depend on the projectors.

## Main results

* `Diagram.PD.exists_homologyIso_curlPow`: projectors against high stacks.
* `Diagram.PD.exists_homologyIso_stable`: one height against another.
* `Diagram.PD.exists_isZero_homology_curlPow`: the high quantum degrees vanish.
* `Diagram.PD.finite_nontrivial_homology_curlPow`: finitely many homological degrees.
-/

open CategoryTheory Limits BarNatan BarNatan.TwistedSum

noncomputable section

namespace Diagram

namespace PD

variable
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
  {P : PD} {k : ℕ} {o : P.Orientation} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
  (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)

/-- The part of quantum degree `j`, before the global shifts, of the homology with the given
boxes. -/
abbrev boxHomology (X : ∀ l, CochainComplex (Mat_ (ShiftedDotted ℚ (n l + n l))) ℤ)
    (hX : ∀ l, boundedAbove (X l)) (j i : ℤ) : ModuleCat.{0} ℚ :=
  (ShiftedDotted.degreeComplex (cutCableComplex e n hn cut X hX) j).homology i

/-- Homotopy equivalent boxes give the same homology. -/
theorem nonempty_boxHomology_iso
    {X X' : ∀ l, CochainComplex (Mat_ (ShiftedDotted ℚ (n l + n l))) ℤ}
    (hX : ∀ l, boundedAbove (X l)) (hX' : ∀ l, boundedAbove (X' l))
    (h : ∀ l, Nonempty (HomotopyEquiv (X l) (X' l))) (j i : ℤ) :
    Nonempty (boxHomology e n hn cut X hX j i ≅ boxHomology e n hn cut X' hX' j i) := by
  obtain ⟨E⟩ := nonempty_homotopyEquiv_cutCableComplex e n hn cut hX hX' h
  exact ShiftedDotted.nonempty_homologyIso_of_homotopyEquiv E i

include hunit hslide in
/-- **In a fixed homological degree projectors are high stacks of cabled curls.** -/
theorem exists_homologyIso_curlPow (i : ℤ) :
    ∃ m₀ : ℕ, ∀ (C : ∀ l, CochainComplex (Mat_ (ShiftedDotted ℚ (n l + n l))) ℤ)
      (hC : ∀ l, IsCategorifiedProjector (Or.inl rfl) (C l)) (m : ℕ), m₀ ≤ m → ∀ j,
        Nonempty (boxHomology e n hn cut C (fun l => (hC l).boundedAbove) j i ≅
          boxHomology e n hn cut (fun l => curlPow ℚ (n l) m)
            (fun l => boundedAbove_curlPow ℚ (n l) m) j i) := by
  classical
  choose A B hM using fun l => exists_hasModel_curlPow hunit hslide (n l)
  choose A' hA' using fun l => exists_curlPow_splitting hunit hslide (n l)
  obtain ⟨D, hD⟩ := exists_isContractibleOn_cutCableComplex (R := ℚ) e n hn cut
    (fun l => max 0 (-A l))
  refine ⟨Finset.univ.sup fun l => (-A' l - (i - 2 - D)).toNat, fun C hC m hm j => ?_⟩
  choose M eM hfM hbM using fun l => hM l m
  have hbddM : ∀ l, boundedAbove (M l) := fun l => boundedAbove_of_finite_support (hfM l)
  have hF : ∀ S : Finset (Fin k), ∀ l,
      boundedAbove (if l ∈ S then curlPow ℚ (n l) m else C l) := fun S l => by
    split_ifs
    exacts [boundedAbove_curlPow ℚ (n l) m, (hC l).boundedAbove]
  suffices h : ∀ S : Finset (Fin k),
      Nonempty (boxHomology e n hn cut C (fun l => (hC l).boundedAbove) j i ≅
        boxHomology e n hn cut (fun l => if l ∈ S then curlPow ℚ (n l) m else C l) (hF S) j i) by
    obtain ⟨f⟩ := h Finset.univ
    obtain ⟨g⟩ := nonempty_boxHomology_iso e n hn cut (hF Finset.univ)
      (fun l => boundedAbove_curlPow ℚ (n l) m)
      (fun l => ⟨HomotopyEquiv.ofIso (eqToIso (if_pos (Finset.mem_univ l)))⟩) j i
    exact ⟨f ≪≫ g⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact nonempty_boxHomology_iso e n hn cut _ _
      (fun l => ⟨HomotopyEquiv.ofIso (eqToIso (if_neg (Finset.notMem_empty l)).symm)⟩) j i
  | insert a S ha ih =>
    obtain ⟨Sa, Q, K, ⟨s⟩, hSa, hQ, hK, ⟨eS⟩, ⟨eK⟩, hQc⟩ := hA' a (C a) (hC a) m
    let W : ∀ l, CochainComplex (Mat_ (ShiftedDotted ℚ (n l + n l))) ℤ := fun l =>
      if l ∈ S then M l else C l
    have hW : ∀ l, boundedAbove (W l) := fun l => by
      simp only [W]
      split_ifs
      exacts [hbddM l, (hC l).boundedAbove]
    have hupd : ∀ Z : CochainComplex (Mat_ (ShiftedDotted ℚ (n a + n a))) ℤ, boundedAbove Z →
        ∀ l, boundedAbove (Function.update W a Z l) := fun Z hZ l => by
      by_cases h : l = a
      · subst h; rwa [Function.update_self]
      · rw [Function.update_of_ne h]; exact hW l
    obtain ⟨f₀⟩ := ih
    obtain ⟨f₁⟩ := nonempty_boxHomology_iso e n hn cut (hF S) (hupd K hK) (fun l => by
      by_cases h : l = a
      · subst h
        rw [Function.update_self, if_neg ha]
        exact ⟨eK⟩
      · rw [Function.update_of_ne h]
        simp only [W]
        split_ifs with hl
        · exact eM l
        · exact ⟨HomotopyEquiv.refl _⟩) j i
    obtain ⟨σ⟩ := nonempty_splitting_cutCableComplex e n hn cut (hupd Sa hSa) (hupd Q hQ)
      (hupd K hK) a (by rw [Function.update_self, Function.update_self, Function.update_self]; exact s)
      (fun l h => eqToIso (by rw [Function.update_of_ne h, Function.update_of_ne h]))
      (fun l h => eqToIso (by rw [Function.update_of_ne h, Function.update_of_ne h]))
    have hcon : (cutCableComplex e n hn cut (Function.update W a Q) (hupd Q hQ)).IsContractibleOn
        (Set.Ioi (i - 2 - D + D)) := by
      refine hD _ _ a _ (fun l h p hp => ?_) ?_
      · rw [Function.update_of_ne h]
        simp only [W]
        split_ifs with hl
        · have : IsEmpty ((M l).X p).ι := ⟨fun x => by
            have := (hbM l p x).1
            omega⟩
          exact isZero_mat_of_isEmpty _
        · exact (hC l).isZero_of_pos p ((le_max_left _ _).trans_lt hp)
      · rw [Function.update_self]
        refine hQc _ fun h2 => ?_
        have h1 : (-A' a - (i - 2 - D)).toNat ≤ m :=
          (Finset.le_sup (f := fun l => (-A' l - (i - 2 - D)).toNat) (Finset.mem_univ a)).trans hm
        have h3 : (m : ℤ) * 1 ≤ m * (2 * n a - 2) :=
          mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg m)
        omega
    obtain ⟨f₂⟩ := ShiftedDotted.nonempty_homologyIso_of_splitting (j := j) σ
      (i := i) (ShiftedDotted.isZero_homology_of_isContractibleOn hcon (Set.mem_Ioi.2 (by omega)))
      (ShiftedDotted.isZero_homology_of_isContractibleOn hcon (Set.mem_Ioi.2 (by omega)))
    obtain ⟨f₃⟩ := nonempty_boxHomology_iso e n hn cut (hupd Sa hSa) (hF (insert a S)) (fun l => by
      by_cases h : l = a
      · subst h
        rw [Function.update_self, if_pos (Finset.mem_insert_self _ _)]
        exact ⟨eS.symm⟩
      · rw [Function.update_of_ne h]
        simp only [W, Finset.mem_insert, h, false_or]
        split_ifs with hl
        · exact (eM l).map HomotopyEquiv.symm
        · exact ⟨HomotopyEquiv.refl _⟩) j i
    exact ⟨f₀ ≪≫ f₁ ≪≫ f₂.symm ≪≫ f₃⟩

include hunit hslide in
/-- **In a fixed quantum degree the homology of high stacks is stable.** -/
theorem exists_homologyIso_stable (j : ℤ) :
    ∃ K : ℕ, ∀ m, K ≤ m → ∀ i,
      Nonempty (boxHomology e n hn cut (fun l => curlPow ℚ (n l) K)
          (fun l => boundedAbove_curlPow ℚ (n l) K) j i ≅
        boxHomology e n hn cut (fun l => curlPow ℚ (n l) m)
          (fun l => boundedAbove_curlPow ℚ (n l) m) j i) := by
  classical
  choose A B hM using fun l => exists_hasModel_curlPow hunit hslide (n l)
  choose A₀ B₀ A' B' hstep using fun l => exists_curlPow_step hunit hslide (n l)
  obtain ⟨c, hc⟩ := exists_within_cutCableComplex (R := ℚ) e n hn cut
  refine ⟨Finset.univ.sup fun l => (c - ((∑ a, B a) - B l + B' l) - j + 1).toNat,
    fun m hm i => ?_⟩
  induction m, hm using Nat.le_induction with
  | base => exact ⟨CategoryTheory.Iso.refl _⟩
  | succ m hm ih =>
    obtain ⟨f⟩ := ih
    suffices h : ∀ S : Finset (Fin k), Nonempty (boxHomology e n hn cut (fun l => curlPow ℚ (n l) m)
        (fun l => boundedAbove_curlPow ℚ (n l) m) j i ≅
          boxHomology e n hn cut (fun l => curlPow ℚ (n l) (if l ∈ S then m + 1 else m))
            (fun l => boundedAbove_curlPow ℚ (n l) _) j i) by
      obtain ⟨g⟩ := h Finset.univ
      obtain ⟨g'⟩ := nonempty_boxHomology_iso e n hn cut
        (X := fun l => curlPow ℚ (n l) (if l ∈ Finset.univ then m + 1 else m))
        (fun l => boundedAbove_curlPow ℚ (n l) _) (fun l => boundedAbove_curlPow ℚ (n l) (m + 1))
        (fun l => by rw [if_pos (Finset.mem_univ l)]; exact ⟨HomotopyEquiv.refl _⟩) j i
      exact ⟨f ≪≫ g ≪≫ g'⟩
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact nonempty_boxHomology_iso e n hn cut _ _
        (fun l => by rw [if_neg (Finset.notMem_empty l)]; exact ⟨HomotopyEquiv.refl _⟩) j i
    | insert a S ha ihS =>
      choose M eM hfM hbM using fun l => hM l (if l ∈ S then m + 1 else m)
      obtain ⟨Sa, Q, t, hfS, hfQ, hbS, hbQ, ⟨eS⟩, ⟨eT⟩⟩ := hstep a m
      have hT : boundedAbove (twistedSum t) := boundedAbove_of_finite_support
        ((hfS.union hfQ).subset fun p hp => by
          obtain ⟨x | x⟩ := hp
          exacts [Or.inl ⟨x⟩, Or.inr ⟨x⟩])
      have hupd : ∀ Z : CochainComplex (Mat_ (ShiftedDotted ℚ (n a + n a))) ℤ, boundedAbove Z →
          ∀ l, boundedAbove (Function.update M a Z l) := fun Z hZ l => by
        by_cases h : l = a
        · subst h; rwa [Function.update_self]
        · rw [Function.update_of_ne h]; exact boundedAbove_of_finite_support (hfM l)
      have hSa := boundedAbove_of_finite_support hfS
      have hQ := boundedAbove_of_finite_support hfQ
      obtain ⟨f₀⟩ := ihS
      obtain ⟨f₁⟩ := nonempty_boxHomology_iso e n hn cut
        (X := fun l => curlPow ℚ (n l) (if l ∈ S then m + 1 else m))
        (fun l => boundedAbove_curlPow ℚ (n l) _) (hupd Sa hSa) (fun l => by
          by_cases h : l = a
          · subst h
            rw [Function.update_self, if_neg ha]
            exact ⟨eS⟩
          · rw [Function.update_of_ne h]
            exact eM l) j i
      obtain ⟨σ⟩ := nonempty_splitting_cutCableComplex e n hn cut (hupd Sa hSa) (hupd Q hQ)
        (hupd _ hT) a
        (by rw [Function.update_self, Function.update_self, Function.update_self]
            exact twistedSumSplitting t)
        (fun l h => eqToIso (by rw [Function.update_of_ne h, Function.update_of_ne h]))
        (fun l h => eqToIso (by rw [Function.update_of_ne h, Function.update_of_ne h]))
      have hlow : ∀ p x,
          (((cutCableComplex e n hn cut (Function.update M a Q) (hupd Q hQ)).X p).X x).shift +
            ((((cutCableComplex e n hn cut (Function.update M a Q) (hupd Q hQ)).X p).X
              x).smoothing.loopCount : ℤ) < j := by
        intro p x
        refine (hc _ _ (Function.update A a (A' a + m * (2 * n a - 2)))
          (Function.update B a (B' a + m * (2 * n a))) (fun l => ?_) p x).trans_lt ?_
        · by_cases h : l = a
          · subst h
            rw [Function.update_self, Function.update_self, Function.update_self]
            exact hbQ
          · rw [Function.update_of_ne h, Function.update_of_ne h, Function.update_of_ne h]
            exact hbM l
        · rw [Finset.sum_update_of_mem (Finset.mem_univ a)]
          have h1 : (c - ((∑ b, B b) - B a + B' a) - j + 1).toNat ≤ m :=
            (Finset.le_sup (f := fun l => (c - ((∑ b, B b) - B l + B' l) - j + 1).toNat)
              (Finset.mem_univ a)).trans hm
          have h2 : (∑ b, B b) = B a + ∑ b ∈ Finset.univ \ {a}, B b := by
            rw [← Finset.sum_update_of_mem (Finset.mem_univ a), Function.update_eq_self]
          have h3 : (m : ℤ) * 1 ≤ m * (2 * n a) :=
            mul_le_mul_of_nonneg_left (by have := hn a; omega) (Int.natCast_nonneg m)
          omega
      obtain ⟨f₂⟩ := ShiftedDotted.nonempty_homologyIso_of_splitting (j := j) σ (i := i)
        (ShiftedDotted.isZero_homology_of_lt (hlow _)) (ShiftedDotted.isZero_homology_of_lt (hlow _))
      obtain ⟨f₃⟩ := nonempty_boxHomology_iso e n hn cut (hupd _ hT)
        (X' := fun l => curlPow ℚ (n l) (if l ∈ insert a S then m + 1 else m))
        (fun l => boundedAbove_curlPow ℚ (n l) _) (fun l => by
          by_cases h : l = a
          · subst h
            rw [Function.update_self, if_pos (Finset.mem_insert_self _ _)]
            exact ⟨eT.symm⟩
          · rw [Function.update_of_ne h]
            simp only [Finset.mem_insert, h, false_or]
            exact (eM l).map HomotopyEquiv.symm) j i
      exact ⟨f₀ ≪≫ f₁ ≪≫ f₂ ≪≫ f₃⟩

include hunit hslide in
/-- **High quantum degrees vanish**, uniformly in the height. -/
theorem exists_isZero_homology_curlPow :
    ∃ J : ℤ, ∀ (m : ℕ) (j i : ℤ), J < j →
      IsZero (boxHomology e n hn cut (fun l => curlPow ℚ (n l) m)
        (fun l => boundedAbove_curlPow ℚ (n l) m) j i) := by
  choose A B hM using fun l => exists_hasModel_curlPow hunit hslide (n l)
  obtain ⟨c, hc⟩ := exists_within_cutCableComplex (R := ℚ) e n hn cut
  refine ⟨c - ∑ l, B l, fun m j i hj => ?_⟩
  choose M eM hfM hbM using fun l => hM l m
  obtain ⟨f⟩ := nonempty_boxHomology_iso e n hn cut
    (X := fun l => curlPow ℚ (n l) m) (fun l => boundedAbove_curlPow ℚ (n l) m)
    (fun l => boundedAbove_of_finite_support (hfM l)) eM j i
  exact (ShiftedDotted.isZero_homology_of_lt fun x =>
    (hc M _ A B hbM i x).trans_lt hj).of_iso f

include hunit hslide in
/-- **Finitely many homological degrees**, for every height and quantum degree. -/
theorem finite_nontrivial_homology_curlPow (m : ℕ) (j : ℤ) :
    {i | Nontrivial (boxHomology e n hn cut (fun l => curlPow ℚ (n l) m)
      (fun l => boundedAbove_curlPow ℚ (n l) m) j i)}.Finite := by
  choose A B hM using fun l => exists_hasModel_curlPow hunit hslide (n l)
  choose M eM hfM hbM using fun l => hM l m
  have hfin : ∀ i, {p | Nonempty ((cutSlots ℚ (P.cable (colourMult e n)) n M i).X p).ι}.Finite ∨
      Finite (ComplexSummand (cutSlots ℚ (P.cable (colourMult e n)) n M i)) := fun i => match i with
    | Sum.inl c => Or.inr (finite_complexSummand_crossingBracket _)
    | Sum.inr l => Or.inl (hfM l)
  have hdeg : ∀ i, (Set.range fun x : ComplexSummand
      (cutSlots ℚ (P.cable (colourMult e n)) n M i) => (x.1 : ℤ)).Finite := fun i => by
    rcases hfin i with h | h
    · exact h.subset (Set.range_subset_iff.2 fun x => ⟨x.2⟩)
    · exact Set.finite_range _
  refine ((Set.Finite.pi hdeg).image fun p => ∑ i, p i).subset fun i hi => ?_
  obtain ⟨f⟩ := nonempty_boxHomology_iso e n hn cut
    (X := fun l => curlPow ℚ (n l) m) (fun l => boundedAbove_curlPow ℚ (n l) m)
    (fun l => boundedAbove_of_finite_support (hfM l)) eM j i
  by_contra hne
  have : IsEmpty ((cutCableComplex e n hn cut M
      (fun l => boundedAbove_of_finite_support (hfM l))).X i).ι :=
    ⟨fun z => hne ⟨fun l => (z.1 l).1, fun l _ => ⟨z.1 l, rfl⟩, z.2⟩⟩
  exact ShiftedDotted.not_nontrivial_of_isZero
    (ShiftedDotted.isZero_homology_of_isEmpty.of_iso f) hi

end PD

end Diagram

end
