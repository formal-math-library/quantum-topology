import Canon.FoamCategories.Webster.Proofs.CupFirst.GapPass
import Canon.FoamCategories.Webster.Proofs.CupFirst.TailPlaced

/-!
# Elements above a cup at the second place, past the first strand

An element above is a diagram of coloured strands between arrangements that begin with a red
strand. It lifts to a diagram below that keeps the box, and the word of the first strand over the
box takes this lift to the diagram beside the box.

## Main results

* `FloerLinks.Webster.CupFirst.exists_passLift`: the lift.
* `FloerLinks.Webster.CupFirst.one_eq_sum_leadTriple`: only leading arrangements are left.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open Canon.Stendhal (Triple RedAlgebra redUnit extParams)
open FloerLinks.Webster.Stendhal (frame insertBox)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lam : Fin (l + 3) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  [Fact (IsParameterPolynomials C Q)]
  (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 1)).succ)
  (hQ : IsParameterPolynomials C Q)

omit [Fact (IsParameterPolynomials C Q)] in
/-- A class of a diagram read through the isomorphism of the two parts of the library. -/
theorem otherEquiv_symm_ofStendhal {n : ℕ} {ls : Fin n → I → ℕ} {ν' : Multiset I}
    {μ' : I →₀ ℕ} (hν : Finsupp.toMultiset μ' = ν')
    (y : Canon.StendhalAlgebra hQ.toOther ls μ') :
    (TensorProductAlgebra.otherEquiv hQ _ hν).symm
        (Canon.TensorProductAlgebra.ofStendhal _ _ _ y) =
      TensorProductAlgebra.mk Q _ (StendhalAlgebra.ofOther hQ _ hν y) :=
  TensorProductAlgebra.ofOther_ofStendhal hQ _ y

omit [Fact (IsParameterPolynomials C Q)] in
include hQ in
/-- Only the arrangements that begin with a red strand are left above. -/
theorem one_eq_sum_leadTriple :
    (1 : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν) =
      ∑ W : Triple μ l, TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 := by
  rw [← TensorProductAlgebra.sum_idem Q, ← Finset.sum_filter_of_ne
    (p := fun t : StendhalTriple (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν =>
      ∃ L, t.word = none :: L) fun t _ ht => by
      by_contra hc
      exact ht (idem_eq_zero_of_not_leading hQ t hc l.succ_ne_zero),
    Finset.sum_subtype _ (p := fun t : StendhalTriple (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν =>
      ∃ L, t.word = none :: L) (fun t => Finset.mem_filter.trans
        (and_iff_right (Finset.mem_univ t))),
    ← (leadTriple_bijective (lam := lam) hν).sum_comp]

omit [Fact (IsParameterPolynomials C Q)] in
/-- Two of these arrangements are apart. -/
theorem idem_leadTriple_mul (W W' : Triple μ l) :
    TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 *
        TensorProductAlgebra.idem Q _ (leadTriple lam hν W').1 =
      if W = W' then TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 else 0 := by
  split_ifs with h
  · rw [h, TensorProductAlgebra.idem_mul_idem]
  · exact TensorProductAlgebra.idem_mul_idem_of_ne Q _ fun e =>
      h ((leadTriple_bijective hν).1 (Subtype.ext e))

omit [Fact (IsParameterPolynomials C Q)] in
/-- The unit behind a first strand is the value of its arrangements. -/
theorem toBelow_cornerValue_gapUnit (W : Triple μ l) :
    toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
        (cornerValue hQ.toOther lam (μ + g) (gapUnit hQ.toOther lam g (redCons W))) =
      secondUnit C Q w succ_zero_val hν hg hQ (leadTriple lam hν W) := by
  rw [cornerValue_gapUnit (isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val
      (w := redCons W) rfl), ← tailBelow_unit hν hg hQ W,
    ← Canon.Stendhal.Placement.hom_one, ← Canon.Stendhal.Placement.hom_one, tailBelow_frame_hom]

omit [Fact (IsParameterPolynomials C Q)] in
/-- A dot behind the box keeps the arrangements of the box. -/
theorem x_mul_gapUnit (W : Triple μ l) (a : ℕ) :
    gapUnit hQ.toOther lam g (redCons W) * Canon.KLR.x (extParams hQ.toOther lam) _ a =
      Canon.KLR.x (extParams hQ.toOther lam) _ a * gapUnit hQ.toOther lam g (redCons W) := by
  rw [gapUnit, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => (Canon.KLR.x_mul_e _ a _).symm

omit [Fact (IsParameterPolynomials C Q)] in
/-- A crossing behind the box moves the arrangements of the box. -/
theorem tau_mul_gapUnit {W : Triple μ l} {q : ℕ} {l₁ l₂ : List (Option I)} {o o' : Option I}
    (hW : W.1 = l₁ ++ o :: o' :: l₂) (hq : q = l₁.length) (ho : o ≠ none ∨ o' ≠ none) :
    Canon.KLR.tau (extParams hQ.toOther lam) _ (Canon.KLR.size g + 2 + (q + 1)) *
        gapUnit hQ.toOther lam g (redCons W) =
      gapUnit hQ.toOther lam g (redCons (W.swap q)) *
        Canon.KLR.tau (extParams hQ.toOther lam) _ (Canon.KLR.size g + 2 + (q + 1)) := by
  rw [gapUnit, gapUnit, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Canon.KLR.tau_mul_e, ← Canon.Stendhal.Triple.toSeq_swap
    (l₁ := [none] ++ z.1 ++ l₁) (l₂ := l₂) (p := o) (q := o')
    (show [none] ++ z.1 ++ W.1 = _ by simp only [hW, List.append_assoc])
    (by simp only [List.length_append, List.length_singleton, z.length_eq]; omega) ho]
  refine congrArg (fun s : Triple (μ + g) (l + 3) =>
    Canon.KLR.e (extParams hQ.toOther lam) s.toSeq * _) (Triple.ext ?_)
  show Canon.KLR.swapAt ([none] ++ z.1 ++ W.1) (Canon.KLR.size g + 2 + (q + 1)) =
    [none] ++ z.1 ++ Canon.KLR.swapAt W.1 q
  rw [← Canon.KLR.swapAt_append_right]
  refine congrArg _ ?_
  rw [List.length_append, List.length_singleton, z.length_eq]
  omega

omit [Fact (IsParameterPolynomials C Q)] in
/-- A dot behind the box passes the word of the first strand. -/
theorem gapPass_mul_x_far (q : ℕ) :
    gapPass hQ.toOther lam μ g *
        Canon.KLR.x (extParams hQ.toOther lam) _ (Canon.KLR.size g + 2 + (q + 1)) =
      Canon.KLR.x (extParams hQ.toOther lam) _ (Canon.KLR.size g + 2 + (q + 1)) *
        gapPass hQ.toOther lam μ g :=
  (commute_x_crossingWord fun b hb => by
    have := Canon.KLR.mem_passLetters hb
    omega).eq.symm

omit [Fact (IsParameterPolynomials C Q)] in
/-- A crossing behind the box passes the word of the first strand. -/
theorem gapPass_mul_tau_far (q : ℕ) :
    gapPass hQ.toOther lam μ g *
        Canon.KLR.tau (extParams hQ.toOther lam) _ (Canon.KLR.size g + 2 + (q + 1)) =
      Canon.KLR.tau (extParams hQ.toOther lam) _ (Canon.KLR.size g + 2 + (q + 1)) *
        gapPass hQ.toOther lam μ g :=
  (commute_tau_crossingWord_of_far fun b hb => by
    have := Canon.KLR.mem_passLetters hb
    omega).eq.symm

omit [Fact (IsParameterPolynomials C Q)] in
/-- Two neighbouring places of an arrangement are not both red, unless there is nothing to
cross. -/
theorem exists_split_or {W : Triple μ l} (q : ℕ) :
    (∃ l₁ l₂ o o', W.1 = l₁ ++ o :: o' :: l₂ ∧ q = l₁.length ∧ (o ≠ none ∨ o' ≠ none)) ∨
      (W.1.length ≤ q + 1 ∨ W.1[q]? = some none ∧ W.1[q + 1]? = some none) := by
  rcases le_or_gt W.1.length (q + 1) with h | h
  · exact .inr (.inl h)
  by_cases ho : W.1[q] = none ∧ W.1[q + 1] = none
  · refine .inr (.inr ?_)
    rw [List.getElem?_eq_getElem (show q < W.1.length by omega),
      List.getElem?_eq_getElem h, ho.1, ho.2]
    exact ⟨rfl, rfl⟩
  · refine .inl ⟨W.1.take q, W.1.drop (q + 2), W.1[q], W.1[q + 1], ?_, ?_, not_and_or.1 ho⟩
    · rw [← List.drop_eq_getElem_cons, ← List.drop_eq_getElem_cons, List.take_append_drop]
    · rw [List.length_take]
      omega

variable (C Q D w) in
/-- A pair that lifts an element above between two arrangements. -/
def IsPassLift (a : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν)
    (W W'' : Triple μ l) (b : RedAlgebra hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 1)).succ) μ)
    (rb : RedAlgebra hQ.toOther lam (μ + g)) : Prop :=
  (TensorProductAlgebra.otherEquiv hQ _ hν).symm
      (Canon.TensorProductAlgebra.ofStendhal _ _ _ (cornerValue hQ.toOther _ μ b)) =
    TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 * a *
      TensorProductAlgebra.idem Q _ (leadTriple lam hν W'').1 ∧
  Canon.KLR.e _ (redCons W).toSeq * b * Canon.KLR.e _ (redCons W'').toSeq = b ∧
  gapUnit hQ.toOther lam g (redCons W) * rb * gapUnit hQ.toOther lam g (redCons W'') = rb ∧
  gapPass hQ.toOther lam μ g * rb =
    boxJoin (0 : Fin (l + 1)).succ lam hQ.toOther μ g (redUnit hQ.toOther _ g ⊗ₜ b) *
      gapPass hQ.toOther lam μ g ∧
  ∀ z, secondClass C Q D w succ_zero_val
      (toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
        (cornerValue hQ.toOther lam (μ + g) rb) * z) =
    ((TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 * a *
        TensorProductAlgebra.idem Q _ (leadTriple lam hν W'').1) ⊗ₜ[k]
      (1 : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ))) •
        secondClass C Q D w succ_zero_val z

/-- An element that is zero between two arrangements lifts to zero. -/
theorem isPassLift_zero {a : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν}
    {W W'' : Triple μ l}
    (h : TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 * a *
      TensorProductAlgebra.idem Q _ (leadTriple lam hν W'').1 = 0) :
    IsPassLift C Q D w hν hg hQ a W W'' 0 0 := by
  refine ⟨?_, ?_, ?_, ?_, fun z => ?_⟩
  · rw [h, map_zero, map_zero, map_zero]
  · rw [mul_zero, zero_mul]
  · rw [mul_zero, zero_mul]
  · rw [mul_zero, TensorProduct.tmul_zero, map_zero, zero_mul]
  · rw [h, TensorProduct.zero_tmul, zero_smul, map_zero, map_zero, zero_mul, map_zero]

/-- The arrangements themselves. -/
theorem isPassLift_one (c : k) (W : Triple μ l) :
    IsPassLift C Q D w hν hg hQ (c • 1) W W
      (c • Canon.KLR.e _ (redCons W).toSeq) (c • gapUnit hQ.toOther lam g (redCons W)) := by
  have ha : TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 *
      (c • (1 : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν)) *
      TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 =
      c • TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 := by
    rw [mul_smul_comm, mul_one, smul_mul_assoc, TensorProductAlgebra.idem_mul_idem]
  refine ⟨?_, ?_, ?_, ?_, fun z => ?_⟩
  · rw [ha, map_smul, cornerValue_e, map_smul, map_smul, otherEquiv_symm_ofStendhal,
      StendhalAlgebra.ofOther_e, TensorProductAlgebra.mk_idem]
    rfl
  · rw [mul_smul_comm, smul_mul_assoc, Canon.KLR.e_mul_self, Canon.KLR.e_mul_self]
  · rw [mul_smul_comm, smul_mul_assoc, gapUnit_mul_self, gapUnit_mul_self]
  · rw [mul_smul_comm, gapPass_mul_gapUnit succ_zero_val rfl, TensorProduct.tmul_smul, map_smul,
      smul_mul_assoc]
  · rw [ha, map_smul, map_smul, smul_mul_assoc, map_smul, toBelow_cornerValue_gapUnit,
      ← secondClass_idem succ_zero_val hν hg hQ, ← TensorProduct.smul_tmul', smul_assoc]

/-- A dot behind the first strand. -/
theorem isPassLift_x (q : ℕ) (W : Triple μ l) :
    IsPassLift C Q D w hν hg hQ (dotPos Q _ (q + 1)) W W
      (Canon.KLR.x _ _ (q + 1) * Canon.KLR.e _ (redCons W).toSeq)
      (Canon.KLR.x _ _ (Canon.KLR.size g + 2 + (q + 1)) *
        gapUnit hQ.toOther lam g (redCons W)) := by
  have hnum : Canon.KLR.size g =
      Multiset.card (capContent C w lam (0 : Fin (l + 1)).succ) := by
    rw [Canon.KLR.size, hg]
  have hW : Canon.Stendhal.redUnit hQ.toOther _ μ *
      Canon.KLR.e (extParams hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 1)).succ))
        (redCons W).toSeq = Canon.KLR.e _ (redCons W).toSeq :=
    Canon.Stendhal.redUnit_mul_toSeq _
  have ha : TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 *
      (dotPos Q _ (q + 1) : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν) *
      TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 =
      dotPos Q _ (q + 1) * TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 := by
    rw [idem_mul_dotPos, mul_assoc, TensorProductAlgebra.idem_mul_idem]
  refine ⟨?_, ?_, ?_, ?_, fun z => ?_⟩
  · rw [ha, ← hW, ← mul_assoc, cornerValue_mul, cornerValue_x, cornerValue_e, map_mul,
      map_mul, otherEquiv_symm_ofStendhal, otherEquiv_symm_ofStendhal,
      StendhalAlgebra.ofOther_x, StendhalAlgebra.ofOther_e, TensorProductAlgebra.mk_idem]
    rfl
  · rw [← mul_assoc, ← Canon.KLR.x_mul_e, mul_assoc, mul_assoc, Canon.KLR.e_mul_self,
      Canon.KLR.e_mul_self]
  · rw [← mul_assoc, x_mul_gapUnit, mul_assoc, mul_assoc, gapUnit_mul_self, gapUnit_mul_self]
  · rw [← mul_assoc, gapPass_mul_x_far, mul_assoc, gapPass_mul_gapUnit succ_zero_val rfl,
      ← mul_assoc, boxJoin_mul_x,
      ← Canon.KLR.size_eq_of_mapDomain_eq
        (strandColour I (boxColour (0 : Fin (l + 1)).succ)) rfl,
      Canon.Stendhal.size_redContent]
  · rw [show Canon.KLR.x (extParams hQ.toOther lam) _ (Canon.KLR.size g + 2 + (q + 1)) *
        gapUnit hQ.toOther lam g (redCons W) =
        Canon.KLR.x (extParams hQ.toOther lam) _ (Canon.KLR.size g + 2 + (q + 1)) *
          redUnit hQ.toOther lam (μ + g) * gapUnit hQ.toOther lam g (redCons W) by
          rw [mul_assoc, (gapUnit_mul_redUnit _).2],
      cornerValue_mul, cornerValue_x, map_mul (toBelow C Q w lam _ hν hg hQ),
      toBelow_cornerValue_gapUnit, toBelow_apply, StendhalAlgebra.ofOther_x]
    show secondClass C Q D w succ_zero_val
      (dotPos Q lam (Canon.KLR.size g + 2 + (q + 1)) * _ * z) = _
    rw [ha, show Canon.KLR.size g + 2 + (q + 1) = boxShiftPos 1
        (Multiset.card (capContent C w lam (0 : Fin (l + 1)).succ)) (q + 1) by
          rw [boxShiftPos, if_neg (by omega)]; omega,
      mul_assoc, ← secondClass_dotPos succ_zero_val, ← secondClass_idem succ_zero_val hν hg hQ,
      smul_smul]
    exact congrArg (· • _) ((tmul_mul_tmul_eq _ _ _ _).trans (by rw [one_mul]))

/-- A crossing behind the first strand. -/
theorem isPassLift_tau {W : Triple μ l} {q : ℕ} {l₁ l₂ : List (Option I)} {o o' : Option I}
    (hW' : W.1 = l₁ ++ o :: o' :: l₂) (hq : q = l₁.length) (ho : o ≠ none ∨ o' ≠ none) :
    IsPassLift C Q D w hν hg hQ (crossPos Q _ (q + 1)) (W.swap q) W
      (Canon.KLR.tau _ _ (q + 1) * Canon.KLR.e _ (redCons W).toSeq)
      (Canon.KLR.tau _ _ (Canon.KLR.size g + 2 + (q + 1)) *
        gapUnit hQ.toOther lam g (redCons W)) := by
  have hnum : Canon.KLR.size g =
      Multiset.card (capContent C w lam (0 : Fin (l + 1)).succ) := by
    rw [Canon.KLR.size, hg]
  have hW : Canon.Stendhal.redUnit hQ.toOther _ μ *
      Canon.KLR.e (extParams hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 1)).succ))
        (redCons W).toSeq = Canon.KLR.e _ (redCons W).toSeq :=
    Canon.Stendhal.redUnit_mul_toSeq _
  have hsw : (leadTriple lam hν W).1.swapPos (q + 1) = (leadTriple lam hν (W.swap q)).1 :=
    word_injective (by
      rw [word_swapPos, leadTriple, leadTriple, word_tripleEquiv_symm, word_tripleEquiv_symm,
        ← swap_redCons]
      rfl)
  have ha : TensorProductAlgebra.idem Q _ (leadTriple lam hν (W.swap q)).1 *
      (crossPos Q _ (q + 1) : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν) *
      TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 =
      crossPos Q _ (q + 1) * TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 := by
    rw [← hsw, idem_swapPos_mul_crossPos, mul_assoc, TensorProductAlgebra.idem_mul_idem]
  refine ⟨?_, ?_, ?_, ?_, fun z => ?_⟩
  · rw [ha, ← hW, ← mul_assoc, cornerValue_mul, cornerValue_tau, cornerValue_e, map_mul,
      map_mul, otherEquiv_symm_ofStendhal, otherEquiv_symm_ofStendhal,
      StendhalAlgebra.ofOther_tau, StendhalAlgebra.ofOther_e, TensorProductAlgebra.mk_idem]
    rfl
  · have he : Canon.KLR.e (extParams hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 1)).succ))
          (redCons (W.swap q)).toSeq * Canon.KLR.tau _ _ (q + 1) =
        Canon.KLR.tau _ _ (q + 1) * Canon.KLR.e _ (redCons W).toSeq := by
      rw [← swap_redCons, Canon.KLR.tau_mul_e, Canon.Stendhal.Triple.toSeq_swap
        (l₁ := none :: l₁) (l₂ := l₂) (p := o) (q := o')
        (show none :: W.1 = _ by rw [hW', List.cons_append]) (by simp [hq]) ho]
    rw [← mul_assoc, he, mul_assoc, mul_assoc, Canon.KLR.e_mul_self, Canon.KLR.e_mul_self]
  · rw [← mul_assoc, ← tau_mul_gapUnit hQ hW' hq ho, mul_assoc, mul_assoc, gapUnit_mul_self,
      gapUnit_mul_self]
  · rw [← mul_assoc, gapPass_mul_tau_far, mul_assoc, gapPass_mul_gapUnit succ_zero_val rfl,
      ← mul_assoc, boxJoin_mul_tau,
      ← Canon.KLR.size_eq_of_mapDomain_eq
        (strandColour I (boxColour (0 : Fin (l + 1)).succ)) rfl,
      Canon.Stendhal.size_redContent]
  · rw [show Canon.KLR.tau (extParams hQ.toOther lam) _ (Canon.KLR.size g + 2 + (q + 1)) *
        gapUnit hQ.toOther lam g (redCons W) =
        Canon.KLR.tau (extParams hQ.toOther lam) _ (Canon.KLR.size g + 2 + (q + 1)) *
          redUnit hQ.toOther lam (μ + g) * gapUnit hQ.toOther lam g (redCons W) by
          rw [mul_assoc, (gapUnit_mul_redUnit _).2],
      cornerValue_mul, cornerValue_tau, map_mul (toBelow C Q w lam _ hν hg hQ),
      toBelow_cornerValue_gapUnit, toBelow_apply, StendhalAlgebra.ofOther_tau]
    show secondClass C Q D w succ_zero_val
      (crossPos Q lam (Canon.KLR.size g + 2 + (q + 1)) * _ * z) = _
    rw [ha, show Canon.KLR.size g + 2 + (q + 1) = boxShiftPos 1
        (Multiset.card (capContent C w lam (0 : Fin (l + 1)).succ)) (q + 1) by
          rw [boxShiftPos, if_neg (by omega)]; omega,
      mul_assoc, ← secondClass_crossPos succ_zero_val q.succ_ne_zero,
      ← secondClass_idem succ_zero_val hν hg hQ, smul_smul]
    exact congrArg (· • _) ((tmul_mul_tmul_eq _ _ _ _).trans (by rw [one_mul]))

omit [Fact (IsParameterPolynomials C Q)] in
/-- Nothing crosses the first strand above. -/
theorem idem_crossPos_zero_idem (W W'' : Triple μ l) :
    TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 *
        (crossPos Q _ 0 : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν) *
      TensorProductAlgebra.idem Q _ (leadTriple lam hν W'').1 = 0 := by
  obtain ⟨L, hL⟩ := (leadTriple lam hν W'').2
  by_cases h : (leadTriple lam hν W).1 = (leadTriple lam hν W'').1.swapPos 0
  · obtain ⟨L', hL'⟩ := (leadTriple lam hν W).2
    rw [h, word_swapPos, hL] at hL'
    rcases L with _ | ⟨o, L⟩
    · have hlen := congrArg List.length hL
      rw [StendhalTriple.length_word, List.length_singleton] at hlen
      rw [mul_assoc, crossPos_mul_idem,
        StendhalAlgebra.tauAt_eq_zero_of_le Q _ (by omega), map_zero, mul_zero]
    · have ho : o = none := (List.cons.inj hL').1
      rw [mul_assoc, crossPos_mul_idem, StendhalAlgebra.tauAt_eq_zero_of_red Q _
        (by rw [hL]; rfl) (by rw [hL, ho]; rfl), map_zero, mul_zero]
  · rw [mul_assoc, ← idem_swapPos_mul_crossPos, ← mul_assoc,
      TensorProductAlgebra.idem_mul_idem_of_ne Q _ h, zero_mul]

omit [Fact (IsParameterPolynomials C Q)] in
/-- A crossing behind the first strand only joins an arrangement with its exchange, where two
strands cross. -/
theorem idem_crossPos_succ_idem {W W'' : Triple μ l} {q : ℕ}
    (h : W ≠ W''.swap q ∨
      (W''.1.length ≤ q + 1 ∨ W''.1[q]? = some none ∧ W''.1[q + 1]? = some none)) :
    TensorProductAlgebra.idem Q _ (leadTriple lam hν W).1 *
        (crossPos Q _ (q + 1) : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν) *
      TensorProductAlgebra.idem Q _ (leadTriple lam hν W'').1 = 0 := by
  rcases h with h | h0
  · rw [mul_assoc, ← idem_swapPos_mul_crossPos, ← mul_assoc,
      TensorProductAlgebra.idem_mul_idem_of_ne Q _ ?_, zero_mul]
    intro e
    refine h ((leadTriple_bijective hν).1 (Subtype.ext (e.trans (word_injective ?_))))
    rw [word_swapPos, leadTriple, leadTriple, word_tripleEquiv_symm, word_tripleEquiv_symm,
      ← swap_redCons]
    rfl
  · rw [mul_assoc, crossPos_mul_idem]
    rcases h0 with h0 | ⟨h0, h0'⟩
    · rw [StendhalAlgebra.tauAt_eq_zero_of_le Q _
        (by
          have := W''.length_eq
          rw [← hν, show Multiset.card (Finsupp.toMultiset μ) = Canon.KLR.size μ from rfl]
          omega), map_zero, mul_zero]
    · rw [StendhalAlgebra.tauAt_eq_zero_of_red Q _
        (by rw [leadTriple, word_tripleEquiv_symm]; exact h0)
        (by rw [leadTriple, word_tripleEquiv_symm]; exact h0'), map_zero, mul_zero]

/-- **An element above is a diagram beside the box that passes the first strand.** -/
theorem exists_passLift (a : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν)
    (W W'' : Triple μ l) : ∃ b rb, IsPassLift C Q D w hν hg hQ a W W'' b rb := by
  obtain ⟨v, rfl⟩ : ∃ v, (TensorProductAlgebra.otherEquiv hQ _ hν).symm
      (Canon.TensorProductAlgebra.ofStendhal _ _ _ v) = a :=
    ((TensorProductAlgebra.otherEquiv hQ _ hν).symm.surjective.comp
      (Canon.TensorProductAlgebra.ofStendhal_surjective _ _)) a
  induction v using Canon.StendhalAlgebra.induction generalizing W W'' with
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one, map_one]
    by_cases h : W = W''
    · subst h
      exact ⟨_, _, isPassLift_one hν hg hQ c W⟩
    · exact ⟨0, 0, isPassLift_zero hν hg hQ (by
        rw [mul_smul_comm, mul_one, smul_mul_assoc, idem_leadTriple_mul, if_neg h, smul_zero])⟩
  | add v v' hv hv' =>
    obtain ⟨b, rb, h1, h2, h3, h4, h5⟩ := hv W W''
    obtain ⟨b', rb', h1', h2', h3', h4', h5'⟩ := hv' W W''
    refine ⟨b + b', rb + rb', ?_, by rw [mul_add, add_mul, h2, h2'],
      by rw [mul_add, add_mul, h3, h3'], ?_, fun z => ?_⟩
    · rw [map_add, map_add, map_add, h1, h1', map_add, map_add, mul_add, add_mul]
    · rw [mul_add, h4, h4', TensorProduct.tmul_add, map_add, add_mul]
    · rw [map_add, map_add, add_mul, map_add, h5, h5', ← add_smul, ← TensorProduct.add_tmul,
        map_add, map_add, mul_add, add_mul]
  | mul v v' hv hv' =>
    choose b rb h1 h2 h3 h4 h5 using fun W' => hv W W'
    choose b' rb' h1' h2' h3' h4' h5' using fun W' => hv' W' W''
    set A := (TensorProductAlgebra.otherEquiv hQ (lam ∘ gapSkip (0 : Fin (l + 1)).succ) hν).symm
      (Canon.TensorProductAlgebra.ofStendhal _ _ _ v)
    set A' := (TensorProductAlgebra.otherEquiv hQ (lam ∘ gapSkip (0 : Fin (l + 1)).succ) hν).symm
      (Canon.TensorProductAlgebra.ofStendhal _ _ _ v')
    set e := fun W : Triple μ l => TensorProductAlgebra.idem Q
      (lam ∘ gapSkip (0 : Fin (l + 1)).succ) (leadTriple lam hν W).1
    have hsum : ∑ W', e W * A * e W' * (e W' * A' * e W'') = e W * (A * A') * e W'' := by
      have hmid : ∀ W', e W * A * e W' * (e W' * A' * e W'') = e W * A * e W' * (A' * e W'') :=
        fun W' => by
          simp only [e, mul_assoc]
          rw [← mul_assoc (TensorProductAlgebra.idem Q _ (leadTriple lam hν W').1)
            (TensorProductAlgebra.idem Q _ (leadTriple lam hν W').1),
            TensorProductAlgebra.idem_mul_idem]
      rw [Finset.sum_congr rfl fun W' _ => hmid W']
      refine (Finset.sum_mul Finset.univ (fun W' => e W * A * e W') (A' * e W'')).symm.trans ?_
      refine (congrArg (· * _) ((Finset.mul_sum Finset.univ e (e W * A)).symm.trans
        ((congrArg (e W * A * ·) (one_eq_sum_leadTriple hν hQ).symm).trans (mul_one _)))).trans ?_
      simp only [mul_assoc]
    have hbU : ∀ W', b W' * Canon.Stendhal.redUnit hQ.toOther _ μ = b W' := fun W' => by
      conv_lhs => rw [← h2 W', mul_assoc, Canon.Stendhal.toSeq_mul_redUnit]
      exact h2 W'
    have hrU : ∀ W', rb W' * redUnit hQ.toOther lam (μ + g) = rb W' := fun W' => by
      conv_lhs => rw [← h3 W', mul_assoc, (gapUnit_mul_redUnit _).1]
      exact h3 W'
    have hvv : (TensorProductAlgebra.otherEquiv hQ (lam ∘ gapSkip (0 : Fin (l + 1)).succ) hν).symm
        (Canon.TensorProductAlgebra.ofStendhal _ _ _ (v * v')) = A * A' := by
      rw [map_mul, map_mul]
    refine ⟨∑ W', b W' * b' W', ∑ W', rb W' * rb' W', ?_, ?_, ?_, ?_, fun z => ?_⟩
    · rw [hvv, ← hsum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun W' _ => ?_
      rw [← hbU W', cornerValue_mul, map_mul, map_mul, h1, h1']
    · rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun W' _ => ?_
      conv_rhs => rw [← h2 W', ← h2' W']
      simp only [mul_assoc]
      conv_lhs => rw [← h2 W', ← h2' W']
      simp only [mul_assoc]
      rw [← mul_assoc (Canon.KLR.e _ (redCons W).toSeq) (Canon.KLR.e _ (redCons W).toSeq),
        Canon.KLR.e_mul_self, Canon.KLR.e_mul_self]
    · rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun W' _ => ?_
      conv_rhs => rw [← h3 W', ← h3' W']
      conv_lhs => rw [← h3 W', ← h3' W']
      simp only [mul_assoc]
      rw [← mul_assoc (gapUnit _ _ _ (redCons W)) (gapUnit _ _ _ (redCons W)),
        gapUnit_mul_self, gapUnit_mul_self]
    · rw [Finset.mul_sum, TensorProduct.tmul_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun W' _ => ?_
      rw [← mul_assoc, h4, mul_assoc, h4', ← mul_assoc, ← boxJoin_mul_tmul,
        (Canon.Stendhal.isIdempotentElem_redUnit _ _ g).eq]
    · rw [hvv, ← hsum, map_sum, map_sum, TensorProduct.sum_tmul, Finset.sum_smul]
      refine (congrArg (secondClass C Q D w succ_zero_val) (Finset.sum_mul _ _ _)).trans
        ((map_sum _ _ _).trans (Finset.sum_congr rfl fun W' _ => ?_))
      rw [← hrU W', cornerValue_mul, map_mul (toBelow C Q w lam _ hν hg hQ), mul_assoc, h5, h5',
        smul_smul]
      exact congrArg (· • _) ((tmul_mul_tmul_eq _ _ _ _).trans (by rw [one_mul]))
  | e V =>
    rw [otherEquiv_symm_ofStendhal, StendhalAlgebra.ofOther_e,
      TensorProductAlgebra.mk_idem]
    by_cases h : W = W'' ∧ (tripleEquiv hν).symm V = (leadTriple lam hν W).1
    · obtain ⟨rfl, hV⟩ := h
      refine ⟨(1 : k) • Canon.KLR.e _ (redCons W).toSeq,
        (1 : k) • gapUnit hQ.toOther lam g (redCons W), ?_⟩
      have := isPassLift_one (D := D) (w := w) hν hg hQ 1 W
      unfold IsPassLift at this ⊢
      rw [one_smul k (1 : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν),
        mul_one, TensorProductAlgebra.idem_mul_idem] at this
      rw [hV, TensorProductAlgebra.idem_mul_idem, TensorProductAlgebra.idem_mul_idem]
      exact this
    · refine ⟨0, 0, isPassLift_zero hν hg hQ ?_⟩
      by_cases hV : (tripleEquiv hν).symm V = (leadTriple lam hν W).1
      · rw [hV, TensorProductAlgebra.idem_mul_idem, idem_leadTriple_mul,
          if_neg fun e => h ⟨e, hV⟩]
      · rw [TensorProductAlgebra.idem_mul_idem_of_ne Q _ (Ne.symm hV), zero_mul]
  | x p =>
    rw [otherEquiv_symm_ofStendhal, StendhalAlgebra.ofOther_x]
    rcases p with _ | q
    · refine ⟨0, 0, isPassLift_zero hν hg hQ ?_⟩
      show _ * dotPos Q _ 0 * _ = 0
      obtain ⟨L, hL⟩ := (leadTriple lam hν W'').2
      rw [mul_assoc, dotPos_mul_idem, StendhalAlgebra.xAt_eq_zero_of_red Q _ (by rw [hL]; rfl),
        map_zero, mul_zero]
    by_cases h : W = W''
    · subst h
      exact ⟨_, _, isPassLift_x hν hg hQ q W⟩
    · refine ⟨0, 0, isPassLift_zero hν hg hQ ?_⟩
      show _ * dotPos Q _ (q + 1) * _ = 0
      rw [idem_mul_dotPos, mul_assoc, idem_leadTriple_mul, if_neg h, mul_zero]
  | tau p =>
    rw [otherEquiv_symm_ofStendhal, StendhalAlgebra.ofOther_tau]
    rcases p with _ | q
    · exact ⟨0, 0, isPassLift_zero hν hg hQ (idem_crossPos_zero_idem hν W W'')⟩
    by_cases h : W = W''.swap q
    · rcases exists_split_or (W := W'') q with ⟨l₁, l₂, o, o', hW'', hq, ho⟩ | h0
      · subst h
        exact ⟨_, _, isPassLift_tau hν hg hQ hW'' hq ho⟩
      · exact ⟨0, 0, isPassLift_zero hν hg hQ (idem_crossPos_succ_idem hν (.inr h0))⟩
    · exact ⟨0, 0, isPassLift_zero hν hg hQ (idem_crossPos_succ_idem hν (.inl h))⟩

end FloerLinks.Webster.CupFirst

end
