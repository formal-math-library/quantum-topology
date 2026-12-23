import Canon.FoamCategories.Webster.Proofs.CupFirst.SecondInjective

/-!
# Strands beside both boxes of a zigzag

Let a box stand at the first two red strands and another behind the first. A dot, a crossing or
an arrangement of the strands beside both passes through a diagram of the box behind that ends
below the box in front, so in the bimodule of a cup at the second place it acts from above.

## Main results

* `FloerLinks.Webster.CupFirst.secondClass_secondHom_mul_dotPos`,
  `FloerLinks.Webster.CupFirst.secondClass_secondHom_mul_crossPos`,
  `FloerLinks.Webster.CupFirst.secondClass_secondHom_mul_unit`: generators pass through.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open Canon.Stendhal (Triple RedAlgebra redUnit extParams)
open FloerLinks.Webster.Stendhal (frame insertBox boxLabels)
open FloerLinks.Webster.RedKLR
open FoamCat.Webster (gapSkip)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

section Tail

open Canon Canon.Stendhal FloerLinks.Webster.Stendhal

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {l : ℕ} {Lam : Fin (l + 2) → I → ℕ} {μ g : I →₀ ℕ}

/-- A diagram of the box in front of all arrangements commutes with all beside it. -/
theorem sum_frame_hom_mul_restValue
    (a : Canon.StendhalAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g)
    (b : RedAlgebra P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ) :
    (∑ W : Triple μ l, (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl W)).hom P a) *
        restValue b =
      restValue b *
        ∑ W : Triple μ l, (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl W)).hom P a := by
  set u' := redUnit P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ with hu'
  set E := fun w : Triple μ l => Canon.KLR.e (extParams P (Lam ∘ gapSkip (0 : Fin (l + 1))))
    w.toSeq
  set F := fun w : Triple μ l => frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl w)
  have hsplit : restValue (g := g) b = ∑ w, ∑ w', restValue (E w * b * E w') := by
    have h : ∑ w, ∑ w', E w * b * E w' = u' * b * u' := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    simp only [← map_sum, h]
    refine congrArg (fun y => cornerValue P Lam (μ + g) (boxJoin 0 Lam P μ g (_ ⊗ₜ y))) ?_
    rw [← hu', ← mul_assoc u' (u' * b), ← mul_assoc u' u', hu',
      (isIdempotentElem_redUnit _ _ μ).eq, mul_assoc (_ * b),
      (isIdempotentElem_redUnit _ _ μ).eq]
  have horth : ∀ v w, v ≠ w → (F v).unit P * (F w).unit P = 0 := fun v w h => by
    rw [← restValue_e (g := g) v, ← restValue_e (g := g) w, ← restValue_mul, mul_assoc,
      redUnit_mul_toSeq, Canon.KLR.e_mul_e, if_neg fun e => h (Triple.toSeq_injective e),
      map_zero]
  have hl : ∀ w w', restValue (g := g) (E w * b * E w') =
      (F w).unit P * restValue (E w * b * E w') := fun w w' => by
    rw [← restValue_e (g := g) w, ← restValue_mul, toSeq_mul_redUnit, ← mul_assoc, ← mul_assoc,
      Canon.KLR.e_mul_self]
  have hr : ∀ w w', restValue (g := g) (E w * b * E w') =
      restValue (E w * b * E w') * (F w').unit P := fun w w' => by
    rw [← restValue_e (g := g) w', ← restValue_mul, mul_assoc (E w * b), toSeq_mul_redUnit,
      mul_assoc (E w * b), Canon.KLR.e_mul_self]
  have hku : ∀ v, (F v).hom P a * (F v).unit P = (F v).hom P a ∧
      (F v).unit P * (F v).hom P a = (F v).hom P a := fun v => by
    rw [← Placement.hom_one, ← map_mul, ← map_mul, mul_one, one_mul]
    exact ⟨rfl, rfl⟩
  rw [hsplit, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_eq_single w, Finset.sum_eq_single w']
  · exact frame_hom_mul_restValue w w' a b
  · intro v _ hv
    rw [hr, ← (hku v).2, mul_assoc, ← mul_assoc ((F w').unit P), horth _ _ (Ne.symm hv), zero_mul,
      mul_zero]
  · simp
  · intro v _ hv
    rw [hl, ← (hku v).1, mul_assoc, ← mul_assoc ((F v).unit P), horth _ _ hv, zero_mul, mul_zero]
  · simp

/-- A crossing beside a box in front carries its unit along. -/
theorem tau_mul_frame_unit {n : ℕ} {Lam' : Fin (n + 2) → I → ℕ} (W : Triple μ n) (p : ℕ) :
    StendhalAlgebra.tau P Lam' (μ + g) (Canon.KLR.size g + 2 + p) *
        (frame Lam' g (isGap_zero (j := (0 : Fin (n + 1))) rfl W)).unit P =
      (frame Lam' g (isGap_zero (j := (0 : Fin (n + 1))) rfl (W.swap p))).unit P *
        StendhalAlgebra.tau P Lam' (μ + g) (Canon.KLR.size g + 2 + p) := by
  simp only [← Placement.sum_idem, idem_frame, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [StendhalAlgebra.tau_mul_e]
  refine congrArg (fun S => StendhalAlgebra.e P Lam' S * _) (Triple.ext ?_)
  show Canon.KLR.swapAt ([] ++ z.1 ++ W.1) _ = [] ++ z.1 ++ Canon.KLR.swapAt W.1 p
  rw [List.nil_append, ← Canon.KLR.swapAt_append_right, z.length_eq]

/-- A crossing beside a box in front commutes with the box in front of all arrangements. -/
theorem tau_mul_sum_frame_unit (p : ℕ) :
    StendhalAlgebra.tau P Lam (μ + g) (Canon.KLR.size g + 2 + p) * frontSum =
      frontSum * StendhalAlgebra.tau P Lam (μ + g) (Canon.KLR.size g + 2 + p) := by
  simp only [frontSum, Finset.mul_sum, Finset.sum_mul, tau_mul_frame_unit]
  exact Fintype.sum_bijective (fun W : Triple μ l => W.swap p)
    (Function.Involutive.bijective fun W : Triple μ l => Triple.swap_swap W p) _ _ fun _ => rfl

/-- The box in front of all arrangements keeps its diagrams. -/
theorem sum_frame_hom_mul_frontSum
    (a : Canon.StendhalAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g) :
    (∑ W : Triple μ l, (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl W)).hom P a) *
        frontSum =
      ∑ W : Triple μ l, (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl W)).hom P a := by
  rw [frontSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single W]
  · rw [← Placement.hom_one, ← map_mul, mul_one]
  · intro v _ hv
    rw [← mul_one a, map_mul, mul_assoc, Placement.hom_one, ← restValue_e (g := g) v,
      ← restValue_e (g := g) W, ← restValue_mul, toSeq_mul_redUnit, Canon.KLR.e_mul_e,
      if_neg fun e => hv (Triple.toSeq_injective e).symm, map_zero, mul_zero]
  · simp

/-- The same from the left. -/
theorem frontSum_mul_sum_frame_hom
    (a : Canon.StendhalAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g) :
    frontSum *
        (∑ W : Triple μ l, (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl W)).hom P a) =
      ∑ W : Triple μ l, (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl W)).hom P a := by
  rw [← restValue_redUnit, ← sum_frame_hom_mul_restValue, restValue_redUnit,
    sum_frame_hom_mul_frontSum]

/-- A dot beside the box in front passes it. -/
theorem sum_frame_hom_mul_x (a : Canon.StendhalAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g)
    (p : ℕ) :
    (∑ W : Triple μ l, (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl W)).hom P a) *
        StendhalAlgebra.x P Lam (μ + g) (Canon.KLR.size g + 2 + p) =
      StendhalAlgebra.x P Lam (μ + g) (Canon.KLR.size g + 2 + p) *
        ∑ W : Triple μ l, (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl W)).hom P a := by
  have hc : frontSum * StendhalAlgebra.x P Lam (μ + g) (Canon.KLR.size g + 2 + p) =
      StendhalAlgebra.x P Lam (μ + g) (Canon.KLR.size g + 2 + p) * frontSum := by
    simp only [frontSum, ← Placement.sum_idem, Finset.sum_mul, Finset.mul_sum,
      Placement.x_mul_idem]
  conv_lhs => rw [← sum_frame_hom_mul_frontSum, mul_assoc, hc, ← restValue_x,
    sum_frame_hom_mul_restValue, restValue_x, mul_assoc, frontSum_mul_sum_frame_hom]

/-- A crossing beside the box in front passes it. -/
theorem sum_frame_hom_mul_tau (a : Canon.StendhalAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g)
    (p : ℕ) :
    (∑ W : Triple μ l, (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl W)).hom P a) *
        StendhalAlgebra.tau P Lam (μ + g) (Canon.KLR.size g + 2 + p) =
      StendhalAlgebra.tau P Lam (μ + g) (Canon.KLR.size g + 2 + p) *
        ∑ W : Triple μ l, (frame Lam g (isGap_zero (j := (0 : Fin (l + 1))) rfl W)).hom P a := by
  have ht : restValue (g := g) (Canon.KLR.tau (extParams P (Lam ∘ gapSkip (0 : Fin (l + 1))))
      (redContent μ l) p) =
      StendhalAlgebra.tau P Lam (μ + g) (Canon.KLR.size g + 2 + p) * frontSum := by
    rw [restValue_tau, tau_mul_sum_frame_unit, ← mul_assoc, frontSum_mul_frontSum]
  conv_lhs => rw [← sum_frame_hom_mul_frontSum, mul_assoc, ← tau_mul_sum_frame_unit, ← ht,
    sum_frame_hom_mul_restValue, ht, mul_assoc, frontSum_mul_sum_frame_hom]

end Tail

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {w : List I} {l : ℕ}
  {lam : Fin (l + 3) → I → ℕ} {ν : Multiset I} {μ g : I →₀ ℕ}
  [Fintype I] [Fact (IsParameterPolynomials C Q)]
  (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 1)).succ)
  (hQ : IsParameterPolynomials C Q)

variable (lam g) in
/-- A diagram of the box behind all first strands, in the tail. -/
abbrev tailBox (r : Canon.StendhalAlgebra hQ.toOther (boxLabels lam (0 : Fin (l + 1)).succ) g) :
    Canon.StendhalAlgebra hQ.toOther (lam ∘ Fin.succ) (μ + g) :=
  ∑ W : Triple μ l, (frame (lam ∘ Fin.succ) g (isGap_zero (j := (0 : Fin (l + 1))) rfl W)).hom
    hQ.toOther r

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- It is the box behind all first strands. -/
theorem secondHom_eq_tailBelow (r) :
    secondHom C Q w lam hν hg hQ r =
      tailBelow C Q w lam hν hg hQ (tailBox lam g hQ (μ := μ) r) := by
  rw [secondHom, LinearMap.comp_apply, LinearMap.sum_apply, tailBox, map_sum, map_sum]
  exact Finset.sum_congr rfl fun W _ => (tailBelow_frame_hom hν hg hQ W r).symm

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The box in front commutes with a dot beside both boxes. -/
theorem frontSecond_mul_dotPos (p : ℕ) :
    frontSecond C Q w lam hν hg hQ * dotPos Q lam p =
      dotPos Q lam p * frontSecond C Q w lam hν hg hQ := by
  rw [show dotPos Q lam p = toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
      (Canon.StendhalAlgebra.x _ _ _ p) by rw [toBelow_apply, StendhalAlgebra.ofOther_x]; rfl,
    frontSecond, ← map_mul, ← map_mul]
  refine congrArg _ ?_
  simp only [← Canon.Stendhal.Placement.sum_idem, Finset.sum_mul, Finset.mul_sum,
    Canon.Stendhal.Placement.x_mul_idem]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The box in front commutes with a crossing beside both boxes. -/
theorem frontSecond_mul_crossPos (p : ℕ) :
    frontSecond C Q w lam hν hg hQ * crossPos Q lam (Canon.KLR.size g + 2 + (p + 1)) =
      crossPos Q lam (Canon.KLR.size g + 2 + (p + 1)) * frontSecond C Q w lam hν hg hQ := by
  rw [show crossPos Q lam (Canon.KLR.size g + 2 + (p + 1)) =
      toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
        (Canon.StendhalAlgebra.tau _ _ _ (Canon.KLR.size g + 2 + (p + 1))) by
        rw [toBelow_apply, StendhalAlgebra.ofOther_tau]; rfl,
    frontSecond, ← map_mul, ← map_mul]
  refine congrArg _ ?_
  simp only [Finset.sum_mul, Finset.mul_sum, tau_mul_frame_unit, swap_redCons]
  exact (Fintype.sum_bijective (fun W : Triple μ l => W.swap p)
    (Function.Involutive.bijective fun W : Triple μ l => Canon.Stendhal.Triple.swap_swap W p)
    _ _ fun _ => rfl).symm

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The box behind passes a dot beside it. -/
theorem secondHom_mul_dotPos (r) (p : ℕ) :
    secondHom C Q w lam hν hg hQ r * dotPos Q lam (Canon.KLR.size g + 2 + (p + 1)) =
      dotPos Q lam (Canon.KLR.size g + 2 + (p + 1)) * secondHom C Q w lam hν hg hQ r := by
  rw [secondHom_eq_tailBelow, show Canon.KLR.size g + 2 + (p + 1) =
      Canon.KLR.size g + 2 + p + 1 by omega, ← tailBelow_x hν hg hQ, ← map_mul, ← map_mul]
  exact congrArg _ (sum_frame_hom_mul_x (Lam := lam ∘ Fin.succ) r p)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The box behind passes a crossing beside it. -/
theorem secondHom_mul_crossPos (r) (p : ℕ) :
    secondHom C Q w lam hν hg hQ r * crossPos Q lam (Canon.KLR.size g + 2 + (p + 1)) =
      crossPos Q lam (Canon.KLR.size g + 2 + (p + 1)) * secondHom C Q w lam hν hg hQ r := by
  rw [secondHom_eq_tailBelow, show Canon.KLR.size g + 2 + (p + 1) =
      Canon.KLR.size g + 2 + p + 1 by omega, ← tailBelow_tau hν hg hQ, ← map_mul, ← map_mul]
  exact congrArg _ (sum_frame_hom_mul_tau (Lam := lam ∘ Fin.succ) r p)

omit [Fintype I] in
/-- **A dot beside both boxes passes through.** -/
theorem secondClass_secondHom_mul_dotPos (r) (p : ℕ) :
    secondClass C Q D w succ_zero_val (secondHom C Q w lam hν hg hQ r *
        frontSecond C Q w lam hν hg hQ * dotPos Q lam (Canon.KLR.size g + 2 + (p + 1))) =
      ((dotPos Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) (p + 1) :
          TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν) ⊗ₜ[k]
        (1 : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ))) •
          secondClass C Q D w succ_zero_val
            (secondHom C Q w lam hν hg hQ r * frontSecond C Q w lam hν hg hQ) := by
  have hp : boxShiftPos 1 (Multiset.card (capContent C w lam (0 : Fin (l + 1)).succ)) (p + 1) =
      Canon.KLR.size g + 2 + (p + 1) := by
    rw [boxShiftPos, if_neg (by omega), Canon.KLR.size, hg]
    omega
  rw [secondClass_dotPos, hp, mul_assoc, frontSecond_mul_dotPos, ← mul_assoc, secondHom_mul_dotPos,
    mul_assoc]

omit [Fintype I] in
/-- **A crossing beside both boxes passes through.** -/
theorem secondClass_secondHom_mul_crossPos (r) (p : ℕ) :
    secondClass C Q D w succ_zero_val (secondHom C Q w lam hν hg hQ r *
        frontSecond C Q w lam hν hg hQ * crossPos Q lam (Canon.KLR.size g + 2 + (p + 1))) =
      ((crossPos Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) (p + 1) :
          TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν) ⊗ₜ[k]
        (1 : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ))) •
          secondClass C Q D w succ_zero_val
            (secondHom C Q w lam hν hg hQ r * frontSecond C Q w lam hν hg hQ) := by
  have hp : boxShiftPos 1 (Multiset.card (capContent C w lam (0 : Fin (l + 1)).succ)) (p + 1) =
      Canon.KLR.size g + 2 + (p + 1) := by
    rw [boxShiftPos, if_neg (by omega), Canon.KLR.size, hg]
    omega
  rw [secondClass_crossPos succ_zero_val p.succ_ne_zero, hp, mul_assoc, frontSecond_mul_crossPos,
    ← mul_assoc, secondHom_mul_crossPos, mul_assoc]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The arrangements of both boxes before one arrangement of the others. -/
theorem secondUnit_mul_frontSecond (W : Triple μ l) :
    secondUnit C Q w succ_zero_val hν hg hQ (leadTriple lam hν W) *
        frontSecond C Q w lam hν hg hQ =
      toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
        ((frame lam g (isGap_zero (j := (0 : Fin (l + 2))) rfl (redCons W))).unit hQ.toOther) := by
  have key : ∀ (W' : Triple μ l) (s : Triple g 2),
      secondUnit C Q w succ_zero_val hν hg hQ (leadTriple lam hν W) *
          toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
            (Canon.StendhalAlgebra.e hQ.toOther lam (insertBox (redCons W') 0 s)) =
        if W' = W then toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
          (Canon.StendhalAlgebra.e hQ.toOther lam (insertBox (redCons W') 0 s)) else 0 := by
    intro W' s
    rcases eq_redCons_or s with ⟨s', rfl⟩ | ⟨i, L, hL⟩
    · obtain ⟨z, hz⟩ : ∃ z : Triple g 2, z.1 = s'.1 ++ [none] :=
        ⟨⟨s'.1 ++ [none], by
          rw [← (redCons s').2]
          exact Multiset.coe_eq_coe.2 (List.perm_append_singleton none _)⟩, rfl⟩
      have hs : insertBox (redCons W') 0 (redCons s') = insertBox (redCons W') 1 z := by
        refine Canon.Stendhal.Triple.ext ?_
        show [] ++ (none :: s'.1) ++ (none :: W'.1) = [none] ++ z.1 ++ W'.1
        simp [hz]
      rw [hs, ← tailBelow_unit, ← Canon.Stendhal.Placement.hom_one, tailBelow_frame_hom,
        Canon.Stendhal.Placement.hom_one, ← map_mul]
      split_ifs with h
      · subst h
        rw [← Stendhal.idem_frame
          (h := isGap_one (j := (0 : Fin (l + 1)).succ) succ_zero_val (w := redCons W') rfl),
          Canon.Stendhal.Placement.unit_mul_idem]
      · rw [← Canon.Stendhal.Placement.sum_idem, Finset.sum_mul, Finset.sum_eq_zero fun y _ => ?_,
          map_zero]
        rw [Stendhal.idem_frame]
        refine Canon.StendhalAlgebra.e_mul_of_ne _ _ fun e => h ?_
        have e' := congrArg (fun x : Triple (μ + g) (l + 3) => x.1) e
        simp only [Stendhal.insertBox_val, redCons, List.take_succ_cons, List.take_zero,
          List.drop_succ_cons, List.drop_zero, List.cons_append, List.cons.injEq,
          true_and] at e'
        exact (Canon.Stendhal.Triple.ext
          (List.append_inj e' (by simp [y.length_eq, z.length_eq])).2).symm
    · rw [(toBelow_eq_zero_iff hν hg hQ).2 (Canon.TensorProductAlgebra.e_eq_zero_of_isViolated _ _
        ⟨i, L ++ (redCons W').1, by simp [hL]⟩), mul_zero, ite_self]
  rw [frontSecond, map_sum]
  refine (Finset.mul_sum _ _ _).trans ((Finset.sum_eq_single W (fun W' _ hne => ?_)
    fun h => absurd (Finset.mem_univ W) h).trans ?_)
  · rw [← Canon.Stendhal.Placement.sum_idem, map_sum]
    refine (Finset.mul_sum _ _ _).trans (Finset.sum_eq_zero fun s _ => ?_)
    rw [Stendhal.idem_frame]
    exact (key W' s).trans (if_neg hne)
  · rw [← Canon.Stendhal.Placement.sum_idem, map_sum]
    refine (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
    rw [Stendhal.idem_frame]
    exact (key W s).trans (if_pos rfl)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The box behind passes an arrangement beside it. -/
theorem secondHom_mul_secondUnit (r) (W : Triple μ l) :
    secondHom C Q w lam hν hg hQ r * secondUnit C Q w succ_zero_val hν hg hQ (leadTriple lam hν W) =
      secondUnit C Q w succ_zero_val hν hg hQ (leadTriple lam hν W) *
        secondHom C Q w lam hν hg hQ r := by
  rw [← tailBelow_unit hν hg hQ, secondHom_eq_tailBelow, ← map_mul, ← map_mul]
  refine congrArg (tailBelow C Q w lam hν hg hQ) ?_
  have h := sum_frame_hom_mul_restValue (Lam := lam ∘ Fin.succ) (μ := μ) r
    (Canon.KLR.e (extParams hQ.toOther ((lam ∘ Fin.succ) ∘ gapSkip (0 : Fin (l + 1)))) W.toSeq)
  rw [restValue_e] at h
  exact h

omit [Fintype I] in
/-- **An arrangement beside both boxes passes through.** -/
theorem secondClass_secondHom_mul_unit (r) (W : Triple μ l) :
    secondClass C Q D w succ_zero_val (secondHom C Q w lam hν hg hQ r *
        frontSecond C Q w lam hν hg hQ * toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
          ((frame lam g (isGap_zero (j := (0 : Fin (l + 2))) rfl (redCons W))).unit hQ.toOther)) =
      (TensorProductAlgebra.idem Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) (leadTriple lam hν W).1
          ⊗ₜ[k] (1 : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ))) •
          secondClass C Q D w succ_zero_val
            (secondHom C Q w lam hν hg hQ r * frontSecond C Q w lam hν hg hQ) := by
  have hF : frontSecond C Q w lam hν hg hQ * toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
      ((frame lam g (isGap_zero (j := (0 : Fin (l + 2))) rfl (redCons W))).unit hQ.toOther) =
      secondUnit C Q w succ_zero_val hν hg hQ (leadTriple lam hν W) *
        frontSecond C Q w lam hν hg hQ := by
    rw [secondUnit_mul_frontSecond, ← Canon.Stendhal.Placement.sum_idem, map_sum]
    refine (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
    rw [Stendhal.idem_frame]
    exact frontSecond_mul_e hν hg hQ W s
  rw [secondClass_idem succ_zero_val hν hg hQ, mul_assoc, hF, ← mul_assoc,
    secondHom_mul_secondUnit, mul_assoc]

end FloerLinks.Webster.CupFirst

end
