import Canon.FoamCategories.Webster.Proofs.CupCapClasses.BaseValue
import Canon.FoamCategories.Webster.Proofs.CupFirst.BesideProjective
import Canon.FoamCategories.Webster.Proofs.CupFirst.PositionFlip
import Canon.FoamCategories.Webster.Proofs.CupFirst.SecondRest

/-!
# The algebra above beside both boxes of a zigzag

When the boxes of the first two pairs of red strands have equal contents, the rows left by a cup
at the first and by one at the second place can be equal. Then an element above is a diagram
beside the box in front that passes the box behind and acts there as the same element.

## Main results

* `FloerLinks.Webster.CupFirst.exists_restBelow_pass`: the diagram beside both boxes.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple

variable {I : Type u} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {n : ℕ}
  {ls ls' : Fin n → I → ℕ} {ν ν' : Multiset I} (hls : ls = ls') (hν : ν = ν')

/-- A relabelled triple has the same word. -/
theorem word_relabelTriple (s : StendhalTriple ls ν) :
    (relabelTriple hls hν s).word = s.word := by
  subst hls hν
  rfl

/-- A dot in a position, relabelled. -/
theorem relabelEquiv_dotPos (p : ℕ) :
    relabelEquiv Q hls hν (dotPos Q ls p) = (dotPos Q ls' p : TensorProductAlgebra Q ls' ν') := by
  subst hls hν
  rfl

/-- A crossing in a position, relabelled. -/
theorem relabelEquiv_crossPos (p : ℕ) :
    relabelEquiv Q hls hν (crossPos Q ls p) =
      (crossPos Q ls' p : TensorProductAlgebra Q ls' ν') := by
  subst hls hν
  rfl

namespace CupFirst

open Canon.Stendhal (Triple RedAlgebra redUnit extParams)
open FloerLinks.Webster.Stendhal (frame insertBox)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {C : CartanDatum I} {D : ℕ} {w : List I} {l : ℕ} {lam : Fin (l + 3) → I → ℕ}
  {μ g : I →₀ ℕ} [Fintype I] [Fact (IsParameterPolynomials C Q)]
  {ν : Multiset I} (hν : Finsupp.toMultiset μ = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (l + 1)).succ)
  (hQ : IsParameterPolynomials C Q)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Nothing moves on a first red strand. -/
theorem dotPos_zero_and_crossPos_zero :
    (dotPos Q (lam ∘ gapSkip (0 : Fin (l + 2))) 0 :
        TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 2))) ν) = 0 ∧
      (crossPos Q (lam ∘ gapSkip (0 : Fin (l + 2))) 0 :
        TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 2))) ν) = 0 := by
  have key : ∀ a : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 2))) ν,
      (∀ t L, t.word = none :: L → a * TensorProductAlgebra.idem Q _ t = 0) → a = 0 :=
      fun a ha => by
    rw [← mul_one a, ← TensorProductAlgebra.sum_idem Q]
    refine (Finset.mul_sum _ _ _).trans (Finset.sum_eq_zero fun t _ => ?_)
    rcases h : t.word with _ | ⟨_ | i, L⟩
    · have := congrArg List.length h
      rw [StendhalTriple.length_word, List.length_nil] at this
      omega
    · exact ha t L h
    · rw [TensorProductAlgebra.idem_eq_zero_of_isViolated Q _
        ((isViolated_iff_word _).2 ⟨i, by rw [h]; rfl⟩), mul_zero]
  refine ⟨key _ fun t L h => ?_, key _ fun t L h => ?_⟩
  · rw [dotPos_mul_idem, StendhalAlgebra.xAt_eq_zero_of_red Q _ (by rw [h]; rfl), map_zero]
  · rcases L with _ | ⟨_ | i, L⟩
    · rw [crossPos_mul_idem, StendhalAlgebra.tauAt_eq_zero_of_le Q _ ?_, map_zero]
      have := congrArg List.length h
      rw [StendhalTriple.length_word] at this
      simpa using this.le
    · rw [crossPos_mul_idem, StendhalAlgebra.tauAt_eq_zero_of_red Q _ (by rw [h]; rfl)
        (by rw [h]; rfl), map_zero]
    · rw [← idem_swapPos_mul_crossPos, TensorProductAlgebra.idem_eq_zero_of_isViolated Q _
        ((isViolated_iff_word _).2 ⟨i, by rw [word_swapPos, h]; rfl⟩), zero_mul]

variable (Q w) in
/-- An element below the box in front, below the box behind. -/
abbrev toSecond (hc : capContent C w lam (0 : Fin (l + 2)) =
      capContent C w lam (0 : Fin (l + 1)).succ) :
    TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 2))) ≃ₐ[k]
      TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ) :=
  relabelEquiv Q rfl (congrArg (ν + ·) hc)

variable (hc : capContent C w lam (0 : Fin (l + 2)) = capContent C w lam (0 : Fin (l + 1)).succ)
  (he : lam ∘ gapSkip (0 : Fin (l + 2)) = lam ∘ gapSkip (0 : Fin (l + 1)).succ)

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- It keeps the diagrams. -/
theorem toSecond_toBelow (y : Canon.StendhalAlgebra hQ.toOther lam (μ + g)) :
    toSecond Q w hc (toBelow C Q w lam (0 : Fin (l + 2)) hν (hg.trans hc.symm) hQ y) =
      toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ y := by
  have key : ∀ {α β : Multiset I} (h : α = β) (hα : Finsupp.toMultiset (μ + g) = α)
      (hβ : Finsupp.toMultiset (μ + g) = β) z,
      relabelEquiv Q (rfl : lam = lam) h ((TensorProductAlgebra.otherEquiv hQ lam hα).symm z) =
        (TensorProductAlgebra.otherEquiv hQ lam hβ).symm z := by
    intro α β h hα hβ z
    subst h
    rfl
  exact key _ _ _ _

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The arrangements in front that begin with a red strand are among all in front. -/
theorem frontSecond_mul_frontSum :
    frontSecond C Q w lam hν hg hQ *
        toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ frontSum =
      frontSecond C Q w lam hν hg hQ := by
  rw [frontSecond, ← map_mul, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun W _ => ?_)
  have h := restValue_mul (P := hQ.toOther) (Lam := lam) (g := g)
    (Canon.KLR.e (extParams hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 2)))) (redCons W).toSeq)
    (redUnit hQ.toOther _ μ)
  rw [Canon.Stendhal.toSeq_mul_redUnit, Canon.Stendhal.toSeq_mul_redUnit, restValue_e,
    restValue_redUnit] at h
  exact h.symm

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Diagrams beside the box multiply above. -/
theorem topValue_mul (b b' : RedAlgebra hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 2))) μ) :
    topValue Q lam hν hQ (b * redUnit hQ.toOther _ μ * b') =
      topValue Q lam hν hQ b * topValue Q lam hν hQ b' := by
  simp only [topValue, LinearMap.comp_apply, AlgHom.toLinearMap_apply, cornerValue_mul, map_mul]

omit [Fintype I] in
/-- Two elements that pass, in a row. -/
theorem pass_mul {z a a' : TensorProductAlgebra Q lam (ν + capContent C w lam
      (0 : Fin (l + 1)).succ)}
    {x x' : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν}
    (h : secondClass C Q D w succ_zero_val (z * a) = (x ⊗ₜ[k] (1 : TensorProductAlgebra Q lam
      (ν + capContent C w lam (0 : Fin (l + 1)).succ))) • secondClass C Q D w succ_zero_val z)
    (h' : secondClass C Q D w succ_zero_val (z * a') = (x' ⊗ₜ[k] (1 : TensorProductAlgebra Q lam
      (ν + capContent C w lam (0 : Fin (l + 1)).succ))) • secondClass C Q D w succ_zero_val z) :
    secondClass C Q D w succ_zero_val (z * (a' * a)) = ((x' * x) ⊗ₜ[k]
      (1 : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ))) •
        secondClass C Q D w succ_zero_val z := by
  have hcomm : ∀ b : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ),
      ((1 : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ) ν) ⊗ₜ[k] b) *
        (x' ⊗ₜ[k] 1) = (x' ⊗ₜ[k] 1) * (1 ⊗ₜ[k] b) := fun b =>
    (tmul_mul_tmul_eq _ _ _ _).trans ((by rw [one_mul, mul_one, mul_one, one_mul] :
      ((1 * x') ⊗ₜ[k] (b * 1) : _ ⊗[k] _) = (x' * 1) ⊗ₜ[k] (1 * b)).trans
      (tmul_mul_tmul_eq _ _ _ _).symm)
  rw [← mul_assoc, secondClass_mul, h', smul_smul, hcomm, ← smul_smul, ← secondClass_mul, h,
    smul_smul]
  exact congrArg (· • _) ((tmul_mul_tmul_eq _ _ _ _).trans (by rw [one_mul]))

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- A triple with one more red strand is another behind a red one, or begins with a black one. -/
theorem exists_redCons_or (W : Triple μ (l + 1)) :
    (∃ W', redCons W' = W) ∨ ∃ i L, W.1 = some i :: L := by
  rcases h : W.1 with _ | ⟨_ | i, L⟩
  · simpa [h] using W.length_eq
  · refine Or.inl ⟨⟨L, ?_⟩, Canon.Stendhal.Triple.ext h.symm⟩
    have := W.2
    rwa [h, ← Multiset.cons_coe, Multiset.replicate_succ none l, Multiset.add_cons,
      Multiset.cons_inj_right] at this
  · exact Or.inr ⟨i, L, rfl⟩

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- A diagram beside the box in front, below the box behind. -/
theorem toSecond_restBelow
    (b : RedAlgebra hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 2))) μ) :
    toSecond Q w hc (restBelow C Q w lam hν (hg.trans hc.symm) hQ b) =
      toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ (restValue b) :=
  toSecond_toBelow hν hg hQ hc _

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The reflection fixes the arrangements in front of one. -/
theorem flip_toBelow_unit (W : Triple μ (l + 1)) :
    TensorProductAlgebra.flip Q lam (toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
      ((frame lam g (isGap_zero (j := (0 : Fin (l + 2))) rfl W)).unit hQ.toOther)) =
      toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ
        ((frame lam g (isGap_zero (j := (0 : Fin (l + 2))) rfl W)).unit hQ.toOther) := by
  rw [← Canon.Stendhal.Placement.sum_idem]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [FloerLinks.Webster.Stendhal.idem_frame, toBelow_apply, StendhalAlgebra.ofOther_e,
    TensorProductAlgebra.mk_idem, TensorProductAlgebra.flip_idem]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The reflection fixes the arrangements in front. -/
theorem flip_frontSum :
    TensorProductAlgebra.flip Q lam
      (toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ frontSum) =
      toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ frontSum := by
  simp only [frontSum, map_sum]
  exact Finset.sum_congr rfl fun W _ => flip_toBelow_unit hν hg hQ W

omit [Fintype I] in
/-- An arrangement above passes both boxes. -/
theorem exists_pass_e (W : Triple μ (l + 1)) :
    ∃ b, topValue Q lam hν hQ b = (TensorProductAlgebra.otherEquiv hQ _ hν).symm
        (Canon.TensorProductAlgebra.ofStendhal hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 2))) μ
          (Canon.StendhalAlgebra.e _ _ W)) ∧ ∀ r,
      secondClass C Q D w succ_zero_val (secondHom C Q w lam hν hg hQ r *
          frontSecond C Q w lam hν hg hQ * TensorProductAlgebra.flip Q lam
            (toSecond Q w hc (restBelow C Q w lam hν (hg.trans hc.symm) hQ b))) =
        (TensorProductAlgebra.flip Q _ (relabelEquiv Q he rfl
            ((TensorProductAlgebra.otherEquiv hQ _ hν).symm
              (Canon.TensorProductAlgebra.ofStendhal _ _ _ (Canon.StendhalAlgebra.e _ _ W)))) ⊗ₜ[k]
          (1 : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ))) •
          secondClass C Q D w succ_zero_val
            (secondHom C Q w lam hν hg hQ r * frontSecond C Q w lam hν hg hQ) := by
  rcases exists_redCons_or W with ⟨W, rfl⟩ | ⟨i, L, hL⟩
  · refine ⟨Canon.KLR.e _ (redCons W).toSeq, congrArg (fun y =>
      (TensorProductAlgebra.otherEquiv hQ _ hν).symm
        (Canon.TensorProductAlgebra.ofStendhal _ _ _ y))
        (cornerValue_e _), fun r => ?_⟩
    rw [otherEquiv_symm_ofStendhal, StendhalAlgebra.ofOther_e, TensorProductAlgebra.mk_idem,
      relabelEquiv_idem, TensorProductAlgebra.flip_idem,
      show relabelTriple he rfl ((tripleEquiv hν).symm (redCons W)) = (leadTriple lam hν W).1 from
        word_injective (by
          rw [word_relabelTriple, word_tripleEquiv_symm]
          exact (word_tripleEquiv_symm hν _).symm)]
    refine Eq.trans ?_ (secondClass_secondHom_mul_unit hν hg hQ r W)
    refine congrArg (fun y => secondClass C Q D w succ_zero_val (_ * y)) ?_
    rw [toSecond_restBelow hν hg hQ hc, restValue_e]
    exact flip_toBelow_unit hν hg hQ _
  · have h0 : Canon.TensorProductAlgebra.ofStendhal hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 2)))
        μ (Canon.StendhalAlgebra.e _ _ W) = 0 :=
      Canon.TensorProductAlgebra.e_eq_zero_of_isViolated _ _ ⟨i, L, hL⟩
    exact ⟨0, by rw [map_zero, h0, map_zero], fun r => by
      simp only [h0, map_zero, mul_zero, TensorProduct.zero_tmul, zero_smul]⟩

omit [Fintype I] in
/-- A dot above passes both boxes. -/
theorem exists_pass_x (p : ℕ) :
    ∃ b, topValue Q lam hν hQ b = (TensorProductAlgebra.otherEquiv hQ _ hν).symm
        (Canon.TensorProductAlgebra.ofStendhal hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 2))) μ
          (Canon.StendhalAlgebra.x _ _ μ p)) ∧ ∀ r,
      secondClass C Q D w succ_zero_val (secondHom C Q w lam hν hg hQ r *
          frontSecond C Q w lam hν hg hQ * TensorProductAlgebra.flip Q lam
            (toSecond Q w hc (restBelow C Q w lam hν (hg.trans hc.symm) hQ b))) =
        (TensorProductAlgebra.flip Q _ (relabelEquiv Q he rfl
            ((TensorProductAlgebra.otherEquiv hQ _ hν).symm
              (Canon.TensorProductAlgebra.ofStendhal _ _ _
                (Canon.StendhalAlgebra.x _ _ μ p)))) ⊗ₜ[k]
          (1 : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ))) •
          secondClass C Q D w succ_zero_val
            (secondHom C Q w lam hν hg hQ r * frontSecond C Q w lam hν hg hQ) := by
  have hflipF := flip_frontSum hν hg hQ
  have hx : (TensorProductAlgebra.otherEquiv hQ (lam ∘ gapSkip (0 : Fin (l + 2))) hν).symm
      (Canon.TensorProductAlgebra.ofStendhal _ _ _ (Canon.StendhalAlgebra.x hQ.toOther _ μ p)) =
      dotPos Q _ p := by
    rw [otherEquiv_symm_ofStendhal, StendhalAlgebra.ofOther_x]
    rfl
  rcases p with _ | p
  · refine ⟨0, ?_, fun r => ?_⟩
    · rw [map_zero, hx, dotPos_zero_and_crossPos_zero.1]
    · simp only [hx, dotPos_zero_and_crossPos_zero.1, map_zero, mul_zero,
        TensorProduct.zero_tmul, zero_smul]
  refine ⟨Canon.KLR.x _ _ (p + 1), congrArg (fun y =>
    (TensorProductAlgebra.otherEquiv hQ _ hν).symm (Canon.TensorProductAlgebra.ofStendhal _ _ _ y))
      (cornerValue_x _), fun r => ?_⟩
  rw [hx, relabelEquiv_dotPos, flip_dotPos]
  refine Eq.trans ?_ (secondClass_secondHom_mul_dotPos hν hg hQ r p)
  refine congrArg (secondClass C Q D w succ_zero_val) ?_
  rw [toSecond_restBelow hν hg hQ hc, restValue_x,
    map_mul (toBelow C Q w lam _ hν hg hQ), TensorProductAlgebra.flip_mul, hflipF,
    ← mul_assoc, mul_assoc (secondHom C Q w lam hν hg hQ r), frontSecond_mul_frontSum,
    toBelow_apply, StendhalAlgebra.ofOther_x]
  exact congrArg (_ * ·) (flip_dotPos _)

omit [Fintype I] in
/-- A crossing above passes both boxes. -/
theorem exists_pass_tau (p : ℕ) :
    ∃ b, topValue Q lam hν hQ b = (TensorProductAlgebra.otherEquiv hQ _ hν).symm
        (Canon.TensorProductAlgebra.ofStendhal hQ.toOther (lam ∘ gapSkip (0 : Fin (l + 2))) μ
          (Canon.StendhalAlgebra.tau _ _ μ p)) ∧ ∀ r,
      secondClass C Q D w succ_zero_val (secondHom C Q w lam hν hg hQ r *
          frontSecond C Q w lam hν hg hQ * TensorProductAlgebra.flip Q lam
            (toSecond Q w hc (restBelow C Q w lam hν (hg.trans hc.symm) hQ b))) =
        (TensorProductAlgebra.flip Q _ (relabelEquiv Q he rfl
            ((TensorProductAlgebra.otherEquiv hQ _ hν).symm
              (Canon.TensorProductAlgebra.ofStendhal _ _ _
                (Canon.StendhalAlgebra.tau _ _ μ p)))) ⊗ₜ[k]
          (1 : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ))) •
          secondClass C Q D w succ_zero_val
            (secondHom C Q w lam hν hg hQ r * frontSecond C Q w lam hν hg hQ) := by
  have hflipF := flip_frontSum hν hg hQ
  have hx : (TensorProductAlgebra.otherEquiv hQ (lam ∘ gapSkip (0 : Fin (l + 2))) hν).symm
      (Canon.TensorProductAlgebra.ofStendhal _ _ _ (Canon.StendhalAlgebra.tau hQ.toOther _ μ p)) =
      crossPos Q _ p := by
    rw [otherEquiv_symm_ofStendhal, StendhalAlgebra.ofOther_tau]
    rfl
  rcases p with _ | p
  · refine ⟨0, ?_, fun r => ?_⟩
    · rw [map_zero, hx, dotPos_zero_and_crossPos_zero.2]
    · simp only [hx, dotPos_zero_and_crossPos_zero.2, map_zero, mul_zero,
        TensorProduct.zero_tmul, zero_smul]
  refine ⟨Canon.KLR.tau _ _ (p + 1), congrArg (fun y =>
    (TensorProductAlgebra.otherEquiv hQ _ hν).symm (Canon.TensorProductAlgebra.ofStendhal _ _ _ y))
      (cornerValue_tau _), fun r => ?_⟩
  rw [hx, relabelEquiv_crossPos, flip_crossPos]
  refine Eq.trans ?_ (secondClass_secondHom_mul_crossPos hν hg hQ r p)
  refine congrArg (secondClass C Q D w succ_zero_val) ?_
  rw [toSecond_restBelow hν hg hQ hc, restValue_tau, tau_mul_sum_frame_unit, ← mul_assoc,
    frontSum_mul_frontSum,
    ← tau_mul_sum_frame_unit,
    map_mul (toBelow C Q w lam _ hν hg hQ), TensorProductAlgebra.flip_mul, hflipF,
    ← mul_assoc, mul_assoc (secondHom C Q w lam hν hg hQ r), frontSecond_mul_frontSum,
    toBelow_apply, StendhalAlgebra.ofOther_tau]
  exact congrArg (_ * ·) (flip_crossPos _)

omit [Fintype I] in
/-- **An element above passes both boxes.** -/
theorem exists_restBelow_pass (x : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (l + 2))) ν) :
    ∃ b, topValue Q lam hν hQ b = x ∧ ∀ r,
      secondClass C Q D w succ_zero_val (secondHom C Q w lam hν hg hQ r *
          frontSecond C Q w lam hν hg hQ * TensorProductAlgebra.flip Q lam
            (toSecond Q w hc (restBelow C Q w lam hν (hg.trans hc.symm) hQ b))) =
        (TensorProductAlgebra.flip Q _ (relabelEquiv Q he rfl x) ⊗ₜ[k]
          (1 : TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ))) •
          secondClass C Q D w succ_zero_val
            (secondHom C Q w lam hν hg hQ r * frontSecond C Q w lam hν hg hQ) := by
  obtain ⟨v, rfl⟩ := ((TensorProductAlgebra.otherEquiv hQ _ hν).symm.surjective.comp
    (Canon.TensorProductAlgebra.ofStendhal_surjective hQ.toOther
      (lam ∘ gapSkip (0 : Fin (l + 2))))) x
  simp only [Function.comp_apply]
  have hflipF := flip_frontSum hν hg hQ
  have hU : toSecond Q w hc (∑ t, frontUnit hν (hg.trans hc.symm) hQ t) =
      toBelow C Q w lam (0 : Fin (l + 1)).succ hν hg hQ frontSum := by
    rw [← restBelow_redUnit, toSecond_restBelow hν hg hQ hc, restValue_redUnit]
  induction v using Canon.StendhalAlgebra.induction with
  | algebraMap c =>
    refine ⟨c • redUnit hQ.toOther _ μ, ?_, fun r => ?_⟩
    · simp only [map_smul, topValue, LinearMap.comp_apply, cornerValue_redUnit,
        AlgHom.toLinearMap_apply, map_one, Algebra.algebraMap_eq_smul_one]
    · have h1 : TensorProductAlgebra.flip Q (lam ∘ gapSkip (0 : Fin (l + 1)).succ)
          (1 : TensorProductAlgebra Q _ ν) = 1 := by
        rw [TensorProductAlgebra.flip_apply, map_one, MulOpposite.unop_one]
      rw [map_smul (restBelow C Q w lam hν (hg.trans hc.symm) hQ), restBelow_redUnit, map_smul,
        map_smul, hU, hflipF, mul_smul_comm, mul_assoc, frontSecond_mul_frontSum, map_smul,
        AlgHom.commutes, AlgEquiv.commutes, AlgEquiv.commutes,
        Algebra.algebraMap_eq_smul_one (R := k), map_smul, h1, ← TensorProduct.smul_tmul',
        smul_assoc]
      exact congrArg (c • ·) (one_smul _ _).symm
  | add v v' hv hv' =>
    obtain ⟨b, hb, hp⟩ := hv
    obtain ⟨b', hb', hp'⟩ := hv'
    refine ⟨b + b', by rw [map_add, hb, hb', map_add, map_add], fun r => ?_⟩
    simp only [map_add, mul_add, TensorProduct.add_tmul, add_smul, hp, hp']
  | mul v v' hv hv' =>
    obtain ⟨b, hb, hp⟩ := hv
    obtain ⟨b', hb', hp'⟩ := hv'
    refine ⟨b * redUnit hQ.toOther _ μ * b', ?_, fun r => ?_⟩
    · rw [topValue_mul, hb, hb', map_mul, map_mul]
    · rw [restBelow_mul, map_mul (toSecond Q w hc), TensorProductAlgebra.flip_mul]
      refine (pass_mul (hp r) (hp' r)).trans (congrArg (fun y => (y ⊗ₜ[k] (1 :
        TensorProductAlgebra Q lam (ν + capContent C w lam (0 : Fin (l + 1)).succ))) • _) ?_)
      rw [← TensorProductAlgebra.flip_mul, ← map_mul (relabelEquiv Q he rfl),
        ← map_mul (TensorProductAlgebra.otherEquiv hQ _ hν).symm, ← map_mul]
  | e W => exact exists_pass_e hν hg hQ hc he W
  | x p => exact exists_pass_x hν hg hQ hc he p
  | tau p => exact exists_pass_tau hν hg hQ hc he p

end CupFirst

end FloerLinks.Webster

end
