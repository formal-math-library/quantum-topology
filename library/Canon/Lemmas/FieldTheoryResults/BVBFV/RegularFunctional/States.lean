/-
The space of states as the formal span of the regular functionals.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.StateSums
import Canon.Lemmas.StatementNotions.BVBFV.ProductSeries.SlotSeries
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional.Existence
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional.Letters
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional.Regular
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional.ResidualCoordinates
import Canon.Lemmas.FieldTheoryResults.BVBFV.RegularFunctional.Words
import Mathlib.Data.Set.Finite.List

/-!
# States are formal sums of regular functionals

The source defines the states as the span of the regular functionals: linear combinations of
integrals of products of composite fields over configurations of points.  The space of states of
the library is this span, completed: a functional is a state exactly when each of its components is
a Laurent series in `ħ` whose coefficients are regular functionals.

## Main results

* `FieldTheoryResults.BVBFV.sum_expressionValue`: a functional as a sum of integral expressions.
* `FieldTheoryResults.BVBFV.mem_stateSpace_iff_isFormalSum`: **the states are the formal sums of regular
  functionals.**
* `FieldTheoryResults.BVBFV.isRegularState_iff_isFormalSum`: the same for regular functionals.
* `FieldTheoryResults.BVBFV.exists_mem_stateSpace_smul_iff`: the same with a constant factor of all states.
-/

open Function
open scoped Manifold ContDiff
open _root_.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- The numbers of variables and letters are at most the weight. -/
theorem le_toNat_of_listWeight {r : List ((Bool × ι × ρ) × ℝ)} {k : ℕ} {c : Fin k → WordKind ι}
    {q : Fin k → ℕ} {β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))} {w : ℤ}
    (h : listWeight (ρ := ρ) (deg := deg) (variableList r (fun a => (c a).inDegree (q a)) β) = w) :
    r.length ≤ w.toNat ∧ k ≤ w.toNat ∧ ∀ a, (c a).2.1.length ≤ w.toNat := by
  rw [listWeight_variableList] at h
  have h1 : ∀ a, 1 ≤ (c a).2.1.length := fun a => List.length_pos_iff.2 (c a).2.2
  have h2 : k ≤ ∑ a, (c a).2.1.length := by
    simpa using Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h1 a
  have h3 : ∀ a, (c a).2.1.length ≤ ∑ a, (c a).2.1.length := fun a =>
    Finset.single_le_sum (f := fun a => (c a).2.1.length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)
  have h4 : ((r.length + ∑ a, (c a).2.1.length : ℕ) : ℤ) = w := by
    rw [← h]
    push_cast
    rfl
  refine ⟨by omega, by omega, fun a => ?_⟩
  have := h3 a
  omega

variable [T2Space N] [CompactSpace N]

variable {oN : Manifold.Orientation (𝓡 n) N} {k : ℕ}

/-- The value of a term as that of its form. -/
theorem value_eq_weight_mul (t : ConfigurationTerm n N k) (c : Fin k → WordKind ι)
    (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    t.value oN c q β = t.weight * placedValue oN t.place t.kernel c q β := by
  rw [ConfigurationTerm.value, mul_assoc]
  rfl

/-- The value sees the lengths of the words only. -/
theorem placedValue_words {m d : ℕ} (place : Fin k → Fin m)
    (L : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) (s : Fin k → Bool)
    (J J' : Fin k → {I : List ι // I ≠ []}) (h : ∀ a, (J a).1.length = (J' a).1.length)
    (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart (WordKind.inDegree (s a, J a) (q a))) :
    placedValue oN place L (fun a => (s a, J a)) q β =
      placedValue oN place L (fun a => (s a, J' a)) q β := by
  simp only [placedValue, h]

/-- The terms of a functional at all words of the slots, weighted by the words of the fields. -/
theorem sum_wordWeight_mul_placedValue [Finite ι]
    {F : List (compositeSpace n N ι ρ aPart deg).Point → ℂ} (hF : IsLetterSymmetric F)
    (T : Finset {I : List ι // I ≠ []}) (r : List ((Bool × ι × ρ) × ℝ))
    (ts : (Fin k → Bool) → (Fin k → T) → List (ConfigurationTerm n N k))
    (hts : ∀ s J q β, F (variableList r (fun a => WordKind.inDegree (s a, (J a).1) (q a)) β) =
      ((ts s J).map fun t => t.value oN (fun a => (s a, (J a).1)) q β).sum)
    (c : Fin k → WordKind ι)
    (hT : ∀ a (J : {I : List ι // I ≠ []}), J.1.length = (c a).2.1.length → J ∈ T)
    (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    ∑ s : Fin k → Bool, ∑ J : Fin k → T, ((ts s J).map fun t => t.weight *
      ((∏ a, wordWeight n (s a) (J a).1.1.get (c a)) *
        placedValue oN t.place t.kernel c q β)).sum =
      F (variableList r (fun a => (c a).inDegree (q a)) β) := by
  rw [Fintype.sum_eq_single fun a => (c a).1, map_variableList_eq_sum_words hF T r c hT q β]
  · refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h : ∀ a, (J a).1.1.length = (c a).2.1.length
    · refine Eq.trans ?_ (congrArg (_ * ·) (hts (fun a => (c a).1) J q β).symm)
      rw [← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
      rw [value_eq_weight_mul, mul_left_comm, placedValue_words t.place t.kernel (fun a => (c a).1)
        (fun a => (J a).1) (fun a => (c a).2) h q β]
    · push Not at h
      obtain ⟨a, ha⟩ := h
      have h0 : ∏ a, wordWeight n (c a).1 (J a).1.1.get (c a) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a) (wordWeight_eq_zero _ _ fun h => ha (by
          simpa using h.2.symm))
      simp [h0]
  · intro s hs
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hs
    refine Finset.sum_eq_zero fun J _ => ?_
    have h0 : ∏ a, wordWeight n (s a) (J a).1.1.get (c a) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (wordWeight_eq_zero _ _ fun h => ha h.1.symm)
    simp [h0]

/-- **The expressions with the terms of a functional as forms add up to it.** -/
theorem sum_expressionValue [Finite ι]
    {F : List (compositeSpace n N ι ρ aPart deg).Point → ℂ}
    (hF : F ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) ℂ) (hF' : IsLetterSymmetric F)
    (T : Finset {I : List ι // I ≠ []}) (r : List ((Bool × ι × ρ) × ℝ))
    (ts : (Fin k → Bool) → (Fin k → T) → List (ConfigurationTerm n N k))
    (hts : ∀ s J q β, F (variableList r (fun a => WordKind.inDegree (s a, (J a).1) (q a)) β) =
      ((ts s J).map fun t => t.value oN (fun a => (s a, (J a).1)) q β).sum)
    (c : Fin k → WordKind ι)
    (hT : ∀ a (J : {I : List ι // I ≠ []}), J.1.length = (c a).2.1.length → J ∈ T)
    (q : Fin k → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    ∑ s : Fin k → Bool, ∑ J : Fin k → T, ((ts s J).map fun t => t.weight *
      expressionValue oN (fun a => (s a, (J a).1)) t.place t.kernel c q β).sum =
      (k.factorial : ℂ) * F (variableList r (fun a => (c a).inDegree (q a)) β) := by
  have hlist : ∀ (l : List (ConfigurationTerm n N k))
      (g : Equiv.Perm (Fin k) → ConfigurationTerm n N k → ℂ),
      (l.map fun t => ∑ π, g π t).sum = ∑ π, (l.map (g π)).sum := fun l g => by
    induction l with
    | nil => simp
    | cons t l ih => simp [ih, Finset.sum_add_distrib]
  have hsum : ∀ s J, ((ts s J).map fun t => t.weight *
      expressionValue oN (fun a => (s a, (J a).1)) t.place t.kernel c q β).sum =
      ∑ π : Equiv.Perm (Fin k), (((permutationExponent π fun b =>
        compositeDegree n (c b).1 (c b).2.1.length - (q b : ℤ)).negOnePow : ℤˣ) : ℤ) *
          ((ts s J).map fun t => t.weight *
            ((∏ a, wordWeight n (s a) (J a).1.1.get (c (π.symm a))) *
              placedValue oN t.place t.kernel (fun a => c (π.symm a)) (fun a => q (π.symm a))
                fun a => β (π.symm a))).sum := fun s J => by
    simp only [expressionValue, Finset.mul_sum, mul_left_comm (ConfigurationTerm.weight _)]
    rw [hlist]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun t _ => mul_assoc _ _ _)
  simp only [hsum]
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm, Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have hterm : ∀ π : Equiv.Perm (Fin k), (((permutationExponent π fun b =>
        compositeDegree n (c b).1 (c b).2.1.length - (q b : ℤ)).negOnePow : ℤˣ) : ℤ) *
          (∑ s : Fin k → Bool, ∑ J : Fin k → T, ((ts s J).map fun t => t.weight *
            ((∏ a, wordWeight n (s a) (J a).1.1.get (c (π.symm a))) *
              placedValue oN t.place t.kernel (fun a => c (π.symm a)) (fun a => q (π.symm a))
                fun a => β (π.symm a))).sum) =
      F (variableList r (fun a => (c a).inDegree (q a)) β) := fun π => by
    rw [sum_wordWeight_mul_placedValue hF' T r ts hts (fun a => c (π.symm a))
      (fun a => hT (π.symm a)) (fun a => q (π.symm a)) fun a => β (π.symm a)]
    have h := apply_ofFn_eq_permutation (W := compositeSpace n N ι ρ aPart deg) (R := ℂ)
      (fun l => F (r.map residualVariable ++ l))
      (fun pre post x y => by
        have h := hF.2.2 (r.map residualVariable ++ pre) post x y
        simpa only [List.append_assoc] using h)
      (fun a => ⟨Sum.inr ((c a).inDegree (q a)), β a⟩) π
    exact h.symm
  rw [Finset.sum_congr rfl fun π _ => hterm π, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- **A state is a formal sum of regular functionals.**  In each weight finitely many monomials in
the residual coordinates and words of fields occur. -/
theorem isFormalSum_of_mem_stateSpace [Finite ι] [Finite ρ]
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hF : F ∈ stateSpace ι aPart ρ deg oN) :
    IsFormalSum (regularFunctionals ι ρ aPart deg oN) F := by
  classical
  intro w
  set B := w.toNat with hB
  have hfin : {I : {I : List ι // I ≠ []} | I.1.length ≤ B}.Finite :=
    (List.finite_length_le ι B).preimage Subtype.val_injective.injOn
  let T : Finset {I : List ι // I ≠ []} := hfin.toFinset
  have hT : ∀ I : {I : List ι // I ≠ []}, I.1.length ≤ B → I ∈ T := fun I h =>
    hfin.mem_toFinset.2 h
  choose M hM E s hE hexp using fun j : ℕ =>
    exists_residual_expansion (n := n) (N := N) (ι := ι) (ρ := ρ) (aPart := aPart) (deg := deg) j
  obtain ⟨hF₁, hF₂, hF₃⟩ := hF
  -- the lower bounds and the terms of the components
  choose e₀ he₀ using fun (j : ℕ) (μ : M j) (k : ℕ) (σ : Fin k → Bool) (J : Fin k → T) =>
    (hF₃ ((s j μ).map fun i => (i, (1 : ℝ))) k (fun a => (σ a, (J a).1))).1
  choose ts hts using fun (j : ℕ) (μ : M j) (k : ℕ) (σ : Fin k → Bool) (J : Fin k → T) =>
    (hF₃ ((s j μ).map fun i => (i, (1 : ℝ))) k (fun a => (σ a, (J a).1))).2
  choose Φ hΦ using fun (j : ℕ) (μ : M j) (k : ℕ) (σ : Fin k → Bool) (J : Fin k → T)
    (t : ConfigurationTerm n N k) => exists_isExpression oN (hE j μ).1 (hE j μ).2.1
      (fun a => (σ a, (J a).1)) t.place (isLogForm_of_isSmoothOnCompactification t.isSmooth)
  -- one lower bound for all of them
  obtain ⟨b, hb⟩ : ∃ b : ℤ, ∀ j ∈ Finset.range (B + 1), ∀ μ, ∀ k ∈ Finset.range (B + 1), ∀ σ J,
      b ≤ e₀ j μ k σ J := by
    obtain ⟨b, hb⟩ := (Set.finite_range fun x : Σ j : Fin (B + 1), Σ _ : M j,
      Σ k : Fin (B + 1), (Fin k → Bool) × (Fin k → T) =>
        e₀ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).bddBelow
    exact ⟨b, fun j hj μ k hk σ J =>
      hb ⟨⟨⟨j, Finset.mem_range.1 hj⟩, μ, ⟨k, Finset.mem_range.1 hk⟩, σ, J⟩, rfl⟩⟩
  have hcoeff : ∀ e, (fun l => (F l).coeff e) ∈
      formalFunctions (compositeSpace n N ι ρ aPart deg) ℂ :=
    StatementNotions.BVBFV.coeff_mem_formalFunctionals hF₁
  have hletter : ∀ e, IsLetterSymmetric fun l => (F l).coeff e :=
    fun e pre post inA u v a b q α => by
      simp only [hF₂ pre post inA u v a b q α, QuantisationTheory.BVBFV.coeff_koszulSign_mul]
  have hval : ∀ e r {k : ℕ} (c : Fin k → WordKind ι) (q : Fin k → ℕ)
      (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))),
      (F (variableList r (fun a => (c a).inDegree (q a)) β)).coeff e =
        ∑ μ : M r.length, E r.length μ (r.map residualVariable) *
          orderCoefficient F ((s r.length μ).map fun i => (i, (1 : ℝ))) c e q β :=
    fun e r k c q β => by
      refine (hexp r.length _ (hcoeff e) r
        (List.ofFn fun a => ⟨Sum.inr ((c a).inDegree (q a)), β a⟩) rfl).trans
          (Finset.sum_congr rfl fun μ _ => ?_)
      rw [orderCoefficient, variableList, List.map_map]
      rfl
  refine ⟨b, fun e => ?_⟩
  by_cases he : e < b
  · refine ⟨0, Submodule.zero_mem _, fun _ => rfl, fun l hl => ?_⟩
    refine eq_zero_of_variableList (F := fun l => (F l).coeff e) (hcoeff e).2.2
      (fun r k c q β hw => ?_) l hl
    obtain ⟨hr, hk, hc⟩ := le_toNat_of_listWeight hw
    refine (hval e r c q β).trans (Finset.sum_eq_zero fun μ _ => mul_eq_zero_of_right _ ?_)
    exact he₀ r.length μ k (fun a => (c a).1) (fun a => ⟨(c a).2, hT _ (hc a)⟩) e
      (he.trans_le (hb _ (Finset.mem_range.2 (by omega)) _ _ (Finset.mem_range.2 (by omega)) _ _))
      q β
  · refine ⟨∑ j ∈ Finset.range (B + 1), ∑ μ : M j, ∑ k ∈ Finset.range (B + 1),
      ∑ σ : Fin k → Bool, ∑ J : Fin k → T, (k.factorial : ℂ)⁻¹ •
        ((ts j μ k σ J e).map fun t => t.weight • Φ j μ k σ J t).sum, ?_, fun h => absurd h he,
      fun l hl => ?_⟩
    · refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun μ _ => Submodule.sum_mem _
        fun k _ => Submodule.sum_mem _ fun σ _ => Submodule.sum_mem _ fun J _ =>
          Submodule.smul_mem _ _ (list_sum_mem fun x hx => ?_)
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨_, _, _, _, _, _, _, t.isSmooth, hΦ j μ k σ J t⟩)
    · set G := ∑ j ∈ Finset.range (B + 1), ∑ μ : M j, ∑ k ∈ Finset.range (B + 1),
        ∑ σ : Fin k → Bool, ∑ J : Fin k → T, (k.factorial : ℂ)⁻¹ •
          ((ts j μ k σ J e).map fun t => t.weight • Φ j μ k σ J t).sum with hG
      have hGm : G ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) ℂ := by
        refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun μ _ => Submodule.sum_mem _
          fun k _ => Submodule.sum_mem _ fun σ _ => Submodule.sum_mem _ fun J _ =>
            Submodule.smul_mem _ _ (list_sum_mem fun x hx => ?_)
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
        exact Submodule.smul_mem _ _ (hΦ j μ k σ J t).1
      refine sub_eq_zero.1 (eq_zero_of_variableList (F := (fun l => (F l).coeff e) - G)
        (Submodule.sub_mem _ (hcoeff e) hGm).2.2 (fun r k c q β hw => ?_) l hl)
      obtain ⟨hr, hk, hc⟩ := le_toNat_of_listWeight hw
      refine sub_eq_zero.2 ((hval e r c q β).trans ?_)
      have happ : ∀ {k' : ℕ} (L : List (ConfigurationTerm n N k')) (f : ConfigurationTerm n N k' →
          List (compositeSpace n N ι ρ aPart deg).Point → ℂ) (l), (L.map f).sum l =
            (L.map fun t => f t l).sum := fun L f l => by
        induction L with
        | nil => rfl
        | cons t L ih => simp [ih]
      have hE0 : ∀ j ≠ r.length, ∀ μ, E j μ (r.map residualVariable) = 0 := fun j hj μ =>
        (hE j μ).2.2.2 _ (by rw [List.length_map]; exact fun h => hj h.symm)
      have hX0 : ∀ k' ≠ k, ∀ (σ : Fin k' → Bool) (J : Fin k' → T) (t : ConfigurationTerm n N k'),
          expressionValue oN (fun a => (σ a, (J a).1)) t.place t.kernel c q β = 0 :=
        fun k' hk' σ J t => by
          have : IsEmpty (Fin k ≃ Fin k') :=
            ⟨fun π => hk' (by simpa using (Fintype.card_congr π).symm)⟩
          exact Fintype.sum_empty _
      rw [hG]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, happ, (hΦ _ _ _ _ _ _).2 r c q β]
      rw [Finset.sum_eq_single_of_mem r.length (Finset.mem_range.2 (by omega)) fun j _ hj => by
        simp [hE0 j hj]]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 (by omega)) fun k' _ hk' => by
        simp [hX0 k' hk']]
      have h := sum_expressionValue (hcoeff e) (hletter e) T
        ((s r.length μ).map fun i => (i, (1 : ℝ))) (fun σ J => ts r.length μ k σ J e)
        (fun σ J q β => hts r.length μ k σ J e q β) c
        (fun a J hJ => hT J (hJ.trans_le (hc a))) q β
      have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
      simp only [mul_left_comm (ConfigurationTerm.weight _), List.sum_map_mul_left,
        mul_left_comm (k.factorial : ℂ)⁻¹, ← Finset.mul_sum]
      rw [h, ← mul_assoc (k.factorial : ℂ)⁻¹, inv_mul_cancel₀ hk0, one_mul]
      rfl

/-- Regular functionals are formal functionals, symmetric in the letters, with regular values. -/
theorem of_mem_regularFunctionals {H : List (compositeSpace n N ι ρ aPart deg).Point → ℂ}
    (hH : H ∈ regularFunctionals ι ρ aPart deg oN) :
    H ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) ℂ ∧ IsLetterSymmetric H ∧
      ∀ (r : List ((Bool × ι × ρ) × ℝ)) {k : ℕ} (c : Fin k → WordKind ι),
        IsConfigurationSum oN c fun q β =>
          H (variableList r (fun a => (c a).inDegree (q a)) β) := by
  induction hH using Submodule.span_induction with
  | mem H h =>
    obtain ⟨E, k, m, d, I, place, L, hL, h⟩ := h
    exact ⟨h.1, h.isLetterSymmetric, h.isConfigurationSum (.smooth hL)⟩
  | zero =>
    exact ⟨Submodule.zero_mem _, fun _ _ _ _ _ _ _ _ _ => by simp,
      fun r k c => isConfigurationSum_zero oN c⟩
  | add H K _ _ hH hK =>
    exact ⟨Submodule.add_mem _ hH.1 hK.1, fun pre post inA u v a b q α => by
      simp only [Pi.add_apply, hH.2.1 pre post inA u v a b q α, hK.2.1 pre post inA u v a b q α,
        mul_add], fun r k c => (hH.2.2 r c).add (hK.2.2 r c)⟩
  | smul z H _ hH =>
    exact ⟨Submodule.smul_mem _ z hH.1, fun pre post inA u v a b q α => by
      simp only [Pi.smul_apply, smul_eq_mul, hH.2.1 pre post inA u v a b q α, mul_left_comm],
      fun r k c => (hH.2.2 r c).const_mul z⟩

/-- **A formal sum of regular functionals is a state.** -/
theorem mem_stateSpace_of_isFormalSum
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hF : IsFormalSum (regularFunctionals ι ρ aPart deg oN) F) :
    F ∈ stateSpace ι aPart ρ deg oN := by
  choose e₀ G hG hG₀ hGF using hF
  have hw : ∀ (pre post : List (compositeSpace n N ι ρ aPart deg).Point) i
      (v v' : (compositeSpace n N ι ρ aPart deg).space i),
      listWeight (pre ++ ⟨i, v⟩ :: post) = listWeight (pre ++ ⟨i, v'⟩ :: post) :=
    fun pre post i v v' => by simp [listWeight]
  refine ⟨⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩,
    fun pre post inA u v a b q α => ?_, fun r k c => ?_⟩
  · ext e
    rw [HahnSeries.coeff_add, hGF _ e _ rfl, hGF _ e _ (hw pre post i v (v + v')),
      hGF _ e _ (hw pre post i v' (v + v'))]
    exact (of_mem_regularFunctionals (hG _ e)).1.1 pre post i v v'
  · ext e
    rw [Algebra.smul_def, PointFunctional.algebraMap_eq_single, HahnSeries.coeff_single_zero_mul,
      hGF _ e _ rfl, hGF _ e _ (hw pre post i v (c • v))]
    exact ((of_mem_regularFunctionals (hG _ e)).1.2.1 pre post i c v).trans (Algebra.smul_def c _)
  · ext e
    rw [QuantisationTheory.BVBFV.coeff_koszulSign_mul, hGF _ e _ rfl,
      hGF (listWeight (pre ++ x :: y :: post)) e (pre ++ y :: x :: post) (by
        simp only [listWeight, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        ring)]
    exact (of_mem_regularFunctionals (hG _ e)).1.2.2 pre post x y
  · ext e
    rw [QuantisationTheory.BVBFV.coeff_koszulSign_mul, hGF _ e _ rfl,
      hGF (listWeight (pre ++ ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, by simp⟩, q), α⟩ :: post)) e
        (pre ++ ⟨Sum.inr (inA, ⟨u ++ b :: a :: v, by simp⟩, q), α⟩ :: post) (by simp [listWeight])]
    exact (of_mem_regularFunctionals (hG _ e)).2.1 pre post inA u v a b q α
  · set w : ℤ := r.length + ∑ a, ((c a).2.1.length : ℤ)
    have h : ∀ e, orderCoefficient F r c e =
        fun q β => G w e (variableList r (fun a => (c a).inDegree (q a)) β) := fun e =>
      funext fun q => funext fun β => hGF w e _ (listWeight_variableList r c q β)
    refine ⟨⟨e₀ w, fun e he q β => ?_⟩, fun e => ?_⟩
    · rw [h, hG₀ w e he]
      rfl
    · rw [h]
      exact (of_mem_regularFunctionals (hG w e)).2.2 r c

/-- **The space of states is the formal span of the regular functionals.** -/
theorem mem_stateSpace_iff_isFormalSum [Finite ι] [Finite ρ]
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ} :
    F ∈ stateSpace ι aPart ρ deg oN ↔
      IsFormalSum (regularFunctionals ι ρ aPart deg oN) F :=
  ⟨isFormalSum_of_mem_stateSpace, mem_stateSpace_of_isFormalSum⟩

/-- A formal functional that is symmetric in the letters of composite fields is **regular** exactly
if it is a formal sum of regular functionals. -/
theorem isRegularState_iff_isFormalSum [Finite ι] [Finite ρ]
    {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) (LaurentSeries ℂ))
    (hs : IsLetterSymmetric F) :
    IsRegularState oN F ↔ IsFormalSum (regularFunctionals ι ρ aPart deg oN) F :=
  ⟨fun h => mem_stateSpace_iff_isFormalSum.1 ⟨hF, hs, h⟩,
    fun h => (mem_stateSpace_iff_isFormalSum.2 h).2.2⟩

/-- **The states times a constant factor `T`**, such as the half-density `T_M` of a manifold, are
the formal sums of regular functionals times this factor. -/
theorem exists_mem_stateSpace_smul_iff [Finite ι] [Finite ρ] {V : Type*} [AddCommGroup V]
    [Module (LaurentSeries ℂ) V] (T : V)
    (Ψ : List (compositeSpace n N ι ρ aPart deg).Point → V) :
    (∃ F ∈ stateSpace ι aPart ρ deg oN, Ψ = fun l => F l • T) ↔
      ∃ F, IsFormalSum (regularFunctionals ι ρ aPart deg oN) F ∧ Ψ = fun l => F l • T := by
  simp only [mem_stateSpace_iff_isFormalSum]

end FieldTheoryResults.BVBFV
