/-
The pairing along a seam and BV pushforwards of the residual fields of the second piece.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Combination
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Slot

/-!
# Pushing forward the second piece after pairing along a seam

The residual fields of the second of two pieces are integrated out, with those of the first one as
spectators.  This may be done before or after the two functionals are paired along the seam.

## Main results

* `BVBFV.isFieldIntegral_combination`: the pairing commutes with finite combinations of values.
* `BVBFV.isSeriesExpectation_seamPairing_right`: it commutes with Gaussian averages.
* `FieldTheoryResults.BVBFV.isSeriesPushforward_seamPairing_right`: **the BV pushforward of the pairing is the
  pairing of the BV pushforward.**
* `FieldTheoryResults.BVBFV.ResidualSpace.IsState.isSeriesPushforward_seamPairing_right`: the same for states.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set
open scoped Manifold ContDiff Classical
open FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M}

section Slot

variable {ι ρ₁ ρ₁' ρ₂ : Type} [Fintype ι] [Fintype ρ₁] [Fintype ρ₂]
  {deg₁ : ρ₁ → ℕ} {deg₁' : ρ₁' → ℕ} {deg₂ : ρ₂ → ℕ} {m : ℕ} {de : Fin m → ℤ}

/-- The restriction of functionals of the second piece to a frame, with those of the first piece as
spectators. -/
abbrev rightFibreMap (M : PolarisedManifold n) (deg₁ : ρ₁ → ℕ) (deg₁' : ρ₁' → ℕ) (deg₂ : ρ₂ → ℕ)
    (de : Fin m → ℤ) (e : Fin m → Bool × ι × ρ₁ → ℝ) (A : Bool × ι × ρ₁' → Bool × ι × ρ₁ → ℝ) :=
  FieldTheoryResults.BVBFV.fibreMap n M.aPart (Sum.elim deg₂ deg₁) (Sum.elim deg₂ deg₁') de
    (fun r => extendVector (Equiv.sumComm ρ₁ ρ₂) (e r))
    (extendMatrix (Equiv.sumComm ρ₁ ρ₂) (Equiv.sumComm ρ₁' ρ₂) A)

variable {e : Fin m → Bool × ι × ρ₁ → ℝ} {A : Bool × ι × ρ₁' → Bool × ι × ρ₁ → ℝ}

/-- The images of a variable of the second piece, or of a line. -/
theorem sum_apply_rightOuter
    {g : (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point → StateRing}
    (hg : ∀ i, g ⟨i, 0⟩ = 0)
    (x : ((compositeSpace n M₁.N ι ρ₁' M₁.aPart deg₁').prod (lineSpace de)).Point) :
    (((rightFibreMap M deg₁ deg₁' deg₂ de e A).apply (mapLines de (rightOuter G) x)).map g).sum =
      (((FieldTheoryResults.BVBFV.fibreMap n M₁.aPart deg₁ deg₁' de e A).apply x).map fun y =>
        g (rightOuter G y)).sum := by
  obtain ⟨(⟨b, i, r⟩ | ⟨b, I, q⟩) | r, t⟩ := x
  · refine (sum_residual_apply (P := M) _ _ t _).trans (Eq.trans ?_
      (sum_residual_apply (P := M₁) _ _ t _).symm)
    have h : extendMatrix (Equiv.sumComm ρ₁ ρ₂) (Equiv.sumComm ρ₁' ρ₂) A (b, i, Sum.inr r) =
        extendVector (Equiv.sumComm ρ₁ ρ₂) (A (b, i, r)) := extendMatrix_inl (b, i, r)
    rw [h]
    exact sum_extendVector_inl (Equiv.sumComm ρ₁ ρ₂) hg (A (b, i, r)) _ t
  · rfl
  · refine (sum_residual_apply (P := M) _ _ t _).trans (Eq.trans ?_
      (sum_residual_apply (P := M₁) _ _ t _).symm)
    exact sum_extendVector_inl (Equiv.sumComm ρ₁ ρ₂) hg (e r) _ t

/-- The image of a variable of the first piece. -/
theorem sum_apply_leftOuter
    {g : (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point → StateRing}
    (hg : ∀ i, g ⟨i, 0⟩ = 0) (x : (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point) :
    (((rightFibreMap M deg₁ deg₁' deg₂ de e A).apply
      (parameter de _ (leftOuter G x))).map g).sum = g (leftOuter G x) := by
  obtain ⟨⟨b, i, r⟩ | ⟨b, I, q⟩, t⟩ := x
  · refine (sum_residual_apply (P := M) _ _ t _).trans ?_
    exact sum_extendMatrix_inr (κ := Equiv.sumComm ρ₁ ρ₂) (κ' := Equiv.sumComm ρ₁' ρ₂) hg
      (b, i, r) t
  · exact add_zero _

variable {F : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point →
  StateRing}

/-- **The restriction of a functional of the glued manifold** to variables of the first piece
followed by variables and lines of the second. -/
theorem comap_rightFibreMap (hF : F ∈ formalFunctionals _ StateRing)
    (a : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point)
    (l : List ((compositeSpace n M₁.N ι ρ₁' M₁.aPart deg₁').prod (lineSpace de)).Point) :
    comap (rightFibreMap M deg₁ deg₁' deg₂ de e A) F
        ((a.map (leftOuter G)).map (parameter de _) ++ l.map (mapLines de (rightOuter G))) =
      comap (FieldTheoryResults.BVBFV.fibreMap n M₁.aPart deg₁ deg₁' de e A)
        (fun c => F (a.map (leftOuter G) ++ c.map (rightOuter G))) l := by
  have h0 : ∀ {F : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point →
      StateRing}, F ∈ formalFunctionals _ StateRing → ∀ k i,
        comap (rightFibreMap M deg₁ deg₁' deg₂ de e A) (insertion ⟨i, 0⟩ F) k = 0 := by
    intro F hF k i
    rw [show insertion ⟨i, 0⟩ F = 0 from funext fun l => eq_zero_of_zero hF i l]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      rfl
  induction a generalizing F with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    induction l generalizing F with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons, comap_cons, comap_cons]
      refine (sum_apply_rightOuter (h0 hF _) x).trans ?_
      exact congrArg List.sum (List.map_congr_left fun y _ => ih (insertion_mem hF _))
  | cons x a ih =>
    rw [List.map_cons, List.map_cons, List.cons_append, comap_cons]
    exact (sum_apply_leftOuter (h0 hF _) x).trans (ih (insertion_mem hF _))

variable {Ψ₂ : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing}
  {Ψ₁ : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}

omit [Fintype ρ₁] [Fintype ρ₂] in
/-- **The pairing along the seam commutes with finite combinations** of values at variables of the
second piece. -/
theorem isFieldIntegral_combination (hF : IsSeriesSeamPairing G Ψ₂ Ψ₁ F)
    {a : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point}
    (ha : ∀ x ∈ a, IsOffSeam G.seam₁ x) {d : ℤ}
    {φ : (List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing) → StateRing}
    (hφ : IsConstantCombination (IsOffSeam G.seam₂) d φ) :
    IsFieldIntegral G (fieldSeries false Ψ₂ a)
      (fun _ i _ β => φ fun c => Ψ₁ (sideVariables deg₁ true i β ++ c)) (GradedSpace.listDegree _ a)
      (φ fun c => F (a.map (leftOuter G) ++ c.map (rightOuter G))) := by
  obtain ⟨hF, hF'⟩ := isSeriesSeamPairing_iff_outer.1 hF
  obtain ⟨xs, hxs, hφ⟩ := hφ
  have h := fun j : Fin xs.length =>
    isSeamIntegral_iff.1 (hF' a (xs[j].2) ha (hxs _ (List.getElem_mem _)).1)
  have h0 := isSeamIntegral_iff.1 (hF' a [] ha (by simp))
  simp only [hφ, ← Fin.sum_univ_fun_getElem]
  exact IsFieldIntegral.sum_right Finset.univ (fun j : Fin xs.length => xs[j].1) (fun j _ => h j)
    h0.hasKernelsLeft h0.exists_isSeamBound fun k i p β _ => rfl

/-- The restriction of a functional of the second piece behind fields on the seam. -/
theorem comap_sideVariables (f : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing)
    {k : ℕ} (i : Fin k → ι) {p : Fin k → Fin (n + 1)}
    (β : ∀ r, sideForms n M₁.N (bif true then M₁.aPart else M₁.aPartᶜ) (p r))
    (l : List ((compositeSpace n M₁.N ι ρ₁' M₁.aPart deg₁').prod (lineSpace de)).Point) :
    comap (FieldTheoryResults.BVBFV.fibreMap n M₁.aPart deg₁ deg₁' de e A) f
        ((sideVariables deg₁' true i β).map (parameter de _) ++ l.map (mapLines de id)) =
      comap (FieldTheoryResults.BVBFV.fibreMap n M₁.aPart deg₁ deg₁' de e A)
        (fun c => f (sideVariables deg₁ true i β ++ c)) l := by
  rw [show l.map (mapLines de id) = l from (List.map_congr_left fun x _ => by
    obtain ⟨i | r, t⟩ := x <;> rfl).trans (List.map_id l)]
  exact comap_sideVariables_append f true i β l

variable {q : Matrix (Fin m) (Fin m) ℝ}

omit [Fintype ι] [Fintype ρ₁] [Fintype ρ₂] in
/-- The variables of the second piece keep their degrees. -/
theorem degree_rightOuter (x : (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point) :
    (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).degree (rightOuter G x).1 =
      (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).degree x.1 := by
  obtain ⟨⟨b, i, r⟩ | ⟨b, I, q⟩, t⟩ := x <;> rfl

variable (G de) in
/-- The variable is no field on the seam. -/
def IsOffSeamLineRight (x : ((compositeSpace n M₁.N ι ρ₁' M₁.aPart deg₁').prod
    (lineSpace de)).Point) : Prop :=
  ∀ y, x = parameter de _ y → IsOffSeam G.seam₂ y

omit [Fintype ι] [Fintype ρ₁] [Fintype ρ₂] in
/-- Lines are no fields on the seam. -/
theorem isOffSeamLineRight_unitLine (r : Fin m) :
    IsOffSeamLineRight G de (unitLine de (compositeSpace n M₁.N ι ρ₁' M₁.aPart deg₁') r) :=
  fun _ h => absurd (congrArg Sigma.fst h) Sum.inr_ne_inl

omit [Fintype ρ₂] in
/-- Restriction to a frame keeps the variables off the seam. -/
theorem isOffSeam_of_mem_apply
    {x : ((compositeSpace n M₁.N ι ρ₁' M₁.aPart deg₁').prod (lineSpace de)).Point}
    (hx : IsOffSeamLineRight G de x) {y : (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point}
    (hy : y ∈ (FieldTheoryResults.BVBFV.fibreMap n M₁.aPart deg₁ deg₁' de e A).apply x) :
    IsOffSeam G.seam₂ y := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
  obtain ⟨(i | a) | r, v⟩ := x
  · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hc
    trivial
  · obtain rfl := List.mem_singleton.1 hc
    exact hx ⟨Sum.inr a, v⟩ rfl
  · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hc
    trivial

/-- Truncated averages over the lines of the second piece commute with the pairing. -/
theorem isFieldIntegral_truncatedExpectation (hF : IsSeriesSeamPairing G Ψ₂ Ψ₁ F)
    (hΨ₁ : Ψ₁ ∈ formalFunctionals _ StateRing) (hdet : q.det ≠ 0)
    (hq : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0))
    {a : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point}
    (ha : ∀ x ∈ a, IsOffSeam G.seam₁ x)
    {c : List (compositeSpace n M₁.N ι ρ₁' M₁.aPart deg₁').Point}
    (hc : ∀ x ∈ c, IsOffSeam G.seam₂ x) (N : ℕ) :
    IsFieldIntegral G (fieldSeries false Ψ₂ a)
      (fieldSeries true (truncatedExpectation de q _ N (unweighted de q
        (FieldTheoryResults.BVBFV.fibreMap n M₁.aPart deg₁ deg₁' de e A) 0 Ψ₁)) c)
      (GradedSpace.listDegree _ a)
      (truncatedExpectation de q _ N (unweighted de q
        (rightFibreMap M deg₁ deg₁' deg₂ de e A) 0 F)
          (a.map (leftOuter G) ++ c.map (rightOuter G))) := by
  have h1 : fieldSeries true (truncatedExpectation de q _ N (unweighted de q
      (FieldTheoryResults.BVBFV.fibreMap n M₁.aPart deg₁ deg₁' de e A) 0 Ψ₁)) c = fun _ i _ β =>
        truncatedExpectation de q _ N (unweighted de q (FieldTheoryResults.BVBFV.fibreMap n M₁.aPart deg₁
          deg₁' de e A) 0 fun c => Ψ₁ (sideVariables deg₁ true i β ++ c)) c := by
    funext k i p β
    have h := truncatedExpectation_append (φ := id) hdet (fun r s => (hq r s).2)
      (fun r s => (hq r s).1) (fun _ => rfl) hΨ₁ _ (comap_sideVariables (e := e) (A := A) Ψ₁ i β)
      N c
    rwa [List.map_id] at h
  rw [h1, truncatedExpectation_append hdet (fun r s => (hq r s).2) (fun r s => (hq r s).1)
    degree_rightOuter hF.1 _ (comap_rightFibreMap hF.1 a) N c]
  refine isFieldIntegral_combination hF ha (isConstantCombination_truncatedExpectation hdet
    (fun r s => (hq r s).2) (p' := IsOffSeamLineRight G de)
    (fun x hx y hy => isOffSeam_of_mem_apply hx hy) isOffSeamLineRight_unitLine N c
      fun x hx y hy => ?_)
  obtain ⟨i, v⟩ := x
  obtain ⟨j, w⟩ := y
  obtain ⟨h1, h2⟩ := Sigma.mk.inj hy
  obtain rfl := Sum.inl_injective h1
  obtain rfl := eq_of_heq h2
  exact hc _ hx

/-- **Averages over lines of the second piece commute with the pairing**, if few lines count. -/
theorem isSeriesExpectation_seamPairing_right (hF : IsSeriesSeamPairing G Ψ₂ Ψ₁ F)
    (hΨ₁ : Ψ₁ ∈ formalFunctionals _ StateRing) (hdet : q.det ≠ 0)
    (hq : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0))
    (hb : HasLeafBound lineWeight (fun x => ∃ r, x = unitLine de _ r) (unweighted de q
      (FieldTheoryResults.BVBFV.fibreMap n M₁.aPart deg₁ deg₁' de e A) 0 Ψ₁))
    {Ψ₀ : List (compositeSpace n M₁.N ι ρ₁' M₁.aPart deg₁').Point → StateRing}
    (hΨ₀ : IsSeriesExpectation de q _ (unweighted de q
      (FieldTheoryResults.BVBFV.fibreMap n M₁.aPart deg₁ deg₁' de e A) 0 Ψ₁) Ψ₀)
    {F' : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁') M.aPart (Sum.elim deg₂ deg₁')).Point → StateRing}
    (hF' : IsSeriesSeamPairing G Ψ₂ Ψ₀ F') :
    IsSeriesExpectation de q _ (unweighted de q (rightFibreMap M deg₁ deg₁' deg₂ de e A) 0 F)
      F' := by
  refine isSeriesExpectation_of_outer (G := G) (unweighted_mem (fun r s => (hq r s).1) _ hF.1 0)
    hF'.1 fun a c ha hc K => ?_
  have hint := isSeamIntegral_iff.1 ((isSeriesSeamPairing_iff_outer.1 hF').2 a c ha hc)
  obtain ⟨m₀, hm⟩ := hint.exists_isSeamBound K
  have h : ∀ᶠ N in atTop, PowerSeries.coeff K (F' (a.map (leftOuter G) ++ c.map (rightOuter G))) =
      PowerSeries.coeff K (truncatedExpectation de q _ N (unweighted de q
        (rightFibreMap M deg₁ deg₁' deg₂ de e A) 0 F)
          (a.map (leftOuter G) ++ c.map (rightOuter G))) := by
    choose B hB using fun K' => hb K' (m₀ + ((c.map (parameter de _)).map lineWeight).sum)
    refine eventually_atTop.2 ⟨∑ K' ∈ Finset.range (K + 1), B K' + 1, fun N hN => ?_⟩
    refine hint.coeff_eq_right (isFieldIntegral_truncatedExpectation hF hΨ₁ hdet hq ha hc N)
      (by simp) hm fun k hk i p β _ K' hK => ?_
    obtain ⟨N', hN', -, h⟩ := ((eventually_ge_atTop N).and
      (isSeriesExpectation_iff_eventually.1 hΨ₀ (sideVariables deg₁' true i β ++ c) K')).exists
    refine h.trans ?_
    rw [fieldSeries, truncatedExpectation, truncatedExpectation, map_sum, map_sum]
    refine (Finset.sum_subset (Finset.range_mono hN') fun j _ hj => ?_).symm
    refine (PowerSeries.coeff_C_mul _ _ _).trans (mul_eq_zero_of_right _
      (coeff_iterate_seriesContraction_eq_zero de q _ _ K' j fun rs hrs =>
        hB K' (rs.map (unitLine de _)) _ (by simp) ?_ ?_))
    · rw [List.map_append, List.map_append, List.sum_append]
      refine Nat.add_le_add_right (le_of_eq_of_le ?_ hk) _
      rw [sideVariables, List.map_map, List.map_ofFn, List.sum_ofFn]
      exact (Finset.sum_const _).trans (by simp)
    · have h1 : B K' ≤ ∑ K' ∈ Finset.range (K + 1), B K' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hK))
      rw [Finset.mem_range] at hj
      rw [List.length_map, hrs]
      omega
  filter_upwards [h, (tendsto_add_atTop_nat 1).eventually h] with N h1 h2
  exact ⟨coeff_iterate_seriesContraction_eq_zero_of_eq (h1.symm.trans h2), h1⟩

omit [Fintype ρ₁] [Fintype ρ₂] in
/-- **The pairing along the seam is homogeneous** in the second functional. -/
theorem IsSeriesSeamPairing.smul_right (hF : IsSeriesSeamPairing G Ψ₂ Ψ₁ F)
    (x : LaurentPolynomial ℂ) : IsSeriesSeamPairing G Ψ₂ ((PowerSeries.C x : StateRing) • Ψ₁)
      ((PowerSeries.C x : StateRing) • F) := by
  obtain ⟨hF, hF'⟩ := isSeriesSeamPairing_iff_outer.1 hF
  refine isSeriesSeamPairing_iff_outer.2 ⟨Submodule.smul_mem _ _ hF, fun a c ha hc => ?_⟩
  have h := isSeamIntegral_iff.1 (hF' a c ha hc)
  have h' := IsFieldIntegral.sum_right
    (v₁ := fieldSeries true ((PowerSeries.C x : StateRing) • Ψ₁) c) (Finset.univ : Finset Unit)
    (fun _ => x) (fun _ _ => h) h.hasKernelsLeft h.exists_isSeamBound fun k i p β _ =>
      (Fintype.sum_unique fun _ : Unit => PowerSeries.C x * fieldSeries true Ψ₁ c k i p β).symm
  rw [Fintype.sum_unique] at h'
  exact isSeamIntegral_iff.2 h'

omit [Fintype ρ₁] [Fintype ρ₂] in
/-- An integral vanishes at an order if one of the two functions does up to this order, for each
number of fields. -/
theorem IsFieldIntegral.coeff_eq_zero {v₂ : FieldSeries M₂ ι false} {v₁ : FieldSeries M₁ ι true}
    {d : ℤ} {w : StateRing} {K : ℕ} (h : IsFieldIntegral G v₂ v₁ d w)
    (h0 : ∀ k (i : Fin k → ι), (∀ p β, ∀ K' ≤ K, PowerSeries.coeff K' (v₂ k i p β) = 0) ∨
      ∀ p β, ∀ K' ≤ K, PowerSeries.coeff K' (v₁ k i p β) = 0) :
    PowerSeries.coeff K w = 0 := by
  obtain ⟨t, ht, hw⟩ := h
  obtain ⟨m, -, he⟩ := hw K
  refine AddMonoidAlgebra.ext (Finsupp.ext fun e => (he e).trans ?_)
  refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ =>
    Finset.sum_eq_zero fun K₂ hK => Finset.sum_eq_zero fun e₂ _ => ?_)
  refine (h0 k i).elim (fun h => (ht k i K₂ e₂ _ _).eq_zero_left fun q β _ => ?_)
    fun h => (ht k i K₂ e₂ _ _).eq_zero_right fun q β _ => ?_
  · rw [fieldCoeff, h q β K₂ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hK))]
    rfl
  · rw [fieldCoeff, h q β _ (Nat.sub_le _ _)]
    rfl

/-- **At order zero the pairing has no terms quadratic in lines of the second piece**, if its
functional has none and the other one vanishes on fields on one side of the seam alone. -/
theorem coeff_zero_unweighted_rightFibreMap (hF : IsSeriesSeamPairing G Ψ₂ Ψ₁ F) (hdet : q.det ≠ 0)
    (hq : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0))
    (h₂ : ∀ k, 0 < k → ∀ (i : Fin k → ι) (p : Fin k → Fin (n + 1)) β,
      PowerSeries.coeff 0 (Ψ₂ (sideVariables deg₂ false i (p := p) β)) = 0)
    (h₁ : ∀ r s, PowerSeries.coeff 0 (unweighted de q (FieldTheoryResults.BVBFV.fibreMap n M₁.aPart deg₁
      deg₁' de e A) 0 Ψ₁ [unitLine de _ r, unitLine de _ s]) = 0) (r s : Fin m) :
    PowerSeries.coeff 0 (unweighted de q (rightFibreMap M deg₁ deg₁' deg₂ de e A) 0 F
      [unitLine de _ r, unitLine de _ s]) = 0 := by
  have hq' := fun r s => (hq r s).2
  have h := isFieldIntegral_combination hF (a := []) (by simp)
    (isConstantCombination_unweighted (p := IsOffSeam G.seam₂) hdet hq'
      (L := FieldTheoryResults.BVBFV.fibreMap n M₁.aPart deg₁ deg₁' de e A)
      (fun x hx y hy => isOffSeam_of_mem_apply hx hy) isOffSeamLineRight_unitLine 0
      [unitLine de _ r, unitLine de _ s] (List.forall_mem_cons.2 ⟨isOffSeamLineRight_unitLine r,
        List.forall_mem_cons.2 ⟨isOffSeamLineRight_unitLine s, by simp⟩⟩))
  refine (congrArg _ (unweighted_append hdet hq' (fun r s => (hq r s).1) degree_rightOuter hF.1 []
    (comap_rightFibreMap hF.1 []) 0 [unitLine de _ r, unitLine de _ s])).trans
      (h.coeff_eq_zero fun k i => ?_)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine Or.inr fun p β K hK => ?_
    obtain rfl := Nat.le_zero.1 hK
    rw [sideVariables, List.ofFn_zero]
    exact h₁ r s
  · refine Or.inl fun p β K hK => ?_
    obtain rfl := Nat.le_zero.1 hK
    rw [fieldSeries, List.append_nil]
    exact h₂ k hk i p β

variable [Fintype ρ₁'] {L : Submodule ℝ (Bool × ι × ρ₁ → ℝ)}
  {Φ₁ : List (compositeSpace n M₁.N ι ρ₁' M₁.aPart deg₁').Point → StateRing}
  {F' : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁') M.aPart (Sum.elim deg₂ deg₁')).Point → StateRing}

/-- **BV pushforward and pairing along a seam**: the residual fields of the second piece may be
integrated out before or after the pairing. -/
theorem _root_.FieldTheoryResults.BVBFV.isSeriesPushforward_seamPairing_right {p : ℕ}
    (h : IsSeriesPushforward n M₁.aPart deg₁ deg₁' A L Ψ₁ Φ₁ p)
    (hF : IsSeriesSeamPairing G Ψ₂ Ψ₁ F) (hF' : IsSeriesSeamPairing G Ψ₂ Φ₁ F')
    (hb : HasFewLines M₁ deg₁ deg₁' A Ψ₁)
    (h₀ : ∀ k, 0 < k → ∀ (i : Fin k → ι) (p : Fin k → Fin (n + 1)) β,
      PowerSeries.coeff 0 (Ψ₂ (sideVariables deg₂ false i (p := p) β)) = 0) :
    IsSeriesPushforward n M.aPart (Sum.elim deg₂ deg₁) (Sum.elim deg₂ deg₁')
      (extendMatrix (Equiv.sumComm ρ₁ ρ₂) (Equiv.sumComm ρ₁' ρ₂) A)
      (L.map (extendVector (Equiv.sumComm ρ₁ ρ₂))) F F' p := by
  obtain ⟨hΨ, hA, m, de, e, f, σ, q, g, z, d, Ψ₀, hL, hσ, hq, -, hg₂, hFg, hz, hΨ₀, rfl⟩ := h
  rw [comap_frameMap _ _ _ hΨ, exponential_quadraticExponent] at hFg
  have hq' := fun r s => (hq r s).2
  have hz0 := constant_ne_zero hq q.det_ne_zero
    (frameBerezinian_pos hA.1 hL.2.1 hL.2.2.2.2 hσ) hz
  replace hb := hb m de e q g (fun r y => (hL.2.1 r y).1) hq' hg₂ hFg
  obtain rfl : unweighted de q (FieldTheoryResults.BVBFV.fibreMap n M₁.aPart deg₁ deg₁' de e A) 0 Ψ₁ = g := by
    rw [unweighted, Function.iterate_zero_apply, hFg, mul_exp_neg_mul_exp hq']
  have hF₀ := hF'.smul_right (hbarMonomial z⁻¹ (-d))
  rw [monomial_smul_cancel hz0] at hF₀
  have hF₁ := monomial_smul_cancel (inv_ne_zero hz0) (-d) F'
  rw [inv_inv, neg_neg] at hF₁
  rw [← hF₁]
  refine isSeriesPushforward_extendMatrix (κ := Equiv.sumComm ρ₁ ρ₂) (κ' := Equiv.sumComm ρ₁' ρ₂)
    (deg := Sum.elim deg₂ deg₁) (deg' := Sum.elim deg₂ deg₁') (fun _ => rfl) hF.1 hA hL hσ hq
    (unweighted_mem (fun r s => (hq r s).1) (rightFibreMap M deg₁ deg₁' deg₂ de e A) hF.1 0)
    (coeff_zero_unweighted_rightFibreMap hF q.det_ne_zero hq h₀ hg₂) ?_ hz
    (isSeriesExpectation_iff.2 (isSeriesExpectation_seamPairing_right hF hΨ q.det_ne_zero hq hb
      (isSeriesExpectation_iff.1 hΨ₀) hF₀))
  rw [comap_frameMap _ _ _ hF.1, exponential_quadraticExponent, unweighted,
    Function.iterate_zero_apply, mul_exp_mul_exp_neg hq']

end Slot

end BVBFV

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {ι : Type} [Fintype ι]
  [DecidableEq ι]

/-- **States on given residual fields**: those of the second piece may be integrated out before or
after the state is paired along the seam with a functional of the first piece. -/
theorem ResidualSpace.IsState.isSeriesPushforward_seamPairing_right {W₂ : ResidualSpace M₂}
    {W₁ W : ResidualSpace M₁} {V : BFLikeTheory n M₁.M (1 : ι → ℤ)}
    {Ψ₂ : List (W₂.fields ι).Point → StateRing} {Ψ₁ : List (W₁.fields ι).Point → StateRing}
    {Φ₁ : List (W.fields ι).Point → StateRing} {R : Bool → W.Res → W₁.Res → ℝ}
    {L : Submodule ℝ (Bool × ι × W₁.Res → ℝ)} {B : ℕ}
    {F : List (compositeSpace n M.N ι (W₂.Res ⊕ W₁.Res) M.aPart
      (Sum.elim W₂.deg W₁.deg)).Point → StateRing}
    {F' : List (compositeSpace n M.N ι (W₂.Res ⊕ W.Res) M.aPart
      (Sum.elim W₂.deg W.deg)).Point → StateRing}
    (hΨ₁ : W₁.IsState V Ψ₁) (h : W₁.IsPushforward W R L Ψ₁ Φ₁)
    (hΨ₂ : HasLetterBound (W := W₂) B Ψ₂) (hF : IsSeriesSeamPairing G Ψ₂ Ψ₁ F)
    (hF' : IsSeriesSeamPairing G Ψ₂ Φ₁ F') :
    IsSeriesPushforward n M.aPart (Sum.elim W₂.deg W₁.deg) (Sum.elim W₂.deg W.deg)
      (extendMatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) (componentMatrix ι R))
      (L.map (extendVector (Equiv.sumComm _ _))) F F' :=
  FieldTheoryResults.BVBFV.isSeriesPushforward_seamPairing_right h.2 hF hF' (hΨ₁.hasFewLines R)
    fun _ hk i _ β => hΨ₂.coeff_zero_sideVariables hk i β

end FieldTheoryResults.BVBFV
