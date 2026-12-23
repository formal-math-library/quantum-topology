/-
The pairing along a seam and Gaussian averages over residual fields of one piece.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Wick
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.FibreIntegral.Existence
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.FramePairing
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.OuterExpectation

/-!
# Pairing along a seam and Gaussian averages over lines

A functional of variables of the first piece and of lines is paired along the seam with a functional
of the second piece.  The pairing commutes with Gaussian weights on the lines and with contractions
of lines, so it commutes with Gaussian averages.

## Main definitions

* `BVBFV.IsLinePairing`: the pairing along the seam with lines in the first functional.

## Main results

* `BVBFV.IsLinePairing.mul_exp`: it commutes with Gaussian weights.
* `BVBFV.IsLinePairing.iterate_seriesContraction`: it commutes with contractions.
* `BVBFV.IsLinePairing.isSeriesExpectation`: **it commutes with Gaussian averages.**

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Algebra

variable {m : ℕ} {de : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ} {W : GradedSpace.{0}}

/-- A Gaussian weight on lines passes parameters in front. -/
theorem mul_exp_parameters_append (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0) (V : List W.Point)
    (X : List (W.prod (lineSpace de)).Point → StateRing) (l : List (W.prod (lineSpace de)).Point) :
    mul (exp (-seriesQuadratic de q W)) X (V.map (parameter de W) ++ l) =
      mul (exp (-seriesQuadratic de q W)) (fun k => X (V.map (parameter de W) ++ k)) l := by
  induction V generalizing X with
  | nil => rfl
  | cons x V ih => exact (congrFun (mul_insertion_parameter hq x X) _).symm.trans (ih _)

/-- Contractions pass variables in front. -/
theorem seriesContraction_append (hdet : q.det ≠ 0) (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0)
    (V : List (W.prod (lineSpace de)).Point) {X : List (W.prod (lineSpace de)).Point → StateRing}
    (hX : X ∈ formalFunctionals _ StateRing) (l : List (W.prod (lineSpace de)).Point) :
    seriesContraction de q W X (V ++ l) = seriesContraction de q W (fun k => X (V ++ k)) l := by
  induction V generalizing X with
  | nil => rfl
  | cons x V ih =>
    exact (congrFun (seriesContraction_insertion hdet hq hX x) _).symm.trans
      (ih (insertion_mem hX x))

end Algebra

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {ι ρ ρ₁ : Type}
  [Fintype ι] {deg : ρ → ℕ} {deg₁ : ρ₁ → ℕ} {m : ℕ} {de : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ}
  {f : List ((compositeSpace n M₂.N ι ρ M₂.aPart deg).prod (lineSpace de)).Point → StateRing}
  {Ψ₁ : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
  {f' : List ((compositeSpace n M.N ι (ρ ⊕ ρ₁) M.aPart (Sum.elim deg deg₁)).prod
    (lineSpace de)).Point → StateRing}

variable (G f Ψ₁ f') in
/-- The functional `f'` of variables of the glued manifold and of lines is the pairing along the
seam of the functional `f` of variables of the first piece and of lines with `Ψ₁`. -/
def IsLinePairing : Prop :=
  ∀ l c, (∀ x ∈ l, IsOffSeamLine G x) → (∀ x ∈ c, IsOffSeam G.seam₂ x) →
    IsFieldIntegral G (fun _ i _ β => f ((sideVariables deg false i β).map (parameter de _) ++ l))
      (fieldSeries true Ψ₁ c) (GradedSpace.listDegree _ l)
      (f' (l.map (leftLine G de) ++ c.map (rightLine G de)))

omit [Fintype ι] in
/-- Variables of the first piece keep their degree on the glued manifold. -/
theorem degree_leftLine (x : ((compositeSpace n M₂.N ι ρ M₂.aPart deg).prod (lineSpace de)).Point) :
    ((compositeSpace n M.N ι (ρ ⊕ ρ₁) M.aPart (Sum.elim deg deg₁)).prod (lineSpace de)).degree
        (leftLine (deg₁ := deg₁) G de x).1 =
      ((compositeSpace n M₂.N ι ρ M₂.aPart deg).prod (lineSpace de)).degree x.1 := by
  obtain ⟨(⟨b, i, r⟩ | ⟨b, I, p⟩) | r, t⟩ := x <;> rfl

omit [Fintype ι] in
/-- The Gaussian weight on lines does not see the variables of the manifold. -/
theorem exp_neg_seriesQuadratic_leftLine (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0)
    (l : List ((compositeSpace n M₂.N ι ρ M₂.aPart deg).prod (lineSpace de)).Point) :
    exp (-seriesQuadratic de q (compositeSpace n M.N ι (ρ ⊕ ρ₁) M.aPart (Sum.elim deg deg₁)))
        (l.map (leftLine G de)) =
      exp (-seriesQuadratic de q (compositeSpace n M₂.N ι ρ M₂.aPart deg)) l := by
  rw [exp_comp_map _ degree_leftLine (twist_neg_seriesQuadratic hq)]
  refine congrArg (exp · l) (funext fun k => congrArg Neg.neg ?_)
  rcases k with _ | ⟨⟨x | r, t⟩, _ | ⟨⟨y | s, u⟩, _ | _⟩⟩ <;> rfl

/-- A series free of the vertex variable is its constant coefficient. -/
theorem C_coeff_zero {x : StateRing} (hx : x ∈ (PowerSeries.C (R := LaurentPolynomial ℂ)).range) :
    PowerSeries.C (PowerSeries.coeff 0 x) = x := by
  obtain ⟨y, rfl⟩ := hx
  simp

/-- **The pairing along the seam commutes with Gaussian weights on lines.** -/
theorem IsLinePairing.mul_exp (h : IsLinePairing G f Ψ₁ f')
    (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0) :
    IsLinePairing G (mul (exp (-seriesQuadratic de q _)) f) Ψ₁
      (mul (exp (-seriesQuadratic de q _)) f') := by
  intro l c hl hc
  have hcoeff : ∀ s ∈ splits StateRing l, PowerSeries.C (PowerSeries.coeff 0
      (s.2.2 * exp (-seriesQuadratic de q (compositeSpace n M₂.N ι ρ M₂.aPart deg)) s.1)) =
        s.2.2 * exp (-seriesQuadratic de q (compositeSpace n M₂.N ι ρ M₂.aPart deg)) s.1 :=
    fun s hs => C_coeff_zero (Subring.mul_mem _ (sign_mem_range hs)
      (exp_neg_seriesQuadratic_mem_range s.1))
  have hright : mul (exp (-seriesQuadratic de q _)) f' (l.map (leftLine G de) ++
      c.map (rightLine G de)) = ((splits StateRing l).map fun s =>
        PowerSeries.C (PowerSeries.coeff 0
          (s.2.2 * exp (-seriesQuadratic de q (compositeSpace n M₂.N ι ρ M₂.aPart deg)) s.1)) *
            f' (s.2.1.map (leftLine G de) ++ c.map (rightLine G de))).sum := by
    have hc' : c.map (rightLine (deg := deg) G de) =
        (c.map (rightOuter G)).map (parameter de _) := by
      rw [List.map_map]
      rfl
    rw [hc', mul_lines_parameter _ _ exp_neg_seriesQuadratic_eq_zero,
      splitSum_map _ degree_leftLine, splitSum]
    refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
    rw [hcoeff s hs, exp_neg_seriesQuadratic_leftLine hq, mul_assoc]
  rw [hright]
  refine IsFieldIntegral.list_sum_left _ _ (v := fun s _ i _ β =>
    f ((sideVariables deg false i β).map (parameter de _) ++ s.2.1))
    (d' := fun s => GradedSpace.listDegree _ s.2.1) (fun s hs hx => ⟨h _ c (fun x hx =>
      hl x (mem_of_mem_splits_snd hs x hx)) hc, ?_⟩) (h [] c (by simp) hc).hasKernelsRight
    fun k i p β _ => ?_
  · have h0 : GradedSpace.listDegree _ s.1 = 0 := by
      by_contra h0
      exact hx (by rw [hasDegree_exp_neg_seriesQuadratic hq s.1 h0, mul_zero, map_zero])
    have h1 := (length_and_degree_of_mem_splits hs).2
    rw [h0, zero_add] at h1
    rw [h1, sub_self]
    exact Even.zero
  · rw [mul_exp_parameters_append hq]
    refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
    rw [hcoeff s hs, mul_assoc]

/-- **The pairing along the seam commutes with contractions of lines.** -/
theorem IsLinePairing.seriesContraction (h : IsLinePairing G f Ψ₁ f')
    (hf : f ∈ formalFunctionals _ StateRing) (hdet : q.det ≠ 0)
    (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0) :
    IsLinePairing G (seriesContraction de q _ f) Ψ₁ (seriesContraction de q _ f') := by
  intro l c hl hc
  have hsum : ∀ F : Fin m × Fin m → StateRing, ∑ r, ∑ s, (q⁻¹ r s) • F (r, s) =
      ((Finset.univ : Finset (Fin m × Fin m)).toList.map fun t =>
        PowerSeries.C (algebraMap ℝ (LaurentPolynomial ℂ) (q⁻¹ t.1 t.2)) * F t).sum := fun F => by
    rw [Finset.sum_map_toList, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply]
  have hright : BVBFV.seriesContraction de q _ f' (l.map (leftLine G de) ++
      c.map (rightLine G de)) = ((Finset.univ : Finset (Fin m × Fin m)).toList.map fun t =>
        PowerSeries.C (algebraMap ℝ (LaurentPolynomial ℂ) (q⁻¹ t.1 t.2)) *
          f' ((unitLine de _ t.1 :: unitLine de _ t.2 :: l).map (leftLine G de) ++
            c.map (rightLine G de))).sum :=
    hsum fun t => f' (unitLine de _ t.1 :: unitLine de _ t.2 :: (l.map (leftLine G de) ++
      c.map (rightLine G de)))
  rw [hright]
  refine IsFieldIntegral.list_sum_left _ _ (v := fun t _ i _ β =>
    f ((sideVariables deg false i β).map (parameter de _) ++ unitLine de _ t.1 ::
      unitLine de _ t.2 :: l)) (d' := fun t => GradedSpace.listDegree _ (unitLine de _ t.1 ::
        unitLine de _ t.2 :: l)) (fun t _ ht => ⟨h _ c ?_ hc, ?_⟩)
    (h [] c (by simp) hc).hasKernelsRight fun k i p β _ => ?_
  · exact List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨trivial, hl⟩⟩
  · have h0 := degree_add_eq_zero_of_inv_ne_zero hdet (fun a b hab => by_contra fun h' =>
      hab (hq a b h')) fun h' : q⁻¹ t.1 t.2 = 0 => ht (by rw [h', map_zero])
    have h1 : GradedSpace.listDegree _ (unitLine de _ t.1 :: unitLine de _ t.2 :: l) =
        de t.1 + (de t.2 + GradedSpace.listDegree _ l) := rfl
    rw [h1, ← add_assoc, h0, zero_add, sub_self]
    exact Even.zero
  · rw [seriesContraction_append hdet hq _ hf]
    exact hsum fun t => f ((sideVariables deg false i β).map (parameter de _) ++
      unitLine de _ t.1 :: unitLine de _ t.2 :: l)

/-- **The pairing along the seam commutes with repeated contractions of lines.** -/
theorem IsLinePairing.iterate_seriesContraction (h : IsLinePairing G f Ψ₁ f')
    (hf : f ∈ formalFunctionals _ StateRing) (hdet : q.det ≠ 0)
    (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0) (j : ℕ) :
    IsLinePairing G ((BVBFV.seriesContraction de q _)^[j] f) Ψ₁
      ((BVBFV.seriesContraction de q _)^[j] f') := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.seriesContraction (iterate_seriesContraction_mem hf j) hdet hq

variable (G Ψ₁) in
/-- At each order in the vertex variable, few fields on the seam in front of given variables
count. -/
def HasFewSeamFields : Prop :=
  ∀ c, (∀ x ∈ c, IsOffSeam G.seam₂ x) → ∀ K, ∃ m, ∀ k, m < k → ∀ (i : Fin k → ι) p β,
    (∀ r, ∀ z ∉ range G.seam₂, (β r).1 z = 0) → ∀ K' ≤ K,
      PowerSeries.coeff K' (fieldSeries true Ψ₁ c k i p β) = 0

/-- Functions of fields that are zero have the integral zero. -/
theorem isFieldIntegral_zero {v₁ : FieldSeries M₁ ι true} (h₁ : HasKernelsRight G v₁) (d : ℤ) :
    IsFieldIntegral G (fun _ _ _ _ => 0) v₁ d 0 :=
  IsFieldIntegral.sum_left (∅ : Finset Unit) (fun _ => 0) (v := fun _ _ _ _ _ => 0)
    (d' := fun _ => d) (w := fun _ => 0) (by simp) (by simp) h₁ fun _ _ _ _ _ => by simp

/-- **The pairing along the seam commutes with Gaussian averages** over lines, if few lines and few
fields on the seam count. -/
theorem IsLinePairing.isSeriesExpectation (h : IsLinePairing G f Ψ₁ f')
    (hf : f ∈ formalFunctionals _ StateRing) (hf' : f' ∈ formalFunctionals _ StateRing)
    (hdet : q.det ≠ 0) (hq : ∀ r s, de r + de s ≠ 0 → q r s = 0)
    (hb : HasLeafBound lineWeight (fun x => ∃ r, x = unitLine de _ r) f)
    (h₁ : HasFewSeamFields G Ψ₁)
    {Φ : List (compositeSpace n M₂.N ι ρ M₂.aPart deg).Point → StateRing}
    {F : List (compositeSpace n M.N ι (ρ ⊕ ρ₁) M.aPart (Sum.elim deg deg₁)).Point → StateRing}
    (hΦ : IsSeriesExpectation de q _ f Φ) (hF : IsSeriesSeamPairing G Φ Ψ₁ F) :
    IsSeriesExpectation de q _ f' F := by
  refine isSeriesExpectation_of_outer (G := G) hf' hF.1 fun a c ha hc K => ?_
  obtain ⟨m₀, hm⟩ := h₁ c hc K
  have hmap : (a.map (leftOuter G) ++ c.map (rightOuter G)).map (parameter de _) =
      (a.map (parameter de _)).map (leftLine G de) ++ c.map (rightLine (deg := deg) G de) := by
    rw [List.map_append, List.map_map, List.map_map, List.map_map]
    rfl
  have hint := fun j => h.iterate_seriesContraction hf hdet hq j (a.map (parameter de _)) c
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ha y hy) hc
  have hright := (hint 0).hasKernelsRight
  have heven : Even (GradedSpace.listDegree _ (a.map (parameter de _)) -
      GradedSpace.listDegree _ (a.map (parameter de _))) := by
    rw [sub_self]
    exact Even.zero
  choose B hB using fun K' => hb K' (m₀ + ((a.map (parameter de _)).map lineWeight).sum)
  have hzero : ∀ j, ∑ K' ∈ Finset.range (K + 1), B K' < 2 * j → ∀ k ≤ m₀, ∀ (i : Fin k → ι)
      (p : Fin k → Fin (n + 1)) (β : ∀ r, sideForms n M₂.N (bif false then M₂.aPart else M₂.aPartᶜ)
        (p r)), ∀ K' ≤ K, PowerSeries.coeff K' ((BVBFV.seriesContraction de q _)^[j] f
          ((sideVariables deg false i β).map (parameter de _) ++ a.map (parameter de _))) = 0 := by
    intro j hj k hk i p β K' hK
    refine coeff_iterate_seriesContraction_eq_zero de q _ f K' j fun rs hrs =>
      hB K' (rs.map (unitLine de _)) _ (by simp) ?_ ?_
    · rw [List.map_append, List.sum_append]
      refine Nat.add_le_add_right (le_of_eq_of_le ?_ hk) _
      rw [sideVariables, List.map_map, List.map_ofFn, List.sum_ofFn]
      exact (Finset.sum_const _).trans (by simp)
    · rw [List.length_map, hrs]
      exact lt_of_le_of_lt (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))) hj
  refine eventually_atTop.2 ⟨∑ K' ∈ Finset.range (K + 1), B K' + 1, fun N hN => ⟨?_, ?_⟩⟩
  · rw [hmap]
    exact (hint N).coeff_eq_left (isFieldIntegral_zero hright _) heven hm
      fun k hk i p β _ K' hK => hzero N (by omega) k hk i p β K' hK
  · have hsum := IsFieldIntegral.sum_left (v₂ := fun _ i _ β => ∑ j ∈ Finset.range N,
      wickCoefficient j * (BVBFV.seriesContraction de q _)^[j] f
        ((sideVariables deg false i β).map (parameter de _) ++ a.map (parameter de _)))
      (Finset.range N) (fun j => hbarMonomial ((Complex.I / 2) ^ j / (j.factorial : ℂ)) j)
      (fun j _ => hint j) (fun j _ => heven) hright fun _ _ _ _ _ => rfl
    rw [truncatedExpectation, hmap]
    refine (isSeamIntegral_iff.1 ((isSeriesSeamPairing_iff_outer.1 hF).2 a c ha hc)).coeff_eq_left
      hsum ?_ hm fun k hk i p β _ K' hK => ?_
    · rw [listDegree_map (parameter de _) fun _ => rfl, sub_self]
      exact Even.zero
    · obtain ⟨N', hN', -, hΦ'⟩ := ((eventually_ge_atTop N).and
        (isSeriesExpectation_iff_eventually.1 hΦ (sideVariables deg false i β ++ a) K')).exists
      refine hΦ'.trans ?_
      rw [truncatedExpectation, List.map_append, map_sum, map_sum]
      refine (Finset.sum_subset (Finset.range_mono hN') fun j _ hj => ?_).symm
      exact (PowerSeries.coeff_C_mul _ _ _).trans (mul_eq_zero_of_right _
        (hzero j (by rw [Finset.mem_range] at hj; omega) k hk i p β K' hK))

end BVBFV
