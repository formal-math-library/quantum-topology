/-
The pairing along a seam of the states of two pieces has an exponent.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamExponent.Bounds
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamExponent.Cancel
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamExponent.Cross
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamExponent.Family
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamExponent.FreeAction

/-!
# The exponent of the pairing of two states

The pairing along a seam of the states of two pieces is the exponential of a quadratic function of
the residual coordinates times a series in which, at each order in the vertices and for given
boundary fields, few residual coordinates occur.  The quadratic function consists of the free
actions of both pieces and of the form of the seam between their residual fields.

## Main definitions and results

* `FieldTheoryResults.BVBFV.seamExponent`: the quadratic function.
* `FieldTheoryResults.BVBFV.hasExponent_of_isSeriesSeamPairing`: it is the exponent of the pairing.

This file contains lemmas and an auxiliary definition only.
-/

open Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {ι : Type}
  [Fintype ι] [DecidableEq ι] {W₂ : ResidualSpace M₂} {W₁ : ResidualSpace M₁}

/-- **Cancelling the pairs of the seam at a residual coordinate** of the first piece: it is in no
component, or meets another variable, or is a field of the second piece in no component. -/
theorem exists_strippedLeft_markedIntegral (hn : n ≠ 0) (V₂ : Interaction n M₂.M ι)
    (V₁ : Interaction n M₁.M ι) (P : List (W₂.gaugeData.variables ι).Point)
    (Q : List (W₁.gaugeData.variables ι).Point) {y : (W₂.gaugeData.variables ι).Point}
    (hy : Sum.isLeft y.1) :
    ∃ (z : (W₁.gaugeData.variables ι).Point) (r : StateRing), isLetterVariable true z ∧
      strippedLeft (residualCross G W₂ W₁) y (markedIntegral G W₂ W₁ V₂ V₁ P Q) =
        markedIntegral G W₂ W₁ V₂ V₁ (P ++ [y]) Q +
          outerLeft (leafPairing M₂.boundaryOrientation y) (markedIntegral G W₂ W₁ V₂ V₁ P Q) +
            r • markedIntegral G W₂ W₁ V₂ V₁ P (Q ++ [z]) := by
  obtain ⟨⟨inA, i, s⟩ | y, v⟩ := y
  swap
  · cases hy
  obtain ⟨α, hα⟩ := G.exists_formsOn_seam₂ (isSmoothForm_residualOnSeam G W₂ s v)
  by_cases h : inA = true ∧ W₂.deg s ≤ n
  · obtain ⟨rfl, hs⟩ := h
    refine ⟨seamField G W₁.deg i α, koszulSign StateRing ((W₂.gaugeData.variables ι).listDegree P)
      (1 - W₂.deg s), rfl, funext fun a => funext fun c => ?_⟩
    have h1 : leafPairing M₁.boundaryOrientation (G := W₁.gaugeData) (seamField G W₁.deg i α) =
        residualCross G W₂ W₁ ⟨Sum.inl (true, i, s), v⟩ :=
      funext fun z => leafPairing_seamField G i s v α hα z
    have h2 := markedIntegral_cons_residual (W₁ := W₁) (V₂ := V₂) (V₁ := V₁) P a Q c hn true i s v
      hs α hα
    have hd : (W₁.gaugeData.variables ι).degree (seamField G W₁.deg i α).1 = 1 - W₂.deg s := by
      show _root_.BVBFV.compositeDegree n true 1 - (W₂.deg s : ℤ) = _
      simp [_root_.BVBFV.compositeDegree]
    have hk : koszulSign StateRing (1 - W₂.deg s) ((W₂.gaugeData.variables ι).listDegree a) *
        koszulSign StateRing ((W₂.gaugeData.variables ι).listDegree P +
          (W₂.gaugeData.variables ι).listDegree a)
            ((W₁.gaugeData.variables ι).degree (seamField G W₁.deg i α).1) =
        koszulSign StateRing ((W₂.gaugeData.variables ι).listDegree P) (1 - W₂.deg s) := by
      rw [hd, koszulSign_add_left, mul_left_comm, koszulSign_comm (1 - _), koszulSign_mul_self,
        mul_one]
    have hr : ∀ x y z t : StateRing, x + (y + z) + t - z = x + t + y := fun _ _ _ _ => by ring
    rw [if_pos rfl, markedIntegral_cons_field P a Q c hn _ rfl, h1, mul_add, ← mul_assoc, hk] at h2
    exact (congrArg (· - _) h2).trans (hr _ _ _ _)
  · have h0 : linearPart (residualCross G W₂ W₁ (⟨Sum.inl (inA, i, s), v⟩ :
        (W₂.gaugeData.variables ι).Point)) = 0 := by
      have h0 : ∀ z, residualCross G W₂ W₁ (⟨Sum.inl (inA, i, s), v⟩ :
          (W₂.gaugeData.variables ι).Point) z = 0 := by
        intro z
        by_contra hz
        have hd := degree_add_eq_zero_of_residualCross_ne_zero G hz
        obtain ⟨⟨b, j, s'⟩ | _, w⟩ := z
        swap
        · exact hz rfl
        have hc : crossCoefficient G W₂ W₁ (inA, i, s) (b, j, s') ≠ 0 := fun h0 => hz (by
          simp [residualCross, couplingForm, h0, constantCoefficient, hbarMonomial_zero])
        rcases inA with _ | _ <;> rcases b with _ | _ <;> try exact hc rfl
        have hs : n < W₂.deg s := by simpa using h
        have hs' := W₁.deg_le s'
        change 1 - (W₂.deg s : ℤ) + ((W₁.deg s' : ℤ) - 2) = 0 at hd
        omega
      funext l
      rcases l with _ | ⟨z, _ | _⟩
      · rfl
      · exact h0 z
      · rfl
    refine ⟨seamField G W₁.deg i α, 0, rfl, funext fun a => funext fun c => ?_⟩
    rw [strippedLeft, h0, zero_mul', Pi.zero_apply, mul_zero, sub_zero, zero_smul, add_zero]
    rcases le_or_gt (W₂.deg s) n with hs | hs
    · obtain rfl : inA = false := by simpa using fun h' => h ⟨h', hs⟩
      refine (markedIntegral_cons_residual P a Q c hn false i s v hs α hα).trans ?_
      rw [if_neg (by simp), add_zero]
      rfl
    · exact markedIntegral_cons_residual_of_lt P a Q c hn inA i s v hs

variable (G W₂ W₁ ι) in
/-- The free actions of both pieces plus the form of the seam between their residual fields. -/
def seamExponent : List (compositeSpace n M.N ι (W₂.Res ⊕ W₁.Res) M.aPart
    (Sum.elim W₂.deg W₁.deg)).Point → StateRing :=
  comap (variableOnFirst G W₂.deg W₁.deg ι) W₂.residualAction +
    (comap (variableOnSecond G W₂.deg W₁.deg ι) W₁.residualAction +
      pairSum (variableOnFirst G W₂.deg W₁.deg ι) (variableOnSecond G W₂.deg W₁.deg ι)
        (pairEntries (residualCross G W₂ W₁)))

/-- **The exponent of the pairing along the seam of the states of two pieces**, on any residual
fields. -/
theorem hasExponent_of_isSeriesSeamPairing (hn : n ≠ 0)
    {V₂ : BFLikeTheory n M₂.M (1 : ι → ℤ)} {V₁ : BFLikeTheory n M₁.M (1 : ι → ℤ)}
    {Ψ₂ : List (W₂.fields ι).Point → StateRing} {Ψ₁ : List (W₁.fields ι).Point → StateRing}
    (h₂ : W₂.IsState V₂ Ψ₂) (h₁ : W₁.IsState V₁ Ψ₁)
    {F : List (compositeSpace n M.N ι (W₂.Res ⊕ W₁.Res) M.aPart
      (Sum.elim W₂.deg W₁.deg)).Point → StateRing} (hF : IsSeriesSeamPairing G Ψ₂ Ψ₁ F) :
    HasExponent (fun x => Sum.isLeft x.1) (seamExponent G ι W₂ W₁) F := by
  have hbi := isBiformal_markedIntegral G W₂ W₁ V₂.toInteraction V₁.toInteraction
  have hres : ∀ {P : PolarisedManifold n} {W : ResidualSpace P}
      (x : (W.gaugeData.variables ι).Point), isResidualVariable x = Sum.isLeft x.1 := by
    rintro P W ⟨x | x, v⟩ <;> rfl
  refine hasExponent_of_graphSum (F₀ := pairSum (variableOnFirst G W₂.deg W₁.deg ι)
    (variableOnSecond G W₂.deg W₁.deg ι)
      (markedIntegral G W₂ W₁ V₂.toInteraction V₁.toInteraction [] []))
    ⟨pairSum_mem hbi, fun l a c hl => ?_⟩
    (hasExponent_of_family (S := residualCross G W₂ W₁)
      (U := markedIntegral G W₂ W₁ V₂.toInteraction V₁.toInteraction)
      (p₂ := fun x => isResidualVariable x) (p₁ := fun x => isLetterVariable true x)
      (C := 3 * (maxArity V₂.toInteraction + maxArity V₁.toInteraction))
      (f₂ := fun x => 3 * (sideWeight true x + sideWeight false x))
      (f₁ := fun x => 3 * (sideWeight true x + sideWeight false x))
      (fun _ _ => degree_add_eq_zero_of_residualCross_ne_zero G)
      (isBiformal_pairEntries_residualCross G) (residualCross_mem_range G)
      (fun _ _ => isLeft_of_residualCross_ne_zero G) hbi (fun x h => (hres x).trans h)
      (fun P Q y _ _ hy => ?_) fun P Q hP hQ K a ys c ha hys hc h => ?_) h₂ h₁ hF
  · rw [pairSum_of_isOuterVariable hbi hl, W₂.graphSum_eq_feynmanState, W₁.graphSum_eq_feynmanState,
      ← markedSum_nil_eq_feynmanState, ← markedSum_nil_eq_feynmanState]
    exact isSeamIntegral_markedIntegral G W₂ W₁ _ _ [] a [] c
  · obtain ⟨z, r, hz, h⟩ := exists_strippedLeft_markedIntegral (G := G) hn V₂.toInteraction
      V₁.toInteraction P Q hy
    exact ⟨z, r, _, leafPairing M₂.boundaryOrientation y, hz,
      isLinearOfParity_leafPairing _ W₂.deg_le y, fun y' hy' =>
        leafPairing_eq_zero_of_alike ((hres y).trans (hy.trans ((hres y').trans hy').symm)), h⟩
  · refine coeff_eq_zero_of_isSeamIntegral_markedSum
      (isSeamIntegral_markedIntegral G W₂ W₁ _ _ P a Q (ys ++ c)) hP hQ
      (fun x hx => by rw [hres]; exact ha x hx) (fun x hx => by rw [hres]; exact hys x hx) ?_
    rw [letterCount_eq, letterCount_eq, ← List.sum_map_add, ← List.sum_map_add]
    rw [List.sum_map_mul_left, List.sum_map_mul_left] at h
    linarith

end FieldTheoryResults.BVBFV
