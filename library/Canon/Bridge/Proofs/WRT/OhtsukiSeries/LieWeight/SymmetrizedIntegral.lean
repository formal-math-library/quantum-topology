/-
The weights of the symmetrised integral in the representations of `sl_2`.
-/
import Canon.Aarhus.Integral
import Canon.Aarhus.Proofs.FramingLift
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.LieWeight.ClosureWeight
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.LieWeight.FramingTwist
import Canon.Lemmas.Jacobi.SO3Colours.Symmetrization
import Canon.Lemmas.Jacobi.Wheeling.StrutGlue
import Canon.Lemmas.LieSuper.SlTwoTrace.Symmetrized

/-!
# The traces of the symmetrised integral and the weight series of the closed link

The symmetrisation turns the trace functional of the spin matrices on the polynomial of an open
diagram into the weight on the strands, and the terms of `Ž(T)` and of the modified framed
integral of the closure are pairs.  So the series of the traces of `σ Ž(T)` is the weight series
of the final framed integral times one factor of `ν` for each circle.

## Main results

* `Aarhus.colouredWeight_pbwEquiv`
* `Aarhus.mk_spinTrace_symmetrizedIntegral`
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi SlTwoTrace

variable {m : ℕ}

/-- A sum over the orderings of a list is a sum over the permutations of its places. -/
theorem sum_map_permutations_eq_sum_perm {α M : Type*} [AddCommMonoid M] (l : List α)
    (g : List α → M) :
    (l.permutations.map g).sum =
      ∑ π : Equiv.Perm (Fin l.length), g (List.ofFn fun i => l.get (π i)) := by
  conv_lhs => rw [← List.map_get_finRange l, ← List.map_permutations, List.map_map]
  rw [List.sum_map_permutations_eq_sum_equiv (List.nodup_finRange _) List.mem_finRange
    (List.length_finRange)]
  exact Finset.sum_congr rfl fun π _ => congrArg g List.map_ofFn

/-- The trace functional on a product of the coordinates of the colours. -/
theorem spinTrace_prod_coordinateProd (n : Colour m → ℕ) (c : Colour m → List (Fin 3)) :
    spinTrace n (∏ s, coordinateProd ℂ m s (c s)) =
      ∏ s, (((c s).length.factorial : ℂ)⁻¹ *
        ((c s).permutations.map (traceFactor (fun s => spinMatrix (n s)) s)).sum) := by
  have h : ∀ s, coordinateProd ℂ m s (c s) = ∏ i, MvPolynomial.X (s, (c s).get i) := fun s => by
    rw [coordinateProd, ← List.prod_ofFn]
    conv_lhs => rw [← List.ofFn_get (c s), List.map_ofFn]
    rfl
  rw [Finset.prod_congr rfl fun s _ => h s, spinTrace_prod]
  refine Finset.prod_congr rfl fun s _ => congrArg _ ?_
  rw [sum_map_permutations_eq_sum_perm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [traceFactor, List.map_ofFn]
  rfl

/-- **The weight of a symmetrised open diagram in the representations of `sl_2`** is the trace
functional at its polynomial. -/
theorem colouredWeight_pbwEquiv (n : Colour m → ℕ) (y : TangleSpace ℂ (colourKinds m)) :
    colouredWeight (isSpinFamily_spinMatrix n) (fun _ => SiteKind.interval) (fun _ => Or.inl rfl)
        (pbwEquiv m y) = spinTrace n (so3Polynomial ℂ m y) :=
  colouredWeight_symmetrizationEquiv _ (spinTrace n) (spinTrace_prod_coordinateProd n) y

/-- **The trace series of `σ Ž(T)`** for a string link whose reduced closure is the Morse link
`D`: the weight series of the final framed integral and, for every circle, that of `ν`. -/
theorem mk_spinTrace_symmetrizedIntegral (n : Fin m → ℕ) (hn : ∀ i, n i ≠ 0) (z : ℂ)
    {T : TangleB m 0} {D : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hD : D.toLink.IsMorse) (h : IsReducedClosure T D.toLink) :
    PowerSeries.mk (fun d => z ^ d * spinTrace n (so3Polynomial ℂ m
        (GradedCompletion.component _ d (symmetrizedIntegral T D.framing)))) =
      (∏ i, PowerSeries.C (n i : ℂ)⁻¹ *
          colouredSeries (isSpinFamily_spinMatrix fun _ : Fin 1 => n i) z LMO.modifiedIntegral.nu) *
        colouredSeries (isSpinFamily_spinMatrix n) z
          (Kontsevich.finalFramedIntegral D.toLink D.framing) := by
  have h1 : PowerSeries.mk (fun d => z ^ d * spinTrace n (so3Polynomial ℂ m
      (GradedCompletion.component _ d (symmetrizedIntegral T D.framing)))) =
      colouredSeries (isSpinFamily_spinMatrix n) z (LMO.modifiedIntegral D) := by
    ext d
    rw [PowerSeries.coeff_mk, coeff_colouredSeries, symmetrizedIntegral,
      GradedCompletion.component_mk, ← colouredWeight_pbwEquiv, LinearEquiv.apply_symm_apply,
      colouredWeight_eq_of_mem_closurePairs _ (mk_checkedStringLinkIntegral_mem_closurePairs hD h d)]
    rfl
  rw [h1, FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse hD,
    colouredSeries_foldr_connectedSum _ _ (fun i => Nat.cast_ne_zero.2 (hn i))
      (fun i => exists_eq_smul_one_of_forall_commute (n i)), ← Fin.prod_univ_def]

end Aarhus

end
