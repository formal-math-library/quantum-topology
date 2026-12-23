/-
Commutation of weighted grid complexes as a homotopy equivalence of commuting maps.
-/
import Canon.Lemmas.Dowlin.CommutePlanar
import Canon.Lemmas.Dowlin.PairFactorisation

/-!
# Commutation as a homotopy equivalence

The maps of a commutation anticommute with the weighted boundaries.  Composing one of them with
the signs of the states makes them commute, so a commutation with unit hexagon weight is a
`LinearMap.HomotopyEquivalence`.

## Main declarations

* `Grid.weightedBoundarySwapEquiv`: commutation of two adjacent columns.
-/

namespace Grid

variable {n : ℕ} {A : Type*} [CommRing A] {T : SignAssignment n} {w : Fin n × Fin n → A}
  {i j ra rb : Fin n}

/-- **Commutation of two adjacent columns with unit hexagon weight**, as a homotopy equivalence
of commuting maps. -/
noncomputable def weightedBoundarySwapEquiv (hij : (i : ℕ) + 1 = j) (hab : ra ≠ rb)
    (hu : IsUnit (hexWeight w i j ra rb)) :
    (weightedBoundary T w).HomotopyEquivalence (weightedBoundary T (swapWeight i j w)) where
  toMap := signStates ∘ₗ pentMap T w i j ra
  invMap := (↑hu.unit⁻¹ : A) • (pentMap' T w i j rb ∘ₗ signStates)
  homotopy := (↑hu.unit⁻¹ : A) • hexMap T w i j ra rb
  homotopy' := -((↑hu.unit⁻¹ : A) •
    (signStates ∘ₗ hexMap T (swapWeight i j w) i j rb ra ∘ₗ signStates))
  toMap_comm v := by
    have hσ := LinearMap.congr_fun (signStates_comp_rectCount T
      (fun r => cellWeight (swapWeight i j w) r.rect.chain)) (pentMap T w i j ra v)
    have h := LinearMap.congr_fun (weightedBoundary_comp_pentMap (T := T) (w := w) hij ra) v
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.zero_apply] at hσ h ⊢
    change signStates (weightedBoundary T (swapWeight i j w) _) =
      -weightedBoundary T (swapWeight i j w) _ at hσ
    rw [← neg_eq_iff_eq_neg.2 hσ, eq_neg_of_add_eq_zero_left h, map_neg, neg_neg]
  invMap_comm v := by
    have hσ := LinearMap.congr_fun (signStates_comp_rectCount T
      (fun r => cellWeight (swapWeight i j w) r.rect.chain)) v
    have h := LinearMap.congr_fun (weightedBoundary_comp_pentMap' (T := T) (w := w) hij rb)
      (signStates v)
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.zero_apply, LinearMap.smul_apply, map_smul] at hσ h ⊢
    change signStates (weightedBoundary T (swapWeight i j w) v) =
      -weightedBoundary T (swapWeight i j w) _ at hσ
    rw [hσ, map_neg, eq_neg_of_add_eq_zero_left h]
  invMap_toMap v := by
    have h := LinearMap.congr_fun (pentMap'_comp_pentMap (T := T) (w := w) hij hab) v
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, signStates_signStates, map_smul] at h ⊢
    rw [h, smul_add, smul_add, smul_smul, IsUnit.val_inv_mul, one_smul]
  toMap_invMap v := by
    have h := LinearMap.congr_fun (pentMap_comp_pentMap' (T := T) (w := w) hij hab) (signStates v)
    have hσ₁ := LinearMap.congr_fun (signStates_comp_rectCount T
      (fun r => cellWeight (swapWeight i j w) r.rect.chain))
      (hexMap T (swapWeight i j w) i j rb ra (signStates v))
    have hσ₂ := LinearMap.congr_fun (signStates_comp_rectCount T
      (fun r => cellWeight (swapWeight i j w) r.rect.chain)) v
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.neg_apply, map_smul, map_neg] at h hσ₁ hσ₂ ⊢
    change signStates (weightedBoundary T (swapWeight i j w) _) =
      -weightedBoundary T (swapWeight i j w) _ at hσ₁
    change signStates (weightedBoundary T (swapWeight i j w) v) =
      -weightedBoundary T (swapWeight i j w) _ at hσ₂
    rw [h, map_add, map_add, map_smul, signStates_signStates, hσ₁,
      show signStates (weightedBoundary T (swapWeight i j w) v) =
        -weightedBoundary T (swapWeight i j w) (signStates v) from hσ₂, map_neg, map_neg,
      smul_add, smul_add, smul_smul, IsUnit.val_inv_mul, one_smul, smul_neg, smul_neg, neg_neg]

end Grid
