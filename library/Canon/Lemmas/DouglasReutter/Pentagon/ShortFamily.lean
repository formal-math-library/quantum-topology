/-
The short side of the pentagon over a complete family, and the 10j symbols as pairings.
-/
import Canon.Lemmas.DouglasReutter.Moves.Basic
import Canon.Lemmas.DouglasReutter.Pentagon.ShortSide

/-!
# The 10j symbols around the short side

The 10j symbol of ten 1-morphisms pairs the composite along the long side of the pentagon with the
composite along the short side in the opposite direction.  With the expansion along the short side
the positive symbols, contracted over a complete family on the short triangle, recover the long
composite under every linear form.

## Main results

* `DouglasReutter.Moves.posValue_eq_tracePairing`, `negValue_eq_tracePairing`: the two symbols as
  pairings.
* `DouglasReutter.Moves.eq_sum_composeShortPos_family`: the expansion over a `HomFamily`.
* `DouglasReutter.Moves.sum_posValue_mul`: contraction of a positive symbol along the short side.
-/

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal}
  (S : Pivotal P)

/-- The dual family pairs with a 2-morphism to its coordinate. -/
theorem tracePairing_homDual {A X : B} (f g : A ⟶ X) (i : Fin (Module.finrank k (f ⟶ g)))
    (a : f ⟶ g) : h.tracePairing S g f (homDual h S f g i) a = (homBasis h f g).repr a i := by
  have := h.isPerfPair_tracePairing S g f
  exact (LinearMap.congr_fun
    ((h.tracePairing S g f).apply_symm_toPerfPair_self ((homBasis h f g).coord i)) a).trans
    ((homBasis h f g).coord_apply i a)

variable {O₀₁ O₁₂ O₂₃ O₃₄ O₀₂ O₁₃ O₂₄ O₀₃ O₁₄ O₀₄ : B}
  (t₀₁₂ : M.tensorObj O₀₁ O₁₂ ⟶ O₀₂) (t₁₂₃ : M.tensorObj O₁₂ O₂₃ ⟶ O₁₃)
  (t₂₃₄ : M.tensorObj O₂₃ O₃₄ ⟶ O₂₄) (t₀₁₃ : M.tensorObj O₀₁ O₁₃ ⟶ O₀₃)
  (t₀₂₃ : M.tensorObj O₀₂ O₂₃ ⟶ O₀₃) (t₁₂₄ : M.tensorObj O₁₂ O₂₄ ⟶ O₁₄)
  (t₁₃₄ : M.tensorObj O₁₃ O₃₄ ⟶ O₁₄) (t₀₁₄ : M.tensorObj O₀₁ O₁₄ ⟶ O₀₄)
  (t₀₂₄ : M.tensorObj O₀₂ O₂₄ ⟶ O₀₄) (t₀₃₄ : M.tensorObj O₀₃ O₃₄ ⟶ O₀₄)

/-- The positive symbol pairs the long composite with the negative short one. -/
theorem posValue_eq_tracePairing (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄)
    (b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄) :
    posValue h S t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ a₄ a₂ a₀ b₃ b₁ =
      h.tracePairing S _ _
        (composeShortNeg M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄ t₀₃₄ b₁ b₃)
        (composeLongPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₃₄ a₄ a₂ a₀) := by
  change _ = h.endUnitEquiv (S.backTrace (_ ≫ _))
  simp only [posValue, pentagonPos, composeLongPos, composeShortNeg, Category.assoc]

/-- The negative symbol pairs the negative long composite with the positive short one. -/
theorem negValue_eq_tracePairing (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄)
    (a₃ : assocLeft M t₀₁₂ t₀₂₄ ⟶ assocRight M t₁₂₄ t₀₁₄)
    (b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄)
    (b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄)
    (b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) :
    negValue h S t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ a₁ a₃ b₀ b₂ b₄ =
      h.tracePairing S _ _
        (composeLongNeg M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₃₄ b₄ b₂ b₀)
        (composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄ t₀₃₄ a₁ a₃) := by
  change _ = h.endUnitEquiv (S.backTrace (_ ≫ _))
  simp only [negValue, pentagonNeg, composeLongNeg, composeShortPos, Category.assoc]

/-- **The short side over a complete family**: every 2-morphism is the sum of the composites of
the bases, weighted by `dim [024]` and its pairings with the composites of the dual families. -/
theorem eq_sum_composeShortPos_family (R : HomFamily (M.tensorObj O₀₂ O₂₄) O₀₄)
    (φ : pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ ⟶
      eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄) :
    φ = ∑ i, h.dim S (R.hom i) • ∑ j, ∑ l,
      h.tracePairing S _ _
          (composeShortNeg M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ (R.hom i) t₀₃₄
            (homDual h S _ _ j) (homDual h S _ _ l)) φ •
        composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ (R.hom i) t₀₃₄
          (homBasis h _ _ j) (homBasis h _ _ l) :=
  eq_sum_composeShortPos h S t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₃₄ R.hom R.simple R.exists_iso
    (fun i j hij => ⟨fun e => hij (R.eq_of_iso i j ⟨e⟩)⟩) _ _ _ _
    (fun _ _ _ => tracePairing_homDual h S _ _ _ _) (fun _ _ _ => tracePairing_homDual h S _ _ _ _)
    φ

/-- **Contraction along the short side**: the positive symbols contracted over a complete family
on `024`, against any linear form on the short composites, give that form on the long one. -/
theorem sum_posValue_mul (R : HomFamily (M.tensorObj O₀₂ O₂₄) O₀₄)
    (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄)
    (F : (pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄ ⟶
      eqToHom (pentagon_assoc M O₀₁ O₁₂ O₂₃ O₃₄) ≫
        (M.tensorLeft O₀₁).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄) →ₗ[k] k) :
    ∑ i, h.dim S (R.hom i) *
      contraction h S (assocLeft M t₀₂₃ t₀₃₄) (assocRight M t₂₃₄ (R.hom i)) (fun e₁ d₁ =>
        contraction h S (assocLeft M t₀₁₂ (R.hom i)) (assocRight M t₁₂₄ t₀₁₄) fun e₃ d₃ =>
          posValue h S t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ (R.hom i) t₀₃₄ a₄ a₂ a₀ d₃ d₁ *
            F (composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ (R.hom i) t₀₃₄ e₁ e₃)) =
      F (composeLongPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₃₄ a₄ a₂ a₀) := by
  conv_rhs => rw [eq_sum_composeShortPos_family h S t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₃₄ R
    (composeLongPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₃₄ a₄ a₂ a₀)]
  simp only [map_sum, map_smul, smul_eq_mul, contraction, posValue_eq_tracePairing]

end DouglasReutter.Moves
