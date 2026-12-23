import Canon.CobordismSingularities.Proofs.Looping.Base
import Canon.Lemmas.CobordismSingularities.Test.ConePath

/-!
# The unlooped cone

The cone of a height is an arrow out of the unit of the bordisms with free boundary: its start is
empty, and so is that of the straight path from it to the half-interval.  So the map out of the
pointed cell given by it is seen as an equivalence by targets with duals.

## Main results

* `CobordismSingularities.Looping.isEquivFor_cellNat_coneVertex`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord CobordismLow CobordismLow.Local
  CobordismProgram CobordismProgram.Retract
open CobordismSingularities.Test

noncomputable section

namespace CobordismSingularities.Looping

variable {n : ℕ}

variable {h h' : ℝ → ℝ} {l : ℕ}

/-- Along the straight path of a height, the half over the first interval is empty. -/
theorem half_le_of_mem_conePath (hh : IsConeHeight h h') (w : Fin (l + 1) → ℝ)
    {z : Fold.FrGraph n (n + 1) l}
    (hz : z ∈ curveGraph (pathIntervals n l) w (pathProfile hh) fun τ => 1 + max τ 0)
    (h0 : 0 ≤ z.1.1.1 0) : 1 / 2 ≤ z.1.1.2.1 0 := by
  obtain ⟨-, -, hx, -⟩ := hz
  have τ0 : 0 ≤ ExtSimplex.stepTime w z.1.1.2.2 := Real.smoothTransition.nonneg _
  have τ1 : ExtSimplex.stepTime w z.1.1.2.2 ≤ 1 := Real.smoothTransition.le_one _
  set σ := z.1.1.1 0 + z.1.1.2.1 0 - 1 / 2 with hσdef
  change z.1.1.1 0 = (1 - _) * (σ - h σ) + _ * (σ / 2) at hx
  have hσ : 0 ≤ σ := by
    by_contra hlt
    push Not at hlt
    rcases hh.position σ with hp | hp
    · have hr : σ - h σ < 0 := neg_of_mul_pos_right hp hlt.le
      rcases eq_or_lt_of_le τ0 with e | hpos
      · rw [← e] at hx
        linarith
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 τ1) hr.le,
          mul_neg_of_pos_of_neg hpos (by linarith : σ / 2 < 0)]
    · exact hlt.ne hp
  have hmono : Monotone h := monotone_of_hasDerivAt_nonneg hh.hasDerivAt hh.nonneg
  have h1 : 0 ≤ h σ := hh.zero ▸ hmono hσ
  nlinarith [mul_nonneg τ0 hσ, mul_nonneg (sub_nonneg.2 τ1) h1]

/-- The start of every cell of the straight path is empty. -/
theorem mem_emptySub_conePathTuple (hh : IsConeHeight h h') (w : Fin (l + 1) → ℝ) :
    (emptySub n).Mem (((bdryDiagram n).map (rowEdge n 1 sourceEnd)).app (op ⦋l⦌)
      (conePathTuple n hh w)) := by
  intro β
  refine Set.eq_empty_of_forall_notMem ?_
  rintro z ⟨hz, hbox⟩
  obtain ⟨γ, -, hg, hh0⟩ := Set.mem_iUnion₂.1 hz
  have h1 : z.1.1.2.1 0 < 1 / 4 := (hbox 0).2
  linarith [half_le_of_mem_conePath hh w hg hh0]

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}

/-- **The cone is an arrow out of the unit that classifies boundary conditions**: the map out of
the pointed cell given by it is seen as an equivalence by targets with duals. -/
theorem isEquivFor_cellNat_coneVertex (hh : IsConeHeight h h')
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    IsEquivFor C ((arrowPart n).cellNat (A := freeBoundaryBord n) (coneVertex n hh)
      (isTrivialOn_arrowPart_of_mem_emptySub _ (mem_emptySub_conePathTuple hh _))) := by
  let X := ((freeBoundaryBord n).obj (1 : ℕ)).obj (op (arrowIndex n))
  have h0 : X.δ 1 (conePathEdge n hh) = coneVertex n hh := by
    refine (spatial_conePathTuple hh (SimplexCategory.δ (1 : Fin 2)).toOrderHom _).trans ?_
    exact congrArg (conePathTuple n hh) (funext fun j => by fin_cases j; exact Nat.cast_zero)
  have h1 : X.δ 0 (conePathEdge n hh) = halfInterval n := by
    refine (spatial_conePathTuple hh (SimplexCategory.δ (0 : Fin 2)).toOrderHom _).trans ?_
    refine (congrArg (conePathTuple n hh) (funext fun j => ?_)).trans (conePathTuple_one hh)
    fin_cases j
    exact Nat.cast_one
  exact isEquivFor_cellNat_arrow_of_edge
    (g := conePathEdge n hh) (mem_emptySub_conePathTuple hh _) h0 h1 _ _
    (isEquivFor_cellNat_halfInterval hC hD)

end CobordismSingularities.Looping
