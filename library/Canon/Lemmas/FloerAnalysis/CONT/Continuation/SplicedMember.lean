/-
Gluing a nondegenerate zero with a piece.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedPieces

/-!
# Gluing with a member

A member is a zero at which the linearisation is bijective, as a regular solution of index zero
of a continuation equation is: nothing translates it, so it is a piece without normalisations.
Spliced at a long neck with a piece on either side it gives exactly one zero near the spliced
section that has the normalisation of that piece.

## Main definitions

* `FloerAnalysis.GLUA.Piece.ofBijective`: the piece of a member.

## Main results

* `FloerAnalysis.GLUA.exists_spliced_zero_member_right`,
  `FloerAnalysis.GLUA.exists_spliced_zero_member_left`: gluing with a member.
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology

noncomputable section

namespace FloerAnalysis.GLUA

variable {S : Type*} [MeasurableSpace S] {μ : Measure (S × ℝ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {hμ : IsTimeInvariant μ}
  {W : Submodule ℝ (Lp (V × V × V) p μ)} {K : ℝ} {hW : IsJetSpace W hμ K}

/-- A zero with bijective linearisation as a piece without normalisations. -/
def Piece.ofBijective [CompleteSpace V] [CompleteSpace W] (c : GLUB.Coefficients μ p V) (sol : W)
    (hle : ∀ᵐ q ∂μ, ‖((sol : Lp (V × V × V) p μ) q).1‖ ≤ c.radius / 2)
    (hbd : ∃ M, ∀ᵐ q ∂μ, ‖(sol : Lp (V × V × V) p μ) q‖ ≤ M) (hin : c.InBall hW.jets sol)
    (hop : c.op hW.jets sol = 0) (hbij : Function.Bijective (c.deriv hW.jets hin)) : Piece hW where
  coeff := c
  sol := sol
  ae_norm_sol_le := hle
  exists_jet_bound := hbd
  inBall := hin
  op_sol := hop
  rank := 0
  functional := 0
  window := 0
  functional_eq_zero _ _ := rfl
  exists_equiv := ⟨(ContinuousLinearEquiv.ofBijective (c.deriv hW.jets hin)
      (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)).trans
      (ContinuousLinearEquiv.prodUnique ℝ (Lp V p μ) (Fin 0 → ℝ)).symm,
    fun _ => Prod.ext rfl (Subsingleton.elim _ _)⟩

/-- A piece without normalisations normalises nothing. -/
theorem Piece.functional_of_rank_eq_zero {P : Piece hW} (h : P.rank = 0) (ξ : W) :
    P.functional ξ = 0 :=
  funext fun i => (Fin.cast h i).elim0

/-- **Gluing a piece and a member.**  For long necks exactly one section near the spliced one
solves the spliced equation and has the normalisation of the piece. -/
theorem exists_spliced_zero_member_right {ν : Measure S} [SFinite ν] (hν : μ = ν.prod volume)
    [CompleteSpace V] (hp : p ≠ ∞) {P₁ P₂ : Piece hW} {R : ℝ} (hJ : IsJoined P₁ P₂ R)
    (hmember : P₂.rank = 0) :
    ∃ m > 0, ∃ η : ℝ → W, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ T in atTop,
      ((spliceCoefficients hμ P₁.coeff P₂.coeff T).op hW.jets (splicedSection P₁ P₂ T + η T) = 0 ∧
        P₁.functional (hW.shift (-T) (η T)) = 0 ∧ ∀ᵐ q ∂μ, ‖hW.jets.val (η T) q‖ ≤ m) ∧
      ∀ ζ, (spliceCoefficients hμ P₁.coeff P₂.coeff T).op hW.jets (splicedSection P₁ P₂ T + ζ) = 0 →
        P₁.functional (hW.shift (-T) ζ) = 0 → (∀ᵐ q ∂μ, ‖hW.jets.val ζ q‖ ≤ m) → ζ = η T := by
  obtain ⟨m, hm, η, hη, h⟩ := exists_spliced_zero_of_pieces hν hp hJ
  exact ⟨m, hm, η, hη, h.mono fun T ⟨⟨h₁, h₂, _, h₄⟩, hu⟩ => ⟨⟨h₁, h₂, h₄⟩, fun ζ a b c =>
    hu ζ a b (Piece.functional_of_rank_eq_zero hmember _) c⟩⟩

/-- **Gluing a member and a piece.**  The mirror image of
`FloerAnalysis.GLUA.exists_spliced_zero_member_right`. -/
theorem exists_spliced_zero_member_left {ν : Measure S} [SFinite ν] (hν : μ = ν.prod volume)
    [CompleteSpace V] (hp : p ≠ ∞) {P₁ P₂ : Piece hW} {R : ℝ} (hJ : IsJoined P₁ P₂ R)
    (hmember : P₁.rank = 0) :
    ∃ m > 0, ∃ η : ℝ → W, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ T in atTop,
      ((spliceCoefficients hμ P₁.coeff P₂.coeff T).op hW.jets (splicedSection P₁ P₂ T + η T) = 0 ∧
        P₂.functional (hW.shift T (η T)) = 0 ∧ ∀ᵐ q ∂μ, ‖hW.jets.val (η T) q‖ ≤ m) ∧
      ∀ ζ, (spliceCoefficients hμ P₁.coeff P₂.coeff T).op hW.jets (splicedSection P₁ P₂ T + ζ) = 0 →
        P₂.functional (hW.shift T ζ) = 0 → (∀ᵐ q ∂μ, ‖hW.jets.val ζ q‖ ≤ m) → ζ = η T := by
  obtain ⟨m, hm, η, hη, h⟩ := exists_spliced_zero_of_pieces hν hp hJ
  exact ⟨m, hm, η, hη, h.mono fun T ⟨⟨h₁, _, h₃, h₄⟩, hu⟩ => ⟨⟨h₁, h₃, h₄⟩, fun ζ a b c =>
    hu ζ a (Piece.functional_of_rank_eq_zero hmember _) b c⟩⟩

end FloerAnalysis.GLUA
