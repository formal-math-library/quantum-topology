/-
BV pushforwards between spaces without residual coordinates.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalReduction
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualFrame
import Canon.FieldTheoryResults.BVBFV.SeriesPushforward

/-!
# Spaces without residual coordinates

Without residual fields, or without components, there is nothing to integrate out, and the BV
pushforward keeps constants.

## Main results

* `FieldTheoryResults.BVBFV.isPushforward_smul_one`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P} {ι : Type} [Fintype ι]
  [IsEmpty (ι × W.Res)] [IsEmpty (ι × W'.Res)]

/-- **Without coordinates the BV pushforward keeps constants.** -/
theorem isPushforward_smul_one {M : Bool → W'.Res → W.Res → ℝ} (hM : IsResidualReduction W W' M)
    (L : Submodule ℝ (Bool × ι × W.Res → ℝ)) (s : StateRing) :
    W.IsPushforward W' M L (s • one) (s • one) := by
  have h1 {B : GradedSpace.{0}} {de : Fin 0 → ℤ}
      (g : List (B.prod (lineSpace de)).Point → StateRing) (q : Matrix (Fin 0) (Fin 0) ℝ) :
      mul (exponential (quadraticExponent de q B) (quadraticExponent_nil de q B)) g = g := by
    rw [exponential_eq_exp, quadraticExponent_noLines, ← exponential_eq_exp rfl, exponential_zero,
      one_mul']
  let g : List ((compositeSpace n P.N ι W'.Res P.aPart W'.deg).prod
      (lineSpace fun i : Fin 0 => i.elim0)).Point → StateRing := s • one
  refine ⟨hM, Submodule.smul_mem _ _ one_mem, ⟨fun x => isEmptyElim x.2, fun v w => ?_⟩, 0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, Equiv.equivOfIsEmpty _ _, 1, g,
    1, 0, fun l => g (l.map fun x => ⟨Sum.inl x.1, x.2⟩), ⟨Subsingleton.elim _ _,
      fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, Subsingleton.elim _ _⟩,
    fun x => isEmptyElim x, fun r => r.elim0,
    Submodule.smul_mem _ _ one_mem, fun r => r.elim0, ?_, fun ħ hħ => ?_, fun l => ?_, ?_⟩
  · have h2 {W : ResidualSpace P} [IsEmpty (ι × W.Res)] (v w : Bool × ι × W.Res → ℝ) :
        coordinatePairing n W.deg v w = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => isEmptyElim (i, r)
    rw [h2, h2]
  · rw [h1, comap_frameMap _ _ _ (Submodule.smul_mem _ _ one_mem), comap_smul,
      IntervalWitness.comap_one]
  · rw [gaussianIntegral_noLines hħ]
    simp [frameBerezinian]
  · rw [expectationValue_noLines]
    exact isValueAtHbar_C _
  · funext l
    simp [g, hbarMonomial, one]

end FieldTheoryResults.BVBFV
