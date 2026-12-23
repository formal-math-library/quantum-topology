/-
The value of a diagram without circles, and changes of colours.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.BracketValue
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianFamily
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CanonicalLift
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.UnitTerms
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueUnique

/-!
# Values of diagrams without circles

The surgery value of a diagram without circles is its series with the colours read off, and a
change of colours keeps the number of trivalent vertices.

## Main results

* `FiniteTypeFoundations.IsSurgeryValue.eq_openSeries`
* `FiniteTypeFoundations.keep_vertexCount_recolour`
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi StrandChord Matrix

/-- A change of colours keeps the number of vertices. -/
theorem keep_vertexCount_recolour {C C' : Type} (m : ℕ) (u : C → C') (x : DiagramSpace ℚ C) :
    DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable m) (DiagramSpace.recolour ℚ u x) =
      DiagramSpace.recolour ℚ u (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable m) x) := by
  refine LinearMap.congr_fun
    (f := (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable m)).comp
      (DiagramSpace.recolour ℚ u).toLinearMap)
    (g := (DiagramSpace.recolour ℚ u).toLinearMap.comp
      (DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable m)))
    (DiagramSpace.hom_ext fun n L _ _ G col => ?_) x
  classical
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, DiagramSpace.recolour_of, DiagramSpace.keep_of,
    DiagramSpace.keep_of, apply_ite (DiagramSpace.recolour ℚ u), map_zero,
    DiagramSpace.recolour_of]

/-- The series of a diagram without circles is its value. -/
theorem IsSurgeryValue.eq_openSeries {g f : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}
    {D : QTangleDecomposition (ArcIndex g f ⊕ Fin 0)} {Lk : Matrix (Fin 0) (Fin 0) ℤ}
    {u : JacobiSeries ℚ (ArcIndex g f)} (hc : D.closed = Sum.isRight)
    (hu : IsSurgeryValue Φ D Lk u) :
    u = JacobiSeries.recolour ℚ (Sum.elim id Fin.elim0)
      (ofOpenSeries (ArcIndex g f ⊕ Fin 0)
        (canonicalLift (D.withNu Φ fun x => D.numMinima x + if Sum.isRight x then 1 else 0))) := by
  set G := ofOpenSeries (ArcIndex g f ⊕ Fin 0)
    (canonicalLift (D.withNu Φ fun x => D.numMinima x + if Sum.isRight x then 1 else 0)) with hGdef
  have hG : G = JacobiSeries.recolour ℚ Sum.inl
      (JacobiSeries.recolour ℚ (Sum.elim id Fin.elim0) G) * 1 := by
    rw [mul_one, JacobiSeries.recolour_recolour_apply]
    refine ((congrArg (fun w => JacobiSeries.recolour ℚ w G) (funext fun x => ?_)).trans
      (JacobiSeries.recolour_id_apply G)).symm
    rcases x with x | x
    · rfl
    · exact x.elim0
  have hgauss : IsGaussianAlong (Lk.map ((↑) : ℤ → ℚ)) G :=
    hG ▸ (isGaussianAlong_one_of_isEmpty _).recolour_inl_mul _
  rw [IsSurgeryValue.eq hc hu ⟨hu.1, _, isSymmetrizedLift_canonicalLift _ _, hgauss, rfl⟩]
  have hsig : signatureFactor Φ Lk = 1 := by
    have h : ∀ M : Matrix (Fin 0) (Fin 0) ℝ, M.posInertia = 0 ∧ M.negInertia = 0 := fun M => by
      simp [Matrix.posInertia, Matrix.negInertia]
    rw [signatureFactor, (h _).1, (h _).2, pow_zero, pow_zero, mul_one]
  rw [hsig, map_one, one_mul]
  conv_lhs => rw [← hGdef, hG]
  rw [gaussianIntegralAlong_recolour_inl_mul _ (isGaussianAlong_one_of_isEmpty _),
    gaussianIntegralAlong_one_of_isEmpty, mul_one]

end FiniteTypeFoundations
