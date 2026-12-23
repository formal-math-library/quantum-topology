/-
Short covers of closed orbits are nondegenerate in coordinates.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Nondegenerate
import Canon.Lemmas.EmbeddedContact.Ends.TubeCover
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Basic
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Structure

/-!
# Short covers of closed orbits

If the closed orbits of period less than `L` are nondegenerate, the operators of the covers of an
orbit of period less than `L` are injective, in all coordinates near the orbit.

## Main result

* `EmbeddedContact.Ends.IsTube.isNondegenerateTube`
-/

open Manifold3 FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M}

/-- A tamed structure takes the direction of the line to the Reeb field. -/
theorem IsTamedStructure.apply_height_eq (hX : IsTamedStructure α X) (hα : IsContactForm o α)
    (x : M) : X x (1, 0) = (0, reebVector α x) :=
  Prod.ext (hX.apply_height x).1 ((Reeb.existsUnique_isReebVector hα x).unique
    (hX.apply_height x).2 (Ends.isReebVector_reebVector hα x))

namespace Ends

/-- **Short covers** of closed orbits are nondegenerate in every tube. -/
theorem IsTube.isNondegenerateTube [T2Space M] {γ : ℝ → M} {T L : ℝ} {Ψ : ℝ × ℂ → M}
    {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hΨ : IsTube X γ T Ψ K) (hX : IsTamedStructure α X)
    (hα : IsContactForm o α) (hn : IsNondegenerateBelow α L) (hγ : IsReebOrbit α γ T) {N : ℕ}
    (hN : N * T < L) : IsNondegenerateTube N K := fun _ hm hmN _ =>
  (hΨ.cover hm).injective_loopOperator hα hn (mul_pos (Nat.cast_pos.2 hm) hγ.1)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 hmN) hγ.1.le).trans_lt hN) hγ.2.1
    (hX.apply_height_eq hα)

end Ends

end EmbeddedContact
