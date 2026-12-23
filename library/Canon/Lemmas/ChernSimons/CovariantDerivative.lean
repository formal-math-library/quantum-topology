/-
Exact variations are the derivatives of sections along horizontal vectors.
-/
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.MomentDerivative

/-!
# The covariant derivative of the sections of the adjoint bundle

A connection on a principal bundle differentiates a section of the adjoint bundle along the
horizontal lifts of the tangent vectors of the surface.  So the exact variations of the connection
are the one-forms with values in the adjoint bundle that are such derivatives.

## Main results

* `ChernSimons.SurfaceBundle.isExactVariation_iff_horizontal`
-/

open Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

open FurtherTheorems.ClassicalChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}

omit [IsTopologicalGroup G] in
/-- **Exact variations are covariant derivatives.** A variation is exact at the connection `A`
exactly when it is, on the horizontal vectors of `A`, the derivative of a section `ξ` of the adjoint
bundle. -/
theorem isExactVariation_iff_horizontal (A : P.Connection) (a : P.Variation) :
    P.IsExactVariation A a ↔ ∃ ξ : P.bundle.E → GroupLieAlgebra I G,
      ContMDiff P.IQ 𝓘(ℝ, E) ∞ (fun q => @id E (ξ q)) ∧
      (∀ (g : G) q, ξ (op g • q) = LieGroup.adjoint I G g⁻¹ (ξ q)) ∧
      ∀ q (w : TangentSpace P.IQ q), A.1 q w = 0 →
        a.1 q w = @id (GroupLieAlgebra I G) (mfderiv P.IQ 𝓘(ℝ, E) (fun q => @id E (ξ q)) q w) := by
  constructor
  · rintro ⟨ξ, hξ, hξg, h⟩
    refine ⟨ξ, hξ, hξg, fun q w hw => (h q w).trans ?_⟩
    rw [hw, zero_lie, add_zero]
  · rintro ⟨ξ, hξ, hξg, h⟩
    obtain ⟨b, hb⟩ := exists_covariantDerivative A hξ hξg
    refine ⟨ξ, hξ, hξg, fun q w => Eq.trans ?_ (hb q w)⟩
    let v : TangentSpace P.IQ q := mfderiv I P.IQ (fun g : G => op g • q) 1 (A.1 q w)
    have hv : A.1 q (w - v) = 0 :=
      (map_sub (A.1 q) w v).trans (sub_eq_zero.2 (A.2.vertical q (A.1 q w)).symm)
    have ha : a.1 q w = a.1 q (w - v) := Eq.symm ((map_sub (a.1 q) w v).trans
      (sub_eq_self.2 (variation_vertical a q (A.1 q w))))
    have hb' : b.1 q w = b.1 q (w - v) := Eq.symm ((map_sub (b.1 q) w v).trans
      (sub_eq_self.2 (variation_vertical b q (A.1 q w))))
    rw [ha, hb', h q _ hv, hb q, hv, zero_lie, add_zero]

end ChernSimons.SurfaceBundle
