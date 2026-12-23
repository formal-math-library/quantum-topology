/-
The constant family of a surface is a trivialised family.
-/
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.CONT.TrivialisedFamily

/-!
# The constant family

The surface of a diagram with the identity at every parameter is a trivialised family, pulled back
structures being the structures themselves.  So what is proved for paths near a parameter holds
for paths of one choice of data.

## Main results

* `FloerAnalysis.pullbackPath_refl`: the pullback by the identity.
* `FloerAnalysis.NearlySymmetricData.isTrivialisedFamily_refl`: the constant family.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport

noncomputable section

namespace FloerAnalysis

/-- The pullback of a path by the identity is the path. -/
theorem pullbackPath_refl {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ}
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    pullbackPath (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) ∞) J = J :=
  (eq_pullbackPath fun s x v => by
    simp only [Diffeomorph.coe_refl, mfderiv_id]
    rfl).symm

namespace NearlySymmetricData

variable {D : PointedDiagram} (A : NearlySymmetricData D)

/-- **The constant family is trivialised**, with no support. -/
theorem isTrivialisedFamily_refl :
    IsTrivialisedFamily (T := fun _ : ℝ => D.Surface)
      (fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞)
      (fun _ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) ∞)
      A.metric (fun _ => A.metric) univ 0 ∅ where
  isOpen_params := isOpen_univ
  base_mem := mem_univ _
  isClosed_support := isClosed_empty
  apply_of_notMem _ _ _ _ := rfl
  apply_base _ := rfl
  invariant _ _ := A.metric_mul_I
  area_eq _ _ x v w := by
    simp only [Diffeomorph.coe_refl, mfderiv_id]
    rfl
  contMDiffOn_tupleMap :=
    (show ContMDiff _ _ 1 (fun q : ℝ × (Fin D.d → D.Surface) => SymmetricProductSpace.mk q.2) from
      contMDiff_mk_real.comp contMDiff_snd).contMDiffOn
  contDiffOn_pullback x₀ := by
    simp only [pullbackPath_refl]
    exact (contDiffOn_coefficients A.isPath_complexStructurePath.1.2 x₀).comp
      contDiff_snd.contDiffOn fun b hb => hb.2

end NearlySymmetricData

end FloerAnalysis

end
