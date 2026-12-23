/-
The series of a knot among open Jacobi diagrams and its symmetrisation.
-/
import Canon.Aarhus.SurgeryPairing
import Canon.Lemmas.Jacobi.FullWheelingLink
import Canon.Lemmas.Links2.WheeledKontsevich.LeggedPart

/-!
# The series of a knot among open Jacobi diagrams

The series `σ Z(K⁰)` of a knot `K` is its Kontsevich integral with framing zero, carried from the
circle to diagrams with free legs by the inverse of the symmetrisation map `χ`, which takes the
average over all orders of the legs.

## Main results

* `Aarhus.map_eq_knotOpenIntegral_iff`: it is the only series whose symmetrisation is `Z(K⁰)`.
* `Aarhus.symmetrization_component_knotOpenIntegral`: the same symmetrisation among all diagrams.
-/

open Jacobi GradedCompletion
open scoped Manifold

namespace Aarhus

variable (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)

/-- **The series `σ Z(K⁰)` is determined by its symmetrisation.**  A series `s` of open diagrams
with a leg on every component, read among all open diagrams, is the series of the knot `K` exactly
when `χ s` is the Kontsevich integral of `K` with framing zero. -/
theorem map_eq_knotOpenIntegral_iff
    (s : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Unit => SiteKind.asterisk))) :
    map (FullOpenSpace.ofOpenAlgHom ℂ) (fun _ _ h => FullOpenSpace.ofOpen_mem_degreePart h) s =
        knotOpenIntegral K ↔
      completedSymmetrization ℂ s =
        ofCompletedChordSpace ℂ (Kontsevich.framedLinkIntegral ⟨K, fun _ => 0⟩) := by
  let e := LinearEquiv.ofBijective _ (completedSymmetrization_bijective ℂ)
  refine Iff.trans ⟨fun h => GradedCompletion.ext fun d => ?_, fun h => congrArg _ h⟩
    e.eq_symm_apply
  exact Published2.Links.KnotSeries.ofOpen_injective ℂ
    (congrArg (component (FullOpenSpace.degreePart ℂ) d) h)

/-- The symmetrisation map of all open diagrams carries the series of a knot to its Kontsevich
integral with framing zero, in every degree. -/
theorem symmetrization_component_knotOpenIntegral (d : ℕ) :
    (FullOpenSpace.symmetrization ℂ fun _ => true)
        (component (FullOpenSpace.degreePart ℂ) d (knotOpenIntegral K)) =
      @SupportSpace.ofTangle ℂ _ Unit (fun _ => true)
        (component (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.circle) d
          (ofCompletedChordSpace ℂ (Kontsevich.framedLinkIntegral ⟨K, fun _ => 0⟩)) :
          TangleSpace ℂ fun _ : Unit => SiteKind.circle) := by
  let e := LinearEquiv.ofBijective _ (completedSymmetrization_bijective ℂ)
  rw [← e.apply_symm_apply (ofCompletedChordSpace ℂ _)]
  refine (congrArg _ (component_map _ _ d _)).trans
    ((FullOpenSpace.symmetrization_ofOpen_circle _).trans (congrArg _ ?_))
  exact (component_mapL _ (symmetrizationAt_mem_degreePart_of_mem _ _) d _).symm

end Aarhus
