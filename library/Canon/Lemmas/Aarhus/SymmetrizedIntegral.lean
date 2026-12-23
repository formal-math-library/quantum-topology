import Canon.Aarhus.Integral
import Canon.Lemmas.Jacobi.SymmetrizationLegCount

/-!
# The series of a string link in open diagrams

* `Aarhus.eq_symmetrizedIntegral_iff`: it is the only series whose symmetrisation is the normalised
  Kontsevich integral.
-/

namespace Aarhus

open GradedCompletion Jacobi TangleSpace

/-- **The series `σ Ž(T)`** is the only series of open diagrams whose symmetrisation is the
normalised Kontsevich integral `Ž(T)`. The symmetrisation `χ` places the legs of each colour on the
strand of this colour, in all orders, and takes the mean. -/
theorem eq_symmetrizedIntegral_iff {m : ℕ}
    {χ : TangleSpace ℂ (colourKinds m) →ₗ[ℂ] TangleSpace ℂ fun _ : Fin m => SiteKind.interval}
    (hχ : ∀ D : TangleDiagram (Fin m), χ (of ℂ (colourKinds m) D) =
      (∏ i, ((D.numLegs i).factorial : ℂ))⁻¹ •
        ((D.reorderings (List.finRange m)).map fun E => of ℂ _ E).sum)
    {T : TangleB m 0} {w : Fin m → ℤ} {S : GradedCompletion (degreePart ℂ (colourKinds m))} :
    S = symmetrizedIntegral T w ↔
      ∀ d, χ (component _ d S) = component _ d (Kontsevich.checkedStringLinkIntegral T w) := by
  have h : χ = (pbwEquiv m).toLinearMap := hom_ext fun D => by
    rw [hχ, ← Finset.prod_inv_distrib, ← List.prod_ofFn, List.ofFn_eq_map]
    exact (symmetrization_of _ _ _ _ (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (List.mem_finRange t) ht) D).symm
  rw [GradedCompletion.ext_iff]
  refine forall_congr' fun d => ?_
  rw [h, symmetrizedIntegral, component_mk]
  exact (pbwEquiv m).eq_symm_apply

end Aarhus
