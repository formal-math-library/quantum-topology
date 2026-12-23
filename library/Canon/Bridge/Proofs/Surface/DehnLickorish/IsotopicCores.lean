/-
Twist classes of bands with isotopic cores.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.GeneratedClass

/-!
# Twist classes of bands with isotopic cores

## Main results

* `Surface.Transversality.twistClass_eq_of_isIsotopicToIdIn`: isotopies keep twist classes.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold ContDiff

namespace Surface.Transversality

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-! ### Transversality and twist classes under isotopies -/

/-- Positive bands whose cores differ by an isotopy have the same twist class. -/
theorem twistClass_eq_of_isIsotopicToIdIn (o : ManifoldOrientation (𝓡 2) F) {h : F → F}
    (hh : IsIsotopicToIdIn (𝓡 2) univ h) {e e' : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (he' : IsAnnularBand (𝓡 2) e')
    (hp : IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation o e)
    (hp' : IsOrientationPreserving Canon.Skein.Torus.planeManifoldOrientation o e')
    (hcore : h '' range (fun x => e (x, 0)) = range fun x => e' (x, 0)) (n : ℤ) :
    Band.twistClass o he n = Band.twistClass o he' n := by
  obtain ⟨φ, hφ, hmk⟩ := Transitivity.exists_mk_eq_one_of_isIsotopicToIdIn o hh
  have h1 := Band.conj_twistClass o he n φ
  rw [hmk, one_mul, inv_one, mul_one] at h1
  rw [h1]
  refine Band.twistClass_eq_of_range_eq (o := o) _ finrank_euclideanSpace_fin
    (γ := (he.comp_diffeomorphism φ.2.1).parallel 0) (γ' := he'.parallel 0) ?_ _ ?_ (fun _ => rfl)
    he' hp' (fun _ => rfl) n
  · change range (fun x => ⇑(φ : F ≃ₜ F) (e (x, 0))) = range fun x => e' (x, 0)
    rw [hφ, ← hcore, ← range_comp]
    rfl
  · exact φ.2.2.1.comp hp ((φ.2.1.1.mdifferentiable (by simp)))
      (he.contMDiff.mdifferentiable (by simp))

end Surface.Transversality
