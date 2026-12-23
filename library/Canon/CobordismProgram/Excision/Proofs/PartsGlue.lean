import Canon.CobordismProgram.Excision.Proofs.PartsCover
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Assembly.Equivalence
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.PicardOmega
import Canon.CobordismProgram.MadsenTillmann.Proofs.Connectivity

/-!
# The parts of the shifted Thom spectrum glue

The parts of the Thom spectrum shifted by the dimension of the planes have no negative homotopy,
so their assembly maps are level equivalences, and the Γ-space of a grouplike target is grouplike
special, so its spectrum is an Ω-spectrum with a special Γ-space of maps into it.

## Main results

* `CobordismProgram.Excision.isGroupLocal_union_thomFamily_shift`
-/

open CategoryTheory Set HigherCat CobordismLow
open CobordismProgram.MadsenTillmann

noncomputable section

namespace CobordismProgram.Excision

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- **The parts of the shifted Thom spectrum glue over open covers.** -/
theorem isGroupLocal_union_thomFamily_shift {T U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hT : T ⊆ U ∪ V)
    (hle : Local.Sub.union (thomFamily θ d (U ∩ T)) (thomFamily θ d (V ∩ T)) ≤
      thomFamily θ d T) :
    IsGroupLocal (Local.Sub.homOfLE hle) :=
  isGroupLocal_union_thomFamily θ d
    (fun _ hC => isWeakEquivalence_segal_mappingGamma_realised
      (isGrouplikeSpecial_targetGamma hC))
    (fun _ hC => isWeakEquivalence_adjointStructureMap_realised
      (isGrouplikeSpecial_targetGamma hC))
    (fun S => isWeakEquivalence_assembly _
      fun _ hk => subsingleton_homotopyGroup_partSpectrum θ S hk)
    hU hV hT hle

end CobordismProgram.Excision
