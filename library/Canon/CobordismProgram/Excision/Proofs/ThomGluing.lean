import Canon.CobordismProgram.Excision.Proofs.GroupGluing
import Canon.CobordismProgram.Excision.Proofs.ThomFamily
import Canon.CobordismProgram.MadsenTillmann.Proofs.MapGluing
import Canon.Lemmas.CobordismProgram.Excision.HomotopyPullbackGap

/-!
# The parts of the Madsen–Tillmann Γ-space glue over open covers

Spaces of maps of spectra out of the parts over an open cover form homotopy pullback squares.  A
natural identification of these spaces with coherent transformations out of the Γ-spaces of the
parts makes the family of the parts glue up to group-local maps.

## Main results

* `CobordismProgram.MadsenTillmann.isHomotopyPullback_restriction_parts`
* `CobordismProgram.Excision.isGroupLocal_union_thomFamily_of_isHomotopyPullback`
-/

open CategoryTheory Simplicial Opposite Set HigherCat CobordismLow HomotopicalAlgebra
open CobordismProgram.MadsenTillmann
open SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) (j : ℕ)
  {T U V : Set X}

open coherentMapsSpace in
/-- Spaces of maps out of the parts over an open cover into a spectrum with Kan levels form a
homotopy pullback square. -/
theorem MadsenTillmann.isHomotopyPullback_restriction_parts (hU : IsOpen U) (hV : IsOpen V)
    (hT : T ⊆ U ∪ V) {F : SSet.Spectrum.{0}} (hF : ∀ n, SSet.KanComplex (F.X n)) :
    IsHomotopyPullback
      (restriction (singPartMono θ j (S := U ∩ T) (S' := T) inter_subset_right) F)
      (restriction (singPartMono θ j (S := V ∩ T) (S' := T) inter_subset_right) F)
      (restriction (singPartMono θ j (S := (U ∩ V) ∩ T) (S' := U ∩ T)
        (inter_subset_inter_left T inter_subset_left)) F)
      (restriction (singPartMono θ j (S := (U ∩ V) ∩ T) (S' := V ∩ T)
        (inter_subset_inter_left T inter_subset_right)) F) := by
  have := fun S => coherentMapsSpace.kanComplex hF (singularSpectrum.obj (partSpectrum θ j S))
  have := fibration_restriction (singPartMono θ j (S := (U ∩ V) ∩ T) (S' := U ∩ T)
    (inter_subset_inter_left T inter_subset_left)) (fun n => mono_singPartMono θ j _ n) hF
  exact (isHomotopyPullback_iff_pullbackLift _).2
    (isWeakEquivalence_restriction_parts θ j hU hV hT hF)

namespace Excision

/-- **Gluing of the family of the parts.** If coherent transformations out of the Γ-spaces of the
parts over an open cover into grouplike targets form homotopy pullback squares, the union of the
members over the cover maps group-locally to the member over the covered set. -/
theorem isGroupLocal_union_thomFamily_of_isHomotopyPullback
    (h : ∀ C, IsGrouplikeTarget C → IsHomotopyPullback
      (coherentNat.precomp (gammaDiagramMap (partMono θ j (S := U ∩ T) (S' := T)
        inter_subset_right)) (Functor.uncurry.obj C))
      (coherentNat.precomp (gammaDiagramMap (partMono θ j (S := V ∩ T) (S' := T)
        inter_subset_right)) (Functor.uncurry.obj C))
      (coherentNat.precomp (gammaDiagramMap (partMono θ j (S := (U ∩ V) ∩ T) (S' := U ∩ T)
        (inter_subset_inter_left T inter_subset_left))) (Functor.uncurry.obj C))
      (coherentNat.precomp (gammaDiagramMap (partMono θ j (S := (U ∩ V) ∩ T) (S' := V ∩ T)
        (inter_subset_inter_left T inter_subset_right))) (Functor.uncurry.obj C)))
    (hle : Local.Sub.union (thomFamily θ j (U ∩ T)) (thomFamily θ j (V ∩ T)) ≤
      thomFamily θ j T) :
    IsGroupLocal (Local.Sub.homOfLE hle) := by
  refine isGroupLocal_union_of_isHomotopyPullback (p := thomFamily θ j ((U ∩ V) ∩ T))
    (thomFamily_mono θ j inter_subset_right) (thomFamily_mono θ j inter_subset_right)
    (thomFamily_mono θ j (inter_subset_inter_left T inter_subset_left))
    (thomFamily_mono θ j (inter_subset_inter_left T inter_subset_right))
    (by rw [← thomFamily_inter, ← inter_inter_distrib_right])
    (thomFamilyIso θ j _) (thomFamilyIso θ j _) (thomFamilyIso θ j _) (thomFamilyIso θ j _)
    (gammaDiagramMap_partMono_comp θ j _) (gammaDiagramMap_partMono_comp θ j _)
    (gammaDiagramMap_partMono_comp θ j _) (gammaDiagramMap_partMono_comp θ j _) h hle

end Excision

end CobordismProgram
