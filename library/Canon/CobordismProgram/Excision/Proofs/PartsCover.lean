import Canon.CobordismProgram.Excision.Proofs.SpectrumSquares
import Canon.CobordismProgram.Excision.Proofs.ThomGluing

/-!
# The family of the parts glues over open covers

Theories of the infinite loop spaces of the parts with values in a grouplike target are maps of
spectra out of the parts, naturally in the inclusions, and those glue over open covers.  So the
union of the members over an open cover maps group-locally to the member over the covered set.

## Main definitions

* `CobordismProgram.MadsenTillmann.partFunctor θ j`: the parts, as a functor of the subset.

## Main results

* `CobordismProgram.Excision.isGroupLocal_union_thomFamily`
-/

open CategoryTheory Simplicial Opposite Set HigherCat CobordismLow
open CobordismProgram.MadsenTillmann

noncomputable section

namespace CobordismProgram

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) (j : ℕ)

/-- The parts, as a functor of the subset. -/
def MadsenTillmann.partFunctor : Set X ⥤ SequentialSpectrum.{0} where
  obj T := partSpectrum θ j T
  map h := partMono θ j (leOfHom h)
  map_id _ := SequentialSpectrum.hom_ext fun _ _ => rfl
  map_comp _ _ := SequentialSpectrum.hom_ext fun _ _ => rfl

namespace Excision

/-- **The parts glue over open covers**, once the spectrum of the Γ-space of every grouplike
target is an Ω-spectrum with a special Γ-space of maps and the assembly of every part is a level
equivalence. -/
theorem isGroupLocal_union_thomFamily
    (hK : ∀ C, IsGrouplikeTarget C → ∀ m : ℕ, HigherCat.IsWeakEquivalence
      (Limits.Pi.lift fun β : Fin m =>
        (mappingGamma.obj (targetSpectrum (targetGamma C))).map (SegalGamma.segalMorphism m β)))
    (hΩ : ∀ C, IsGrouplikeTarget C → ∀ n, HigherCat.IsWeakEquivalence
      ((targetSpectrum (targetGamma C)).adjointStructureMap n))
    (hasm : ∀ (S : Set X) (n : ℕ),
      HigherCat.IsWeakEquivalence ((assembly (partSpectrum θ j S)).app n))
    {T U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hT : T ⊆ U ∪ V)
    (hle : Local.Sub.union (thomFamily θ j (U ∩ T)) (thomFamily θ j (V ∩ T)) ≤
      thomFamily θ j T) :
    IsGroupLocal (Local.Sub.homOfLE hle) := by
  refine isGroupLocal_union_thomFamily_of_isHomotopyPullback θ j (fun C hC => ?_) hle
  have h₁ : U ∩ T ⊆ T := inter_subset_right
  have h₂ : V ∩ T ⊆ T := inter_subset_right
  have h₃ : (U ∩ V) ∩ T ⊆ U ∩ T := inter_subset_inter_left T inter_subset_left
  have h₄ : (U ∩ V) ∩ T ⊆ V ∩ T := inter_subset_inter_left T inter_subset_right
  exact ((areWeaklyEquivalent_gammaDiagram_maps (partFunctor θ j) hC (hK C hC) (hΩ C hC)
    hasm).isHomotopyPullback_iff (a := (homOfLE h₁).op) (b := (homOfLE h₂).op)
      (f := (homOfLE h₃).op) (g := (homOfLE h₄).op) rfl).2
    (isHomotopyPullback_restriction_parts θ j hU hV hT
      fun n => kanComplex_singularSpectrum _ n)

end Excision

end CobordismProgram
