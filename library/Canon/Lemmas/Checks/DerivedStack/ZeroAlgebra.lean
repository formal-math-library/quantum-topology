import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.DerivedGeometry.ZeroAlgebra
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.SSet.ContractibleCompact

/-!
# The points of a derived stack over the zero algebra

A derived stack carries the empty product to the empty product of spaces, so its points over a
final animated algebra, the zero algebra, form a contractible space.

See more: Gaitsgory–Rozenblyum, Chapter 2, Section 2.3.

## Main results

* `Checks.DerivedStack.isWeakEquivalence_points_final`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat DerivedGeometry

noncomputable section

namespace Checks.DerivedStack

variable {k : Type u} [CommRing k] {Y : Over (animatedAlgebras k)}

/-- Families of points of a derived stack over a final animated algebra extend along every
inclusion of the parameters. -/
theorem trivialFibrations_points_final (hY : IsDerivedStack Y) {Z : (animatedAlgebras k) _⦋0⦌}
    (hZ : IsStronglyFinal Z) :
    trivialFibrations (stdSimplex.isTerminalObj₀.from (fibre Y.hom Z : SSet.{u + 1})) := by
  intro P Q a ha
  have : Mono a := ha
  refine ⟨fun {f g} sq => ?_⟩
  let T : SSet.{u + 1} := nerve (ProductShape.{u} 0)ᵒᵖ
  let s : T _⦋0⦌ := nerveEquiv.symm (op WithTerminal.star)
  obtain ⟨w, hw, hwa⟩ : ∃ w : T ⊗ Q ⟶ Y.left, w ≫ Y.hom = fst _ _ ≫ SSet.const Z ∧
      (T ◁ a) ≫ w = snd _ _ ≫ f ≫ (fibre Y.hom Z).ι :=
    SSet.IsLocalAlong.exists_extension_of_isEmpty (g := emptyProductInclusion Z) hY.1
      (hY.2.1 0 _ (isProductDiagram_zero hZ)) a _ (by
        rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const]
        exact (comp_const _ _).symm)
  have hφ : (lift (SSet.const s) (𝟙 Q) ≫ w) ≫ Y.hom = SSet.const Z := by
    rw [Category.assoc, hw, lift_fst_assoc, comp_const]
  refine ⟨⟨Subcomplex.lift _ (range_le_fibre _ _ _ hφ), ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  rw [← cancel_mono (fibre Y.hom Z).ι, Category.assoc, Subcomplex.lift_ι, comp_lift_assoc,
    comp_const, Category.comp_id]
  have h := congrArg (lift (SSet.const s) (𝟙 P) ≫ ·) hwa
  simpa using h

/-- **The points of a derived stack over a final animated algebra form a contractible space.** -/
theorem isWeakEquivalence_points_final (hY : IsDerivedStack Y) {Z : (animatedAlgebras k) _⦋0⦌}
    (hZ : IsStronglyFinal Z) :
    IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (fibre Y.hom Z : SSet.{u + 1})) :=
  isWeakEquivalence_of_trivialFibrations (trivialFibrations_points_final hY hZ)

end Checks.DerivedStack
