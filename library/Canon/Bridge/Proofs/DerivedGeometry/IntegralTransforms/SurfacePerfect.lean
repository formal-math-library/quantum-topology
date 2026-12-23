import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.EquivalentStacks
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectInvariance
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.TensorColimits
import Canon.Lemmas.IntegralTransform.Surface.Proofs.PieceCover

/-!
# The mapping stacks of cut families of bordisms are perfect

If `X` and `S` are perfect stacks and fibre products of perfect stacks are perfect, all the values
of the diagram of mapping stacks over `S` of a simplex of the bordism category are perfect, as
Ben-Zvi, Francis and Nadler use to define their field theory (Corollary 6.8).

## Main results

* `DerivedGeometry.Prestack.isPerfectQC_surfaceStacks`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat HigherBord
open IntegralTransform.Surface InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

variable {X S : Prestack k} (f : X ⟶ S)

/-- **The mapping stacks out of the pieces of cut bordisms are perfect stacks**, if fibre
products of perfect stacks are perfect. -/
theorem isPerfectQC_surfaceStacks
    (hfp : ∀ {Y Z W : Prestack k}, IsDerivedStack Y.obj ∧ IsPerfectQC Y →
      IsDerivedStack Z.obj ∧ IsPerfectQC Z → IsDerivedStack W.obj ∧ IsPerfectQC W →
      ∀ (a : Y ⟶ W) (b : Z ⟶ W), IsPerfectQC (fibreProduct a b))
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) (hS : IsDerivedStack S.obj ∧ IsPerfectQC S)
    {n m l : ℕ} {K : Fin 1 → ℕ} (p : StablePBordTuple n 1 m K l) (E : Set (Fin m))
    (a : (CutInterval (K 0) × Over (⦋l⦌ : SimplexCategory))ᵒᵖ) :
    IsDerivedStack ((surfaceStacks f p E).obj a).left.obj ∧
      IsPerfectQC ((surfaceStacks f p E).obj a).left :=
  prop_surfaceStacks f (P := fun Y => IsDerivedStack Y.obj ∧ IsPerfectQC Y)
    (fun e he => and_congr (isDerivedStack_iff_of_isEquivalenceOver e he)
      (IsPerfectQC.iff_of_isEquivalenceOver
        isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj
        (ObjectProperty.homMk e) he))
    (fun a b hY hZ hW => ⟨isDerivedStack_fibreProduct a b hY.1 hZ.1 hW.1, hfp hY hZ hW a b⟩)
    hX hS p E a

end DerivedGeometry.Prestack
