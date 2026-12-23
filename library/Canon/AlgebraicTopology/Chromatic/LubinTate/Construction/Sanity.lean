import Canon.AlgebraicTopology.Chromatic.LubinTate.Construction
import Canon.AlgebraicGeometry.Spectral.FormalGroup.Orientation.Sanity
import Canon.Lemmas.Topology.WeakHomotopyEquivComponents
import Canon.Lemmas.Topology.WeakHomotopyEquivContractible

namespace LubinTateConstructionSanity

universe u

open CategoryTheory MonoidalCategory Limits Pretriangulated EInfinityRingSpace
open ComplementaryLemmas.EInfinityRing

section Orientation

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} {R₀ : R.Pi0Ring}
  {X : PointedFormalHyperplaneCat R₀} {O : HyperplaneFunctions X}
  {h1 : Coalgebra.IsFormalHyperplaneOfDim R₀.ring 1 (X.obj ⋙ forget Pointed)}

open ComplementaryLemmas.ModuleFunctor in
/-- The pointed formal hyperplane of a formal group is pointed at the identity `0`. -/
theorem toPointedFormalHyperplane_point
    {G : Under (openComponents R) ⥤ SimplicialObject AddCommGrpCat.{u}}
    (hG : IsFormalGroup R₀ G) (S : CommAlgCat.{u} R₀.ring) :
    @Eq ((discrete R₀ G).obj S) (hG.toPointedFormalHyperplane.obj.obj S).point 0 :=
  rfl

end Orientation

variable {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] [HasShift 𝒞 ℤ] [MonoidalCategory 𝒞]
  {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Preadditive 𝒟] [HasZeroObject 𝒟]
  [HasShift 𝒟 ℤ] [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive] [Pretriangulated 𝒟]
  {P : Operad.EInfinityPair.{u}} {U : 𝒟 ⥤ 𝒞} [U.LaxMonoidal]

section Degenerate

open FormalGroupOrientationSanity

/-- Every point of `Spec 0` is one of `Spf 0`. -/
noncomputable def toFormalSpectrum {A : Under zeroRing}
    (f : (spec (Under.mk (𝟙 zeroRing))).obj A) : functionsDegenerate.formalSpectrum.obj A :=
  ⟨f, fun _ => Subsingleton.set_cases (α := zeroAdic.pi0.ring) (p := IsOpen) isOpen_empty
    isOpen_univ _⟩

/-- A map of contractible spaces is a weak homotopy equivalence, also over a subset that
contains all points. -/
theorem isWeakHomotopyEquiv_restrictPreimage {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [ContractibleSpace X] [ContractibleSpace Y] (f : C(X, Y)) {s : Set Y}
    (hs : ∀ y, y ∈ s) : (f.restrictPreimage s).IsWeakHomotopyEquiv := by
  have : ContractibleSpace s := (⟨Equiv.subtypeUnivEquiv hs, continuous_subtype_val,
    continuous_id.subtype_mk _⟩ : s ≃ₜ Y).contractibleSpace
  have : ContractibleSpace (f ⁻¹' s) := (⟨Equiv.subtypeUnivEquiv fun x => hs (f x),
    continuous_subtype_val, continuous_id.subtype_mk _⟩ : f ⁻¹' s ≃ₜ X).contractibleSpace
  exact ContinuousMap.isWeakHomotopyEquiv_of_contractibleSpace _

end Degenerate

end LubinTateConstructionSanity
