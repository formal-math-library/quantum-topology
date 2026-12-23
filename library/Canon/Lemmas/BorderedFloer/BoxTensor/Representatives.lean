/-
The box tensor product of representatives of the invariants.
-/
import Canon.BorderedFloer.Invariants
import Canon.Lemmas.BorderedFloer.BoxTensor.TypeD
import Canon.Lemmas.BorderedFloer.GenericStructure
import Canon.Lemmas.BorderedFloer.ModuleCategory.AInfinity
import Canon.Lemmas.BorderedFloer.ModuleCategory.TypeD

/-!
# Representatives

When the modules of any two diagrams of a bordered manifold are homotopy equivalent for generic
structures, all its representatives are homotopy equivalent.  So in the pairing theorem one pair of
bounded representatives suffices.

## Main results

* `BorderedFloer.isHomotopyEquivalent_of_isTypeARepresentative`,
  `BorderedFloer.isHomotopyEquivalent_of_isTypeDRepresentative`: representatives are equivalent.
* `BorderedFloer.isChainHomotopyEquivalent_of_representatives`: the box products of two pairs of
  representatives are equivalent.
-/

open scoped Manifold ContDiff

namespace BorderedFloer

variable {k : ℕ} {Z : PointedMatchedCircle k} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
  {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}

/-- The type A modules of any two diagrams of the manifold are homotopy equivalent for generic
structures. -/
def TypeAInvariant (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y) : Prop :=
  ∀ H H' : AnalyticBorderedDiagram Z, H.Represents o φ → H.IsProvinciallyAdmissible →
    H'.Represents o φ → H'.IsProvinciallyAdmissible →
    H.HoldsForGenericStructure fun J => H'.HoldsForGenericStructure fun J' =>
      ∀ M M', H.IsTypeAModule J M → H'.IsTypeAModule J' M' → M.IsHomotopyEquivalent M'

/-- The type D structures of any two diagrams of the manifold are homotopy equivalent for generic
structures. -/
def TypeDInvariant (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y) : Prop :=
  ∀ H H' : AnalyticBorderedDiagram Z, H.Represents o φ → H.IsProvinciallyAdmissible →
    H'.Represents o φ → H'.IsProvinciallyAdmissible →
    H.HoldsForGenericStructure fun J => H'.HoldsForGenericStructure fun J' =>
      ∀ N N', H.IsTypeDStructure J N → H'.IsTypeDStructure J' N' → N.IsHomotopyEquivalent N'

/-- Under invariance two representatives of the type A invariant are homotopy equivalent. -/
theorem isHomotopyEquivalent_of_isTypeARepresentative (hinv : TypeAInvariant o φ)
    {M M' : AInfinityModule (borderedDGA Z)} (hM : IsTypeARepresentative o φ M)
    (hM' : IsTypeARepresentative o φ M') : M.IsHomotopyEquivalent M' := by
  obtain ⟨H, hr, hp, hg⟩ := hM
  obtain ⟨H', hr', hp', hg'⟩ := hM'
  obtain ⟨-, -, -, -, J, -, ⟨N, hN, e⟩, h⟩ := exists_of_holdsForGenericStructure H
    (holdsForGenericStructure_and H hg (hinv H H' hr hp hr' hp'))
  obtain ⟨-, -, -, -, J', -, ⟨N', hN', e'⟩, h'⟩ := exists_of_holdsForGenericStructure H'
    (holdsForGenericStructure_and H' hg' h)
  exact e.trans ((h' N N' hN hN').trans e'.symm)

/-- Under invariance two representatives of the type D invariant are homotopy equivalent. -/
theorem isHomotopyEquivalent_of_isTypeDRepresentative (hinv : TypeDInvariant o φ)
    {N N' : TypeDStructure (borderedDGA Z.reverse)} (hN : IsTypeDRepresentative o φ N)
    (hN' : IsTypeDRepresentative o φ N') : N.IsHomotopyEquivalent N' := by
  obtain ⟨H, hr, hp, hg⟩ := hN
  obtain ⟨H', hr', hp', hg'⟩ := hN'
  obtain ⟨-, -, -, -, J, -, ⟨L, hL, e⟩, h⟩ := exists_of_holdsForGenericStructure H
    (holdsForGenericStructure_and H hg (hinv H H' hr hp hr' hp'))
  obtain ⟨-, -, -, -, J', -, ⟨L', hL', e'⟩, h'⟩ := exists_of_holdsForGenericStructure H'
    (holdsForGenericStructure_and H' hg' h)
  exact e.trans ((h' L L' hL hL').trans e'.symm)

variable {W : PointedMatchedCircle k} {Y₁ : Type*} [TopologicalSpace Y₁] [T2Space Y₁]
  [ChartedSpace (EuclideanHalfSpace 3) Y₁] [IsManifold (𝓡∂ 3) ∞ Y₁]
  {o₁ : Manifold.Orientation (𝓡∂ 3) Y₁} {φ₁ : W.reverse.Surface → Y₁} {Y₂ : Type*}
  [TopologicalSpace Y₂] [T2Space Y₂] [ChartedSpace (EuclideanHalfSpace 3) Y₂]
  [IsManifold (𝓡∂ 3) ∞ Y₂] {o₂ : Manifold.Orientation (𝓡∂ 3) Y₂} {φ₂ : W.Surface → Y₂}

/-- Under invariance a pair of representatives with one bounded has the box tensor product of
any pair of bounded representatives, up to homotopy. -/
theorem isChainHomotopyEquivalent_of_representatives (hA : TypeAInvariant o₁ φ₁)
    (hD : TypeDInvariant o₂ φ₂) {M M₀ : AInfinityModule (borderedDGA W.reverse)}
    {N N₀ : TypeDStructure (borderedDGA W.reverse)} (hM : IsTypeARepresentative o₁ φ₁ M)
    (hN : IsTypeDRepresentative o₂ φ₂ N) (hb : M.IsBounded ∨ N.IsBounded)
    (hM₀ : IsTypeARepresentative o₁ φ₁ M₀) (hN₀ : IsTypeDRepresentative o₂ φ₂ N₀)
    (hM₀b : M₀.IsBounded) (hN₀b : N₀.IsBounded) {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {d : V →ₗ[ZMod 2] V} (hd : IsChainHomotopyEquivalent d (boxDifferential M₀ N₀)) :
    IsChainHomotopyEquivalent d (boxDifferential M N) :=
  hd.trans (isChainHomotopyEquivalent_boxDifferential_bounded hb
    (isHomotopyEquivalent_of_isTypeARepresentative hA hM hM₀)
    (isHomotopyEquivalent_of_isTypeDRepresentative hD hN hN₀) hM₀b hN₀b).symm

end BorderedFloer
