/-
The isomorphisms of embedded contact homology and plus homology with monopole homology.
-/
import Canon.EmbeddedContact.Homology
import Canon.HeegaardFloer.RelativeGrading
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.MonopoleFloer.Opposite.Homology

/-!
# The isomorphisms with monopole homology modulo two

The theorems about embedded contact homology and the two Floer homologies modulo two follow from two
isomorphisms modulo two: the one between the plus homology and the “to” monopole homology of an
oriented manifold, and the one between embedded contact homology and the “from” monopole cohomology.
They are joined by the duality of monopole homology under reversal of the orientation.

## Main definitions

* `EmbeddedContact.Equivalence.HasCheckEquiv`, `EmbeddedContact.Equivalence.HasHatEquiv`: the two
  isomorphisms.

## Main result

* `EmbeddedContact.Equivalence.nonempty_addEquiv`: embedded contact homology is the plus homology of
  the oppositely oriented manifold, in one structure.
-/

open scoped Manifold ContDiff Polynomial
open HeegaardFloer MonopoleFloer SmoothEulerStructure

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace EmbeddedContact.Equivalence

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [SecondCountableTopology Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The plus homology and the “to” monopole homology modulo two are isomorphic, and the second one
exists. -/
def HasCheckEquiv (o : Manifold.Orientation (𝓡 3) Y) (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    Prop :=
  (∃ B : ModuleCat.{0} (ZMod 2)[X], IsCheckHomologyModTwo o s B) ∧
    ∀ (A B : ModuleCat.{0} (ZMod 2)[X]) (P : ℤ → AddSubgroup A),
      IsSpinPlusHomology o s P → IsCheckHomologyModTwo o s B → Nonempty (A ≃+ B)

/-- Embedded contact homology of class `Γ` modulo two is isomorphic to the “from” monopole
cohomology in the structure `t`, and the first one exists. -/
def HasHatEquiv (o : Manifold.Orientation (𝓡 3) Y)
    (α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y))
    (t : Manifold.VectorFieldClass (𝓡 3) Y) : Prop :=
  (∃ V : ModuleCat.{0} (ZMod 2), IsEmbeddedContactHomologyModTwo α Γ o V) ∧
    ∀ V W : ModuleCat.{0} (ZMod 2), IsEmbeddedContactHomologyModTwo α Γ o V →
      IsHatCohomologyModTwo o t W → Nonempty (V ≃+ W)

variable {o : Manifold.Orientation (𝓡 3) Y} {α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {t : Manifold.VectorFieldClass (𝓡 3) Y}

omit [ConnectedSpace Y] in
/-- Embedded contact homology is the plus homology of the oppositely oriented manifold, in one
structure. -/
theorem nonempty_addEquiv (hU : HasChainAction (-o) (conj t)) (hB : HasCheckEquiv (-o) (conj t))
    (hW : HasHatEquiv o α Γ t) {V : ModuleCat.{0} (ZMod 2)} {A : ModuleCat.{0} (ZMod 2)[X]}
    {P : ℤ → AddSubgroup A} (hV : IsEmbeddedContactHomologyModTwo α Γ o V)
    (hA : IsSpinPlusHomology (-o) (conj t) P) : Nonempty (V ≃+ A) := by
  obtain ⟨⟨B, hB⟩, h⟩ := hB
  obtain ⟨W, hW', ⟨f⟩⟩ := exists_isHatCohomologyModTwo hU hB
  obtain ⟨g⟩ := hW.2 V W hV hW'
  obtain ⟨k⟩ := h A B P hA hB
  exact ⟨(g.trans f).trans k.symm⟩

end EmbeddedContact.Equivalence
