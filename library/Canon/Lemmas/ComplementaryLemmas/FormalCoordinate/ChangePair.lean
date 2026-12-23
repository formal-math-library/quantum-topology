/-
The Harish-Chandra pair of the changes of a formal coordinate.
-/
import Canon.Lemmas.ComplementaryLemmas.FormalCoordinate.Density
import Canon.Lemmas.ComplementaryLemmas.FormalCoordinate.Points
import Canon.Lemmas.ComplementaryLemmas.GroupSchemeAction.IsomorphicGroup
import Canon.Lemmas.ComplementaryLemmas.GroupSchemeAction.VectorFieldPair
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.OfHopf

/-!
# The pair of the changes of a formal coordinate

The derivations of `k⟦t⟧` and the group of changes of the coordinate `t` form a Harish-Chandra pair
of infinite dimension, over an infinite field `k`.

## Main definitions

* `ComplementaryLemmas.FormalCoordinate.changePair`: the pair.
-/

noncomputable section

universe u

open HopfAlgebra LieAlgebra PowerSeries TensorProduct WithConv

namespace ComplementaryLemmas.FormalCoordinate

variable (k : Type u) [Field k] [Infinite k]

/-- The points of the group of changes of coordinate with its regular functions. -/
abbrev changeFunctions : RegularFunctions k (WithConv (ChangeRing k →ₐ[k] k)) :=
  .ofHopf k (ChangeRing k)

/-- The functions on the group scheme are the regular functions on its points. -/
def changeEquiv : ChangeRing k ≃ₐc[k] (changeFunctions k).Ring :=
  RegularFunctions.ofHopfEquiv eq_zero_of_forall_apply_eq_zero

/-- The action of the group on the space of coordinate systems. -/
def changeComodule : RightComodule k (changeFunctions k).Ring (LineRing k) :=
  (lineComodule k).corestrict (changeEquiv k : ChangeRing k →ₐc[k] (changeFunctions k).Ring)

/-- The action of the group is by maps of algebras. -/
theorem isAlgebraCoaction_changeComodule : (changeComodule k).IsAlgebraCoaction :=
  GroupSchemeAction.isAlgebraCoaction_corestrict (isAlgebraCoaction_lineComodule k) _

/-- The automorphisms of the points. -/
theorem automorphisms_changeComodule (x : WithConv (ChangeRing k →ₐ[k] k)) :
    GroupSchemeAction.automorphisms (isAlgebraCoaction_changeComodule k)
      ((changeFunctions k).points x) =
        GroupSchemeAction.automorphisms (isAlgebraCoaction_lineComodule k) x :=
  GroupSchemeAction.automorphisms_corestrict (isAlgebraCoaction_lineComodule k) _ _

/-- The Lie algebra of the group, in the derivations of `k⟦t⟧`. -/
def lieOfChange :
    PointDerivation k (changeFunctions k).Ring →ₗ⁅k⁆ Derivation k k⟦X⟧ k⟦X⟧ :=
  (lieChange k).comp (PointDerivation.map (changeEquiv k))

/-- The derivation of a tangent vector of the group scheme. -/
theorem lieOfChange_map_symm (ξ : PointDerivation k (ChangeRing k)) :
    lieOfChange k (PointDerivation.map (changeEquiv k).symm ξ) = lieChange k ξ :=
  congrArg (lieChange k) (PointDerivation.ext fun f ↦
    congrArg (PointDerivation.toForm k _ ξ) ((changeEquiv k).symm_apply_apply f))

/-- Different tangent vectors give different derivations. -/
theorem lieOfChange_injective : Function.Injective (lieOfChange k) :=
  lieChange_injective.comp fun ξ η h ↦ PointDerivation.ext fun f ↦ by
    obtain ⟨g, rfl⟩ := (changeEquiv k).surjective f
    exact congrArg (fun ζ ↦ PointDerivation.toForm k _ ζ g) h

/-- The vector fields of these derivations are the derivative of the action of the group. -/
theorem lineAction_lieOfChange (ξ : PointDerivation k (changeFunctions k).Ring) :
    lineAction k (lieOfChange k ξ) =
      GroupSchemeAction.vectorField (isAlgebraCoaction_changeComodule k) ξ :=
  (lineAction_lieChange k _).trans (GroupSchemeAction.vectorField_corestrict _ _ ξ).symm

/-- The action of the group on the functions on the space of coordinate systems. -/
def changeAutomorphisms : WithConv (ChangeRing k →ₐ[k] k) →* (LineRing k ≃ₐ[k] LineRing k) :=
  (GroupSchemeAction.automorphisms (isAlgebraCoaction_changeComodule k)).comp
    (changeFunctions k).points

/-- The vector fields of the derivations of `k⟦t⟧` are equivariant. -/
theorem lineAction_equivariant (x : WithConv (ChangeRing k →ₐ[k] k))
    (v : Derivation k k⟦X⟧ k⟦X⟧) :
    lineAction k (derivationRepresentation (substitution k) x v) =
      derivationRepresentation (changeAutomorphisms k) x (lineAction k v) := by
  rw [lineAction_derivationRepresentation]
  exact congrArg (fun σ ↦ derivationRepresentation σ x (lineAction k v))
    (MonoidHom.ext (automorphisms_changeComodule k)).symm

/-- **The pair of the derivations of `k⟦t⟧` and the group of changes of the coordinate `t`.** -/
def changePair :
    HarishChandraPair k (Derivation k k⟦X⟧ k⟦X⟧) (WithConv (ChangeRing k →ₐ[k] k)) :=
  RegularFunctions.vectorFieldPair
    (RegularFunctions.isAlgebraic_automorphisms (isAlgebraCoaction_changeComodule k))
    lineAction_injective (lieOfChange_injective k)
    (fun ξ ↦ congrArg _ (lineAction_lieOfChange k ξ)) (lineAction_equivariant k)

/-- The Lie algebra of the group consists of the derivations that vanish at the origin. -/
theorem mem_lieAlgebra_changePair (v : Derivation k k⟦X⟧ k⟦X⟧) :
    v ∈ (changePair k).lieAlgebra ↔ constantCoeff (v X) = 0 := by
  rw [← exists_lieChange_eq_iff]
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨ξ, rfl⟩
    exact ⟨_, lieOfChange_map_symm k ξ⟩

end ComplementaryLemmas.FormalCoordinate
