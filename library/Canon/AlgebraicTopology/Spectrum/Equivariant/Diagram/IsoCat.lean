import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.GInnerProductSpace
import Mathlib.Algebra.Group.Action.Defs

/-!
# The category `I_G^W` of linear isometric isomorphisms

For a collection `W` of `G`-inner product spaces, the category with these objects and with all
linear isometric isomorphisms as arrows, each space of arrows carrying the topology of operators
and the action of `G` by conjugation.

## Main definitions

* `GIsoCat W`: the objects, with their category, topologies and actions as instances.
* `GIsoCat.conj`: conjugation of an isometry by an element of `G`.
-/

universe w v

open CategoryTheory

noncomputable section

variable {G : Type w} [Group G] [TopologicalSpace G]

/-- An **object of the category `I_G^W`** of linear isometries, for a collection `W` of `G`-inner
product spaces (the collection `V(U)` of a universe, or a cofinal subcollection): a member of `W`,
and nothing more. The arrows are given apart, by `GIsoCat.Hom`: all linear isometric isomorphisms,
on which `G` acts by conjugation (`GIsoCat.conj`).

See more: mandell-may-equivariant-orthogonal p.36
Convention: `W` may be any set of `G`-inner product spaces; closure under sums and cofinality are assumed only by what needs them, the monoidal structure (`GIsoCat.symmetricCategory`). -/
structure GIsoCat (𝒱 : Set (GInnerProductSpace.{w, v} G)) where
  obj : GInnerProductSpace.{w, v} G
  mem : obj ∈ 𝒱

namespace GIsoCat

variable {𝒱 : Set (GInnerProductSpace.{w, v} G)}

/-- The arrows of `I_G^W` from `V` to `W`: all linear isometric isomorphisms, equivariant or not. -/
def Hom (V W : GIsoCat 𝒱) : Type v := V.obj ≃ₗᵢ[ℝ] W.obj

instance : Category (GIsoCat 𝒱) where
  Hom := GIsoCat.Hom
  id V := LinearIsometryEquiv.refl ℝ V.obj
  comp f g := LinearIsometryEquiv.trans f g
  id_comp f := LinearIsometryEquiv.refl_trans f
  comp_id f := LinearIsometryEquiv.trans_refl f
  assoc f g h := LinearIsometryEquiv.trans_assoc f g h

instance (V W : GIsoCat 𝒱) : TopologicalSpace (V ⟶ W) :=
  .induced (fun f : V.obj ≃ₗᵢ[ℝ] W.obj => f.toLinearIsometry.toContinuousLinearMap) inferInstance

/-- The conjugate of an isometry `f : V → W` by `g`, the map `x ↦ g • f (g⁻¹ • x)`; its fixed
points are the equivariant isometries. -/
def conj {V W : GInnerProductSpace.{w, v} G} (g : G) (f : V ≃ₗᵢ[ℝ] W) : V ≃ₗᵢ[ℝ] W :=
  (V.act g⁻¹).trans (f.trans (W.act g))

instance (V W : GIsoCat 𝒱) : MulAction G (V ⟶ W) where
  smul g f := conj (V := V.obj) (W := W.obj) g f
  one_smul := fun (f : V.obj ≃ₗᵢ[ℝ] W.obj) => LinearIsometryEquiv.ext fun x =>
    show W.obj.act 1 (f (V.obj.act 1⁻¹ x)) = f x by
      simp only [inv_one, map_one, LinearIsometryEquiv.coe_one, id_eq]
  mul_smul g h := fun (f : V.obj ≃ₗᵢ[ℝ] W.obj) => LinearIsometryEquiv.ext fun x =>
    show W.obj.act (g * h) (f (V.obj.act (g * h)⁻¹ x)) =
      W.obj.act g (W.obj.act h (f (V.obj.act h⁻¹ (V.obj.act g⁻¹ x)))) by
        simp only [mul_inv_rev, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]

end GIsoCat
