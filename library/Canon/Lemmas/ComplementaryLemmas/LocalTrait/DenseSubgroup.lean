import Canon.NumberTheory.GaloisRepresentation.Basic

/-!
# Restriction of continuous representations to a dense subgroup

A morphism between continuous finite-dimensional representations is already determined, and
already equivariant, over a dense subgroup.

## Main result

* `ComplementaryLemmas.LocalTrait.restrictDenseFullyFaithful`: for a homomorphism `f : H →* G` with dense
  range, restriction along `f` is fully faithful on the continuous finite-dimensional
  representations of `G` over a Hausdorff topological field.
-/

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas.LocalTrait

universe u v

variable {k : Type u} [Field k] [TopologicalSpace k]

/-- The matrix coefficients `g ↦ ψ (ρ g v)` of a continuous representation are continuous. -/
theorem continuous_coefficient [IsTopologicalRing k] {G V : Type*} [Monoid G] [TopologicalSpace G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} (hρ : ρ.IsContinuousLinear) (v : V)
    (ψ : V →ₗ[k] k) : Continuous fun g => ψ (ρ g v) := by
  let := moduleTopology k V
  have : IsModuleTopology k V := ⟨rfl⟩
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd k V
  exact (IsModuleTopology.continuous_of_linearMap ψ).comp
    (hρ.comp (continuous_id.prodMk continuous_const))

variable (k) {G H : Type v} [Group G] [TopologicalSpace G] [Group H] (f : H →* G)

/-- Restriction along `f : H →* G`, on the continuous finite-dimensional representations of `G`. -/
def restrictDense : ObjectProperty.FullSubcategory
    (fun V : FDRep k G => Representation.IsContinuousLinear V.ρ) ⥤ FDRep k H :=
  ObjectProperty.ι _ ⋙ Action.res _ f

/-- Restriction to a dense subgroup is fully faithful on continuous representations. -/
def restrictDenseFullyFaithful [IsTopologicalRing k] [T2Space k] (hf : DenseRange f) :
    (restrictDense k f).FullyFaithful where
  preimage {V W} φ := ObjectProperty.homMk ⟨φ.hom, fun g => by
    ext v
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => ?_)
    rw [map_sub, sub_eq_zero]
    refine congrFun (hf.equalizer (g := fun g => ψ (φ.hom.hom (V.obj.ρ g v)))
      (h := fun g => ψ (W.obj.ρ g (φ.hom.hom v)))
      (continuous_coefficient V.property v (ψ ∘ₗ φ.hom.hom.hom))
      (continuous_coefficient W.property _ ψ) (funext fun h => ?_)) g
    exact congrArg ψ (ConcreteCategory.congr_hom (φ.comm h) v)⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

end ComplementaryLemmas.LocalTrait
