import Canon.FieldTheory.Galois.Cohomology
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The category of discrete modules

The discrete modules over a topological group form an abelian category with enough injective
objects, closed under subobjects, quotients and finite products in all representations.

## Main definitions

* `ComplementaryLemmas.RelativeExt.discretePartAdjunction`: the inclusion in all representations is left
  adjoint to the largest discrete submodule.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas.RelativeExt

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A representation is discrete if and only if every element is fixed by an open subgroup. -/
theorem isDiscrete_iff (A : Rep.{u} k G) :
    A.IsDiscrete ↔ ∀ a : A, ∃ U : OpenSubgroup G, ∀ g ∈ U, A.ρ g a = a := by
  let _ : TopologicalSpace A := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  refine ⟨fun h a ↦ ?_, fun h ↦ continuous_prod_of_discrete_right.2 fun a ↦ ?_⟩
  · let S : Subgroup G :=
      { carrier := {g | A.ρ g a = a}
        one_mem' := by simp
        mul_mem' {g h} hg hh := by
          change A.ρ (g * h) a = a
          rw [map_mul, Module.End.mul_apply, hh, hg]
        inv_mem' {g} hg := by
          change A.ρ g⁻¹ a = a
          conv_lhs => rw [← (show A.ρ g a = a from hg)]
          simp }
    exact ⟨⟨S, (isOpen_discrete {a}).preimage
      ((show Continuous fun p : G × A ↦ A.ρ p.1 p.2 from h).comp (.prodMk_left a))⟩, fun _ ↦ id⟩
  · obtain ⟨U, hU⟩ := h a
    refine ((IsLocallyConstant.iff_eventually_eq _).2 fun g ↦ ?_).continuous
    have hg : Filter.Tendsto (g⁻¹ * ·) (nhds g) (nhds 1) := by
      simpa using (continuous_const_mul g⁻¹).tendsto g
    filter_upwards [hg (U.isOpen.mem_nhds U.one_mem)] with x hx
    rw [← mul_inv_cancel_left g x, map_mul, Module.End.mul_apply]
    exact congrArg (A.ρ g) (hU _ hx)

variable (k G) in
/-- The property of a representation to be discrete. -/
abbrev discrete : ObjectProperty (Rep.{u} k G) := fun A ↦ A.IsDiscrete

instance : (discrete k G).IsClosedUnderSubobjects where
  prop_of_mono f _ h := (isDiscrete_iff _).2 fun a ↦
    have ⟨U, hU⟩ := (isDiscrete_iff _).1 h (f.hom a)
    ⟨U, fun g hg ↦ (Rep.mono_iff_injective f).1 ‹_› ((Rep.hom_comm_apply f g a).trans (hU g hg))⟩

instance : (discrete k G).IsClosedUnderQuotients where
  prop_of_epi f _ h := (isDiscrete_iff _).2 fun b ↦ by
    obtain ⟨a, rfl⟩ := (Rep.epi_iff_surjective f).1 ‹_› b
    obtain ⟨U, hU⟩ := (isDiscrete_iff _).1 h a
    exact ⟨U, fun g hg ↦ (Rep.hom_comm_apply f g a).symm.trans (congrArg f.hom (hU g hg))⟩

instance : (discrete k G).ContainsZero where
  exists_zero := ⟨.trivial k G PUnit, (Rep.isZero_iff _ _ _).2 inferInstance,
    (isDiscrete_iff _).2 fun _ ↦ ⟨⊤, fun _ _ ↦ rfl⟩⟩

instance : (discrete k G).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    refine (isDiscrete_iff X).2 fun a ↦ ?_
    choose U hU using fun j ↦ (isDiscrete_iff _).1 (p.prop_diag_obj j) ((p.π.app j).hom a)
    refine ⟨U ⟨.left⟩ ⊓ U ⟨.right⟩, fun g hg ↦ Concrete.isLimit_ext _
      (isLimitOfPreserves (forget₂ (Rep.{u} k G) (ModuleCat k)) p.isLimit) _ _ fun j ↦ ?_⟩
    refine (Rep.hom_comm_apply (p.π.app j) g a).trans (hU j g ?_)
    obtain ⟨_ | _⟩ := j
    exacts [(OpenSubgroup.mem_inf.1 hg).1, (OpenSubgroup.mem_inf.1 hg).2]

instance : (discrete k G).IsClosedUnderFiniteProducts := .mk'

instance : Abelian (DiscreteRep k G) := inferInstanceAs (Abelian (discrete k G).FullSubcategory)

/-- The largest discrete submodule is right adjoint to the inclusion of discrete modules. -/
def discretePartAdjunction : (discrete k G).ι ⊣ Rep.toDiscreteRep.{u} (k := k) (G := G) :=
  .mkOfHomEquiv
    { homEquiv A N :=
        { toFun f := ObjectProperty.homMk (Rep.ofHom ⟨f.hom.toLinearMap.codRestrict
              N.discretePart.toSubmodule fun a ↦
                have ⟨U, hU⟩ := (isDiscrete_iff _).1 A.property a
                ⟨U, fun g hg ↦ (Rep.hom_comm_apply f g a).symm.trans (congrArg f.hom (hU g hg))⟩,
            fun g ↦ LinearMap.ext fun a ↦ Subtype.ext (Rep.hom_comm_apply f g a)⟩)
          invFun f := f.hom ≫ Rep.discretePartι.app N
          left_inv _ := rfl
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

instance : PreservesFiniteLimits (discrete k G).ι :=
  have := (discrete k G).preservesKernels_ι
  Functor.preservesFiniteLimits_of_preservesKernels _

instance : PreservesFiniteColimits (discrete k G).ι :=
  have := (discrete k G).preservesCokernels_ι
  Functor.preservesFiniteColimits_of_preservesCokernels _

instance : EnoughInjectives (DiscreteRep k G) :=
  have : EnoughInjectives (Rep.{u} k G) :=
    .of_equivalence (Rep.equivalenceModuleMonoidAlgebra (k := k) (G := G)).functor
  .of_adjunction discretePartAdjunction

end ComplementaryLemmas.RelativeExt
