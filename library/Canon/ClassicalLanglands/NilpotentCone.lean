/-
The nilpotent cone of an affine group scheme and the Weyl group of a torus in it.
-/
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.ClassicalLanglands.Representation.Weight
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.TorusConjugation
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# The nilpotent cone and the Weyl group of a torus

An element of the Lie algebra of `G = Spec H` acts on each representation of `G`, that is on each
comodule over `H`, by the differential of the representation; the nilpotent cone is where all these
endomorphisms are nilpotent. The quotient of the normaliser of a torus `T ⊆ G` by its centraliser
acts on `Lie T` through the adjoint representation, and in characteristic zero the Weyl group of `T`
is this group of automorphisms of `Lie T`.

## Main definitions

* `HopfAlgebra.nilpotentCone k H`: the nilpotent cone.
* `HopfAlgebra.torusWeylGroup φ`: the Weyl group of a torus, acting on its Lie algebra.
-/

noncomputable section

open WithConv

universe u v w

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- The nilpotent cone in the Lie algebra of `Spec H`: the elements that act by a nilpotent
endomorphism in every finite-dimensional representation of `Spec H`.  Here `Spec H` may be any
affine group scheme over any field, where the literature has a reductive group over an algebraically
closed one, and only the set of `k`-rational elements is defined, not the closed subscheme of the
Lie algebra.

See more: standard textbooks -/
def nilpotentCone : Set (PointDerivation k H) :=
  {ξ | ∀ M : FDComod k H, IsNilpotent (PointDerivation.differential M ξ)}

/-- Membership in the nilpotent cone. -/
theorem mem_nilpotentCone {ξ : PointDerivation k H} :
    ξ ∈ nilpotentCone k H ↔ ∀ M : FDComod k H, IsNilpotent (PointDerivation.differential M ξ) :=
  Iff.rfl

section Torus

variable {X : Type w} [AddCommGroup X]

/-- The homomorphism `T(k) → G(k)` of a homomorphism `T = Spec k[X] → G` given on functions. -/
def torusPointHom (φ : H →ₐc[k] AddMonoidAlgebra k X) :
    WithConv (AddMonoidAlgebra k X →ₐ[k] k) →* WithConv (H →ₐ[k] k) where
  toFun s := toConv (s.ofConv.comp (φ : H →ₐ[k] AddMonoidAlgebra k X))
  map_one' := ofConv_injective (AlgHom.ext fun a => by simp [AlgHom.convOne_apply])
  map_mul' s t := ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib s t φ)

section Action

variable [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X}

/-- The adjoint action of a point that normalises a closed torus preserves its Lie algebra. -/
theorem adjoint_map_mem_range_of_mem_normalizer (hφ : Function.Surjective φ)
    {g : WithConv (H →ₐ[k] k)} (hg : g ∈ Subgroup.normalizer (Set.range (torusPointHom φ)))
    (x : PointDerivation k (AddMonoidAlgebra k X)) :
    lieAdjointRepresentation k H g (PointDerivation.map φ x) ∈
      LinearMap.range (PointDerivation.map φ).toLinearMap :=
  adjoint_mem_range_of_conj hφ (fun s => by
    obtain ⟨t, ht⟩ := (hg (torusPointHom φ (toConv s))).1 ⟨toConv s, rfl⟩
    exact ⟨t.ofConv, fun a => (apply_conj g _ a).symm.trans (by rw [← ht])⟩) x

/-- The adjoint action of a point that centralises a torus fixes its Lie algebra. -/
theorem adjoint_map_eq_self_of_mem_centralizer {g : WithConv (H →ₐ[k] k)}
    (hg : g ∈ Subgroup.centralizer (Set.range (torusPointHom φ)))
    (x : PointDerivation k (AddMonoidAlgebra k X)) :
    lieAdjointRepresentation k H g (PointDerivation.map φ x) = PointDerivation.map φ x :=
  adjoint_eq_self_of_conj (fun s a => by
    refine (apply_conj g (torusPointHom φ (toConv s)) a).symm.trans ?_
    rw [← Subgroup.mem_centralizer_iff.1 hg _ ⟨toConv s, rfl⟩, mul_inv_cancel_right]
    rfl) x

/-- The adjoint action of a point that normalises a closed torus `T ⊆ G`, restricted to the Lie
algebra of `T`. -/
def torusAdjoint (hφ : Function.Surjective φ)
    (g : Subgroup.normalizer (Set.range (torusPointHom φ))) :
    Module.End k (PointDerivation k (AddMonoidAlgebra k X)) :=
  (LinearEquiv.ofInjective (PointDerivation.map φ).toLinearMap
    (map_injective_of_surjective hφ)).symm ∘ₗ
    (lieAdjointRepresentation k H g ∘ₗ (PointDerivation.map φ).toLinearMap).codRestrict _
      (adjoint_map_mem_range_of_mem_normalizer hφ g.2)

/-- The restricted action is the adjoint action on `Lie T ⊆ Lie G`. -/
theorem map_torusAdjoint (hφ : Function.Surjective φ)
    (g : Subgroup.normalizer (Set.range (torusPointHom φ)))
    (x : PointDerivation k (AddMonoidAlgebra k X)) :
    PointDerivation.map φ (torusAdjoint hφ g x) =
      lieAdjointRepresentation k H g (PointDerivation.map φ x) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (PointDerivation.map φ).toLinearMap
    (map_injective_of_surjective hφ)).apply_symm_apply _)

/-- The action on `Lie T` of the quotient of the normaliser of a closed torus `T ⊆ G` by the
centraliser: the class of a point `g` acts on `Lie T ⊆ Lie G` as the adjoint action of `g`. -/
def torusWeylAction (hφ : Function.Surjective φ) :
    Subgroup.normalizer (Set.range (torusPointHom φ)) ⧸
        (Subgroup.centralizer (Set.range (torusPointHom φ))).subgroupOf
          (Subgroup.normalizer (Set.range (torusPointHom φ))) →*
      (PointDerivation k (AddMonoidAlgebra k X) ≃ₗ[k] PointDerivation k (AddMonoidAlgebra k X)) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv k _).toMonoidHom.comp <| MonoidHom.toHomUnits <|
    QuotientGroup.lift _
      { toFun := torusAdjoint hφ
        map_one' := LinearMap.ext fun x => map_injective_of_surjective hφ <| by
          rw [map_torusAdjoint, Subgroup.coe_one, map_one]
          rfl
        map_mul' := fun g h => LinearMap.ext fun x => map_injective_of_surjective hφ <| by
          rw [map_torusAdjoint, Subgroup.coe_mul, map_mul, Module.End.mul_apply,
            Module.End.mul_apply, map_torusAdjoint, map_torusAdjoint] }
      fun g hg => LinearMap.ext fun x => map_injective_of_surjective hφ <|
        (map_torusAdjoint hφ g x).trans
          (adjoint_map_eq_self_of_mem_centralizer (Subgroup.mem_subgroupOf.1 hg) x)

/-- The class of a point `g` acts as the adjoint action of `g`. -/
theorem map_torusWeylAction (hφ : Function.Surjective φ)
    (g : Subgroup.normalizer (Set.range (torusPointHom φ)))
    (x : PointDerivation k (AddMonoidAlgebra k X)) :
    PointDerivation.map φ (torusWeylAction hφ g x) =
      lieAdjointRepresentation k H g (PointDerivation.map φ x) :=
  map_torusAdjoint hφ g x

end Action

open scoped Classical in
/-- The Weyl group `N_G(T) / Z_G(T)` of a torus `T = Spec k[X]` in an affine group scheme
`G = Spec H` over an algebraically closed field `k` of characteristic zero, as the group of
automorphisms of `Lie T` by which it acts there. The closed immersion `T → G` is given on functions
by `φ`.

See more: standard textbooks
Convention: the quotient is taken on `k`-points and given as its image in `GL(Lie T)`, where it acts faithfully. `T` is any torus in any affine group scheme `G`, and not only a maximal torus of a connected reductive group. If `φ` is not surjective, so that `T → G` is no closed immersion, the group is trivial. -/
def torusWeylGroup [IsAlgClosed k] [CharZero k] [Module.Free ℤ X] [Module.Finite ℤ X]
    (φ : H →ₐc[k] AddMonoidAlgebra k X) :
    Subgroup (PointDerivation k (AddMonoidAlgebra k X) ≃ₗ[k]
      PointDerivation k (AddMonoidAlgebra k X)) :=
  if hφ : Function.Surjective φ then (torusWeylAction hφ).range else ⊥

variable [IsAlgClosed k] [CharZero k] [Module.Free ℤ X] [Module.Finite ℤ X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X}

/-- The Weyl group of a closed torus is the image of the quotient of the normaliser by the
centraliser. -/
theorem torusWeylGroup_eq_range (hφ : Function.Surjective φ) :
    torusWeylGroup φ = (torusWeylAction hφ).range :=
  dif_pos hφ

/-- The Weyl group of a closed torus consists of the automorphisms of the Lie algebra of the torus
that normalising points induce. -/
theorem mem_torusWeylGroup_iff (hφ : Function.Surjective φ)
    {σ : PointDerivation k (AddMonoidAlgebra k X) ≃ₗ[k]
      PointDerivation k (AddMonoidAlgebra k X)} :
    σ ∈ torusWeylGroup φ ↔ ∃ g ∈ Subgroup.normalizer (Set.range (torusPointHom φ)), ∀ x,
      PointDerivation.map φ (σ x) = lieAdjointRepresentation k H g (PointDerivation.map φ x) := by
  rw [torusWeylGroup_eq_range hφ]
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
    exact ⟨g, g.2, map_torusWeylAction hφ g⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨QuotientGroup.mk ⟨g, hg⟩, LinearEquiv.ext fun x => map_injective_of_surjective hφ
      ((map_torusWeylAction hφ ⟨g, hg⟩ x).trans (h x).symm)⟩

end Torus

end HopfAlgebra
