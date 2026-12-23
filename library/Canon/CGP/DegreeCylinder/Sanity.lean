import Canon.CGP.DegreeCylinder
import Canon.CGP.Cylinder.Sanity
import Canon.CGP.Sphere
import Canon.Lemmas.CGP.DegreeCylinderValue
import Canon.Lemmas.CGP.TorusSurface

/-!
# Tests for the degree cylinder of a decorated surface

* The degree cylinder is the set of the degree cylinders of `CGP.DecoratedCobordism`.
* It is not empty, for every decorated surface and every class of `H⁰`; in particular for the
  decorated sphere with two marked points and every element of `ℂ / 2ℤ`, the example of the
  source.
* It is one class of decorated cobordisms: any two of its members are diffeomorphic.
* Its members have weight `0`, their graphs have no coupons, and gluing with one of them does
  not change the weight.
* For the zero class it is the set of the identity cylinders.
* Over a decorated surface with the zero class, the class of a member takes the value `φ i` on
  every path from the `i`-th base point of the incoming end to the `i`-th base point of the
  outgoing end; so the degree cylinders of two different classes of `H⁰` have no common member,
  and an identity cylinder does not represent the degree cylinder of a non-zero class.  This is
  worked out on the decorated torus.
* A member with its weight changed to `1` is not a member.
-/

namespace CGP.DegreeCylinderSanity

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

variable {r : ℕ} [NeZero r] {S : DecoratedSurface r}
  {φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-! ### Every decorated surface -/

/-- The members of the degree cylinder are the degree cylinders of
`CGP.DecoratedCobordism.IsDegreeCylinder`. -/
theorem mem_degreeCylinder_iff {M : DecoratedCobordism S S} :
    M ∈ S.degreeCylinder φ ↔ M.IsDegreeCylinder φ :=
  Iff.rfl

/-- Real example: the degree cylinder of every decorated surface with respect to every class of
`H⁰` has a representative. -/
theorem degreeCylinder_nonempty (S : DecoratedSurface r)
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (S.degreeCylinder φ).Nonempty :=
  DecoratedCobordism.exists_isDegreeCylinder S φ

/-- The degree cylinder is one class of decorated cobordisms: any two of its representatives
are diffeomorphic. -/
theorem isDiffeomorphic_of_mem {M M' : DecoratedCobordism S S} (h : M ∈ S.degreeCylinder φ)
    (h' : M' ∈ S.degreeCylinder φ) : M.IsDiffeomorphic M' :=
  DecoratedCobordism.IsDegreeCylinder.isDiffeomorphic h h'

/-- The integer of the degree cylinder is `0`. -/
theorem weight_eq_zero_of_mem {M : DecoratedCobordism S S} (h : M ∈ S.degreeCylinder φ) :
    M.weight = 0 := by
  obtain ⟨-, -, -, hw, -⟩ := h
  exact hw

/-- The graph of the degree cylinder has no coupons: it consists of the vertical ribbons. -/
theorem coupons_eq_empty_of_mem {M : DecoratedCobordism S S} (h : M ∈ S.degreeCylinder φ) :
    M.graph.figure.2 = ∅ := by
  obtain ⟨ψ, -, hfig, -⟩ := h
  rw [hfig]
  rfl

/-- Gluing with the degree cylinder does not change the weight: the weight of a gluing of a
representative of the degree cylinder of `S` and a decorated cobordism `M₂` from `S` is the
weight of `M₂`. -/
theorem weight_eq_of_isGluing_of_mem {S'' : DecoratedSurface r} {M : DecoratedCobordism S S}
    (h : M ∈ S.degreeCylinder φ) {M₂ X : DecoratedCobordism S S''} (hX : M.IsGluing M₂ X) :
    X.weight = M₂.weight :=
  CylinderSanity.weight_eq_of_isGluing_isDegreeCylinder h hX

/-- The degree cylinder with respect to the zero class is the identity cylinder: its
representatives are the mapping cylinders of the identity. -/
theorem degreeCylinder_zero (S : DecoratedSurface r) :
    S.degreeCylinder 0 =
      {M | M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)} :=
  Set.ext fun _ => CylinderSanity.isDegreeCylinder_zero_iff

/-- The values of the class of the degree cylinder.  Over a decorated surface with the zero
class, the class of a representative of the degree cylinder with respect to `φ` takes the value
`φ i` on every path, in the complement of the graph, from the `i`-th base point of the incoming
end to the `i`-th base point of the outgoing end. -/
theorem evalPath_of_mem (hS : S.cohomologyClass = 0) {M : DecoratedCobordism S S}
    (h : M ∈ S.degreeCylinder φ) (i : Fin S.numComponentsB) {y₀ y₁ : ↥(M.graph.support)ᶜ}
    (h₀ : y₀ ∈ M.graph.basePoints) (h₁ : y₁ ∈ M.graph.basePoints) (γ : Path y₀ y₁)
    (hy₀ : M.toBordismB.inEnd (S.base i) = y₀) (hy₁ : M.toBordismB.outEnd (S.base i) = y₁) :
    relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ
      M.cohomologyClass = φ i :=
  DecoratedCobordism.IsDegreeCylinder.evalPath_eq hS h i h₀ h₁ γ hy₀ hy₁

/-- Such paths exist: in a representative of the degree cylinder there is a path of the
complement of the graph from the `i`-th base point of the incoming end to the `i`-th base point
of the outgoing end. -/
theorem exists_path_of_mem {M : DecoratedCobordism S S} (h : M ∈ S.degreeCylinder φ)
    (i : Fin S.numComponentsB) :
    ∃ (y₀ y₁ : ↥(M.graph.support)ᶜ) (_ : y₀ ∈ M.graph.basePoints)
      (_ : y₁ ∈ M.graph.basePoints) (_ : Path y₀ y₁),
      M.toBordismB.inEnd (S.base i) = (y₀ : M.toBordismB.carrier) ∧
        M.toBordismB.outEnd (S.base i) = (y₁ : M.toBordismB.carrier) :=
  DecoratedCobordism.IsDegreeCylinder.exists_path h i

/-- Over a decorated surface with the zero class, the degree cylinders with respect to two
different classes of `H⁰` have no common representative. -/
theorem disjoint_degreeCylinder (hS : S.cohomologyClass = 0)
    {φ' : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hφ : φ ≠ φ') :
    Disjoint (S.degreeCylinder φ) (S.degreeCylinder φ') :=
  Set.disjoint_left.2 fun _ h h' =>
    hφ (DecoratedCobordism.IsDegreeCylinder.eq_of_isDegreeCylinder hS h h')

/-- Failing example: over a decorated surface with the zero class, an identity cylinder does
not represent the degree cylinder with respect to a non-zero class. -/
theorem notMem_of_isMappingCylinder_refl (hS : S.cohomologyClass = 0) (hφ : φ ≠ 0)
    {M : DecoratedCobordism S S}
    (h : M.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)) :
    M ∉ S.degreeCylinder φ :=
  CylinderSanity.not_isDegreeCylinder_of_isMappingCylinder_refl hS hφ h

/-- Failing example: a representative of the degree cylinder with its weight changed to `1` is
a decorated cobordism from `S` to itself that does not represent the degree cylinder. -/
theorem exists_notMem (S : DecoratedSurface r)
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ M : DecoratedCobordism S S, M.weight = 1 ∧ M ∉ S.degreeCylinder φ := by
  obtain ⟨M, -⟩ := degreeCylinder_nonempty S φ
  exact ⟨{ M with weight := 1 }, rfl, fun h => one_ne_zero (weight_eq_zero_of_mem h)⟩

/-! ### The decorated sphere with two marked points and the decorated torus -/

/-- The example of the source: the degree cylinder of the decorated sphere with two marked
points, at level `2`, with respect to every element of `ℂ / 2ℤ`, has a representative. -/
theorem degreeCylinder_sphere_nonempty (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ((sphere 2 0).degreeCylinder fun _ => a).Nonempty :=
  degreeCylinder_nonempty _ _

/-- The degree cylinder of the decorated torus with the zero class, at level `2`, with respect
to every element `a` of `ℂ / 2ℤ`, has a representative. -/
theorem degreeCylinder_torus_nonempty (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ((torusSurface 2 0).degreeCylinder fun _ => a).Nonempty :=
  degreeCylinder_nonempty _ _

/-- On the decorated torus with the zero class, at level `2`: the class of every representative
of the degree cylinder with respect to the element `a` of `ℂ / 2ℤ` takes the value `a` on every
path, in the complement of the graph, from the base point of the incoming end to the base point
of the outgoing end. -/
theorem evalPath_torus (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (M : DecoratedCobordism (torusSurface 2 0) (torusSurface 2 0))
    (h : M ∈ (torusSurface 2 0).degreeCylinder fun _ => a)
    (y₀ y₁ : ↥(M.graph.support)ᶜ) (h₀ : y₀ ∈ M.graph.basePoints)
    (h₁ : y₁ ∈ M.graph.basePoints) (γ : Path y₀ y₁)
    (hy₀ : M.toBordismB.inEnd ((torusSurface 2 0).base (0 : Fin 1)) = y₀)
    (hy₁ : M.toBordismB.outEnd ((torusSurface 2 0).base (0 : Fin 1)) = y₁) :
    relativeCohomology.evalPath ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ h₀ h₁ γ
      M.cohomologyClass = a :=
  evalPath_of_mem rfl h (0 : Fin 1) h₀ h₁ γ hy₀ hy₁

/-- On the decorated torus with the zero class, at level `2`, every representative of the degree
cylinder has weight `0`. -/
theorem weight_torus (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (M : DecoratedCobordism (torusSurface 2 0) (torusSurface 2 0))
    (h : M ∈ (torusSurface 2 0).degreeCylinder fun _ => a) : M.weight = 0 :=
  weight_eq_zero_of_mem h

end CGP.DegreeCylinderSanity
