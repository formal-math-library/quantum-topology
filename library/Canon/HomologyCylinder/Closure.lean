/-
The closure of a homology cylinder and the Massey products on it.
-/
import Canon.AlgebraicTopology.CapProduct
import Canon.AlgebraicTopology.MasseyProduct
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.HomologyCylinder.Johnson

/-!
# The closure of a homology cylinder

The closure `M̂` of a homology cylinder `M` is obtained by identifying `i₊(x)` with `i₋(x)` for
every `x ∈ Σ`.  When `M` acts trivially on `H`, its first homology is `H`, and Poincaré duality
carries Massey products of degree one classes to subsets of `H`.

## Main definitions

* `HomologyCylinder.Closure M`, `HomologyCylinder.toClosure M`: the closure and the quotient map.
* `HomologyCylinder.IsClosureClass M w`: `w` is the fundamental class of the closure.
* `HomologyCylinder.masseySet M u`: the Massey product of `u` on the closure, as a subset of `H`.
-/

open CategoryTheory AlgebraicTopology TopManifold Set

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} (M : HomologyCylinder S)

/-- The relation `i₊(x) ~ i₋(x)` on a homology cylinder. -/
def closureRel (a b : M.carrier) : Prop :=
  ∃ x, a = M.plus x ∧ b = M.minus x

/-- The **closure** `M̂` of a homology cylinder: the quotient space of `M` by the identification
of `i₊(x)` with `i₋(x)` for every `x ∈ Σ`. For the mapping cylinder of `φ` it is the mapping torus
of `φ` with a solid torus pasted in: `Checks.TorusFilling.exists_homeomorph_closure`. For every
homology cylinder it is a closed three-manifold (`HomologyCylinder.isClosedManifold_closure`).

See more: garoufalidis-levine-tree-level-invariants p.26
Convention: the quotient topological space; for a mapping cylinder it is the filled mapping torus of the source. -/
def Closure : Type :=
  Quot M.closureRel

instance : TopologicalSpace M.Closure :=
  inferInstanceAs (TopologicalSpace (Quot M.closureRel))

/-- The quotient map `M → M̂`. -/
def toClosure : C(M.carrier, M.Closure) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

/-- The homomorphism `H → H₁(M̂; ℤ)` induced by `i₊`. When `M` acts trivially on `H` it is
bijective: `HomologyCylinder.closurePlus_bijective`. For a mapping cylinder it is induced by the
inclusion of the fibre in the filled mapping torus:
`Checks.TorusFilling.exists_closurePlus_eq_map_fibre`.

See more: garoufalidis-levine-tree-level-invariants p.26
Convention: for a mapping cylinder this is induced by the inclusion of the fibre in the filled mapping torus. -/
def closurePlus : ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)) →ₗ[ℤ]
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M.Closure) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
    (TopCat.ofHom (M.toClosure.comp M.plus))).hom

/-- The class `w ∈ H₃(M̂; ℤ)` is the **fundamental class of the closure** for the orientation
coming from `M`: in `H₃(M̂, S'; ℤ)`, with `S'` the image of `∂M`, it is the image of the
fundamental class of `M`. Exactly one class satisfies this:
`HomologyCylinder.existsUnique_isClosureClass`.

`HomologyCylinder.existsUnique_isInducedOrientation_closure` proves that the orientation of `M`
induces exactly one orientation of the closed manifold `M̂`, and
`HomologyCylinder.isClosureClass_iff_isRelativeFundamentalClass` that this relation holds exactly
when `w` is the fundamental class of `M̂` for it: `w` restricts at every point to the generator
that the orientation gives.

See more: garoufalidis-levine-tree-level-invariants p.26
Convention: a relation, between classes in H₃(M̂, S'; ℤ) where S' is the image of ∂M, a copy of Σ. -/
def IsClosureClass (w : (singularHomologyB ℤ 3).obj (TopCat.of M.Closure)) : Prop :=
  (relativeHomology.fromAbsolute ℤ univ (M.toClosure '' manifoldBoundary 3 M.carrier)
      (subset_univ _) 3).hom
    ((HomologicalComplex.homologyMap (singularChainMap ℤ
      (⟨fun x => ⟨x, mem_univ x⟩, by fun_prop⟩ : C(M.Closure, (univ : Set M.Closure)))) 3).hom w) =
  (relativeHomology.map ℤ M.toClosure (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
    (mapsTo_image _ _) 3).hom M.fundamentalClass

/-- The Massey product `⟨u_1, …, u_n⟩` on the closure `M̂`, **transported to a subset of `H`**:
the classes `u i ∈ Hom(H, ℤ)` are regarded as classes of `H¹(M̂; ℤ)` through `i₊`, and a class of
`H²(M̂; ℤ)` in their Massey product gives `a ∈ H` when its Poincaré dual is the image of `a`.  The
values of the classes `v` of degree one on `a` are then the numbers `[M̂] ⌢ (v ⌣ m)` of the source,
for the classes `m` in the product: `HomologyCylinder.mem_masseySet_iff_kronecker_cupProduct`.

See more: garoufalidis-levine-tree-level-invariants p.26
Convention: used for M acting trivially on H, where H → H₁(M̂; ℤ) is bijective; Poincaré duality is the cap product with the fundamental class of the closure. -/
def masseySet {n : ℕ} (u : Fin n → ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ)) :
    Set ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)) :=
  {a | ∃ (U : Fin n → singularCohomologyB ℤ M.Closure ℤ 1) (m : singularCohomologyB ℤ M.Closure ℤ 2)
      (w : (singularHomologyB ℤ (1 + 2)).obj (TopCat.of M.Closure)),
    (∀ i h, singularCohomologyB.kronecker ℤ M.Closure ℤ 1 (U i) (M.closurePlus h) = u i h) ∧
    IsMasseyProduct U m ∧ M.IsClosureClass w ∧ IsCapProduct m w (M.closurePlus a)}

end HomologyCylinder
