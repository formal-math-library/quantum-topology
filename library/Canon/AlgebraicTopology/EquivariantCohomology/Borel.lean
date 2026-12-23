import Canon.AlgebraicTopology.HomotopyColimit.Borel
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Topology.Algebra.Group.Quotient
/-!
# Cell complexes with a group action and free actions

Orbits of a topological group, finite complexes of equivariant cells, principal bundles over orbit
spaces, and the naturality of an equivariant cohomology theory for free actions.
-/

universe u

open CategoryTheory Limits MonoidalCategory TopCat

namespace Action

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (G) in
/-- The orbit `G/H` of a subgroup `H`, with the quotient topology and `G` acting by left
translation `g · aH = gaH`.
See more: Lurie, A survey of elliptic cohomology, p. 24, prose (§3.4).
Catalogue: ht-def-finite-g-cw-complex. -/
def orbit (H : Subgroup G) : Action TopCat.{u} G where
  V := TopCat.of (G ⧸ H)
  ρ :=
    { toFun g := TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩
      map_one' := TopCat.ext fun x => one_smul G x
      map_mul' g h := TopCat.ext fun x => mul_smul g h x }

/-- The equivariant cell inclusion `G/H × ∂Dⁿ ⟶ G/H × Dⁿ`, `G` acting on the orbit factor only.
See more: Lurie, A survey of elliptic cohomology, p. 24, prose (§3.4).
Catalogue: ht-def-finite-g-cw-complex. -/
noncomputable def orbitCellInclusion (H : Subgroup G) (n : ℕ) :
    orbit G H ⊗ trivial G (diskBoundary.{u} n) ⟶ orbit G H ⊗ trivial G (disk.{u} n) :=
  orbit G H ◁ { hom := diskBoundaryInclusion n, comm := fun _ => rfl }

/-- A finite `G`-CW complex structure on a `G`-space `X` (Lurie's finite `T`-space): a filtration
`∅ = X₀ ⟶ X₁ ⟶ ⋯ ⟶ X_N ≅ X` with `X_{i+1}` the pushout of `X_i` along one cell
`G/H × ∂Dⁿ ⟶ G/H × Dⁿ`, `H` a closed subgroup, and the action `G × X → X` jointly continuous.
Dimension-`0` cells `G/H × D⁰` are attached along `∂D⁰ = ∅`; `N = 0` gives the empty `G`-space.
See more: Lurie, A survey of elliptic cohomology, p. 24, prose (§3.4).
Catalogue: ht-def-finite-g-cw-complex. -/
structure FiniteCellComplex (X : Action TopCat.{u} G) where
  /-- The number `N` of cells. -/
  cells : ℕ
  /-- The filtration `X₀ ⟶ X₁ ⟶ ⋯ ⟶ X_N`. -/
  skeleton : Fin (cells + 1) → Action TopCat.{u} G
  isEmpty_skeleton_zero : IsEmpty (skeleton 0).V
  /-- The isotropy `H` of the `i`-th cell. -/
  isotropy : Fin cells → Subgroup G
  isClosed_isotropy (i : Fin cells) : IsClosed (isotropy i : Set G)
  /-- The dimension `n` of the `i`-th cell `G/H × Dⁿ`. -/
  dim : Fin cells → ℕ
  /-- The attaching map `G/H × ∂Dⁿ ⟶ X_i`. -/
  attach (i : Fin cells) :
    orbit G (isotropy i) ⊗ trivial G (diskBoundary.{u} (dim i)) ⟶ skeleton i.castSucc
  /-- The inclusion `X_i ⟶ X_{i+1}`. -/
  incl (i : Fin cells) : skeleton i.castSucc ⟶ skeleton i.succ
  /-- The characteristic map `G/H × Dⁿ ⟶ X_{i+1}`. -/
  characteristic (i : Fin cells) :
    orbit G (isotropy i) ⊗ trivial G (disk.{u} (dim i)) ⟶ skeleton i.succ
  isPushout (i : Fin cells) :
    IsPushout (attach i) (orbitCellInclusion (isotropy i) (dim i)) (incl i) (characteristic i)
  /-- The identification `X_N ≅ X`. -/
  iso : skeleton (Fin.last cells) ≅ X
  continuous_action : Continuous fun p : G × X.V => TopCat.Hom.hom (X.ρ p.1) p.2

/-- The orbit map `X ⟶ X/G`, `x ↦ Gx`.
See more: Lurie, A survey of elliptic cohomology, §2, unnumbered.
Catalogue: ht-def-expected-naturality-property-of-equivariant-cohomology-for-f. -/
noncomputable def orbitProjection (X : Action TopCat.{u} G) : X.V ⟶ orbitSpace.obj X :=
  TopCat.ofHom ⟨Quot.mk _, continuous_quot_mk⟩

/-- `X` is a principal `G`-bundle over its orbit space: every point of `X/G` has an open
neighbourhood `U` with an equivariant homeomorphism `G × U ≃ p⁻¹(U)` over `U` (`G` acting on `G`
by left translation). In particular the action is free. Convention: `G` acts on the left; the
`PrincipalBundle` of `Canon.Topology.FiberBundle.Principal` (right action, trivializations
`p⁻¹(U) ≅ U × G`) is the same notion for the right action `x · g = g⁻¹ · x`, the fibre coordinate
inverted (`Action.Sanity.EquivariantBorel.isPrincipal_iff_exists_principalBundle`).
See more: Lurie, A survey of elliptic cohomology, §2, unnumbered.
Catalogue: ht-def-expected-naturality-property-of-equivariant-cohomology-for-f. -/
def IsPrincipal (X : Action TopCat.{u} G) : Prop :=
  ∀ y : orbitSpace.obj X, ∃ U : Set (orbitSpace.obj X), IsOpen U ∧ y ∈ U ∧
    ∃ φ : G × U ≃ₜ (orbitProjection X ⁻¹' U : Set X.V), ∀ (g h : G) (v : U),
      (φ (g * h, v) : X.V) = TopCat.Hom.hom (X.ρ g) (φ (h, v)) ∧
        orbitProjection X (φ (h, v)) = v

/-- The expected naturality of an equivariant cohomology theory `A_G` for free actions (Lurie):
for every principal `G`-bundle `X ⟶ X/G` an isomorphism `A_Gⁿ(X) ≅ Aⁿ(X/G)` with the
non-equivariant theory `A`, natural in equivariant maps of principal `G`-spaces.
See more: Lurie, A survey of elliptic cohomology, §2, unnumbered.
Catalogue: ht-def-expected-naturality-property-of-equivariant-cohomology-for-f. -/
structure FreeActionNaturality (A : ℤ → TopCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u})
    (AG : ℤ → (Action TopCat.{u} G)ᵒᵖ ⥤ AddCommGrpCat.{u}) where
  /-- The natural isomorphism `A_Gⁿ(X) ≅ Aⁿ(X/G)` on principal `G`-spaces. -/
  iso (n : ℤ) : (ObjectProperty.ι (IsPrincipal (G := G))).op ⋙ AG n ≅
    (ObjectProperty.ι (IsPrincipal (G := G)) ⋙ orbitSpace).op ⋙ A n

end Action
