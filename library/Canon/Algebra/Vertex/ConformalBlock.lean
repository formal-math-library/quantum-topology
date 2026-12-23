/-
The affine Lie algebra of a Lie algebra with an invariant form on formal Laurent series, and the
spaces of conformal blocks of its modules on a compact Riemann surface with marked points.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Central
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Conformal blocks of affine Lie algebra modules

Let `g` be a complex Lie algebra with a symmetric invariant bilinear form `κ`.  The loop algebra
`g ⊗ ℂ((t))` has the two-cocycle `(f ⊗ x, h ⊗ y) ↦ κ(x, y) Res (h df)`, whose central extension is
the affine Lie algebra.  Given distinct points of a compact connected Riemann surface `Σ` with
local coordinates, and at each point a module of level `ℓ`, a function `f` which is holomorphic
away from the points and meromorphic at them acts together with `x ∈ g` on the tensor product of
the modules through its Laurent expansions.  Conformal blocks are the linear forms killed by all
these actions, that is, the dual of the coinvariants.

## Main definitions

* `LieAlgebra.AffineLaurent κ hκ hκs`: the affine Lie algebra on `ℂ((t)) ⊗ g`, by
  the cocycle `LieAlgebra.kacMoodyCocycle`.
* `LieAlgebra.AffineLaurent.LevelModule`: a module on which the central element acts by a
  given scalar.
* `LaurentSeries.IsExpansionAtZero c F`: `c` is the Laurent expansion of `F` at `0`.
* `CFT.InsertionData`: distinct points of a surface with local coordinates vanishing at them.
* `CFT.conformalRelations`: the sum of the images of the `f ⊗ x` in the tensor product.
* `CFT.conformalBlocks`: the space of conformal blocks.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open Filter HahnSeries

namespace LieAlgebra

open LieModule.Cohomology

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}

set_option maxSynthPendingDepth 3 in
/-- The affine Lie algebra `ĝ = ℂ((t)) ⊗ g ⊕ ℂK` of a complex Lie algebra `g` with a symmetric
invariant form `κ`: the element `K` is central and
`[f ⊗ x, h ⊗ y] = fh ⊗ [x, y] + κ(x, y) Res (h df) K`.  Here `g` is any complex Lie algebra and
`κ` any symmetric invariant form; loops are written `f ⊗ x`, the series first. -/
abbrev AffineLaurent (κ : LinearMap.BilinForm ℂ g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm) :
    Type _ :=
  ofTwoCocycle (kacMoodyCocycle ℂ g κ hκ hκs)

namespace AffineLaurent

variable (hκ : κ.lieInvariant g) (hκs : κ.IsSymm)

/-- The element of the affine Lie algebra given by a loop `f ⊗ x`. -/
def loop : LaurentSeries ℂ ⊗[ℂ] g →ₗ[ℂ] AffineLaurent κ hκ hκs where
  toFun u := ofProd _ (u, 0)
  map_add' u v := by rw [← of_add, Prod.mk_add_mk, add_zero]
  map_smul' r u := by rw [RingHom.id_apply, ← of_smul, Prod.smul_mk, smul_zero]

/-- The central element `K` of the affine Lie algebra. -/
def center : AffineLaurent κ hκ hκs :=
  ofProd _ (0, (TrivialLieModule.equiv ℂ _ ℂ).symm 1)

attribute [local instance] LieRing.ofAssociativeRing

/-- A module of level `ℓ` over the affine Lie algebra: a representation on `M` in which the
central element acts as multiplication by `ℓ`, any complex number. -/
abbrev LevelModule (ℓ : ℂ) (M : Type*) [AddCommGroup M] [Module ℂ M] : Type _ :=
  {φ : AffineLaurent κ hκ hκs →ₗ⁅ℂ⁆ Module.End ℂ M // φ (center hκ hκs) = ℓ • 1}

variable {hκ hκs} {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The action of the affine Lie algebra on a module of level `ℓ`. -/
abbrev LevelModule.toLieHom (ρ : LevelModule hκ hκs ℓ M) :
    AffineLaurent κ hκ hκs →ₗ⁅ℂ⁆ Module.End ℂ M :=
  ρ.1

theorem LevelModule.map_center (ρ : LevelModule hκ hκs ℓ M) :
    ρ.toLieHom (center hκ hκs) = ℓ • 1 :=
  ρ.2

end AffineLaurent

end LieAlgebra

namespace LaurentSeries

/-- The formal Laurent series `c` is the Laurent expansion at `0` of the function `F`: on a
punctured neighbourhood of `0` the sum of `c n s ^ n` over all integers `n` is `F s`.  The value
`F 0` does not enter. -/
def IsExpansionAtZero (c : LaurentSeries ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ᶠ s in 𝓝[≠] (0 : ℂ), HasSum (fun n : ℤ => c.coeff n * s ^ n) (F s)

end LaurentSeries

namespace CFT

open LieAlgebra

/-- Distinct points of a Riemann surface, labelled by `ι`, with a holomorphic local coordinate
at each of them which vanishes there.  Compactness and connectedness of the surface, and
finiteness of the labels, enter in `CFT.conformalBlocks`. -/
abbrev InsertionData (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    (ι : Type*) : Type _ :=
  {P : (ι ↪ X) × (ι → OpenPartialHomeomorph X ℂ) //
    ∀ i, P.2 i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ P.1 i ∈ (P.2 i).source ∧ P.2 i (P.1 i) = 0}

namespace InsertionData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {ι : Type*}

/-- The marked points. -/
abbrev point (P : InsertionData X ι) : ι → X := P.1.1

/-- The local coordinates at the marked points. -/
abbrev coord (P : InsertionData X ι) : ι → OpenPartialHomeomorph X ℂ := P.1.2

theorem point_injective (P : InsertionData X ι) : Function.Injective P.point :=
  P.1.1.injective

end InsertionData

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]

/-- The span of the vectors `(f ⊗ x) · v` in the tensor product of the modules, for `x ∈ g`, a
function `f` holomorphic away from the points with Laurent expansions `c i` at them, and a vector
`v`, where `(f ⊗ x) · v` is the sum over `i` of `c i ⊗ x` acting on the `i`-th factor. -/
def conformalRelations (P : InsertionData X ι)
    (ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i)) : Submodule ℂ (⨂[ℂ] i, H i) :=
  Submodule.span ℂ
    {w | ∃ (x : g) (f : X → ℂ) (c : ι → LaurentSeries ℂ) (v : ⨂[ℂ] i, H i),
      (∀ p ∉ Set.range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p) ∧
      (∀ i, (c i).IsExpansionAtZero (f ∘ (P.coord i).symm)) ∧
      w = ∑ i, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i
        ((ρ i).toLieHom (AffineLaurent.loop hκ hκs (c i ⊗ₜ x)))) v}

/-- The space of conformal blocks of the modules `H i` of one level `ℓ` at marked points of a
compact connected Riemann surface: the linear forms on the tensor product of the `H i` that
vanish on `(f ⊗ x) · v` for every `x ∈ g`, every function `f` holomorphic away from the points
and meromorphic at them, and every vector `v`.  Equivalently it is the dual of the space of
coinvariants.

See more: ohtsuki-problems-invariants p.72
See more: zhu-intro-affine-grassmannians p.51
See more: ohtsuki-problems-invariants p.72
See more: zhu-intro-affine-grassmannians p.51
Convention: any modules of one level over the affine algebra of any complex Lie algebra with invariant form, as in the first source; the integrable highest-weight modules of a simple algebra are the case in use; a meromorphic `f` enters as a function with Laurent expansions at the points. -/
@[nolint unusedArguments]
def conformalBlocks [CompactSpace X] [ConnectedSpace X] [Nonempty ι] (P : InsertionData X ι)
    (ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i)) :
    Submodule ℂ (Module.Dual ℂ (⨂[ℂ] i, H i)) :=
  (conformalRelations P ρ).dualAnnihilator

end CFT
