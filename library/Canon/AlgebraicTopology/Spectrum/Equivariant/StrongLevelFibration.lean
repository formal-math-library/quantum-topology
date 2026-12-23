import Canon.AlgebraicTopology.Spectrum.Equivariant.OrthogonalGSpectrum
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Instances.Matrix

/-!
# Strong level fibrations of orthogonal `G`-spectra

A morphism of orthogonal `G`-spectra is a strong level fibration when it induces Serre fibrations
on the fixed points of all levels, for all closed subgroups of `G` and all their representations.

## Main definitions

* `OrthogonalGSpectrum.HasCubeLifting`: a map has the homotopy lifting property for all cubes.
* `OrthogonalGSpectrum.fixedPoints`: the fixed points of a level of an orthogonal `G`-spectrum
  under a subgroup acting through a representation.
* `OrthogonalGSpectrum.strongLevelFibrations`: the strong level fibrations, as a property of
  morphisms of orthogonal `G`-spectra.
-/

universe u

open CategoryTheory unitInterval

open scoped Topology

namespace OrthogonalGSpectrum

variable {G : Type} [Group G] [TopologicalSpace G]

/-- A map `g : A → B` of topological spaces has the homotopy lifting property for the cubes
`[0, 1]^k`, for all `k`: whenever a homotopy `K : [0, 1]^k × [0, 1] → B` starts at the image under
`g` of a map `c : [0, 1]^k → A`, there is a homotopy `L : [0, 1]^k × [0, 1] → A` that starts at `c`
and that `g` sends to `K`. -/
def HasCubeLifting {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (g : A → B) : Prop :=
  ∀ (k : ℕ) (c : C(I^(Fin k), A)) (K : C((I^(Fin k)) × I, B)), (∀ p, K (p, 0) = g (c p)) →
    ∃ L : C((I^(Fin k)) × I, A), (∀ p, L (p, 0) = c p) ∧ ∀ q, K q = g (L q)

/-- The fixed points of the level `n` of an orthogonal `G`-spectrum `X` under a subgroup `H` of `G`
and a representation `ρ : H →* O(n)`: the points `x` with `ρ h • (h • x) = x` for all `h` in `H`,
where `ρ h` acts through the action of `O(n)` on the level and `h` through the action of `G` on
the spectrum. -/
def fixedPoints (X : OrthogonalGSpectrum.{u} G) (H : Subgroup G) {n : ℕ}
    (ρ : H →* Matrix.orthogonalGroup (Fin n) ℝ) : Set (X.obj.V.X n) :=
  {x | ∀ h : H, X.obj.V.act n (ρ h) ((X.obj.ρ h).f n x) = x}

/-- A morphism `f : X ⟶ Y` of orthogonal `G`-spectra restricts, at each level, to a map between
the fixed points under a subgroup `H` of `G` and a representation `ρ : H →* O(n)`. -/
def fixedPointsMap {X Y : OrthogonalGSpectrum.{u} G} (f : X ⟶ Y) (H : Subgroup G) {n : ℕ}
    (ρ : H →* Matrix.orthogonalGroup (Fin n) ℝ) : X.fixedPoints H ρ → Y.fixedPoints H ρ :=
  fun x => ⟨f.hom.hom.f n x, fun h => by
    have hc := congrArg (fun ψ : X.obj.V ⟶ Y.obj.V => ψ.f n x.1) (f.hom.comm h)
    have hc' : (Y.obj.ρ h).f n (f.hom.hom.f n x.1) = f.hom.hom.f n ((X.obj.ρ h).f n x.1) :=
      hc.symm
    rw [hc', ← f.hom.hom.f_act n (ρ h), x.2 h]⟩

/-- The **strong level fibrations** of orthogonal `G`-spectra, as a property of morphisms. A
morphism `f : X ⟶ Y` is a strong level fibration when, for every closed subgroup `H` of `G`, every
`n` and every continuous representation `ρ : H →* O(n)`, the map which `f` induces between the
`H`-fixed points of the levels `n` of `X` and of `Y` is a Serre fibration: it has the homotopy
lifting property for all cubes. An element `h` of `H` acts on a level `n` by `x ↦ ρ h • (h • x)`.
The source takes `G` to be a compact Lie group.

See more: schwede-global-homotopy-theory p.270
See more: schwede-global-homotopy-theory p.270
Convention: a spectrum is its levels at `ℝⁿ` with `O(n)`-actions, which determine its values at all inner product spaces, so an `H`-representation is a continuous `ρ : H →* O(n)` and `h` acts on the level `n` by `ρ h` after its action through `G`; disks are cubes; `G` is any group with a topology. -/
def strongLevelFibrations : MorphismProperty (OrthogonalGSpectrum.{u} G) := fun _ _ f =>
  ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ (n : ℕ) (ρ : H →* Matrix.orthogonalGroup (Fin n) ℝ),
    Continuous ρ → HasCubeLifting (fixedPointsMap f H ρ)

end OrthogonalGSpectrum
