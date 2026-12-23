import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Convex.Cone.Face.Basic
import Mathlib.Geometry.Convex.Cone.Simplicial
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Hausdorff

universe u

open Topology

namespace PointedCone

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A `Γ`-invariant rational polyhedral cone decomposition of `C ⊆ V`: a set of strongly convex
cones, each the hull of finitely many points of the lattice `Λ`, closed under taking faces, any two
meeting in a common face, whose union is `C`, stable under `Γ`, with finitely many `Γ`-orbits.
See more: clay-harmonic-analysis-trace-formula, §3.2, unnumbered.
Catalogue: nt-con-cone-decomposition-data-for-a-toroidal-compactification. -/
structure ConeDecomposition (Λ : Submodule ℤ V) (Γ : Subgroup (V ≃ₗ[ℝ] V)) (C : Set V) where
  /-- The cones of the decomposition. -/
  cones : Set (PointedCone ℝ V)
  rational : ∀ σ ∈ cones, ∃ s : Finset V, (s : Set V) ⊆ Λ ∧ σ = hull ℝ (s : Set V)
  lineal_eq_bot : ∀ σ ∈ cones, σ.lineal = ⊥
  isFaceOf_mem : ∀ σ ∈ cones, ∀ τ : PointedCone ℝ V, τ.IsFaceOf σ → τ ∈ cones
  inf_isFaceOf : ∀ σ ∈ cones, ∀ τ ∈ cones, (σ ⊓ τ).IsFaceOf σ ∧ (σ ⊓ τ).IsFaceOf τ
  iUnion_eq : ⋃ σ ∈ cones, (σ : Set V) = C
  map_mem : ∀ g ∈ Γ, ∀ σ ∈ cones, σ.map g.toLinearMap ∈ cones
  finite_orbits : ∃ s : Finset (PointedCone ℝ V),
    ∀ σ ∈ cones, ∃ g ∈ Γ, ∃ τ ∈ s, σ = τ.map g.toLinearMap

/-- A unimodular cone: the hull of an integral basis of `Λ` (of `dim V` vectors). When `Λ` is a
full lattice of the finite-dimensional `V`, these are then the shortest lattice vectors on the rays
of `σ`.
See more: clay-harmonic-analysis-trace-formula, §3.2, unnumbered.
Catalogue: nt-def-smooth-unimodular-cone-decomposition. -/
def IsUnimodular (Λ : Submodule ℤ V) (σ : PointedCone ℝ V) : Prop :=
  ∃ b : Module.Basis (Fin (Module.finrank ℝ V)) ℤ Λ, σ = hull ℝ (Set.range fun i ↦ (b i : V))

namespace ConeDecomposition

variable {Λ : Submodule ℤ V} {Γ : Subgroup (V ≃ₗ[ℝ] V)} {C : Set V}
  (F : ConeDecomposition Λ Γ C)

/-- A simplicial cone decomposition: every cone is simplicial, the hull of finitely many
`ℝ`-linearly independent vectors (Mathlib's `PointedCone.IsSimplicial`). The cones are rational
(the law `rational`), so the generators may be taken on the rays through points of `Λ`.
See more: clay-harmonic-analysis-trace-formula, §3.2, unnumbered.
Catalogue: nt-con-cone-decomposition-data-for-a-toroidal-compactification. -/
def IsSimplicial : Prop :=
  ∀ σ ∈ F.cones, σ.IsSimplicial

/-- A cone decomposition subordinate to a stratification, given by its closed strata: each closed
stratum `S` is a subcomplex, the union of the cones contained in `S`.
See more: clay-harmonic-analysis-trace-formula, §3.2, unnumbered.
Catalogue: nt-con-cone-decomposition-data-for-a-toroidal-compactification. -/
def IsSubordinate (strata : Set (Set V)) : Prop :=
  ∀ S ∈ strata, S = ⋃ σ ∈ F.cones, ⋃ (_ : (σ : Set V) ⊆ S), (σ : Set V)

/-- A smooth (unimodular) cone decomposition: each top-dimensional cone is unimodular. When `Λ` is
a full lattice of the finite-dimensional `V`, this says that the shortest lattice vectors on the
rays of every top-dimensional cone form an integral basis of `Λ`.
See more: clay-harmonic-analysis-trace-formula, §3.2, unnumbered.
Catalogue: nt-def-smooth-unimodular-cone-decomposition. -/
def IsSmooth : Prop :=
  ∀ σ ∈ F.cones, Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = Module.finrank ℝ V →
    σ.IsUnimodular Λ

end ConeDecomposition

/-- The dual monoid `σ^∨ ∩ Λ^∨` of a cone `σ`: the characters `m : Λ → ℤ` that are non-negative on
the lattice points of `σ` (for a rational `σ`, the lattice points of the dual cone `σ^∨`).
See more: clay-harmonic-analysis-trace-formula, §1, prose.
Catalogue: nt-def-toroidal-compactification. -/
def dualMonoid (Λ : Submodule ℤ V) (σ : PointedCone ℝ V) : AddSubmonoid (Module.Dual ℤ Λ) where
  carrier := {m | ∀ v : Λ, (v : V) ∈ σ → 0 ≤ m v}
  add_mem' {a b} ha hb v hv := by
    simpa only [LinearMap.add_apply] using add_nonneg (ha v hv) (hb v hv)
  zero_mem' _ _ := le_rfl

/-- The complex points `U_σ(ℂ) = Hom(σ^∨ ∩ Λ^∨, (ℂ, ·))` of the affine torus embedding of `σ`:
the monoid homomorphisms from `σ^∨ ∩ Λ^∨` to the multiplicative monoid of `ℂ`. The topology (the
instance below) is the analytic one, that of a subspace of `ℂ^(σ^∨ ∩ Λ^∨)`. For `σ = {0}` this is
the torus `Hom(Λ^∨, ℂ^×)`; for the ray `ℝ_{≥0}` in `ℝ` with `Λ = ℤ` it is `ℂ`.
See more: clay-harmonic-analysis-trace-formula, §1, prose.
Catalogue: nt-def-toroidal-compactification. -/
def TorusChart (Λ : Submodule ℤ V) (σ : PointedCone ℝ V) : Type _ :=
  {f : Multiplicative (dualMonoid Λ σ) → ℂ // f 1 = 1 ∧ ∀ a b, f (a * b) = f a * f b}

/-- The analytic topology of `U_σ(ℂ)`, as a subspace of `ℂ^(σ^∨ ∩ Λ^∨)`.
See more: clay-harmonic-analysis-trace-formula, §1, prose.
Catalogue: nt-def-toroidal-compactification. -/
noncomputable instance TorusChart.instTopologicalSpace (Λ : Submodule ℤ V) (σ : PointedCone ℝ V) :
    TopologicalSpace (TorusChart Λ σ) :=
  instTopologicalSpaceSubtype

/-- The closed orbit `O_σ ⊆ U_σ(ℂ)` of the torus: the homomorphisms that are nonzero exactly on
the characters vanishing on the lattice points of `σ` (on `σ^⊥ ∩ Λ^∨`). For `σ = {0}` it is the
whole torus; for the ray `ℝ_{≥0}` in `ℝ` it is the point `0 ∈ ℂ`.
See more: clay-harmonic-analysis-trace-formula, §1, prose.
Catalogue: nt-def-toroidal-compactification. -/
def TorusChart.closedOrbit (Λ : Submodule ℤ V) (σ : PointedCone ℝ V) : Set (TorusChart Λ σ) :=
  {f | ∀ a, f.1 a ≠ 0 ↔
    ∀ v : Λ, (v : V) ∈ σ → ((Multiplicative.toAdd a : dualMonoid Λ σ) : Module.Dual ℤ Λ) v = 0}

end PointedCone

open PointedCone

/-- The cone decomposition data `Σ` of a toroidal compactification of `Γ \ D`.  For each `i : ι` (a
maximal rational parabolic `P` minimal for `≺`; finitely many of them represent the `Γ`-classes)
there is a rational polyhedral decomposition of the cone `C_P^std` in `V i = z_P`, invariant under
the group `ΓP i` of linear automorphisms and subordinate to the closed strata of the cone.

The spaces `V i` lie in a common space `H` (the Lie algebra of `G`) by way of the maps `e i`, and
`Γ` acts on `H`.  The elements of `ΓP i` come from `Γ`, and the decompositions are compatible: when
an element of `Γ` carries a closed stratum for `i` to one for `j`, it carries the cones inside the
one to the cones inside the other.

Simpliciality, which the source also asks for, is the separate predicate
`ToroidalConeData.IsSimplicial`.

See more: clay-harmonic-analysis-trace-formula p.572 -/
structure ToroidalConeData {ι : Type*} [Finite ι] (V : ι → Type*) [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℝ (V i)] {H : Type*} (Γ : Subgroup (Equiv.Perm H)) (e : ∀ i, V i → H)
    (Λ : ∀ i, Submodule ℤ (V i)) (ΓP : ∀ i, Subgroup (V i ≃ₗ[ℝ] V i)) (C : ∀ i, Set (V i))
    (strata : ∀ i, Set (Set (V i))) where
  /-- The decomposition of the cone `C_P^std` for each `i`. -/
  decomp : ∀ i, ConeDecomposition (Λ i) (ΓP i) (C i)
  isSubordinate : ∀ i, (decomp i).IsSubordinate (strata i)
  /-- The automorphisms of `z_P` in `ΓP i` are induced by elements of `Γ`. -/
  exists_perm : ∀ i, ∀ g ∈ ΓP i, ∃ γ ∈ Γ, ∀ v, γ (e i v) = e i (g v)
  compatible : ∀ i j, ∀ S ∈ strata i, ∀ S' ∈ strata j, ∀ γ ∈ Γ, γ '' (e i '' S) = e j '' S' →
    {T | ∃ σ ∈ (decomp i).cones, (σ : Set (V i)) ⊆ S ∧ T = γ '' (e i '' σ)} =
      {T | ∃ σ ∈ (decomp j).cones, (σ : Set (V j)) ⊆ S' ∧ T = e j '' σ}

/-- Simplicial cone decomposition data: the decomposition is simplicial for every `i`.

See more: clay-harmonic-analysis-trace-formula p.572 -/
def ToroidalConeData.IsSimplicial {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] {H : Type*} {Γ : Subgroup (Equiv.Perm H)}
    {e : ∀ i, V i → H} {Λ : ∀ i, Submodule ℤ (V i)} {ΓP : ∀ i, Subgroup (V i ≃ₗ[ℝ] V i)}
    {C : ∀ i, Set (V i)} {strata : ∀ i, Set (Set (V i))}
    (Sig : ToroidalConeData V Γ e Λ ΓP C strata) : Prop :=
  ∀ i, (Sig.decomp i).IsSimplicial

/-- A toroidal compactification `X^tor_Σ` of `X = Γ \ D ⊆ X^BB`: a compact Hausdorff space with a
continuous surjection `π : X^tor_Σ → X^BB` that is a homeomorphism over `X`, in which `X` is dense,
and which is the union of strata `X_σ` indexed by the cones of `Σ`:

* `X_{0} = X`, the strata of the other cones cover the boundary, and every stratum has a point;
* two cones have the same stratum if an element of `Γ` carries one to the other, and disjoint strata
  if not;
* `X_σ` lies in the closure of `X_τ` exactly if an element of `Γ` carries `τ` into `σ`, as a face;
* `π(X_σ)` is the Baily–Borel stratum `bbStratum i S` of the smallest closed stratum `S` of the cone
  `C_P^std` that contains `σ`;
* the torus embedding of `σ` is attached along `X_σ`: each point of `X_σ` has an open neighbourhood
  that is the quotient, by a finite group, of an open subset `W` of `U_σ(ℂ) × ℂ^m`, in which `X_σ`
  corresponds to the closed orbit of `U_σ(ℂ)`.

The conditions describe `X^tor_Σ` as a topological space only; its structure of a complex space is
not recorded.

See more: clay-harmonic-analysis-trace-formula p.571
See more: clay-harmonic-analysis-trace-formula p.572 -/
structure ToroidalCompactification (XBB : Type*) [TopologicalSpace XBB] (X : Set XBB)
    {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    {H : Type*} {Γ : Subgroup (Equiv.Perm H)} {e : ∀ i, V i → H} {Λ : ∀ i, Submodule ℤ (V i)}
    {ΓP : ∀ i, Subgroup (V i ≃ₗ[ℝ] V i)} {C : ∀ i, Set (V i)} {strata : ∀ i, Set (Set (V i))}
    (bbStratum : ∀ i, Set (V i) → Set XBB) (Sig : ToroidalConeData V Γ e Λ ΓP C strata) where
  /-- The space `X^tor_Σ`. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  /-- The map `π : X^tor_Σ → X^BB`. -/
  toBB : carrier → XBB
  continuous_toBB : Continuous toBB
  surjective_toBB : Function.Surjective toBB
  dense_preimage : Dense (toBB ⁻¹' X)
  isHomeomorph_restrictPreimage : IsHomeomorph (X.restrictPreimage toBB)
  /-- The stratum `X_σ` of a cone `σ` of `Σ`. -/
  stratum : ∀ i, (Sig.decomp i).cones → Set carrier
  stratum_bot : ∀ i (h : ⊥ ∈ (Sig.decomp i).cones), stratum i ⟨⊥, h⟩ = toBB ⁻¹' X
  iUnion_stratum : ⋃ i, ⋃ σ : {σ : (Sig.decomp i).cones // σ.1 ≠ ⊥}, stratum i σ.1 = toBB ⁻¹' Xᶜ
  stratum_nonempty : ∀ i (σ : (Sig.decomp i).cones), (stratum i σ).Nonempty
  /-- Cones that are moved to each other by `Γ` have the same stratum. -/
  stratum_eq : ∀ i j (σ : (Sig.decomp i).cones) (τ : (Sig.decomp j).cones),
    (∃ γ ∈ Γ, γ '' (e i '' σ.1) = e j '' τ.1) → stratum i σ = stratum j τ
  /-- Cones that are not moved to each other by `Γ` have disjoint strata. -/
  disjoint_stratum : ∀ i j (σ : (Sig.decomp i).cones) (τ : (Sig.decomp j).cones),
    (¬ ∃ γ ∈ Γ, γ '' (e i '' σ.1) = e j '' τ.1) → Disjoint (stratum i σ) (stratum j τ)
  stratum_subset_closure_iff : ∀ i j (σ : (Sig.decomp i).cones) (τ : (Sig.decomp j).cones),
    stratum i σ ⊆ closure (stratum j τ) ↔ ∃ γ ∈ Γ, γ '' (e j '' τ.1) ⊆ e i '' σ.1
  image_stratum : ∀ i (σ : (Sig.decomp i).cones), ∀ S ∈ strata i, (σ.1 : Set (V i)) ⊆ S →
    (∀ S' ∈ strata i, (σ.1 : Set (V i)) ⊆ S' → S ⊆ S') → toBB '' stratum i σ = bbStratum i S
  localToricChart : ∀ i (σ : (Sig.decomp i).cones), ∀ x ∈ stratum i σ,
    ∃ (m : ℕ) (W : Type) (_ : TopologicalSpace W)
      (φ : W → TorusChart (Λ i) σ.1 × (Fin m → ℂ)), IsOpenEmbedding φ ∧
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : MulAction G W),
      (∀ g : G, Continuous fun w : W ↦ g • w) ∧
    ∃ p : W → carrier, Continuous p ∧ IsOpenMap p ∧ x ∈ Set.range p ∧
      (∀ w w', p w = p w' ↔ ∃ g : G, g • w = w') ∧
      ∀ w, p w ∈ stratum i σ ↔ (φ w).1 ∈ TorusChart.closedOrbit (Λ i) σ.1

attribute [instance] ToroidalCompactification.topologicalSpace
  ToroidalCompactification.compactSpace ToroidalCompactification.t2Space
