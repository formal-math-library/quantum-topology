import Canon.Cluster.Scattering.ClassicalConsistent

/-!
# The cluster scattering diagram of fixed data with multipliers

Gross, Hacking, Keel and Kontsevich attach to fixed data and a seed a consistent scattering
diagram, unique up to equivalence, which contains the initial walls and whose other walls are
outgoing.  The coordinates are those of `Cluster.Wall` and the multipliers those of
`Cluster.ScatteringDiagram.IsConsistent`.

## Main definitions

* `Cluster.ScatteringDiagram.IsEquivalent`: two diagrams have the same path-ordered products.
* `Cluster.ScatteringDiagram.IsClusterDiagram`: the diagram is the cluster scattering diagram of
  the seed, up to equivalence.
* `Cluster.dualBasisPoint`: a point of `M°` from its coordinates in the basis dual to that of `N°`.
-/

namespace Cluster

variable {ι : Type*} [Fintype ι]

/-- The point of `M°` with the coordinates `g` in the basis `f i` dual to the basis `d i • e i`
of `N°`, written in the coordinates of `Cluster.Wall` for `D = multiplierLcm d`: its coordinate
at `i` is `D * ⟨e i, ∑ j, g j • f j⟩ = (D / d i) * g i`.

See more: ghkk-canonical-bases-cluster p.111; ghkk-canonical-bases-cluster p.17
Convention: the coordinates of `Cluster.Wall`, in which `M°` consists of the `m` with `D ∣ d i * m i`. -/
def dualBasisPoint (d : ι → ℕ+) (g : ι → ℤ) : ι → ℤ :=
  fun i => ((multiplierLcm d / d i : ℕ) : ℤ) * g i

variable [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

namespace ScatteringDiagram

/-- Two scattering diagrams for fixed data with multipliers `d` are *equivalent* when they have
the same path-ordered product along every path along which both products are defined.

See more: ghkk-canonical-bases-cluster p.21
Convention: paths are the smooth immersions of `Cluster.ScatteringDiagram.IsConsistent`; the products are compared degree by degree on the monomials `z ^ m`, `m ∈ M°`. -/
def IsEquivalent (d : ι → ℕ+) (𝔇 𝔇' : ScatteringDiagram B k) : Prop :=
  ∀ γ : ℝ → ι → ℝ, 𝔇.IsAdmissiblePath γ → 𝔇'.IsAdmissiblePath γ →
    ∀ (ν : ex →₀ ℕ) (l l' : List (ℝ × Wall B k)),
      𝔇.IsCrossingList γ ν.degree l → 𝔇'.IsCrossingList γ ν.degree l' →
        ∀ m : ι → ℤ, IsMultiplierExponent d m →
          MvPowerSeries.coeff ν (classicalPathOrderedProduct d γ l m) =
            MvPowerSeries.coeff ν (classicalPathOrderedProduct d γ l' m)

/-- The scattering diagram is a *cluster scattering diagram* of the seed with the matrix `B` and
the multipliers `d`: `B` is the form of fixed data with these multipliers, the diagram is
consistent, it contains for every exchangeable index `j` the wall `e j ^⊥` with the function
`1 + z ^ p*(e j)`, and each of its other walls is outgoing.  Such a diagram exists and is unique
up to equivalence by a theorem of Gross, Hacking, Keel and Kontsevich.

See more: ghkk-canonical-bases-cluster p.21
See more: ghkk-canonical-bases-cluster p.22
Convention: coordinates and consistency as in `Cluster.ScatteringDiagram.IsConsistent`; no existence or uniqueness is part of the definition. -/
def IsClusterDiagram (𝔇 : ScatteringDiagram B k) (d : ι → ℕ+) : Prop :=
  HasMultipliers B d ∧ 𝔇.IsConsistent d ∧ (∀ j : ex, ∃ W ∈ 𝔇.walls, W.IsInitial j) ∧
    ∀ W ∈ 𝔇.walls, (∀ j : ex, ¬ W.IsInitial j) → ¬ W.IsIncoming

end ScatteringDiagram

end Cluster
