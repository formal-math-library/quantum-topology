import Canon.AlgebraicTopology.HQFT.PiSystem
import Canon.AlgebraicTopology.HQFT.Lattice
import Canon.AlgebraicTopology.HQFT.LatticeState

open Set Topology Topology.CWComplex

universe u v

noncomputable section

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}
  [DecidableEq π]

/-- The state sum `⟨g⟩ = D_g (B_g) ∈ K` of closed flag data labelled by `g_e ∈ π`, for a
non-degenerate π-algebra: the §9 amplitude (face forms `(a₁, …, aₙ) ↦ η (a₁ ⋯ aₙ, 1_L)` with
the §9.1 inner product `η (a, b) = Tr (μ_{ab} | L)`, copairings dual to it) on the unit of
`⨂⁰ L = K`. Turaev's §9.1 form is `|π|` times the §7.1 form `Tr (μ_{ab} | L₁)` of the biangular
state sum, so the two state sums differ (by `|π|` to the number of faces minus that of edges).
See more: Turaev, HQFTs in dimension 2 and group algebras, §9.1, unnumbered (pdf p. 55).
See more: Turaev, HQFTs in dimension 2 and group algebras, §9.3, equation (9.3.a).
Catalogue: qt-con-renormalized-lattice-state-sum-w-of-a-closed-x-surface. -/
def IsNonDegenerateAlgebra.stateSum [Finite π] (h : IsNonDegenerateAlgebra 𝒜) {m : ℕ}
    (d : HQFT.FlagData 0 m 0) (g : Fin m → π) : K :=
  (TensorPower.algebraMap₀ (R := K) (M := L)).symm
    (h.amplitude d g finZeroElim (TensorPower.algebraMap₀ 1))

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- The state sum `⟨g⟩ ∈ K` of §9.3 of a closed X-surface: the state sum of the flag
presentation `P` of a CW-decomposition of `W` and a π-system `g` (through
`φ : π₁(X, x)ᵐᵒᵖ → π`), for a non-degenerate π-algebra, with the §9.1 inner product
`Tr (μ_{ab} | L)` (`IsNonDegenerateAlgebra.stateSum`), not the §7.1 one of
`XSurface.latticeStateSum`.
See more: Turaev, HQFTs in dimension 2 and group algebras, §9.3, equation (9.3.a).
Catalogue: qt-con-renormalized-lattice-state-sum-w-of-a-closed-x-surface. -/
def XSurface.latticeStateSum9 [Finite π] (h : IsNonDegenerateAlgebra 𝒜) {W : XSurface.{u} X x}
    [CWComplex (univ : Set W.W)] {m : ℕ} (P : W.FlagPresentation 0 m 0)
    (φ : (FundamentalGroup X x)ᵐᵒᵖ →* π)
    (g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ) : K :=
  h.stateSum P.toFlagData fun e => φ (g (P.edge (.inr (.inl (e, 0)))))

/-- The unrenormalized lattice state sum `⟨W⟩_L = Σ_{g ∈ G} ⟨g⟩ ∈ K` of a closed X-surface `W`:
the sum of the state sums `⟨g⟩` (§7.3 with the §9.1 form `Tr (μ_{ab} | L)`) of the flag
presentation `P` of a CW-decomposition `T` of `W`, over the set `G` of characteristic π-systems
on `T` (those with an associated map `g̃` homotopic rel base points to the characteristic map of
`W`), for a non-degenerate π-algebra over a finite `π`. It is `0` when `G` is empty, and `0`
when infinitely many `⟨g⟩` are nonzero (the `finsum` convention).
See more: Turaev, HQFTs in dimension 2 and group algebras, §9.3, equation (9.3.a).
Catalogue: qt-con-renormalized-lattice-state-sum-w-of-a-closed-x-surface. -/
def XSurface.totalLatticeStateSum [Finite π] (h : IsNonDegenerateAlgebra 𝒜)
    {W : XSurface.{u} X x} [CWComplex (univ : Set W.W)] [IsEmpty W.base₀.M] [IsEmpty W.base₁.M]
    {m : ℕ} (P : W.FlagPresentation 0 m 0) (φ : (FundamentalGroup X x)ᵐᵒᵖ ≃* π) : K :=
  ∑ᶠ (g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ)
    (_ : ∃ f : C(W.W, X), g.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints),
    XSurface.latticeStateSum9 h P φ.toMonoidHom g

/-- The renormalized lattice state sum `τ(W) = (|π|^{n_T} / card G) ⟨W⟩_L ∈ K` (9.3.a) of a
closed X-surface `W`: `|π|^{n_T}` is the order of the gauge group `F_T` of maps `Vert(T) → π`
trivial at the base vertices (the vertices that are base points of `W`), `G` is the set of
characteristic π-systems on `T`, and `⟨W⟩_L = Σ_{g ∈ G} ⟨g⟩`. The quotient is taken in `ℕ`; it is
exact because `G` is an `F_T`-orbit (§9.2). A closed X-surface has no base points, so here
`|F_T| = |π|^{|Vert(T)|}`; the base vertices are nevertheless taken from `W`, not set to `∅`.
`L` is a non-degenerate π-algebra and `⟨g⟩` is taken with Turaev's §9.1 inner product
`η (a, b) = Tr (μ_{ab} | L)`, `|π|` times the §7.1 one `Tr (μ_{ab} | L₁)`; with the latter the
value would be `|π|^{n_T} τ₁(W)`, which depends on the number of vertices of `T`, while with the
former it is `|π|^{χ(W)} τ₁(W)` (Remark 9.7.1). For a biangular `L`, `τ` is defined through its
non-degenerate structure only when `|π|` is a unit in `K`; otherwise only `τ₁` exists.
See more: Turaev, HQFTs in dimension 2 and group algebras, §9.3, equation (9.3.a).
See more: Turaev, HQFTs in dimension 2 and group algebras, §9.1, unnumbered (pdf p. 55).
Catalogue: qt-con-renormalized-lattice-state-sum-w-of-a-closed-x-surface. -/
def XSurface.renormalizedLatticeStateSum [Finite π] (h : IsNonDegenerateAlgebra 𝒜)
    {W : XSurface.{u} X x} [CWComplex (univ : Set W.W)] [IsEmpty W.base₀.M] [IsEmpty W.base₁.M]
    {m : ℕ} (P : W.FlagPresentation 0 m 0) (φ : (FundamentalGroup X x)ᵐᵒᵖ ≃* π) : K :=
  (Nat.card (gaugeGroup (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ
      (Subtype.val ⁻¹' W.basepoints)) /
    Nat.card {g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ //
      ∃ f : C(W.W, X), g.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints}) •
    XSurface.totalLatticeStateSum h P φ

end HQFT
