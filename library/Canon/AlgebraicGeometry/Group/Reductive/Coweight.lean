import Canon.NumberTheory.Automorphic.LGroup.Dual
import Canon.NumberTheory.Automorphic.ArithmeticSubgroup
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Matrix

open TensorProduct

noncomputable section

namespace LinearMap.GeneralLinearGroup

/-- An automorphism `α` of a finite-dimensional `k`-vector space `V`, `k ⊆ ℂ`, is neat: the
eigenvalues of `α` in `ℂ` (the complex roots of its characteristic polynomial) generate a
torsion-free subgroup of `ℂˣ`.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 288,
unnumbered.
See more: Milne, *Introduction to Shimura varieties*, p. 34, prose (neat automorphism).
See more: Milne, *Introduction to Shimura varieties*, p. 34, prose (neat element and subgroup).
Catalogue: nt-def-neat-element-neat-subgroup-of-an-algebraic-group. -/
def IsNeat {k V : Type*} [Field k] [Algebra k ℂ] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (α : GeneralLinearGroup k V) : Prop :=
  ∀ z ∈ Subgroup.closure {u : ℂˣ | Polynomial.aeval (u : ℂ) (α : V →ₗ[k] V).charpoly = 0},
    IsOfFinOrder z → z = 1

namespace AlgebraicSubgroup

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- An algebraic group `G ⊆ GL(V)` over `ℝ` is compact: `G(ℝ)` is compact, as a set of matrices
(its matrix entries in the chosen basis, with the real topology).
See more: Milne, *Introduction to Shimura varieties*, p. 15, prose (before Example 1.17).
Catalogue: nt-def-compact-algebraic-group-over-r. -/
def IsRealCompact (G : AlgebraicSubgroup ℝ V) : Prop :=
  IsCompact (Set.range fun g : G.points ℝ => coord ℝ (g : GeneralLinearGroup ℝ (ℝ ⊗[ℝ] V)))

end AlgebraicSubgroup

end LinearMap.GeneralLinearGroup

namespace Matrix.GeneralLinearGroup.AlgebraicSubgroup

variable {n : ℕ} (G : AlgebraicSubgroup n)

/-- `G(ℝ)⁺ ⊆ GL_n(ℝ)`: the elements of `G(ℝ)` whose image in `G^ad(ℝ)` lies in `G^ad(ℝ)⁺`. It is
`G(ℝ)° · Z(ℝ)`: the identity component of `G(ℝ)`, together with the points `z ∈ G(ℝ)` of the centre
(`z` commutes with all of `G(ℂ)`).
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 303,
prose (Notations for reductive groups).
See more: Milne, *Introduction to Shimura varieties*, p. 52, prose (Notation for reductive groups).
Catalogue: nt-not-g-r-and-g-q-for-a-reductive-group-over-q. -/
def realPointsPlus : Subgroup (GL (Fin n) ℝ) :=
  (Subgroup.connectedComponentOfOne (G.points ℝ)).map (G.points ℝ).subtype ⊔
    (G.points ℝ ⊓ (Subgroup.centralizer (G.points ℂ : Set (GL (Fin n) ℂ))).comap
      (Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ)))

/-- `G(ℚ)⁺ = G(ℚ) ∩ G(ℝ)⁺`. For `G = GL₂` it is the group of rational matrices of positive
determinant.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 303,
prose (Notations for reductive groups).
See more: Milne, *Introduction to Shimura varieties*, p. 52, prose (Notation for reductive groups).
Catalogue: nt-not-g-r-and-g-q-for-a-reductive-group-over-q. -/
def rationalPointsPlus : Subgroup (GL (Fin n) ℚ) :=
  G.points ℚ ⊓ G.realPointsPlus.comap (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ))

/-- `Γ ⊆ G(ℚ)` is a neat subgroup: every `g ∈ Γ` is neat, i.e. `g` is neat as an automorphism of
`ℚⁿ` through the faithful representation `G ↪ GL_n`.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), p. 288,
unnumbered.
See more: Milne, *Introduction to Shimura varieties*, p. 34, prose (neat automorphism).
See more: Milne, *Introduction to Shimura varieties*, p. 34, prose (neat element and subgroup).
Catalogue: nt-def-neat-element-neat-subgroup-of-an-algebraic-group. -/
def IsNeatSubgroup (Γ : Subgroup (GL (Fin n) ℚ)) : Prop :=
  Γ ≤ G.points ℚ ∧ ∀ g ∈ Γ, (Matrix.GeneralLinearGroup.toLin g).IsNeat

end Matrix.GeneralLinearGroup.AlgebraicSubgroup

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- Borovoi's fundamental group `π₁(G) = X_*(T)/(coroot lattice)` of the root datum `P` of `G`:
the cocharacters modulo the `ℤ`-span of the coroots.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 90, prose.
Catalogue: nt-def-borovoi-fundamental-group. -/
abbrev FundamentalGroup (P : RootPairing ι ℤ M N) : Type _ :=
  N ⧸ Submodule.span ℤ (Set.range P.coroot)

/-- The action of `Γ = Gal(Ē/E)` on `π₁(G) = P.FundamentalGroup` induced by an action `ρ` of `Γ`
on `X_*(T)` that permutes the coroots.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, p. 90, prose.
Catalogue: nt-def-borovoi-fundamental-group. -/
def fundamentalGroupRep {Γ : Type*} [Monoid Γ] (P : RootPairing ι ℤ M N)
    (ρ : Representation ℤ Γ N) (hρ : ∀ σ i, ∃ j, ρ σ (P.coroot i) = P.coroot j) :
    Representation ℤ Γ (N ⧸ Submodule.span ℤ (Set.range P.coroot)) :=
  Representation.quotient ρ _ fun σ => Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun i => by
    obtain ⟨j, hj⟩ := hρ σ i
    exact Submodule.mem_comap.mpr (hj ▸ Submodule.subset_span ⟨j, rfl⟩)

end RootPairing

namespace HopfAlgebra.SplitReductiveGroup

universe u

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] {G : SplitReductiveGroup k H ι X Y}

/-- The (pinned) Chevalley involution of the pinned split reductive group `(G, T, B, {u_α})`: the
pinned automorphism `a` acting on `X^*(T)` (and so on `X_*(T)`) by `-w₀`, `w₀` the longest
element of the Weyl group. It is written as `φ = -w` for some `w ∈ W`, since `-w₀` is the only
element of `-W` preserving the simple roots.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §VI.12,
unnumbered, p. 239.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §2.3.2, unnumbered.
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture III*, §0.1.1, p. 5.
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture II*, §1.4.10.
Catalogue: nt-def-chevalley-involution. -/
def Pinning.IsPinnedChevalleyInvolution (p : G.Pinning)
    (a : CategoryTheory.Aut (convPointsFunctor k H)) : Prop :=
  ∃ φ : X ≃+ X, p.IsPinnedAut a φ ∧
    ∃ w ∈ G.rootDatum.weylGroup, ∀ x, φ x = -((w : G.rootDatum.Aut).toHom.weightMap x)

end HopfAlgebra.SplitReductiveGroup
