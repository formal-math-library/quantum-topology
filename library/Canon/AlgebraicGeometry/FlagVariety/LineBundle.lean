import Canon.AlgebraicGeometry.FlagVariety.Bruhat
import Canon.AlgebraicGeometry.Group.Reductive.Representation

universe u

open CategoryTheory

noncomputable section

namespace HopfAlgebra

/-- The Lie algebra `𝔱 = Lie(T)` of the split torus `T = Spec k[X]` with character group `X`:
`Hom_ℤ(X, k)` (the `ε`-derivations `k[X] → k`, `e^χ ↦ d(χ)`); so `X` is the group of weights and
`T ↦ 𝔱` is the notation `X, T_k, 𝔱_k`. For a split reductive `G` it maps into `Lie(G)` by
`HopfAlgebra.SplitReductiveGroup.torusLiePoint`.
See more: andersen-jantzen-soergel, Introduction, unnumbered (p. 4).
Catalogue: rt-not-weight-lattice-maximal-torus-reductive-group. -/
abbrev SplitTorusLie (k X : Type*) [CommRing k] [AddCommGroup X] : Type _ := X →+ k

end HopfAlgebra

namespace FlagVariety

variable {G : Type*} [Group G] {B : Subgroup G} {k : Type*} [CommRing k]

/-- The line bundle `L_λ = P ×^B k_λ̄` on `P ×^G (G/B) = P/B`, for a right `G`-set `P` (a principal
`G`-bundle), `T = B/U` and `λ : T → kˣ` with pullback `λ̄ : B → kˣ`, given by its fibres: over
`x ∈ P/B` the `f : P → k` that vanish off `x` and satisfy `f(p·b) = λ̄(b)⁻¹ f(p)`. For `P = G` it
is `O(λ)`; on each fibre `gB ≅ G/B` of `P ×^G (G/B)` it restricts to `O(λ)`. Any `λ` is allowed.
See more: ginzburg-perverse-loop-group, proof of Theorem 6.3.1, pp. 68-69, unnumbered.
Catalogue: rt-con-line-bundle-l-p-g-b-associated-dominant-weight. -/
def associatedLineBundle (U : Subgroup B) [U.Normal] (l : B ⧸ U →* kˣ) (P : Type*)
    [MulAction Gᵐᵒᵖ P] (x : MulAction.orbitRel.Quotient B.op P) : Submodule k (P → k) :=
  (⨅ (p : P) (_ : (Quotient.mk (MulAction.orbitRel B.op P) p) ≠ x),
      LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ : P => k) p)) ⊓
    ⨅ (p : P) (b : B), LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ : P => k)
      (MulOpposite.op (b : G) • p) - (((l b)⁻¹ : kˣ) : k) • LinearMap.proj p)

/-- The points-level fibre family of `G ×^B k_λ̄ → G/B`, for an abstract character
`λ : B/U →* kˣ` with pullback `λ̄ : B → kˣ`: over `gB` the `f : G → k` supported on `gB` with
`f(hb) = λ̄(b)⁻¹ f(h)`. It is the case `P = G` of `FlagVariety.associatedLineBundle`. `L(−2ρ^∨) = T` and `B⁻(k) ⧸ U⁻(k) → T(k)`).
See more: bezrukavnikov-two-realizations-affine-hecke, §2.1, unnumbered (p. 8).
See more: bezrukavnikov-mirkovic-rumynin-localization, §3.1.1, unnumbered (p. 12).
Catalogue: rt-def-equivariant-line-bundles-o-b-dual-flag-variety. -/
def lineBundle (U : Subgroup B) [U.Normal] (l : B ⧸ U →* kˣ) (x : FlagVariety B) :
    Submodule k (G → k) :=
  associatedLineBundle U l G x

end FlagVariety

namespace HopfAlgebra.SplitReductiveGroup

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type u} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y)

/-- The map `𝔱_k = Hom(X, k) → Lie(G) ⊆ G(k[ε])`, `d ↦ t_d`, with `t_d(χ) = 1 + d(χ)ε` the point
of `T(k[ε]) = Hom(X, k[ε]ˣ)` pushed into `G`: it lands in `Lie(G) = ker(G(k[ε]) → G(k))`
(`AlgebraicGeometry.AffineGroupScheme.lieAlgebra (HopfAlgebra.convPointsFunctor k H)`) and in
`B(k[ε])` for every base `b`, so `t_k = Lie(T_k) ⊆ b_k`.
See more: andersen-jantzen-soergel, Introduction, unnumbered (p. 4).
Catalogue: rt-not-weight-lattice-maximal-torus-reductive-group. -/
def torusLiePoint (d : X →+ k) : Points k H (DualNumber k) :=
  torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k X)
    { toFun := fun χ => 1 + TrivSqZeroExt.inr (d (Multiplicative.toAdd χ))
      map_one' := by
        simp only [toAdd_one, map_zero, TrivSqZeroExt.inr_zero, add_zero]
      map_mul' := fun χ ψ => by
        ext <;> simp only [toAdd_mul, map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one,
          TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_mul, mul_one, TrivSqZeroExt.snd_add,
          TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_mul,
          smul_eq_mul, one_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, add_comm] }

/-- The global sections `H⁰(λ) = H⁰(G/B⁻, O(λ)) = ind_{B⁻}^G λ ⊆ k[G]`: the `f ∈ H` with
`f(gu) = f(g)` for `u ∈ U⁻(R)` (`t^{-2ρ^∨} u t^{2ρ^∨}` extends over `t = 0` with value `1`) and
`f(gt) = λ(t)⁻¹ f(g)` for `t ∈ T(R) = Hom(X, R)`, all `g ∈ G(R)`, all `k`-algebras `R`. It is a
`G`-module under left translation, nonzero iff `λ` is dominant, of highest weight `λ`.
See more: bezrukavnikov-mirkovic-rumynin-localization, §3.1.1, unnumbered (p. 12).
Catalogue: rt-def-line-bundle-o-flag-variety-standard-module-v. -/
def inducedModule (b : G.rootDatum.Base) (l : X) : Submodule k H :=
  (⨅ (R : CommAlgCat.{u} k) (g : Points k H R) (v : Points k H R)
      (_ : conjByCocharacter ((G.cocharacter (-(∑ᶠ (i) (_ : b.IsPos i),
          G.rootDatum.coroot i))).comp G.torus) R v ∈
        (pointsMap k H ((Polynomial.aeval (0 : R)).restrictScalars k)).ker.map
          (pointsMap k H ((Polynomial.toLaurentAlg (R := R)).restrictScalars k))),
      LinearMap.ker ((g * v).val.ofConv.toLinearMap - g.val.ofConv.toLinearMap)) ⊓
    ⨅ (R : CommAlgCat.{u} k) (g : Points k H R) (t : Multiplicative X →* R),
      LinearMap.ker (AlgHom.toLinearMap
          (g * torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k X) t).val.ofConv -
        t (Multiplicative.ofAdd (-l)) • g.val.ofConv.toLinearMap)

/-- The standard module `V_ν = H⁰(G/B, O(ν₊))` of extremal weight `ν ∈ X`, `ν₊` the dominant
`W`-conjugate of `ν`: the sum of `H⁰(μ)` over the dominant `μ ∈ W·ν` (exactly one).
See more: bezrukavnikov-mirkovic-rumynin-localization, §3.1.1, unnumbered (p. 12).
Catalogue: rt-def-line-bundle-o-flag-variety-standard-module-v. -/
def standardModule (b : G.rootDatum.Base) (ν : X) : Submodule k H :=
  ⨆ (μ : X) (_ : b.IsDominant μ ∧ ∃ w : G.rootDatum.weylGroup, w • ν = μ), G.inducedModule b μ

end HopfAlgebra.SplitReductiveGroup
