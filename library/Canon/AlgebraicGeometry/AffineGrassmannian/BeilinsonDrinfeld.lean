import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.AlgebraicGeometry.Group.Reductive.Pinning
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section

open scoped TensorProduct
open HopfAlgebra

namespace AlgebraicGeometry

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

section Neighbourhood

variable {k} {A R : Type*} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]
  {I : Type*} [Fintype I]

/-- The ideal `J_x ⊆ A ⊗_k R` of the graph `Γ_x ⊂ X × Spec R` of `x ∈ X(R)`, `X = Spec A`: the
kernel of `a ⊗ r ↦ x(a) r`.
See more: lafforgue-v-chtoucas, p. 45, unnumbered.
Catalogue: nt-con-finite-order-neighborhoods-p-nixi-and-group-schemes-gp-nixi. -/
def pointGraphIdeal (x : A →ₐ[k] R) : Ideal (A ⊗[k] R) :=
  RingHom.ker (Algebra.TensorProduct.productMap x (AlgHom.id k R))

/-- The ideal `∏ᵢ J_{xᵢ}^{nᵢ}` of `Γ_{Σ nᵢxᵢ} ⊂ X × Spec R`, for `x ∈ X^I(R)` and `n ∈ ℕ^I`.
See more: lafforgue-v-chtoucas, p. 45, unnumbered.
Catalogue: nt-con-finite-order-neighborhoods-p-nixi-and-group-schemes-gp-nixi. -/
def neighbourhoodIdeal (x : I → (A →ₐ[k] R)) (n : I → ℕ) : Ideal (A ⊗[k] R) :=
  ∏ i, pointGraphIdeal (x i) ^ n i

variable (k) in
/-- The fibre `G_{Σ nᵢxᵢ}(R) = G(𝒪(Γ_{Σ nᵢxᵢ}))` over `x ∈ X^I(R)` of the Weil restriction of `G`
along `Γ_{Σ nᵢxᵢ} ⊂ X × X^I`.
See more: lafforgue-v-chtoucas, p. 45, unnumbered.
Catalogue: nt-con-finite-order-neighborhoods-p-nixi-and-group-schemes-gp-nixi. -/
abbrev GraphJetGroup (x : I → (A →ₐ[k] R)) (n : I → ℕ) :=
  Points k H (A ⊗[k] R ⧸ neighbourhoodIdeal x n)

end Neighbourhood

variable {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y) (b : G.rootDatum.Base)

namespace AffineGrassmannian

/-- The dominant coweights `μ` with `ω - μ ∈ ℕΦ^∨_+`: the dominant weights of `V_ω`.
See more: lafforgue-v-chtoucas, p. 45–46, prose before Définition 1.12.
Catalogue: nt-def-schubert-variety-in-the-affine-grassmannian. -/
def dominantBelow (ω : Y) : Set Y :=
  {μ | (∀ i, b.IsPos i → 0 ≤ G.rootDatum.toLinearMap (G.rootDatum.root i) μ) ∧
    ω - μ ∈ AddSubmonoid.closure (G.positiveCoroots b)}

/-- The Schubert variety `Gr_ω ⊆ Gr_G(k)`: the union of the `G(O)`-orbits `Gr⁰_μ` of `t^μ`, `μ`
dominant with `ω - μ ∈ ℕΦ^∨_+`.
See more: lafforgue-v-chtoucas, p. 45–46, prose before Définition 1.12.
Catalogue: nt-def-schubert-variety-in-the-affine-grassmannian. -/
def schubertOfCoweight (ω : Y) : Set (AffineGrassmannian k H k) :=
  ⋃ μ ∈ dominantBelow k H G b ω, cartanOrbit k H ((G.cocharacter μ).comp G.torus)

end AffineGrassmannian

namespace BeilinsonDrinfeld

/-- `G(O) ⊆ G(K)` acts on `Gr_G(k)` by left multiplication. Scoped to `BeilinsonDrinfeld`.
See more: lafforgue-v-chtoucas, Remarque 1.11.
Catalogue: nt-con-s-points-of-gr-i-gp-nixi-from-bounded-chains-with-finite-lev. -/
scoped instance _root_.AlgebraicGeometry.AffineGrassmannian.arcGroupAction :
    MulAction (ArcGroup k H k) (AffineGrassmannian k H k) :=
  MulAction.compHom _ (ArcGroup.toLoopGroup k H k)

variable {C I : Type*} [Fintype I] (x : I → C) {n : ℕ} (p : I → Fin n)

/-- Chains `(y₀, …, y_n)` in `Gr_G(k)` at each point `y ∈ x(I)` of the curve.
See more: lafforgue-v-chtoucas, Définition 1.12.
Catalogue: nt-def-beilinson-drinfeld-schubert-variety-gr-i. -/
abbrev Chains (n : ℕ) := Set.range x → Fin (n + 1) → AffineGrassmannian k H k

/-- The fibre `Gr_I^{(I₁,…,I_n)}(k)` at `x`, `I_j = p⁻¹ j`: chains ending at the base point whose
step `j` is trivial at `y` unless some `i ∈ I_j` has `xᵢ = y`.
See more: lafforgue-v-chtoucas, Définition 1.12.
Catalogue: nt-def-beilinson-drinfeld-schubert-variety-gr-i. -/
def fibre : Set (Chains k H x n) :=
  {c | ∀ y, c y (Fin.last n) = QuotientGroup.mk 1 ∧
    ∀ j : Fin n, (∀ i, p i = j → x i ≠ y) → c y j.castSucc = c y j.succ}

/-- The group `∏_y G(k[[t]])`, `y ∈ x(I)`, acts on the fibre of `Gr_I^{(I₁,…,I_n)}` at `x`: an arc
at `y` changes the trivialisation of `G_n` near `y`, so it multiplies every term of the chain at `y`
on the left. The base point is fixed by arcs, and a step that is trivial at `y` stays trivial.
See more: lafforgue-v-chtoucas, Remarque 1.11. -/
def _root_.ComplementaryLemmas.BeilinsonDrinfeld.fibreAction :
    SubMulAction (Set.range x → ArcGroup k H k) (Chains k H x n) where
  carrier := fibre k H x p
  smul_mem' a c hc y := by
    refine ⟨?_, fun j hj => congrArg (a y • ·) ((hc y).2 j hj)⟩
    change a y • c y (Fin.last n) = _
    rw [(hc y).1]
    exact QuotientGroup.eq.2 ⟨(a y)⁻¹, by simp⟩

variable [DecidableEq C]

/-- The fibre of `Gr_{I,ω}^{(I₁,…,I_n)}` at `x`: step `j` at `y` has relative position
`Inv(φ_j) = [g_{j+1}⁻¹ g_j]` in `Gr_μ`, `μ = ∑_{i ∈ I_j, xᵢ = y} ωᵢ`.
See more: lafforgue-v-chtoucas, Définition 1.12.
Catalogue: nt-def-beilinson-drinfeld-schubert-variety-gr-i. -/
def schubertFibre (ω : I → Y) : Set (Chains k H x n) :=
  {c ∈ fibre k H x p | ∀ (y : Set.range x) (j : Fin n), ∃ a g : LoopGroup k H k,
    QuotientGroup.mk a = c y j.succ ∧ QuotientGroup.mk g = c y j.castSucc ∧
    (QuotientGroup.mk (a⁻¹ * g) : AffineGrassmannian k H k) ∈ AffineGrassmannian.schubertOfCoweight
      k H G b (∑ i ∈ Finset.univ.filter (fun i => p i = j ∧ x i = y), ω i)}

/-- The `k`-points of `Gr_I^{(I₁,…,I_n)}/G_{Σ nᵢxᵢ}` at `x`, up to isomorphism, whose `G_n` is
trivial near `x(I)` (all of them for `k` algebraically closed): the orbits of `∏_y G(k[[t]])` on the
fibre of `Gr_I^{(I₁,…,I_n)}`. The jet group `G_{Σ nᵢxᵢ}` itself acts only on bounded chains, with
`nᵢ` large for the bound; there the orbits are the same.
See more: lafforgue-v-chtoucas, Remarque 1.11.
Catalogue: nt-con-s-points-of-gr-i-gp-nixi-from-bounded-chains-with-finite-lev. -/
abbrev ChainsModJets :=
  MulAction.orbitRel.Quotient (Set.range x → ArcGroup k H k)
    (ComplementaryLemmas.BeilinsonDrinfeld.fibreAction k H x p)

/-- The point `(G₀ → ⋯ → G_n) ∈ Gr_{I,ω}/G_{Σ nᵢxᵢ}` of a bounded chain.
See more: lafforgue-v-chtoucas, Remarque 1.11.
Catalogue: nt-con-s-points-of-gr-i-gp-nixi-from-bounded-chains-with-finite-lev. -/
def chainClass (ω : I → Y) (c : schubertFibre k H G b x p ω) : ChainsModJets k H x p :=
  Quotient.mk _ ⟨c.1, c.2.1⟩

/-- `κ_{I,(ωᵢ)}`: step `j` of a chain, as a point of `Gr_{I_j}^{(I_j)}/G_{(i∈I_j) nᵢxᵢ}` at each
`y ∈ x(I_j)`, i.e. the relative position `G(O) g_{j+1}⁻¹ g_j G(O)` of `G_j → G_{j+1}`.
See more: lafforgue-v-chtoucas, eq. (1.12)–(1.13), p. 47.
Catalogue: nt-con-factorization-morphism-of-the-affine-grassmannian. -/
def factorization (c : Chains k H x n) (j : Fin n)
    (y : Set.range fun i : {i // p i = j} => x i) :
    DoubleCoset.Quotient ((ArcGroup.toLoopGroup k H k).range : Set (LoopGroup k H k))
      (ArcGroup.toLoopGroup k H k).range :=
  let y' : Set.range x := ⟨y.1, y.2.elim fun i hi => ⟨i.1, hi⟩⟩
  DoubleCoset.mk _ _ ((c y' j.succ).out⁻¹ * (c y' j.castSucc).out)

/-- `Gr_{I,W}` at `x`, for `W = ⊕_ω (⊗ᵢ V_{ωᵢ}) ⊗ W_ω` given by `m ω = dim W_ω`: the union of the
`Gr_{I,ω}` with `W_ω ≠ 0`.
See more: lafforgue-v-chtoucas, eq. (1.14), p. 48.
Catalogue: nt-def-closed-subscheme-gr-i-w-attached-to-a-representation-w. -/
def schubertFibreOfRep (m : (I → Y) →₀ ℕ) : Set (Chains k H x n) :=
  ⋃ ω ∈ m.support, schubertFibre k H G b x p ω

end BeilinsonDrinfeld

end AlgebraicGeometry
