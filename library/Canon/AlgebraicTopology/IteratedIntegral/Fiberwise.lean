import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval

open CategoryTheory

local notation "I" => unitInterval

universe u

namespace IteratedIntegral

variable {B C : Type u} [TopologicalSpace B] [TopologicalSpace C]

/-- `PB`: the space of paths `γ : I → B` with `γ 0 = b₀`, in the compact-open topology.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.8, unnumbered, p. 27.
Catalogue: ht-def-chen-s-iterated-integral. -/
def PathsFrom (b₀ : B) : Set C(I, B) := {γ | γ 0 = b₀}

/-- `P'B`: the space of paths `γ : I → B` with `γ 1 = c`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.10, p. 28–29.
Catalogue: ht-def-p-b-the-space-of-paths-ending-at-c-and-the-reversal-map-iota. -/
def PathsTo (c : B) : Set C(I, B) := {γ | γ 1 = c}

/-- The reversal `ι : PB → P'B`, `ι γ = (t ↦ γ (1 - t))`; `σ' = ι ∘ σ` is `(reversal c).comp σ`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.10, p. 28–29.
Catalogue: ht-def-p-b-the-space-of-paths-ending-at-c-and-the-reversal-map-iota. -/
def reversal (c : B) : C(PathsFrom c, PathsTo c) where
  toFun γ := ⟨γ.1.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
    (congrArg γ.1 unitInterval.symm_one).trans γ.2⟩
  continuous_toFun :=
    ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val).subtype_mk _

/-- `Δ^{k-1} = {0 ≤ s₁ ≤ ⋯ ≤ s_{k-1} ≤ 1}`, as monotone `t : Fin k → I` with last time `t_k = 1`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.8, unnumbered, p. 27.
Catalogue: ht-def-chen-s-iterated-integral. -/
def simplex (k : ℕ) : Set (Fin k → I) := {t | Monotone t ∧ ∀ i : Fin k, (i : ℕ) + 1 = k → t i = 1}

/-- `σ̂ : C × Δ^{k-1} → Bᵏ`, `(x, s) ↦ (σ x (s₁), …, σ x (s_{k-1}), σ x (1))`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.8, unnumbered, p. 27.
Catalogue: ht-def-chen-s-iterated-integral. -/
def chenEval (σ : C(C, C(I, B))) (k : ℕ) : C(C × simplex k, Fin k → B) where
  toFun x i := σ x.1 (x.2.1 i)
  continuous_toFun := continuous_pi fun i => (σ.continuous.comp continuous_fst).eval
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

/-- The pullback `σ̂^* Y ⊆ (C × Δ^{k-1}) × Y` of a space `ψ : Y → Bᵏ` over `Bᵏ` along `σ̂`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.8, unnumbered, p. 27.
Catalogue: ht-def-chen-s-iterated-integral. -/
abbrev ChenPullback (σ : C(C, C(I, B))) {k : ℕ} {Y : Type u} (ψ : Y → Fin k → B) : Type u :=
  {x : (C × simplex k) × Y // ψ x.2 = chenEval σ k x.1}

/-- Chen's iterated integral `∫_σ A₁⋯A_k := σ̂^*(A₁ × ⋯ × A_k)`, over `C × Δ^{k-1}`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.8, unnumbered, p. 27.
Catalogue: ht-def-chen-s-iterated-integral. -/
def iteratedIntegral (σ : C(C, C(I, B))) {k : ℕ} (A : Fin k → Over (TopCat.of B)) :
    Over (TopCat.of (C × simplex k)) :=
  Over.mk (TopCat.ofHom (Y := C × simplex k)
    ⟨fun x : ChenPullback σ fun a : (∀ i, (A i).left) => fun i => (A i).hom (a i) => x.1.1,
      by fun_prop⟩)

variable {k : ℕ} {n : Fin (k + 1) → Type}
  (A : ∀ l : Fin k, n l.castSucc → n l.succ → Over (TopCat.of B)) (i : n 0) (j : n (Fin.last k))

/-- Entry `(i, j)` of the direct product `A₁ × ⋯ × A_k` of matrices of fiberwise spaces
(`A_l` of shape `n (l-1) × n l`): `Σ_{i = c₀, …, c_k = j} A₁(c₀, c₁) × ⋯ × A_k(c_{k-1}, c_k)`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.8, p. 28.
Catalogue: ht-con-direct-product-and-iterated-integrals-of-matrices-of-fiberwi-2. -/
abbrev MatrixProd : Type u :=
  Σ c : {c : ∀ l, n l // c 0 = i ∧ c (Fin.last k) = j},
    ∀ l, (A l (c.1 l.castSucc) (c.1 l.succ)).left

/-- The structure map `(A₁ × ⋯ × A_k)_{ij} → Bᵏ`, factor by factor.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.8, p. 28.
Catalogue: ht-con-direct-product-and-iterated-integrals-of-matrices-of-fiberwi-2. -/
def MatrixProd.proj : C(MatrixProd A i j, Fin k → B) :=
  ⟨fun x l => (A l (x.1.1 l.castSucc) (x.1.1 l.succ)).hom (x.2 l), continuous_sigma fun c =>
    continuous_pi fun l =>
      (ConcreteCategory.hom (A l (c.1 l.castSucc) (c.1 l.succ)).hom).continuous.comp
        (continuous_apply l)⟩

/-- The matrix iterated integral `(∫_σ A₁⋯A_k)_{ij} := σ̂^*((A₁ × ⋯ × A_k)_{ij})`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.8, p. 28.
Catalogue: ht-con-direct-product-and-iterated-integrals-of-matrices-of-fiberwi-2. -/
def matrixIntegral (σ : C(C, C(I, B))) : Over (TopCat.of (C × simplex k)) :=
  Over.mk (TopCat.ofHom (Y := C × simplex k)
    ⟨fun x : ChenPullback σ (MatrixProd.proj A i j) => x.1.1, by fun_prop⟩)

variable (B) in
/-- The empty fiberwise space `∅ → B`, the vanishing entry of a matrix of fiberwise spaces.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.10, p. 28.
Catalogue: ht-not-matrices-x-y-omega-adjoining-the-ell-infinity-entries. -/
def emptySpace : Over (TopCat.of B) :=
  Over.mk (TopCat.ofHom ⟨fun x : PEmpty.{u + 1} => x.elim, continuous_of_discreteTopology⟩)

variable {ι : Type} [DecidableEq ι]

/-- The matrix `((1 - δ_ij) M_ij)` (empty diagonal), entries with orientation sign `1`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.10, p. 28.
Catalogue: ht-not-matrices-x-y-omega-adjoining-the-ell-infinity-entries. -/
def offDiag (M : ι → ι → Over (TopCat.of B)) (i j : ι) : Over (TopCat.of B) × ℤˣ :=
  (if i = j then emptySpace B else M i j, 1)

/-- The row `e_p = (∅ ⋯ ∅ {p} ∅ ⋯ ∅)` for loci `P`: the entry `P p` at `p`, `∅` elsewhere.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.9, unnumbered setup and Eq. (3.4), before Lemma 3.14, p. 28.
Catalogue: ht-con-parallel-transport-count-n-p-q-via-iterated-integrals. -/
def basisRow (P : ι → Over (TopCat.of B)) (p i : ι) : Over (TopCat.of B) × ℤˣ :=
  (if i = p then P i else emptySpace B, 1)

/-- The compactified Morse data entering `X`, `Y`, `Ω`, as input: `ℓ∞`, the loci `p₁, …, p_N`
(`f(p₁(b₀)) > ⋯ > f(p_N(b₀))`), `Ā_{pᵢ}(ξ)`, `D̄_{pᵢ}(ξ)`, `Ā∞(ξ)`, `D̄∞(ξ)`, and `M̄'_{pq}(ξ)`
for loci `p, q ∈ {ℓ∞, p₁, …, p_N}` (`none = ℓ∞`, `some i = p_{i+1}`), compact (Propositions 3.9,
3.10, Remark 3.11). `M̄'` is indexed by loci, so `p₀ = p_{N+1} = ℓ∞` gives `Ω` equal `ℓ∞` rows and
columns.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.10, p. 28.
Catalogue: ht-not-matrices-x-y-omega-adjoining-the-ell-infinity-entries. -/
structure CompactifiedLoci (B : Type u) [TopologicalSpace B] (N : ℕ) where
  /-- `ℓ∞`. -/ ellInf : Over (TopCat.of B)
  /-- `p₁, …, p_N`. -/ locus : Fin N → Over (TopCat.of B)
  /-- `Ā_{pᵢ}(ξ)`. -/ asc : Fin N → Over (TopCat.of B)
  /-- `D̄_{pᵢ}(ξ)`. -/ desc : Fin N → Over (TopCat.of B)
  /-- `Ā∞(ξ)`. -/ ascInf : Over (TopCat.of B)
  /-- `D̄∞(ξ)`. -/ descInf : Over (TopCat.of B)
  /-- `M̄'_{pq}(ξ)` for loci `p, q`, `none = ℓ∞`. -/
  traj : Option (Fin N) → Option (Fin N) → Over (TopCat.of B)
  /-- Compactness. -/
  compact_asc_desc (i : Fin N) : CompactSpace (asc i).left ∧ CompactSpace (desc i).left
  /-- Compactness. -/ compact_inf : CompactSpace ascInf.left ∧ CompactSpace descInf.left
  /-- Compactness. -/ compact_traj (p q : Option (Fin N)) : CompactSpace (traj p q).left

namespace CompactifiedLoci

variable {N : ℕ} (D : CompactifiedLoci B N)

/-- The locus at each position: `p₀ = p_{N+1} = ℓ∞` (`none`) and `pᵢ = some (i - 1)`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.10, p. 28.
Catalogue: ht-not-matrices-x-y-omega-adjoining-the-ell-infinity-entries. -/
def locusIndex : Fin (N + 2) → Option (Fin N) := Fin.cons none (Fin.snoc some none)

/-- The loci `p₀ = ℓ∞, p₁, …, p_N, p_{N+1} = ℓ∞`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.10, p. 28.
Catalogue: ht-not-matrices-x-y-omega-adjoining-the-ell-infinity-entries. -/
def locusAt : Fin (N + 2) → Over (TopCat.of B) := Fin.cons D.ellInf (Fin.snoc D.locus D.ellInf)

/-- The row `X = (-ℓ∞, Ā_{p₁}(ξ), …, Ā_{p_N}(ξ), Ā∞(ξ))`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.10, p. 28.
Catalogue: ht-not-matrices-x-y-omega-adjoining-the-ell-infinity-entries. -/
def ascRow : Fin (N + 2) → Over (TopCat.of B) × ℤˣ :=
  Fin.cons (D.ellInf, -1) (Fin.snoc (fun i => (D.asc i, 1)) (D.ascInf, 1))

/-- The row `Y = (D̄∞(ξ), D̄_{p₁}(ξ), …, D̄_{p_N}(ξ), -ℓ∞)`, entering as the column `Yᵀ`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.10, p. 28.
Catalogue: ht-not-matrices-x-y-omega-adjoining-the-ell-infinity-entries. -/
def descRow : Fin (N + 2) → Over (TopCat.of B) × ℤˣ :=
  Fin.cons (D.descInf, 1) (Fin.snoc (fun i => (D.desc i, 1)) (D.ellInf, -1))

/-- The square matrix `Ω = ((1 - δ_ij) M̄'_{pᵢpⱼ}(ξ))`, `M̄'` read through the loci `locusIndex`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.10, p. 28.
Catalogue: ht-not-matrices-x-y-omega-adjoining-the-ell-infinity-entries. -/
def trajMatrix : Fin (N + 2) → Fin (N + 2) → Over (TopCat.of B) × ℤˣ :=
  offDiag fun i j => D.traj (locusIndex i) (locusIndex j)

end CompactifiedLoci

variable (L : ι → Over (TopCat.of B) × ℤˣ) (M : ι → ι → Over (TopCat.of B) × ℤˣ)
  (R : ι → Over (TopCat.of B) × ℤˣ)

/-- The entry of `L Ω⋯Ω Rᵀ` (`k` copies of `Ω = M`), row `L`, column `Rᵀ`:
`Σ_{c₀, …, c_k} L(c₀) × M(c₀, c₁) × ⋯ × M(c_{k-1}, c_k) × R(c_k)`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.10, unnumbered setup, p. 28.
Catalogue: ht-con-iterated-integral-building-blocks-x-y-d-0-p-a-0-q. -/
abbrev WordProd (k : ℕ) : Type u :=
  Σ c : Fin (k + 1) → ι, (L (c 0)).1.left × (∀ l : Fin k, (M (c l.castSucc) (c l.succ)).1.left) ×
    (R (c (Fin.last k))).1.left

/-- The structure map `WordProd L M R k → B^{k+2}`, factor by factor.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.10, unnumbered setup, p. 28.
Catalogue: ht-con-iterated-integral-building-blocks-x-y-d-0-p-a-0-q. -/
def WordProd.proj (k : ℕ) (x : WordProd L M R k) : Fin (k + 2) → B :=
  Fin.cons (α := fun _ => B) ((L (x.1 0)).1.hom x.2.1) <| Fin.snoc (α := fun _ => B)
    (fun l => (M (x.1 l.castSucc) (x.1 l.succ)).1.hom (x.2.2.1 l))
    ((R (x.1 (Fin.last k))).1.hom x.2.2.2)

/-- The formal sum `Σ_{k ≥ 0} ∫_σ L Ω⋯Ω Rᵀ`, a disjoint union over `k`: the pullback of
`WordProd L M R k → B^{k+2}` along `(x, s) ↦ (σx(0), σx(s₁), …, σx(s_k), σx(1))` over
`C × Δ^k`, `Δ^k = {0 ≤ s₁ ≤ ⋯ ≤ s_k ≤ 1}` (monotone `s : Fin k → I`). The row `L` sits over
`σx(0)`, the column `Rᵀ` over `σx(1)`: `L(σx(0)) × Σ_{s₁ ≤ ⋯ ≤ s_k} Ω(σx(s₁)) × ⋯ × Ω(σx(s_k)) ×
R(σx(1))ᵀ`, as in the proof of Lemma 3.14 and the face `∫ (e_p ×_c Ω) Ω⋯Ω Yᵀ` of Prop. 3.23.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.10, unnumbered setup, p. 28; proof of Lemma 3.14, p. 28; proof of Proposition 3.23, p. 33.
Catalogue: ht-con-iterated-integral-building-blocks-x-y-d-0-p-a-0-q. -/
abbrev WordSeries (σ : C(C, C(I, B))) : Type u :=
  Σ k : ℕ, {x : (C × {s : Fin k → I // Monotone s}) × WordProd L M R k //
    WordProd.proj L M R k x.2 = Fin.cons (α := fun _ => B) (σ x.1.1 0)
      (Fin.snoc (α := fun _ => B) (fun l => σ x.1.1 (x.1.2.1 l)) (σ x.1.1 1))}

/-- The orientation sign of a point of `WordSeries`: the product of its entries' signs.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.10, unnumbered setup, p. 28.
Catalogue: ht-con-iterated-integral-building-blocks-x-y-d-0-p-a-0-q. -/
def WordSeries.sign {σ : C(C, C(I, B))} (x : WordSeries L M R σ) : ℤˣ :=
  (L (x.2.1.2.1 0)).2 * (∏ l : Fin x.1, (M (x.2.1.2.1 l.castSucc) (x.2.1.2.1 l.succ)).2) *
    (R (x.2.1.2.1 (Fin.last x.1))).2

/-- `D⁰_p(ξ,η)_σ = Σ_{k ≥ 0} ∫_σ e_p Ω⋯Ω Yᵀ` for a chain `σ : C → PB` of paths from `c`;
`e_p` sits over `σx(0) = c` (a Z-path from `p ∩ F_c`), `Yᵀ` over `σx(1)`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.10, unnumbered setup, p. 28; proof of Proposition 3.23, p. 33.
Catalogue: ht-con-iterated-integral-building-blocks-x-y-d-0-p-a-0-q. -/
abbrev DescZero {N : ℕ} (D : CompactifiedLoci B N) {c : B} (σ : C(C, PathsFrom c))
    (p : Fin (N + 2)) : Type u :=
  WordSeries (basisRow D.locusAt p) D.trajMatrix D.descRow (.comp ⟨Subtype.val, by fun_prop⟩ σ)

/-- `A⁰_q(ξ,η)_σ = Σ_{k ≥ 0} ∫_{σ'} X Ω⋯Ω e_qᵀ` over the reversed chain `σ' = ι ∘ σ`;
`X` sits over `σ'x(0)`, `e_qᵀ` over `σ'x(1) = c` (a Z-path to `q ∩ F_c`).
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.10, unnumbered setup, p. 28.
Catalogue: ht-con-iterated-integral-building-blocks-x-y-d-0-p-a-0-q. -/
abbrev AscZero {N : ℕ} (D : CompactifiedLoci B N) {c : B} (σ : C(C, PathsFrom c))
    (q : Fin (N + 2)) : Type u :=
  WordSeries D.ascRow D.trajMatrix (basisRow D.locusAt q)
    (.comp ⟨Subtype.val, by fun_prop⟩ ((reversal c).comp σ))

/-- (3.4): the Z-paths along `α` from `p_{α(0)}` to `q_{α(1)}`, `Σ_{k ≥ 0} ∫_σ e_p Ω_α⋯Ω_α e_qᵀ`
for the `0`-chain `σ : {∗} → {α} ⊂ PB` and `Ω_α = ((1 - δ_ij) M'_{pᵢpⱼ}(ξ))` (pulled back through
`σ̂`): `e_p(α(0)) × Σ_{s₁ ≤ ⋯ ≤ s_k} Ω_α(α(s₁)) × ⋯ × Ω_α(α(s_k)) × e_q(α(1))ᵀ`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.9, unnumbered setup and Eq. (3.4), before Lemma 3.14, p. 28; proof of Lemma 3.14, p. 28.
Catalogue: ht-con-parallel-transport-count-n-p-q-via-iterated-integrals. -/
abbrev ZPathSet {b₀ : B} (α : PathsFrom b₀) (P : ι → Over (TopCat.of B))
    (M' : ι → ι → Over (TopCat.of B)) (p q : ι) : Type u :=
  WordSeries (basisRow P p) (offDiag M') (basisRow P q) (.const PUnit.{u + 1} α.1)

end IteratedIntegral
