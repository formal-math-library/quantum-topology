/-
The set of classes of links of a given pattern in a manifold with boundary, after Habiro, Claspers
and finite type invariants of links, §1.1, §4 and §8.3.
-/
import Canon.Clasper.Link

/-!
# The set `L(P)` of links of a given pattern

Fix a manifold `M`, possibly with boundary, and a pattern: `a` intervals and `c` circles together
with the places `P` of the end points of the intervals on the boundary of `M`.  The links of this
pattern are compared up to ambient isotopies of `M` that keep every point of the boundary of `M`
fixed, and the set of classes is `L(P)`.  When a link `γ₀` of the pattern is chosen as a base
point the same set is written `L(M, γ₀)`.

## Main definitions

* `Clasper.Link.EquivalentRelBoundary γ γ'`: an ambient isotopy of `M` that fixes the boundary
  pointwise carries the link `γ` onto the link `γ'`.
* `Clasper.LinkClass I M P c`: the set `L(P)` of classes of links of the pattern `(a, c, P)`.
* `Clasper.LinkClass.mk γ`: the class of the link `γ`.
-/

open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c : ℕ}
  {P : Fin a × Bool → M}

/-- Two links of the same pattern are equivalent relative to the boundary if an ambient isotopy
of `M` that fixes the boundary of `M` pointwise carries the first onto the second, component by
component and with the orientations.  In full: there are diffeomorphisms `ψ t` of `M`, depending
smoothly on the real parameter `t` jointly with the point of `M`, such that `ψ 0` is the
identity, every `ψ t` fixes every point of the boundary of `M`, and `ψ 1` maps each arc and each
circle component of `γ` onto the corresponding component of `γ'` up to an orientation-preserving
change of parameter (a diffeomorphism of `[0, 1]` fixing `0`, respectively a diffeomorphism of
the line commuting with the translation by `2π`). -/
def Link.EquivalentRelBoundary (γ γ' : Link I M P c) : Prop :=
  ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M,
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
    ψ 0 = Diffeomorph.refl I M ∞ ∧
    (∀ t, ∀ x ∈ I.boundary M, ψ t x = x) ∧
    (∀ i, ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Set.Icc (0 : ℝ) 1,
      φ (0 : unitInterval) = (0 : unitInterval) ∧ ∀ t, γ'.arc i t = ψ 1 (γ.arc i (φ t))) ∧
    ∀ j, ∃ φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
      (∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) ∧ ∀ s, γ'.toFun j s = ψ 1 (γ.toFun j (φ s))

/-- The set `L(P)` of links of the pattern `(a, c, P)` in the manifold `M`: the set of classes of
the links of this pattern, two links being in one class when they are ambient isotopic in `M` by
an isotopy that fixes the boundary of `M` pointwise (`Clasper.Link.EquivalentRelBoundary`).  It
is also written `L(M, P)`, and `L(M, γ₀)` or `L(γ₀)` when a link `γ₀` of the pattern serves as a
base point; all these are the same set.

See more: habiro-claspers p.71
See more: habiro-claspers p.31
See more: habiro-claspers p.46
See more: habiro-claspers p.71
See more: habiro-claspers p.31
Convention: the pattern is given by the numbers `a` of intervals and `c` of circles and the map `P` placing the end points; the set is the quotient of the type of links by the relation, which is an equivalence relation; `M` is a manifold of any dimension; a base link is not part of the data. -/
def LinkClass (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    {a : ℕ} (P : Fin a × Bool → M) (c : ℕ) : Type _ :=
  Quot (Link.EquivalentRelBoundary (I := I) (M := M) (P := P) (c := c))

/-- The class in `L(P)` of a link of the pattern. -/
def LinkClass.mk (γ : Link I M P c) : LinkClass I M P c :=
  Quot.mk _ γ

end Clasper
