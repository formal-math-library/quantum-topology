/-
The group of string links in a thickened surface modulo `A_k`-equivalence: statement.
-/
import Canon.Clasper.StringLinkAClass
import Canon.Surface.CompactConnectedOriented
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Finiteness

/-!
# String links in a thickened surface modulo `A_k`-equivalence

Habiro's statement that the `A_k`-equivalence classes of `n`-string links in `Σ × [0, 1]`, for a
compact connected oriented surface `Σ`, form a finitely generated nilpotent group under the
composition of string links.
-/

open scoped Manifold ContDiff

namespace Clasper

/-- **Habiro, Claspers and finite type invariants of links, §8.3** (cf. Theorem 5.4).

Let `Σ` be a compact connected oriented surface, that is, a smooth manifold `S` with a structure
`T` of a compact connected oriented surface, `x 0, …, x (n - 1)` distinct points of its interior
and `k ≥ 1`.  The thickened surface `Σ × [0, 1]` carries the product orientation.  On the set
`StringLinkAClass T.orientation x k` of `A_k`-equivalence classes of `n`-string links over `x`
in `Σ × [0, 1]` there is a group structure whose product is induced by the composition of string
links: whenever a string link `γ''` is the composition of string links `γ` and `γ'`, the class
of `γ''` is the product of the classes of `γ` and `γ'`, and any two classes have representatives
that can be composed.  This group is nilpotent and finitely generated.

Catalogue: qt-thm-a-k-equivalence-classes-of-string-links-in-a-surface-form-a
Convention: composition is the relation Clasper.IsComposition between string links; the product of two classes is the class of a composition of suitable representatives, which determines the group structure.
First proved or stated (we believe): Habiro (2000), Claspers and finite type invariants of links. -/
theorem exists_group_stringLink_aEquivalent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    (T : Surface.CompactConnectedOriented I S) {n : ℕ} (x : Fin n → S)
    (hx : Function.Injective x) (hint : ∀ i, x i ∈ I.interior S) (k : ℕ) (hk : 1 ≤ k) :
    ∃ G : Group (StringLinkAClass T.orientation x k),
      (∀ γ γ' γ'' : StringLink I x, IsComposition γ γ' γ'' →
        StringLinkAClass.mk T.orientation k γ * StringLinkAClass.mk T.orientation k γ' =
          StringLinkAClass.mk T.orientation k γ'') ∧
      (∀ a b : StringLinkAClass T.orientation x k, ∃ γ γ' γ'' : StringLink I x,
        StringLinkAClass.mk T.orientation k γ = a ∧ StringLinkAClass.mk T.orientation k γ' = b ∧
          IsComposition γ γ' γ'') ∧
      Group.IsNilpotent (StringLinkAClass T.orientation x k) ∧
      Group.FG (StringLinkAClass T.orientation x k) :=
  sorry

end Clasper
