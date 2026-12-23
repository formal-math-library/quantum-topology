/-
The monoid of string links in vertical position is the monoid of all string links: statement.
-/
import Canon.Clasper.StringLinkMonoid.ClassMonoid
import Canon.Clasper.TrivialStringLink

/-!
# The monoid of vertical string links is the monoid of all string links

Habiro composes string links in a thickened surface `Σ × [0, 1]` up to ambient isotopy relative to
the end points.  The library stacks string links that are vertical near the two faces, up to smooth
families of such string links.  The statement says that the two monoids are isomorphic.
-/

open Clasper
open scoped ContDiff

namespace ComparisonTheorems.StringLinkMonoid

/-- **Habiro, Claspers and finite type invariants of links, §5.1.**

Let `x 0, …, x (n - 1)` be distinct points of the interior of a smooth surface `S`, which need not
be connected, oriented or compact.

* Two string links over these points that are vertical near the two faces are collared-isotopic if
  and only if they are equivalent: an ambient isotopy relative to the end points carries the one
  onto the other.
* Every string link over these points is equivalent to a vertical one.
* The equivalence classes of string links form a monoid: the product comes from composition, and the
  unit is the class of the trivial string link.  The map that sends the class of a vertical string
  link to its equivalence class is an isomorphism onto this monoid from the classes of vertical
  string links, which are multiplied by stacking (`Clasper.StringLinkClass.monoid`).

Catalogue: qt-thm-w-std-bridge-2-51-monoid
Convention: composition is the relation Clasper.IsComposition between string links; the product of two classes is the class of a composition of suitable representatives.
First proved or stated (we believe): This library. -/
theorem exists_mulEquiv_quot_equivalent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : Module.finrank ℝ E = 2)
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]
    {n : ℕ} (x : Fin n ↪ I.interior S) :
    (∀ γ γ' : StringLink I fun i => (x i : S), IsVertical γ → IsVertical γ' →
      (CollaredIsotopic γ γ' ↔ γ.Equivalent γ')) ∧
    (∀ γ : StringLink I fun i => (x i : S), ∃ γ' : StringLink I fun i => (x i : S),
      IsVertical γ' ∧ γ.Equivalent γ') ∧
    ∃ (_ : Monoid (Quot (α := StringLink I fun i => (x i : S)) Link.Equivalent))
      (Φ : VerticalClass I x ≃* Quot (α := StringLink I fun i => (x i : S)) Link.Equivalent),
      (∀ γ γ' δ : StringLink I fun i => (x i : S), IsComposition γ γ' δ →
        Quot.mk Link.Equivalent γ * Quot.mk Link.Equivalent γ' = Quot.mk Link.Equivalent δ) ∧
      (∀ γ γ' : StringLink I fun i => (x i : S), ∃ η η' δ : StringLink I fun i => (x i : S),
        γ.Equivalent η ∧ γ'.Equivalent η' ∧ IsComposition η η' δ) ∧
      (∃ γ : StringLink I fun i => (x i : S), γ.IsTrivial) ∧
      (∀ γ : StringLink I fun i => (x i : S), γ.IsTrivial → Quot.mk Link.Equivalent γ = 1) ∧
      ∀ (c : VerticalClass I x) (γ : StringLink I fun i => (x i : S)),
        IsClassOf c γ ↔ Φ c = Quot.mk Link.Equivalent γ :=
  sorry

end ComparisonTheorems.StringLinkMonoid
