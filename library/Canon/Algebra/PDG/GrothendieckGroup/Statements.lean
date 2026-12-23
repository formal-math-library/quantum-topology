/-
The Grothendieck group of a p-DG algebra is a module over the cyclotomic integers: statement.
-/
import Canon.Algebra.PDG.GrothendieckGroup
import Mathlib.Algebra.CharP.Defs
import Mathlib.RingTheory.AdjoinRoot

/-!
# The module structure of the Grothendieck group of a p-DG algebra

The shift by the degree of the differential is an automorphism `q` of `K₀(A)` with
`1 + q + ⋯ + q^(p-1) = 0`, and the shift by one degree makes `K₀(A)` a module over the
Grothendieck ring of p-complexes.
-/

open CategoryTheory Limits Polynomial

namespace PDG

universe u

/-- **The Grothendieck group of a p-DG algebra is a module over `O_p`.**  Let `A` be a p-DG algebra
over a field of characteristic `p`, with differential of positive degree `δ`.  Its derived category
has coproducts, and then:

1. the shift of a compact object by `δ` is compact, and `[M] ↦ [M{δ}]` is an automorphism `q` of
   `K₀(A)`;
2. `1 + q + ⋯ + q^(p-1) = 0`, so `K₀(A)` is a module over `O_p = ℤ[q]/(1 + q + ⋯ + q^(p-1))`,
   the class of `q` acting as `q`;
3. the shift by one degree makes `K₀(A)` a module over `ℤ[v]/(1 + v^δ + ⋯ + v^((p-1)δ))`, the class
   of `v` taking `[M]` to `[M{1}]`.  For `δ = 2` this is the ring that the source calls `𝕆_p`, the
   Grothendieck ring of the finite-dimensional p-complexes, with `v` for its variable `q`.

Catalogue: qt-thm-w-the-grothendieck-group-of-a-p-dg-algebra-is-a-mo

First proved or stated (we believe): Khovanov (2005), Hopfological algebra and categorification at a root of unity: the first steps; Qi (2012), Hopfological algebra.
See more: khovanov-qi-approach-categorification-some p.20

Convention: in (1) the text's `M{δ}`, `(M{δ})_i = M_{i+δ}`, is `M.shift (-δ)`, so its `q` acts as `v^(-δ)`; `(M.shift t)_i = M_{i-t}` follows the source's p.7, as does the `M{1}` of (3), which is `M.shift 1`; the derived category is triangulated by the setting, its exact triangles entering through `K₀`. -/
theorem grothendieckGroup_module_cyclotomic (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (δ : ℤ) (hδ : 0 < δ) (A : Alg k p δ) :
    HasCoproducts.{u} (DerivedCategory A) ∧
    (∃ q : GrothendieckGroup A ≃+ GrothendieckGroup A,
      (∀ (M : Mod A) (hM : IsCompact.{u} (toDerived M)),
        ∃ hM' : IsCompact.{u} (toDerived (M.shift (-δ))),
          q (GrothendieckGroup.of (toDerived M) hM) =
            GrothendieckGroup.of (toDerived (M.shift (-δ))) hM') ∧
      (∀ x, ∑ i ∈ Finset.range p, q^[i] x = 0) ∧
      ∃ _ : _root_.Module (AdjoinRoot (∑ i ∈ Finset.range p, (X : ℤ[X]) ^ i))
          (GrothendieckGroup A),
        ∀ x, AdjoinRoot.root (∑ i ∈ Finset.range p, (X : ℤ[X]) ^ i) • x = q x) ∧
    ∃ _ : _root_.Module (AdjoinRoot (∑ i ∈ Finset.range p, (X : ℤ[X]) ^ (δ.toNat * i)))
        (GrothendieckGroup A),
      ∀ (M : Mod A) (hM : IsCompact.{u} (toDerived M)),
        ∃ hM' : IsCompact.{u} (toDerived (M.shift 1)),
          AdjoinRoot.root (∑ i ∈ Finset.range p, (X : ℤ[X]) ^ (δ.toNat * i)) •
              GrothendieckGroup.of (toDerived M) hM =
            GrothendieckGroup.of (toDerived (M.shift 1)) hM' :=
  sorry

end PDG
