import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Canon.AlgebraicTopology.CharacteristicClass.Euler
import Canon.Geometry.Manifold.VectorBundle.Tangent

universe u

open CategoryTheory Opposite Bundle TopPair AlgebraicTopology
open scoped Manifold ContDiff

/-- Singular homology `Hₙ(X; ℤ/2)` (Mathlib's `singularHomologyFunctor` over `ℤ/2`-modules).
Original citation: Milnor, Stasheff, Characteristic Classes, §4.
See more: Friedl, Algebraic topology I-VI, §75.4, Proposition 75.19; Lemma 74.6; Sossinsky,
Topology-2; Miller, Lectures on Algebraic Topology, Definition 8.6.
Catalogue: ht-def-kronecker-index. -/
noncomputable abbrev AlgebraicTopology.modTwoSingularHomology (n : ℕ) :
    TopCat.{0} ⥤ ModuleCat.{0} (ZMod 2) :=
  (singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj (ModuleCat.of (ZMod 2) (ZMod 2))

/-- The *Kronecker pairing* `⟨v, a⟩ ∈ ℤ/2` of `v ∈ Hⁿ(X; ℤ/2)` (the theory `T`) with
`a ∈ Hₙ(X; ℤ/2)` (singular homology): biadditive, natural (`⟨f*v, a⟩ = ⟨v, f_*a⟩`) and perfect
(`Hⁿ(X; ℤ/2) ≅ Hom(Hₙ(X; ℤ/2), ℤ/2)`, universal coefficients over a field).
Original citation: Milnor, Stasheff, Characteristic Classes, §4.
See more: Friedl, Algebraic topology I-VI, §75.4, Proposition 75.19; Lemma 74.6; Sossinsky,
Topology-2; Miller, Lectures on Algebraic Topology, Definition 8.6.
Catalogue: ht-def-kronecker-index. -/
structure KroneckerPairing (T : OrdinaryCohomologyWithCup.{0} (ULift.{0} (ZMod 2))) where
  /-- The pairing `Hⁿ(X; ℤ/2) × Hₙ(X; ℤ/2) → ℤ/2`. -/
  pair (X : TopCat.{0}) (n : ℕ) :
    (incl.op ⋙ T.A n).obj (op X) →+ (modTwoSingularHomology n).obj X →+ ZMod 2
  /-- Naturality: `⟨f*v, a⟩ = ⟨v, f_*a⟩`. -/
  map_pair {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (v) (a) :
    pair X n (((incl.op ⋙ T.A n).map f.op).hom v) a =
      pair Y n v (((modTwoSingularHomology n).map f).hom a)
  /-- Perfectness: `v ↦ ⟨v, −⟩` is bijective. -/
  bijective_pair (X : TopCat.{0}) (n : ℕ) : Function.Bijective (pair X n)

/-- The *Kronecker index* `v[M] = ⟨v, μ⟩ ∈ ℤ/2` of `v ∈ Hⁿ(M; ℤ/2)` on a class `μ ∈ Hₙ(M; ℤ/2)`;
for `M` a closed smooth `n`-manifold, `μ` is its mod 2 fundamental class.
Original citation: Milnor, Stasheff, Characteristic Classes, §4.
See more: Freed, Bordism: old and new; Friedl, Algebraic topology I-VI, Proposition 75.19.
Catalogue: ht-def-kronecker-index. -/
noncomputable def KroneckerPairing.kroneckerIndex
    {T : OrdinaryCohomologyWithCup.{0} (ULift.{0} (ZMod 2))}
    (P : KroneckerPairing T) {X : TopCat.{0}} {n : ℕ} (μ : (modTwoSingularHomology n).obj X)
    (v : (incl.op ⋙ T.A n).obj (op X)) : ZMod 2 :=
  P.pair X n v μ
