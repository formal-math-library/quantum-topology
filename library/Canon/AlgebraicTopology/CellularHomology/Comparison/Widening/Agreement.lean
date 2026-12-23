import Canon.AlgebraicTopology.CellularHomology.Comparison
import Canon.AlgebraicTopology.Hurewicz.Basic
import Mathlib.Algebra.Homology.ConcreteCategory

universe u

open CategoryTheory Limits

namespace TopPair

variable (R : Type u) [CommRing R]

/-- Helper lemma for `singularHomologyδ_apply`: for a pair `P` (the space `P.fst = X` and the
subspace `P.snd = A`, embedded by `P.map`), a chain `x₁ ∈ S_n(A; R)` whose image in `S_n(X; R)`
is the boundary of a chain `x₂ ∈ S_{n+1}(X; R)` is a cycle of `A`: its boundary is zero.
This is Hatcher's remark that `∂α` is a cycle of `A` for a relative cycle `α`.
See more: Rognes, Lecture Notes on Algebraic Topology II. -/
theorem singularChainComplex_snd_d_eq_zero_of_map_eq_d (P : TopPair.{u}) (n k : ℕ)
    (x₂ : ((TopCat.singularChainComplex R).obj P.fst).X (n + 1))
    (x₁ : ((TopCat.singularChainComplex R).obj P.snd).X n)
    (hx₁ : (((TopCat.singularChainComplex R).map P.map).f n).hom x₁ =
      (((TopCat.singularChainComplex R).obj P.fst).d (n + 1) n).hom x₂) :
    (((TopCat.singularChainComplex R).obj P.snd).d n k).hom x₁ = 0 := by
  have : Mono P.map := (TopCat.mono_iff_injective _).2 P.isEmbedding_map.injective
  exact (ShortComplex.ShortExact.mk'
    (S := ShortComplex.mk _ _ (cokernel.condition ((TopCat.singularChainComplex R).map P.map)))
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) inferInstance
    inferInstance).d_eq_zero_of_f_eq_d_apply (n + 1) n x₂ x₁ hx₁ k

/-- The connecting homomorphism `singularHomologyδ R P n : H_{n+1}(X, A; R) → H_n(A; R)` of the
pair `P`, where `P.fst` is the space `X` and `P.snd` is the subspace `A` (embedded in `X` by
`P.map`), agrees with Hatcher's element description of the boundary map, with no sign: if
`x₂ ∈ S_{n+1}(X; R)` maps to the relative cycle `x₃ ∈ S_{n+1}(X, A; R)` and `x₁ ∈ S_n(A; R)` maps
to the boundary `d x₂`, then `∂[x₃] = [x₁]`. The coefficients are any commutative ring `R` in the
universe of the spaces; Hatcher's coefficients are `ℤ`. Hatcher's degree `n` is `n + 1` here.
It is Mathlib's `ShortComplex.ShortExact.δ_apply` for `0 → S_*(A; R) → S_*(X; R) →
S_*(X, A; R) → 0`.
See more: Rognes, Lecture Notes on Algebraic Topology II. -/
theorem singularHomologyδ_apply (P : TopPair.{u}) (n : ℕ)
    (x₃ : (P.singularChainComplex R).X (n + 1))
    (hx₃ : ((P.singularChainComplex R).d (n + 1) n).hom x₃ = 0)
    (x₂ : ((TopCat.singularChainComplex R).obj P.fst).X (n + 1))
    (hx₂ : ((cokernel.π ((TopCat.singularChainComplex R).map P.map)).f (n + 1)).hom x₂ = x₃)
    (x₁ : ((TopCat.singularChainComplex R).obj P.snd).X n)
    (hx₁ : (((TopCat.singularChainComplex R).map P.map).f n).hom x₁ =
      (((TopCat.singularChainComplex R).obj P.fst).d (n + 1) n).hom x₂) :
    (singularHomologyδ R P n).hom (((P.singularChainComplex R).homologyπ (n + 1)).hom
        ((P.singularChainComplex R).cyclesMk x₃ n (ChainComplex.next_nat_succ n) hx₃)) =
      (((TopCat.singularChainComplex R).obj P.snd).homologyπ n).hom
        (((TopCat.singularChainComplex R).obj P.snd).cyclesMk x₁ _ rfl
          (singularChainComplex_snd_d_eq_zero_of_map_eq_d R P n _ x₂ x₁ hx₁)) := by
  have : Mono P.map := (TopCat.mono_iff_injective _).2 P.isEmbedding_map.injective
  exact (ShortComplex.ShortExact.mk'
    (S := ShortComplex.mk _ _ (cokernel.condition ((TopCat.singularChainComplex R).map P.map)))
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)) inferInstance
    inferInstance).δ_apply (n + 1) n rfl x₃ hx₃ x₂ hx₂ x₁ hx₁ _ rfl

/-- The connecting homomorphism `singularHomologyδ R P n : H_{n+1}(X, A; R) → H_n(A; R)` of this
module is the same map as the second realisation of the boundary map of a pair,
`TopCat.pairBoundary X A G n : H_{n+1}(X, A; G) → H_n(A; G)`, where the two have one type.
`TopCat.pairBoundary` takes a space `X : TopCat.{u}`, a subset `A : Set X` and a coefficient
module `G : ModuleCat.{u} ℤ`, and is the connecting map of the short exact sequence
`0 → C_*(A; G) → C_*(X; G) → C_*(X, A; G) → 0`; `singularHomologyδ` takes any commutative ring
`R : Type u` and any pair `P` (the space `P.fst = X`, the subspace `P.snd = A`, embedded by
`P.map`). Their inputs meet where the ring is `ℤ` (so the spaces live in `TopCat.{0}`, the
universe of `ℤ`), the coefficient module is `ℤ` itself, and the pair is the subset pair
`TopPair.ofSubset A`: for every such `X`, `A` and `n` the two are equal as morphisms
`H_{n+1}(X, A; ℤ) ⟶ H_n(A; ℤ)`. That the inputs meet nowhere else is not proved here; for other rings, other coefficient modules and other universes no
comparison is stated here. This is Hatcher's boundary map with his coefficients `ℤ`, and
Davis–Kirk's boundary map of a pair with coefficients `ℤ`.
See more: Friedl, Algebraic Topology I–VI, §43.5, Proposition 43.15 (1) with A = ∅; Corollary 43.16;
Rognes, Lecture Notes on Algebraic Topology II.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §1.1.1.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Proposition 43.15 (1), Corollary 43.16
(1). -/
theorem singularHomologyδ_ofSubset_eq_pairBoundary (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    singularHomologyδ ℤ (TopPair.ofSubset A) n = TopCat.pairBoundary X A (ModuleCat.of ℤ ℤ) n :=
  rfl

end TopPair
