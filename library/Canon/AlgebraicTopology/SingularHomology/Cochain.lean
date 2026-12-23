import Canon.Algebra.Homology.Kunneth
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SingularSet

open CategoryTheory Simplicial Limits
open scoped TensorProduct

universe u

namespace ComplexShape

/-- The inclusion `k ↦ k` of `ℕ` into `ℤ`, as an embedding of the shapes of chain complexes.
Extending a chain complex by zero along it gives a `ℤ`-graded complex concentrated in
non-negative degrees. -/
def embeddingDownNatToInt :
    (down ℕ).Embedding (down ℤ) :=
  Embedding.mk' _ _ (fun k => (k : ℤ)) (fun k l hkl => Int.ofNat_inj.mp hkl)
    (by intro k l; simp only [down_Rel]; omega)

end ComplexShape

namespace TopCat

variable (K : Type u) [CommRing K]
variable (Y : TopCat.{u})

/-- The `ℤ`-graded complex of normalized singular chains of `Y` with coefficients in `K`. Its term
in degree `n ≥ 0` is free over `K` on the singular `n`-simplices that are nondegenerate, and its
terms in negative degrees vanish. It is the normalization of Mathlib's singular chain complex on
all simplices (`AlgebraicTopology.integralSingularChainComplex`), and not that complex itself. -/
noncomputable def normalizedSingularChains :
    ChainComplex (ModuleCat.{u} K) ℤ :=
  (toSSet.obj Y).normalizedChainComplex (ModuleCat.of K K)
    |>.extend ComplexShape.embeddingDownNatToInt

/-- The class of a singular `n`-simplex `τ` in the normalized chains: a degenerate `τ` gives `0`,
and a nondegenerate one gives the corresponding basis element. -/
noncomputable def normalizedSimplexChain {n : ℕ}
    (τ : (toSSet.obj Y) _⦋n⦌) : (normalizedSingularChains K Y).X n :=
  ((toSSet.obj Y).normalizedChainComplex (ModuleCat.of K K)
      |>.extendXIso ComplexShape.embeddingDownNatToInt (i := n) rfl).inv.hom <|
    ((toSSet.obj Y).ιNormalizedChainComplex
      (R := ModuleCat.of K K) τ).hom 1

variable (M : ModuleCat.{u} K)

/-- Singular cochains of a space `Y` with values in a `K`-module `M`, that is, the complex
`C^*(Y; M) = Hom_K(C_*(Y; K), M)`. The differential carries May's sign: `(d f)(x) = (-1)^q f(dx)`
for `f ∈ C^q`. Since the normalized singular chains are the cellular chains of `ΓY = |S Y|`, May's
canonical CW approximation, this is the cellular cochain complex of `ΓY`.
See more: May, A Concise Course in Algebraic Topology, §2, unnumbered, prose (p. 138).
Catalogue: ht-def-singular-cochain-complex-2. -/
noncomputable def normalizedSingularCochainComplex : CochainComplex (ModuleCat.{u} K) ℤ :=
  normalizedSingularChains K Y |>.homCochainComplex M

/-- Evaluation of singular cochains on singular chains, also called the Kronecker pairing:
`C^d(Y; M) ⊗ C_d(Y; N) → M ⊗ N` sends `f` and `c ⊗ r` to `⟨f, c ⊗ r⟩ = f(c) ⊗ r`. Here
`C_*(Y; N)` means `C_*(Y; K) ⊗_K N`, and the pairing is given in curried form, as a linear map into
linear maps. By definition its two sources are
`(normalizedSingularCochainComplex K Y M).X d = Hom_K(C_d(Y; K), M)` and
`((normalizedSingularChains K Y).withCoefficients N).X d = C_d(Y; K) ⊗_K N`; both vanish when
`d < 0`.
This is only the chain-level map, the first display of May p. 151, taken one degree at a time; it
asserts nothing about the differentials. The tensor products are formed over an arbitrary `K`,
which generalizes the text: the printed map is the case `K = ℤ` (at `u = 0`). The same page also has
the pairings in homology, `H^d(Y; M) ⊗ H_d(Y; N) → M ⊗ N` and
`⟨α, x⟩ : H^d(Y; K) ⊗_K H_d(Y; K) → K`. Those are not declared in this file.
See more: May, A Concise Course in Algebraic Topology, §20.1, unnumbered, prose (p. 151).
Catalogue: ht-def-kronecker-pairing. -/
noncomputable def singularKroneckerPairing (N : ModuleCat.{u} K) (d : ℤ) :
    ((normalizedSingularChains K Y).X d →ₗ[K] M)
      →ₗ[K] ((normalizedSingularChains K Y).X d ⊗[K] N
        →ₗ[K] M ⊗[K] N) :=
  LinearMap.rTensorHom N

/-- The cap product `∩ : C^p(X; π) ⊗ C_{p+q}(X; R) → C_q(X; π)` on the chain level, where `X`, `R`,
`π`, `p`, `q` stand for the arguments `Y`, `K`, `M`, `a`, `b`. It is computed
on the CW approximation `|Sing X| → X`: the cells there are the nondegenerate singular simplices of
`X`, and the cellular chains are therefore the normalized singular chains. A cellular approximation
of the diagonal induces the Alexander–Whitney chain map `Δ'σ = Σₚ σ|[0, …, p] ⊗ σ|[p, …, n]`, and
the cap product is `(ε ⊗ id) ∘ (id ⊗ Δ')`, where `ε` evaluates cochains on chains. Explicitly, a
cell `σ` of dimension `p + q` has `f ∩ σ = σ|[p, …, p+q] ⊗ f(σ|[0, …, p])`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.76.
See more: May, A Concise Course in Algebraic Topology, Chapter 20, §2; Sossinsky, Topology-2
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.77.
See more: May, A Concise Course in Algebraic Topology, Chapter 20, §2; Sossinsky, Topology-2
Convention: a general space is replaced by the CW approximation `|Sing X|`, whose cellular chain complex is the normalized singular chain complex, and the cellular diagonal is the one of Alexander and Whitney; the tensor factors of the target are written `C_q(X; R) ⊗ π`; in degrees below `p` the target is zero and is not listed. -/
noncomputable def singularCapProduct (a b : ℕ) :
    ((normalizedSingularChains K Y).X a →ₗ[K] M)
      →ₗ[K] (normalizedSingularChains K Y).X (a + b : ℕ)
        →ₗ[K] (normalizedSingularChains K Y).X b ⊗[K] M :=
  LinearMap.flip <|
    (Cofan.IsColimit.desc
        (A := ModuleCat.of K
          (((normalizedSingularChains K Y).X a →ₗ[K] M)
            →ₗ[K] (normalizedSingularChains K Y).X b ⊗[K] M))
        ((toSSet.obj Y).isColimitCofanNormalizedChainComplex
          (ModuleCat.of K K) (a + b))
        fun x => ModuleCat.ofHom <| LinearMap.toSpanSingleton K _ <|
          -- the back face, as the left tensor factor
          TensorProduct.mk K _ M
              (normalizedSimplexChain K Y <|
                (toSSet.obj Y).map
                  (SimplexCategory.subinterval (n := a + b) a b le_rfl).op x.1)
            -- the front face, on which the cochain is evaluated
            ∘ₗ LinearMap.applyₗ
              (normalizedSimplexChain K Y <|
                (toSSet.obj Y).map
                  (SimplexCategory.subinterval (n := a + b) 0 a (by omega)).op x.1)).hom
      ∘ₗ ((toSSet.obj Y).normalizedChainComplex (ModuleCat.of K K)
        |>.extendXIso ComplexShape.embeddingDownNatToInt (i := a + b) rfl).hom.hom

end TopCat
