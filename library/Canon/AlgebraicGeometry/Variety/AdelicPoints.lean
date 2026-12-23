import Canon.AlgebraicGeometry.Variety.Nonsingular
import Canon.NumberTheory.ClassFieldTheory.SplitPrime
import Canon.NumberTheory.Automorphic.ArithmeticSubgroup
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped RestrictedProduct

noncomputable section

namespace IsDedekindDomain

section AdelicPoints

variable (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] {A : Type*} [CommRing A] [Algebra K A]

namespace HeightOneSpectrum

/-- The topology on the points `V(K_v) = Hom_K(A, K_v)` of `V = Spm A` with values in the
completion `K_v`: pointwise convergence, i.e. the topology induced from `A → K_v`. For generators
`x_1, …, x_m` of `A` it is the subspace topology of `V(K_v) ⊆ K_vᵐ`.
See more: Milne, *Introduction to Shimura varieties*, p. 43, prose.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), §4,
unnumbered, p. 296.
Catalogue: nt-def-finite-adelic-points-of-an-affine-q-variety. -/
instance adicPointsTopology (v : HeightOneSpectrum R) :
    TopologicalSpace (A →ₐ[K] v.adicCompletion K) :=
  .induced (fun P => (P : A → v.adicCompletion K)) Pi.topologicalSpace

/-- The integral points `V(𝒪_v) ⊆ V(K_v)` of `V = Spm A` with respect to the coordinates
`x : ι → A`: the `K`-algebra maps `P : A → K_v` with `P(x_i) ∈ 𝒪_v` for every `i`. Over `ℚ` with
`A = ℚ[x_1, …, x_m]` this is `V(ℤ_ℓ) = Hom_ℤ(ℤ[x_1, …, x_m], ℤ_ℓ) = V(ℚ_ℓ) ∩ ℤ_ℓᵐ`.
See more: Milne, *Introduction to Shimura varieties*, p. 43, prose.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), §4,
unnumbered, p. 296.
Catalogue: nt-def-finite-adelic-points-of-an-affine-q-variety. -/
def adicIntegralPoints (v : HeightOneSpectrum R) {ι : Type*} (x : ι → A) :
    Set (A →ₐ[K] v.adicCompletion K) :=
  {P | ∀ i, P (x i) ∈ v.adicCompletionIntegers K}

end HeightOneSpectrum

/-- The finite adèlic points `V(𝔸_f) = ∏'_v (V(K_v), V(𝒪_v))` of the affine variety `V = Spm A`
with coordinates `x : ι → A`: the restricted topological product, over the finite places `v`, of
the points `V(K_v)` with respect to the integral points `V(𝒪_v)`. For `K = ℚ` this is the
`V(𝔸_f)` of the sources, with `𝔸_f = FiniteAdeleRing ℤ ℚ`.
See more: Milne, *Introduction to Shimura varieties*, p. 43, prose.
See more: Clay Math. Proc. 4 (Harmonic analysis, the trace formula, and Shimura varieties), §4,
unnumbered, p. 296.
Catalogue: nt-def-finite-adelic-points-of-an-affine-q-variety. -/
abbrev FiniteAdelicPoints {ι : Type*} (x : ι → A) : Type _ :=
  Πʳ v : HeightOneSpectrum R, [A →ₐ[K] v.adicCompletion K, v.adicIntegralPoints R K x]

end AdelicPoints

end IsDedekindDomain

namespace Matrix.GeneralLinearGroup.AlgebraicSubgroup

variable {n : ℕ} (G : AlgebraicSubgroup n)

/-- `K ⊆ G(𝔸_f)` is a basic compact open subgroup: it is cut out of `G(𝔸_f)` by a condition
`k_v ∈ K_v ⊆ GL_n(ℤ_v)` at each prime separately, and that condition is a congruence condition,
i.e. `K` contains `K(N) = {k ∈ G(Ẑ) | k ≡ 1 mod N}` for some `N ≥ 1` (so `K_v ⊇ G(ℤ_v)` for
`v ∤ N`). `G(ℚ) ∩ K` is then the congruence subgroup of `G(ℚ)` defined by the same conditions.
See more: Milne, *Introduction to Shimura varieties*, p. 44, Aside.
Catalogue: nt-def-basic-compact-open-subgroup. -/
def IsBasicCompactOpen (K : Subgroup (GL (Fin n) (FiniteAdeleRing ℤ ℚ))) : Prop :=
  ∃ (N : ℕ) (Kloc : ∀ v : HeightOneSpectrum ℤ, Subgroup (GL (Fin n) (v.adicCompletionIntegers ℚ))),
    N ≠ 0 ∧ G.adelicPrincipalCongruenceSubgroup N ≤ K ∧
      K = G.points (FiniteAdeleRing ℤ ℚ) ⊓
        (⨅ v, (Kloc v).comap (Matrix.GeneralLinearGroup.map
          (Pi.evalRingHom (fun w : HeightOneSpectrum ℤ => w.adicCompletionIntegers ℚ) v))).map
          (Matrix.GeneralLinearGroup.map (FiniteAdeleRing.structureRingHom ℤ ℚ))

end Matrix.GeneralLinearGroup.AlgebraicSubgroup

end
