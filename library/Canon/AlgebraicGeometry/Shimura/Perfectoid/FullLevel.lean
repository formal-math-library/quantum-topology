import Canon.AlgebraicGeometry.Shimura.Perfectoid.AnticanonicalTower
import Canon.AlgebraicGeometry.Shimura.AutomorphicBundle
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Trace.Defs

noncomputable section
open TensorProduct

namespace SiegelModularVariety

variable {G : Type*} [AddCommGroup G]

/-- The characteristic-`p` quotient `D'_m = A'(ε)[p^m]/C'_m` over `X'(ε)`, fibrewise: the quotient
of `A[p^m]` by the canonical subgroup `C'_m` (intersected with `A[p^m]`).
See more: scholze-torsion-locally-symmetric, p. 49, prose.
Catalogue: nt-def-the-characteristic-p-quotient-d-m-a-p-m-c-m-over-x. -/
abbrev TiltedLevelQuotient (p m : ℕ) (C : AddSubgroup G) : Type _ :=
  AddSubgroup.torsionBy G ((p : ℤ) ^ m) ⧸ C.addSubgroupOf (AddSubgroup.torsionBy G ((p : ℤ) ^ m))

/-- `Y*_m = X*_{Γ₁(p^m)}(ε)^a → X*_{Γ₀(p^m)}(ε)^a` away from the boundary, fibrewise over a point
with `A[p^m] ⊆ G`, Weil pairing `e` and canonical subgroup `C`: pairs of an anticanonical
`Γ₀(p^m)`-structure `D` and a `Γ₁(p^m)`-structure on it, an isomorphism `D ≅ (ℤ/p^m)^g`; the
projection is `Sigma.fst`.
See more: scholze-torsion-locally-symmetric, p. 50, prose.
Catalogue: nt-def-the-characteristic-0-anticanonical-type-tower-y-m-x-1-p-m-a. -/
def AnticanonicalGammaOneFibre (p g m : ℕ) (e : G →+ G →+ ZMod (p ^ m)) (C : AddSubgroup G) :
    Type _ :=
  Σ D : anticanonicalLocus p g m e C, GammaOneLevel p g m D.1

/-- The fibre of `X'_{Γ₁(p^m)}(ε) → X'*` over a chart point `f : Spf S → X'*` (`ω` trivialised,
`ha` the Hasse invariant, `ε.τ = t^ε`) with `A[p^m] ⊆ G` and canonical subgroup `C`: a section `u`
with `u · Ha = t^ε` (the point lies in `X'(ε)`) and an isomorphism `D'_m ≅ (ℤ/p^m)^g`.
See more: scholze-torsion-locally-symmetric, p. 50, prose.
Catalogue: nt-def-the-characteristic-p-1-p-m-level-strict-neighborhood-x-1-p-m. -/
def TiltedGammaOneFibre {S : Type*} [CommRing S] {t : S} (ha : S) (ε : TiltedStrictNbhdParam t)
    (p g m : ℕ) (C : AddSubgroup G) : Type _ :=
  tiltedStrictNbhdPoints ha ε × GammaOneLevel p g m (TiltedLevelQuotient p m C)

/-- The boundary `Z'*_{Γ₁(p^m)}(ε) ⊆ X'*_{Γ₁(p^m)}(ε)` on charts: for `f : S → S₁` a chart of
`X'*_{Γ₁(p^m)}(ε) → X'*(ε)` and `J ⊆ S` the ideal of the boundary `Z'*(ε)`, the pullback
`V(J S₁) ⊆ Spec S₁`.
See more: scholze-torsion-locally-symmetric, p. 50, prose.
Catalogue: nt-def-the-characteristic-p-1-p-m-level-strict-neighborhood-x-1-p-m. -/
def tiltedGammaOneBoundary {S S₁ : Type*} [CommRing S] [CommRing S₁] (f : S →+* S₁)
    (J : Ideal S) : Set (PrimeSpectrum S₁) :=
  PrimeSpectrum.zeroLocus (J.map f : Set S₁)

end SiegelModularVariety

namespace ShimuraVariety

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- The ideal sheaf `I ⊆ O` of the boundary `Z ⊆ X*_{K^p}` on an affinoid chart with ring `A`,
`Z` a closed subset of the chart: the functions vanishing on `Z` (the reduced boundary).
See more: scholze-torsion-locally-symmetric, p. 69, prose.
Catalogue: nt-def-ideal-sheaf-of-the-boundary-of-x-k-p-and-its-integral-versio. -/
def boundaryIdeal (Z : Set (PrimeSpectrum A)) : Ideal A :=
  PrimeSpectrum.vanishingIdeal Z

/-- The integral version `I⁺ = I ∩ O⁺` on a chart `(A, A⁺)`, as an ideal of `A⁺`.
See more: scholze-torsion-locally-symmetric, p. 69, prose.
Catalogue: nt-def-ideal-sheaf-of-the-boundary-of-x-k-p-and-its-integral-versio. -/
def integralBoundaryIdeal (Aplus : Subring A) (Z : Set (PrimeSpectrum A)) : Ideal Aplus :=
  Ideal.comap Aplus.subtype (boundaryIdeal Z)

/-- The trace `tr : π_* O⁺/p^n → O⁺/p^n` along the finite étale `X*_{K^p_1} \ Z → X*_{K^p_2} \ Z`,
on a chart `Spa (B, B⁺) → Spa (A, A⁺)` small enough that `B` is free over `A` (finite étale is
Zariski-locally free): `tr_{B/A}`, which maps `B⁺` (the integral closure of `A⁺`) into `A⁺`
(hypothesis `h`), reduced mod `p^n`. The source's map is its almostification.
See more: scholze-torsion-locally-symmetric, p. 69-70, prose.
Catalogue: nt-con-trace-map-for-the-finite-tale-projection-between-boundary-co. -/
def integralTraceModPow [Module.Free A B] [Module.Finite A B] (Aplus : Subring A)
    (Bplus : Subring B) (h : ∀ b ∈ Bplus, Algebra.trace A B b ∈ Aplus) (p n : ℕ) :
    Bplus ⧸ (Ideal.span {(p : Bplus) ^ n}).toAddSubgroup →+
      Aplus ⧸ (Ideal.span {(p : Aplus) ^ n}).toAddSubgroup :=
  QuotientAddGroup.map _ _
    { toFun := fun b => ⟨Algebra.trace A B b, h b b.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
    fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      refine Ideal.mem_span_singleton'.2 ⟨⟨_, h c c.2⟩, Subtype.ext ?_⟩
      have e : ((p : B) ^ n) = algebraMap A B ((p : A) ^ n) := by simp
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Subring.coe_mul, SubmonoidClass.coe_pow,
        SubringClass.coe_natCast, e, ← Algebra.smul_def, mul_comm _ (algebraMap A B _)]
      rw [map_smul, smul_eq_mul, mul_comm]

/-- The trace `tr : π_* O → O` along a finite, generically étale `π_{K₁/K₂}`, on a chart
`Spec B → Spec A` with `A` a normal domain (connected chart), `B` finite over `A` and `K = Frac A`:
`b ↦ tr_{(K ⊗ B)/K}` of `1 ⊗ b` (no freeness of `B` over `A` is assumed; finiteness makes `K ⊗ B`
finite-dimensional over `K`). Restricted to `I`, `O⁺`, `I⁺` it gives the other three traces
(Lemma IV.3.2: the images lie in `A`, `I`, `A⁺`, `I⁺`).
See more: scholze-torsion-locally-symmetric, p. 73, prose, following Lemma IV.3.2.
Catalogue: nt-con-trace-maps-on-structure-and-boundary-ideal-sheaves-along-the. -/
def genericTrace (A B : Type*) [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    [Module.Finite A B] : B →ₗ[A] FractionRing A :=
  ((Algebra.trace (FractionRing A) (FractionRing A ⊗[A] B)).restrictScalars A).comp
    Algebra.TensorProduct.includeRight.toLinearMap

variable {C ι : Type*} [Field C] {R : ι → Type*} [∀ i, CommRing (R i)] [∀ i, Algebra C (R i)]
  {R₂ : ι → ι → Type*} [∀ i j, CommRing (R₂ i j)] [∀ i j, Algebra C (R₂ i j)]

/-- `p`-adic automorphic forms of weight `k`, `H⁰(X*_K, ω_K^{⊗k})` over the `p`-adic field `C`,
as Čech sections on an affinoid cover `(U_i)` trivialising `ω_K`: `R i = O(U_i)`, `R₂ i j =
O(U_i ∩ U_j)` with restrictions `l`, `r`, transition functions `g i j`; the tuples `(f_i)` with
`f_i = g_{ij}^k f_j` on `U_i ∩ U_j`.
See more: scholze-torsion-locally-symmetric, p. 65, prose.
Catalogue: nt-def-p-adic-automorphic-forms. -/
def pAdicAutomorphicForms (l : ∀ i j, R i →ₐ[C] R₂ i j) (r : ∀ i j, R j →ₐ[C] R₂ i j)
    (g : ∀ i j, (R₂ i j)ˣ) (k : ℕ) : Submodule C (∀ i, R i) :=
  ⨅ (i) (j), LinearMap.ker ((l i j).toLinearMap ∘ₗ LinearMap.proj i -
    LinearMap.mulLeft C ((g i j : R₂ i j) ^ k) ∘ₗ (r i j).toLinearMap ∘ₗ LinearMap.proj j)

/-- Overconvergent sections on an affinoid `U ⊆ X*_K` (e.g. the ordinary locus) of `ω_K^{⊗k}` or
another automorphic vector bundle, with sections `M` over `U`: given a cofinal decreasing sequence
of strict neighbourhoods `U_n` of `U` with sections `N n` and restrictions `res n`, the sections
over `U` extending to some `U_n`.
See more: scholze-torsion-locally-symmetric, p. 66, prose.
Catalogue: nt-def-overconvergent-p-adic-automorphic-forms. -/
def overconvergentForms {M : Type*} [AddCommGroup M] [Module C M] {N : ℕ → Type*}
    [∀ n, AddCommGroup (N n)] [∀ n, Module C (N n)] (res : ∀ n, N n →ₗ[C] M) : Submodule C M :=
  ⨆ n, LinearMap.range (res n)

end ShimuraVariety
