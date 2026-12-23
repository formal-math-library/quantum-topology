/-
Smooth singular chains under smooth maps and their underlying singular chains.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.Geometry.Manifold.SmoothSingularChains
import Canon.Lemmas.Geometry.Manifold.SmoothSingularCycles

/-!
# Smooth singular chains under smooth maps

A smooth map `f : M → N` carries a smooth singular simplex `σ` of `M` to the smooth singular
simplex `f ∘ σ` of `N`, and this gives a map of chains that commutes with the boundary. A smooth
singular simplex is continuous, so a smooth singular chain is in particular a singular chain, and
this too commutes with the boundary.

## Main definitions

* `Manifold.SmoothSimplex.map`: the composite of a smooth singular simplex with a smooth map.
* `Manifold.pushChain`: the map of smooth singular chains induced by a smooth map.
* `Manifold.toSingularChain`: a smooth singular chain as a singular chain.
-/

open CategoryTheory Simplicial Opposite
open scoped Manifold ContDiff

universe u v

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type v} [TopologicalSpace N] [ChartedSpace H' N]

namespace SmoothSimplex

/-- The composite `f ∘ σ` of a smooth singular simplex `σ` with a smooth map `f`. -/
def map {f : M → N} (hf : ContMDiff I J ∞ f) {k : ℕ} (σ : SmoothSimplex I M k) :
    SmoothSimplex J N k :=
  ⟨f ∘ σ.1, by
    obtain ⟨U, g, hU, hsub, hg, hσ⟩ := σ.2
    exact ⟨U, f ∘ g, hU, hsub, hf.comp_contMDiffOn hg, fun x => congrArg f (hσ x)⟩⟩

/-- The value of `f ∘ σ` at a point of the standard simplex. -/
theorem map_apply {f : M → N} (hf : ContMDiff I J ∞ f) {k : ℕ} (σ : SmoothSimplex I M k)
    (x : stdSimplex ℝ (Fin (k + 1))) : (σ.map hf).1 x = f (σ.1 x) :=
  rfl

/-- Taking faces commutes with composition with a smooth map. -/
theorem map_comap {f : M → N} (hf : ContMDiff I J ∞ f) {k m : ℕ}
    (p : Fin (m + 1) → Fin (k + 1)) (σ : SmoothSimplex I M k) :
    (σ.map hf).comap p = (σ.comap p).map hf :=
  rfl

/-- A smooth singular simplex is continuous. -/
theorem continuous {k : ℕ} (σ : SmoothSimplex I M k) : Continuous σ.1 := by
  obtain ⟨U, g, -, hsub, hg, hσ⟩ := σ.2
  have h : Continuous fun x : stdSimplex ℝ (Fin (k + 1)) => g x.1 :=
    hg.continuousOn.comp_continuous continuous_subtype_val fun x => hsub x.2
  exact h.congr hσ

/-- A smooth singular simplex as a singular simplex. -/
def toSingular {k : ℕ} (σ : SmoothSimplex I M k) : (TopCat.toSSet.obj (TopCat.of M)) _⦋k⦌ :=
  ((TopCat.of M).toSSetObjEquiv (op ⦋k⦌)).symm ⟨σ.1, σ.continuous⟩

/-- The singular simplex underlying `σ` takes the values of `σ`. -/
theorem toSingular_apply {k : ℕ} (σ : SmoothSimplex I M k) (x : stdSimplex ℝ (Fin (k + 1))) :
    (TopCat.of M).toSSetObjEquiv (op ⦋k⦌) σ.toSingular x = σ.1 x := by
  rw [toSingular, Equiv.apply_symm_apply]
  rfl

/-- The faces of the singular simplex underlying `σ` underlie the faces of `σ`. -/
theorem δ_toSingular {k : ℕ} (σ : SmoothSimplex I M (k + 1)) (i : Fin (k + 2)) :
    (TopCat.toSSet.obj (TopCat.of M)).δ i σ.toSingular = (σ.comap i.succAbove).toSingular := by
  apply ((TopCat.of M).toSSetObjEquiv (op ⦋k⦌)).injective
  refine ContinuousMap.ext fun x => ?_
  rw [toSingular_apply]
  change (TopCat.of M).toSSetObjEquiv _ σ.toSingular (stdSimplex.map i.succAbove x) = _
  rw [toSingular_apply]
  rfl

end SmoothSimplex

/-- The map of smooth singular chains induced by a smooth map `f`: a simplex `σ` goes to
`f ∘ σ`. -/
def pushChain {f : M → N} (hf : ContMDiff I J ∞ f) (k : ℕ) :
    (SmoothSimplex I M k →₀ ℤ) →ₗ[ℤ] (SmoothSimplex J N k →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (SmoothSimplex.map hf)

/-- The chain map induced by a smooth map on a single simplex. -/
theorem pushChain_single {f : M → N} (hf : ContMDiff I J ∞ f) {k : ℕ} (σ : SmoothSimplex I M k)
    (n : ℤ) : pushChain hf k (Finsupp.single σ n) = Finsupp.single (σ.map hf) n :=
  Finsupp.mapDomain_single

/-- A smooth singular chain as a singular chain. -/
def toSingularChain (k : ℕ) :
    (SmoothSimplex I M k →₀ ℤ) →ₗ[ℤ] AlgebraicTopology.singularChain M k :=
  Finsupp.lmapDomain ℤ ℤ SmoothSimplex.toSingular

/-- The singular chain underlying a multiple of a single simplex. -/
theorem toSingularChain_single {k : ℕ} (σ : SmoothSimplex I M k) (n : ℤ) :
    toSingularChain k (Finsupp.single σ n) = Finsupp.single σ.toSingular n :=
  Finsupp.mapDomain_single

/-- The boundary `∂ : C_{k+1}(M) → C_k(M)` of smooth singular chains: the differential of
`Manifold.smoothSingularChainComplex`. -/
def chainBoundary [IsManifold I ∞ M] (k : ℕ) :
    (SmoothSimplex I M (k + 1) →₀ ℤ) →ₗ[ℤ] (SmoothSimplex I M k →₀ ℤ) :=
  ((smoothSingularChainComplex I M).d (k + 1) k).hom

/-- The boundary of a smooth singular simplex is the alternating sum of its faces. -/
theorem chainBoundary_single [IsManifold I ∞ M] (k : ℕ) (σ : SmoothSimplex I M (k + 1)) :
    chainBoundary k (Finsupp.single σ 1) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ.comap i.succAbove) (1 : ℤ) :=
  smoothSingularChainComplex.d_hom_single I M k σ

/-- The boundary of smooth singular chains is natural in smooth maps. -/
theorem chainBoundary_pushChain [IsManifold I ∞ M] [IsManifold J ∞ N] {f : M → N}
    (hf : ContMDiff I J ∞ f) (k : ℕ) (c : SmoothSimplex I M (k + 1) →₀ ℤ) :
    chainBoundary k (pushChain hf (k + 1) c) = pushChain hf k (chainBoundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, map_add, hc, hd, map_add]
  | single σ n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul,
      map_smul, pushChain_single]
    refine congrArg (n • ·) ?_
    rw [chainBoundary_single, chainBoundary_single, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, pushChain_single, SmoothSimplex.map_comap]

/-- The boundary of smooth singular chains is that of the underlying singular chains. -/
theorem singularChainBoundary_toSingularChain [IsManifold I ∞ M] (k : ℕ)
    (c : SmoothSimplex I M (k + 1) →₀ ℤ) :
    AlgebraicTopology.singularChainBoundary M (k + 1) (toSingularChain (k + 1) c) =
      toSingularChain k (chainBoundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp only [map_add]
    exact congrArg₂ (· + ·) hc hd
  | single σ n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul,
      map_smul, toSingularChain_single]
    refine congrArg (n • ·) ?_
    rw [chainBoundary_single, map_sum]
    simp only [AlgebraicTopology.singularChainBoundary, LinearMap.sum_apply, LinearMap.smul_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_smul, toSingularChain_single,
      SmoothSimplex.δ_toSingular]

end Manifold
