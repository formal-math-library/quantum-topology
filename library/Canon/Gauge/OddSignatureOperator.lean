/-
The odd signature operator of a connection on a closed oriented Riemannian three-manifold.
-/
import Canon.Gauge.TwistedCohomology
import Canon.Manifold.HodgeStar

/-!
# The odd signature operator of a connection

Let `M` be a closed oriented Riemannian three-manifold and `A` a connection on the trivial
principal `G`-bundle over `M`, where `G` is a submonoid of a finite-dimensional real algebra, for
instance a group of matrices, with Lie algebra `𝔤` (`Gauge.Connection`): a one-form on `M` with
values in `𝔤`.  With the Hodge star `⋆` of the metric and the orientation and the covariant
derivative `d_A f = df + [A, f]`, the forms of odd degree with values in `𝔤` carry the operator
with the rows `(⋆d_A, -d_A⋆)` and `(d_A⋆, 0)`,

  `(a, b) ↦ (⋆d_A a - d_A ⋆b, d_A ⋆a)`,

for a one-form `a` and a three-form `b`.  It is the operator whose eigenvalues are counted by the
spectral flow of a connection (`Gauge.IsSpectralFlow`).

## Main definitions

* `Gauge.oddSignatureOperator A g o`: the odd signature operator of the connection `A`, for the
  Riemannian metric `g` and the orientation `o`, as a partially defined linear operator on pairs
  of a one-form and a three-form.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The **odd signature operator** of a connection `A` on the trivial principal `G`-bundle over
the closed oriented Riemannian three-manifold `M`, with Riemannian metric `g` and orientation
`o`: the operator

  `(a, b) ↦ (⋆d_A a - d_A ⋆b, d_A ⋆a)`

on pairs of a one-form `a` and a three-form `b` on `M` with values in the Lie algebra `𝔤` of
`G`, that is, the operator on `Ω¹(M; 𝔤) ⊕ Ω³(M; 𝔤)` with the rows `(⋆d_A, -d_A⋆)` and
`(d_A⋆, 0)`.  Here `⋆` is the Hodge star of `g` and `o` (`Manifold.hodgeStar`), which takes
forms of degree `k` to forms of degree `3 - k`, and `d_A f = df + [A, f]` is the covariant
derivative of `A` (`Gauge.Connection.covariantExtDeriv`), in which the bracket combines the
wedge product of forms with the commutator of matrices.

The manifold `M` is compact and Hausdorff and is modelled on `ℝ³`, so it is a three-manifold
without boundary; `G` is a set of matrices closed under products, a submonoid of a
finite-dimensional real algebra `𝔸`, and a connection is a smooth one-form with values in `𝔤`.
Only the Lie algebra of `G` enters, and by Ado's theorem every real Lie algebra of finite
dimension is a Lie algebra of matrices.  The operator is a partially defined linear operator on
pairs of forms with values in `𝔸`.  Its domain consists of the pairs `(a, b)` of smooth forms
with values in `𝔤` whose Hodge duals, the two-form `⋆a` and the function `⋆b`, are smooth forms
with values in `𝔤` too.

See more: ohtsuki-problems-invariants p.103; ohtsuki-problems-invariants p.103
Convention: `G` is a submonoid of a finite-dimensional real algebra, as in `Gauge.Connection`; only its Lie algebra enters, and every real Lie algebra of finite dimension is one of matrices (Ado's theorem). Domain: pairs of smooth forms with values in the Lie algebra whose Hodge duals are such forms. -/
def oddSignatureOperator [T2Space M] [CompactSpace M] [FiniteDimensional ℝ 𝔸]
    (A : Connection (𝓡 3) M G)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (o : Manifold.Orientation (𝓡 3) M) :
    (((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] 𝔸) ×
        ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] 𝔸)) →ₗ.[ℝ]
      (((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] 𝔸) ×
        ((x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] 𝔸)) where
  domain :=
    ((lieAlgebraForms (𝓡 3) M G 1).prod (lieAlgebraForms (𝓡 3) M G 3)) ⊓
      ((lieAlgebraForms (𝓡 3) M G 2).prod (lieAlgebraForms (𝓡 3) M G 0)).comap
        ((Manifold.hodgeStar g o 2).prodMap (Manifold.hodgeStar g o 0))
  toFun :=
    { toFun := fun p =>
        (Manifold.hodgeStar g o 1 (A.covariantExtDeriv p.1.1) -
            A.covariantExtDeriv (Manifold.hodgeStar g o 0 p.1.2),
          A.covariantExtDeriv (Manifold.hodgeStar g o 2 p.1.1))
      map_add' := fun p q => by
        have h1 := (A.covariantExtDerivLinear 1).map_add ⟨p.1.1, p.2.1.1⟩ ⟨q.1.1, q.2.1.1⟩
        have h2 := (A.covariantExtDerivLinear 2).map_add ⟨_, p.2.2.1⟩ ⟨_, q.2.2.1⟩
        have h0 := (A.covariantExtDerivLinear 0).map_add ⟨_, p.2.2.2⟩ ⟨_, q.2.2.2⟩
        simp only [Connection.covariantExtDerivLinear, LinearMap.coe_mk, AddHom.coe_mk,
          AddMemClass.mk_add_mk, LinearMap.prodMap_apply] at h1 h2 h0
        simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, map_add, h1, h2, h0,
          Prod.mk_add_mk]
        congr 1
        abel
      map_smul' := fun c p => by
        have h1 := (A.covariantExtDerivLinear 1).map_smul c ⟨p.1.1, p.2.1.1⟩
        have h2 := (A.covariantExtDerivLinear 2).map_smul c ⟨_, p.2.2.1⟩
        have h0 := (A.covariantExtDerivLinear 0).map_smul c ⟨_, p.2.2.2⟩
        simp only [Connection.covariantExtDerivLinear, LinearMap.coe_mk, AddHom.coe_mk,
          SetLike.mk_smul_mk, LinearMap.prodMap_apply] at h1 h2 h0
        simp only [Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, map_smul, h1, h2, h0,
          RingHom.id_apply, Prod.smul_mk, smul_sub] }

end Gauge
