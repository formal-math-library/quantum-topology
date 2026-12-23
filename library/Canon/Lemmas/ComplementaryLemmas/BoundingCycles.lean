/-
Finitely supported singular cycles bound when the singular homology vanishes.
-/
import Canon.AlgebraicTopology.SingularHomology.Chains
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Topology.ThreeManifold.HomologySphere.Surgery
import Canon.Topology.ThreeManifold.SphereOrientation
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Bounding cycles

The integral singular chains of `TopCat.SingularChain` are finitely supported functions on the
singular simplices.  They form the singular chain complex of Mathlib (`chainEquiv`, `chainEquiv_d`),
so where the homology of that complex vanishes every cycle is a boundary
(`ker_singularBoundary_le_range`).  In particular the round three-sphere is an
`IntegralHomologySphere` (`ComplementaryLemmas.BentCircle.sphere`).
-/

noncomputable section

open CategoryTheory Limits Simplicial AlgebraicTopology

namespace ComplementaryLemmas.BentCircle

variable (X : TopCat.{0})

/-- The singular chain complex of Mathlib, with integral coefficients. -/
abbrev chains : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  SSet.chainComplex (TopCat.toSSet.obj X) (ModuleCat.of ℤ ℤ)

/-- The map from finitely supported chains that takes a simplex to its generator. -/
def toChains (n : ℕ) : X.SingularChain n →ₗ[ℤ] (chains X).X n :=
  Finsupp.linearCombination ℤ fun σ =>
    ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom 1

theorem toChains_single {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    toChains X n (Finsupp.single σ 1) =
      ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom 1 :=
  (Finsupp.linearCombination_single ℤ (1 : ℤ) σ).trans
    (((chains X).X n).isModule.toMulAction.one_smul _)

/-- The map back from the chains of the singular chain complex. -/
def ofChains (n : ℕ) : (chains X).X n ⟶ ModuleCat.of ℤ (X.SingularChain n) :=
  Cofan.IsColimit.desc ((TopCat.toSSet.obj X).isColimitChainComplexXCofan _ n) fun σ =>
    ModuleCat.ofHom (Finsupp.lsingle σ)

theorem ofChains_apply {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (ofChains X n).hom (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom 1) =
      Finsupp.single σ 1 := by
  have h := Cofan.IsColimit.fac
    ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of ℤ ℤ) n)
    (fun τ => ModuleCat.ofHom (Finsupp.lsingle (R := ℤ) (M := ℤ) τ)) σ
  exact congrArg (fun f => f.hom (1 : ℤ)) h

/-- Finitely supported chains are the chains of the singular chain complex. -/
def chainEquiv (n : ℕ) : X.SingularChain n ≃ₗ[ℤ] (chains X).X n :=
  LinearEquiv.ofLinearMap (toChains X n) (ofChains X n).hom
    (congrArg ModuleCat.Hom.hom (show ofChains X n ≫ ModuleCat.ofHom (toChains X n) = 𝟙 _ from
      Cofan.IsColimit.hom_ext ((TopCat.toSSet.obj X).isColimitChainComplexXCofan _ n) _ _ fun σ =>
        ModuleCat.hom_ext (LinearMap.ext_ring
          ((congrArg (toChains X n) (ofChains_apply X σ)).trans (toChains_single X σ)))))
    (Finsupp.lhom_ext' fun σ => LinearMap.ext_ring
      ((congrArg (ofChains X n).hom (toChains_single X σ)).trans (ofChains_apply X σ)))

/-- The comparison commutes with the boundaries. -/
theorem chainEquiv_d (n : ℕ) (c : X.SingularChain (n + 1)) :
    ((chains X).d (n + 1) n).hom (chainEquiv X (n + 1) c) =
      chainEquiv X n (X.singularBoundary n c) := by
  have h : ((chains X).d (n + 1) n).hom ∘ₗ toChains X (n + 1) =
      toChains X n ∘ₗ X.singularBoundary n := by
    refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
    have h := congrArg (fun f => f.hom (1 : ℤ))
      (SSet.ιChainComplex_d (TopCat.toSSet.obj X) (ModuleCat.of ℤ ℤ) σ)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
      ModuleCat.hom_zsmul] at h
    refine ((congrArg ((chains X).d (n + 1) n).hom (toChains_single X σ)).trans h).trans ?_
    refine Eq.trans ?_ (congrArg (toChains X n)
      ((Finsupp.linearCombination_single ℤ (1 : ℤ) σ).trans (one_smul ℤ _))).symm
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    exact congrArg (((-1 : ℤ) ^ (i : ℕ)) • ·) (toChains_single X _).symm
  exact LinearMap.congr_fun h c

/-- Where the singular homology vanishes every finitely supported cycle is a boundary. -/
theorem ker_singularBoundary_le_range {k : ℕ} (h : IsZero ((chains X).homology (k + 1))) :
    LinearMap.ker (X.singularBoundary k) ≤ LinearMap.range (X.singularBoundary (k + 1)) := by
  intro c hc
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff' _
    (k + 2) (k + 1) k (ChainComplex.prev ℕ _) (ChainComplex.next_nat_succ k),
    ShortComplex.moduleCat_exact_iff] at h
  obtain ⟨b, hb⟩ : ∃ b : (chains X).X (k + 2),
      ((chains X).d (k + 2) (k + 1)).hom b = chainEquiv X (k + 1) c := by
    refine h (chainEquiv X (k + 1) c) ((chainEquiv_d X k c).trans ?_)
    rw [LinearMap.mem_ker.1 hc]
    exact map_zero _
  obtain ⟨a, rfl⟩ := (chainEquiv X (k + 2)).surjective b
  exact ⟨a, (chainEquiv X (k + 1)).injective ((chainEquiv_d X (k + 1) a).symm.trans hb)⟩

/-- The round three-sphere, with its orientation, is an integral homology sphere. -/
def sphere : IntegralHomologySphere where
  carrier := ThreeSphere.S3
  connectedSpace := Subtype.connectedSpace (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace]; norm_num) 0 zero_le_one)
  orientation := ThreeSphere.orientation
  h₁ := ker_singularBoundary_le_range _
    (isZero_singularHomologyFunctor_sphere (d := 3) (by norm_num) (by norm_num))

end ComplementaryLemmas.BentCircle
