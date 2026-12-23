/-
Mapping classes preserve the Goldman pairing.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Orientation
import Canon.Lemmas.Goldman.Ergodicity.MappingClass
import Canon.Surface.DehnNielsenBaer

/-!
# Mapping classes preserve the Goldman pairing

An orientation-preserving homeomorphism of a closed surface acts as the identity on the second
homology of the fundamental group, so the automorphisms in its outer class keep the cup pairing of
cocycles on a representative of the fundamental class.

## Main results

* `Goldman.IsFundamentalGroupCycle.mapDomain_sub_mem_boundaries₂`: the class of the chain is fixed.
* `Goldman.IsFundamentalGroupCycle.cupPairing_mappingClass`: the pairing is preserved.
-/

open CategoryTheory groupHomology
open Homeomorph (MappingClassGroup)
open scoped Manifold ContDiff

universe u

noncomputable section

namespace Goldman

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] {oS : Manifold.Orientation (𝓡 2) S} {g : ℕ}
  {x : S} {c : FundamentalGroup.Concat S x × FundamentalGroup.Concat S x →₀ ℤ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- Each automorphism in the outer class of a homeomorphism is induced along some path. -/
theorem exists_mulAutFundamentalGroup_eq (f : S ≃ₜ S) (α : MulAut (FundamentalGroup.Concat S x))
    (hα : MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk α) :
    ∃ γ : Path (f x) x, α = f.mulAutFundamentalGroup γ := by
  let γ₀ : Path (f x) x := PathConnectedSpace.somePath _ _
  have h : (QuotientGroup.mk (f.mulAutFundamentalGroup γ₀) :
      MulAut (FundamentalGroup.Concat S x) ⧸ (MulAut.conj : _ →* _).range) = QuotientGroup.mk α :=
    (Homeomorph.toOuterMulAut_eq_mk x f γ₀).symm.trans hα
  have hn : (MulAut.conj : _ →* MulAut (FundamentalGroup.Concat S x)).range.Normal :=
    inferInstance
  obtain ⟨y, hy⟩ := hn.mem_comm (QuotientGroup.eq.1 h)
  obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y.unop)
  obtain rfl : FundamentalGroup.Concat.mk a = y := by rw [FundamentalGroup.Concat.mk, ha]; rfl
  refine ⟨γ₀.trans a.symm, ?_⟩
  rw [f.mulAutFundamentalGroup_change_path (γ₀.trans a.symm) γ₀,
    show FundamentalGroup.Concat.mk ((γ₀.trans a.symm).symm.trans γ₀) =
      FundamentalGroup.Concat.mk a from Homeomorph.concatMk_eq_concatMk (by
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.symm_trans_eq, Path.Homotopic.Quotient.symm_symm_eq,
          Path.Homotopic.Quotient.trans_assoc]; simp), hy]
  group

omit [PathConnectedSpace S] in
/-- A representative of the fundamental class is a cycle of the bar complex. -/
theorem IsFundamentalGroupCycle.mem_cycles₂ (hS : Surface.IsOfType S g 0 0)
    (hc : IsFundamentalGroupCycle oS x c) :
    c ∈ cycles₂ (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ) := by
  show d₂₁ (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ) c = 0
  have he : (d₂₁ (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ)).hom =
      Finsupp.linearCombination ℤ fun ab : _ × _ => Finsupp.single ab.1 (1 : ℤ) +
        Finsupp.single ab.2 1 - Finsupp.single (ab.1 * ab.2) 1 := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
      one_smul]
    erw [d₂₁_single]
    simp only [Representation.isTrivial_apply]
    abel
  exact (LinearMap.congr_fun he c).trans
    (hc.linearCombination_coboundary oS hS fun a => Finsupp.single a (1 : ℤ))

/-- An orientation-preserving homeomorphism fixes the class of a representative of the
fundamental class. -/
theorem IsFundamentalGroupCycle.mapDomain_sub_mem_boundaries₂ (hS : Surface.IsOfType S g 0 0)
    (hc : IsFundamentalGroupCycle oS x c) (f : S ≃ₜ S) (hf : oS.HomeomorphPreserves oS f)
    (γ : Path (f x) x) :
    Finsupp.mapDomain (fun ab => (f.mulAutFundamentalGroup γ ab.1,
        f.mulAutFundamentalGroup γ ab.2)) c - c ∈
      boundaries₂ (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ) := by
  let α := (f.mulAutFundamentalGroup γ).toMonoidHom
  have he : (chainsMap₂ α (trivialResHom α)).hom =
      Finsupp.lmapDomain ℤ ℤ fun ab => (α ab.1, α ab.2) := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp [trivialResHom, Prod.map]
  let z : cycles₂ (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ) := ⟨c, hc.mem_cycles₂ hS⟩
  have h := (mapCycles₂_comp_H2π_eq_iff _).2
    ((⟨oS, hS⟩ : Surface.ClosedOriented S g).map_secondHomology_eq_id f γ hf)
  have hz := (H2π_eq_iff _ _).1 (congr($(h) z))
  exact (congrArg (fun w : _ × _ →₀ ℤ => w - c ∈
    boundaries₂ (Rep.trivial ℤ (FundamentalGroup.Concat S x) ℤ)) (LinearMap.congr_fun he c)).mp hz

/-- **Mapping classes preserve the Goldman pairing of cocycles.** -/
theorem IsFundamentalGroupCycle.cupPairing_mappingClass (hS : Surface.IsOfType S g 0 0)
    (hc : IsFundamentalGroupCycle oS x c) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hinv : ∀ (h : G) X Y, B (LieGroup.adRepresentation 𝓘(ℝ, E) G h X)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G h Y) = B X Y)
    (f : S ≃ₜ S) (hf : oS.HomeomorphPreserves oS f)
    (α : MulAut (FundamentalGroup.Concat S x))
    (hα : MappingClassGroup.toOuterMulAut x (MappingClassGroup.mk f) = QuotientGroup.mk α)
    (φ : FundamentalGroup.Concat S x →* G)
    (u v : groupCohomology.cocycles₁
      (Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, E) G).comp φ))) :
    cupPairing 𝓘(ℝ, E) B (φ.comp (α⁻¹ : MulAut _).toMonoidHom) c
        (fun γ => u ((α⁻¹ : MulAut _) γ)) (fun γ => v ((α⁻¹ : MulAut _) γ)) =
      cupPairing 𝓘(ℝ, E) B φ c u v := by
  obtain ⟨γ, rfl⟩ := exists_mulAutFundamentalGroup_eq f α hα
  exact cupPairing_comp_symm 𝓘(ℝ, E) hinv _ (hc.mapDomain_sub_mem_boundaries₂ hS f hf γ)
    ((groupCohomology.mem_cocycles₁_iff u.1).1 u.2) ((groupCohomology.mem_cocycles₁_iff v.1).1 v.2)

end Goldman
