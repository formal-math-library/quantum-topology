/-
The two cellular chain complexes of a CW complex in this library are isomorphic.
-/
import Canon.AlgebraicTopology.CellularChain
import Canon.AlgebraicTopology.CellularHomology.Comparison
import Canon.Lemmas.CWComplex.CellularBasis

/-!
# The two forms of the cellular chain complex of a CW complex

The library has the cellular chain complex of a (relative) CW complex `C` in two forms.

* `Topology.RelCWComplex.cellularChainComplex R C` is built from the pairs of consecutive skeleta
  as objects of `TopPair` and from singular chains with coefficient module `R`.
* `Topology.RelCWComplex.cellularChainComplexB R p C` is built from the preimages of the skeleta
  under a map `p`, as subsets of the total space, and from singular chains with coefficient
  module `ULift R`.

For `p` the identity the two complexes are isomorphic
(`Topology.RelCWComplex.cellularChainComplexBIso`): the isomorphism `ULift R ≃ R` of coefficient
modules induces an isomorphism of the short exact sequences of singular chain complexes of every
pair of consecutive skeleta, hence of their relative homology, and the connecting maps are
natural.
-/

open CategoryTheory Limits AlgebraicTopology

universe u

noncomputable section

namespace Topology.RelCWComplex

variable (R : Type u) [CommRing R] {X : Type u} [TopologicalSpace X] [T2Space X] (C : Set X)
  {D : Set X} [RelCWComplex C D]

/-- The isomorphism between the singular chain complex functors with coefficient modules
`ULift R` and `R`, induced by the isomorphism of these modules. -/
def singularChainComplexULiftIso :
    (singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R (ULift.{u} R)) ≅
      TopCat.singularChainComplex R :=
  (singularChainComplexFunctor (ModuleCat.{u} R)).mapIso
    (ULift.moduleEquiv (R := R) (M := R)).toModuleIso

/-- The relative singular chain complexes of the pair of consecutive skeleta `(Xⁿ, Xⁿ⁻¹)` in the
two forms are isomorphic. -/
def skeletonPairChainIso (n : ℕ) :
    relativeChainComplex R (liftedSkeletonLT (id : X → X) C (n + 1))
        (liftedSkeletonLT (id : X → X) C n) (liftedSkeletonLT_subset_succ id C n) ≅
      TopPair.singularChainComplex R (skeletonPair C n) :=
  cokernel.mapIso _ _ ((singularChainComplexULiftIso R).app (skeletonPair C n).snd)
    ((singularChainComplexULiftIso R).app (skeletonPair C n).fst)
    ((singularChainComplexULiftIso R).hom.naturality (skeletonPair C n).map)

/-- The short complex `S_*(Xⁿ⁻¹) → S_*(Xⁿ) → S_*(Xⁿ, Xⁿ⁻¹)` of singular chain complexes with
coefficient module `R` of the pair of consecutive skeleta. -/
def skeletonPairShortComplex (n : ℕ) : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk _ _
    (cokernel.condition ((TopCat.singularChainComplex R).map (skeletonPair C n).map))

/-- The short complex of singular chain complexes of a pair of consecutive skeleta is short
exact. -/
theorem skeletonPairShortComplex_shortExact (n : ℕ) :
    (skeletonPairShortComplex R C n).ShortExact :=
  have : Mono (skeletonPair C n).map :=
    (TopCat.mono_iff_injective _).2 (skeletonPair C n).isEmbedding_map.injective
  ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
    (inferInstanceAs (Mono ((TopCat.singularChainComplex R).map (skeletonPair C n).map)))
    (inferInstanceAs
      (Epi (cokernel.π ((TopCat.singularChainComplex R).map (skeletonPair C n).map))))

/-- The connecting map of a pair of consecutive skeleta is the connecting map of its short exact
sequence of singular chain complexes. -/
theorem singularHomologyδ_skeletonPair (n k : ℕ) :
    TopPair.singularHomologyδ R (skeletonPair C n) k =
      (skeletonPairShortComplex_shortExact R C n).δ (k + 1) k rfl :=
  rfl

/-- The morphism between the short complexes of singular chain complexes of a pair of consecutive
skeleta in the two forms. -/
def skeletonPairShortComplexHom (n : ℕ) :
    pairShortComplex R (liftedSkeletonLT (id : X → X) C (n + 1))
        (liftedSkeletonLT (id : X → X) C n) (liftedSkeletonLT_subset_succ id C n) ⟶
      skeletonPairShortComplex R C n where
  τ₁ := (singularChainComplexULiftIso R).hom.app (skeletonPair C n).snd
  τ₂ := (singularChainComplexULiftIso R).hom.app (skeletonPair C n).fst
  τ₃ := (skeletonPairChainIso R C n).hom
  comm₁₂ := ((singularChainComplexULiftIso R).hom.naturality (skeletonPair C n).map).symm
  comm₂₃ := (cokernel.π_desc _ _ _).symm

/-- The differential of `cellularChainComplex` from degree `n + 1` to degree `n`: the connecting
map of the pair `(Xⁿ⁺¹, Xⁿ)` followed by the map to the homology relative to `Xⁿ⁻¹`. -/
theorem cellularChainComplex_d_succ (n : ℕ) :
    (cellularChainComplex R C).d (n + 1) n =
      TopPair.singularHomologyδ R (skeletonPair C (n + 1)) n ≫
        HomologicalComplex.homologyMap (cokernel.π
          ((TopCat.singularChainComplex R).map (skeletonPair C n).map)) n := by
  unfold cellularChainComplex
  simp only [ChainComplex.of, ChainComplex.of.d, dif_pos rfl, eqToHom_refl, Category.id_comp]

/-- The isomorphisms of relative homology induced by the change of coefficient module commute
with the cellular differentials of the two forms of the cellular chain complex. -/
theorem cellularDifferential_comp_homologyMap_skeletonPairChainIso (n : ℕ) :
    cellularDifferential R (id : X → X) C n ≫
        HomologicalComplex.homologyMap (skeletonPairChainIso R C n).hom n =
      HomologicalComplex.homologyMap (skeletonPairChainIso R C (n + 1)).hom (n + 1) ≫
        (cellularChainComplex R C).d (n + 1) n := by
  have h1 := HomologicalComplex.HomologySequence.δ_naturality
    (skeletonPairShortComplexHom R C (n + 1)) (pairShortComplex_shortExact R _ _ _)
    (skeletonPairShortComplex_shortExact R C (n + 1)) (n + 1) n rfl
  have h2 : HomologicalComplex.homologyMap
        ((singularChainComplexULiftIso R).hom.app (skeletonPair C n).fst) n ≫
      HomologicalComplex.homologyMap (cokernel.π
        ((TopCat.singularChainComplex R).map (skeletonPair C n).map)) n =
      relativeHomology.fromAbsolute R (liftedSkeletonLT (id : X → X) C (n + 1))
        (liftedSkeletonLT (id : X → X) C n) (liftedSkeletonLT_subset_succ id C n) n ≫
      HomologicalComplex.homologyMap (skeletonPairChainIso R C n).hom n :=
    (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
      ((congrArg (fun f => HomologicalComplex.homologyMap f n)
        (skeletonPairShortComplexHom R C n).comm₂₃).trans
        (HomologicalComplex.homologyMap_comp _ _ n))
  exact (Category.assoc _ _ _).trans ((congrArg (fun f => _ ≫ f) h2.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ _) h1).trans
      ((Category.assoc _ _ _).trans
        (congrArg (fun f => _ ≫ f) (cellularChainComplex_d_succ R C n).symm)))))

/-- The two forms of the cellular chain complex of a (relative) CW complex `C` are isomorphic:
the complex `cellularChainComplexB R id C` of the filtration of the space by the skeleta of `C`
and the complex `cellularChainComplex R C` of the pairs of consecutive skeleta. In degree `n`
the isomorphism is the map induced on the relative homology `H_n(Xⁿ, Xⁿ⁻¹; R)` by the
isomorphism `ULift R ≃ R` of coefficient modules. -/
def cellularChainComplexBIso :
    cellularChainComplexB R (id : X → X) C ≅ cellularChainComplex R C :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (HomologicalComplex.homologyFunctor _ _ n).mapIso (skeletonPairChainIso R C n))
    (fun i j hij => by
      have hij' : j + 1 = i := hij
      subst hij'
      have hd : (cellularChainComplexB R (id : X → X) C).d (j + 1) j =
          cellularDifferential R (id : X → X) C j :=
        ChainComplex.of_d _ _ j
      exact (cellularDifferential_comp_homologyMap_skeletonPairChainIso R C j).symm.trans
        (congrArg (fun f => f ≫ _) hd.symm))

/-- The two forms of the cellular chain complex of a (relative) CW complex are isomorphic. -/
theorem nonempty_cellularChainComplexB_iso_cellularChainComplex :
    Nonempty (cellularChainComplexB R (id : X → X) C ≅ cellularChainComplex R C) :=
  ⟨cellularChainComplexBIso R C⟩

/-- The module of `n`-chains of `cellularChainComplex R C` is free, with a basis indexed by the
`n`-cells of the CW complex `C`. -/
theorem nonempty_basis_cellularChainComplex_X (n : ℕ) :
    Nonempty (Module.Basis (cell C n) R ((cellularChainComplex R C).X n)) := by
  obtain ⟨b, -⟩ := exists_basis_cellularChainComplex_id R C n
  exact ⟨b.map ((HomologicalComplex.eval _ _ n).mapIso
    (cellularChainComplexBIso R C)).toLinearEquiv⟩

end Topology.RelCWComplex
