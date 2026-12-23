import Canon.AlgebraicTopology.SingularChain
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.AlgebraicTopology.HomologySphere
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains

/-!
# Singular chains and singular homology in the two parts of the library

`AlgebraicTopology.singularChain`, finitely supported integer functions on singular simplices,
compared with `Canon.singularChains`, the groups of Mathlib's singular chain complex at `ℤ`; and
`AlgebraicTopology.singularHomology ℤ` compared with `Canon.singularHomology`.

## Main results

* `AlgebraicTopology.otherChainEquiv`: the isomorphism of chain groups, with boundaries and
  chains carried by a subset matched.
* `AlgebraicTopology.otherHomologyEquiv`: the isomorphism of homology, natural in the space.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- A chain of Mathlib's complex as a finitely supported function on singular simplices. -/
def chainOfOther (X : Type) [TopologicalSpace X] (n : ℕ) :
    Canon.singularChains X n →+ singularChain X n :=
  Canon.evalChain fun σ => Finsupp.single (SingularSimplex.ofMap σ) 1

/-- The chain of a simplex becomes the function with value one at it. -/
@[simp]
theorem chainOfOther_toChain (σ : Canon.SingularSimplex X n) :
    chainOfOther X n σ.toChain = Finsupp.single (SingularSimplex.ofMap σ) 1 :=
  Canon.evalChain_toChain _ σ

/-- A finitely supported function on singular simplices as a chain of Mathlib's complex. -/
def chainToOther (X : Type) [TopologicalSpace X] (n : ℕ) :
    singularChain X n →+ Canon.singularChains X n :=
  Finsupp.liftAddHom fun s =>
    (zmultiplesHom _) (Canon.SingularSimplex.toChain (SingularSimplex.toMap s))

/-- A function supported at one simplex becomes the multiple of its chain. -/
@[simp]
theorem chainToOther_single (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (c : ℤ) :
    chainToOther X n (Finsupp.single s c) =
      c • Canon.SingularSimplex.toChain (SingularSimplex.toMap s) := by
  rw [chainToOther, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]

/-- The chain groups of the two parts of the library are isomorphic. -/
def otherChainEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    singularChain X n ≃+ Canon.singularChains X n where
  toFun := chainToOther X n
  invFun := chainOfOther X n
  left_inv z := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single s c =>
      rw [chainToOther_single, map_zsmul, chainOfOther_toChain, SingularSimplex.ofMap_toMap,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  right_inv c :=
    DFunLike.congr_fun (Canon.singularChains_addHom_ext
      (f := (chainToOther X n).comp (chainOfOther X n)) (g := AddMonoidHom.id _) fun σ => by
        simp) c
  map_add' := map_add _

/-- The isomorphism is `chainToOther`. -/
theorem otherChainEquiv_apply (z : singularChain X n) :
    otherChainEquiv X n z = chainToOther X n z := rfl

/-- The inverse isomorphism is `chainOfOther`. -/
theorem otherChainEquiv_symm_apply (c : Canon.singularChains X n) :
    (otherChainEquiv X n).symm c = chainOfOther X n c := rfl

/-- The isomorphism on the chain of one simplex given by a map. -/
theorem otherChainEquiv_single_ofMap (σ : Canon.SingularSimplex X n) (c : ℤ) :
    otherChainEquiv X n (Finsupp.single (SingularSimplex.ofMap σ) c) = c • σ.toChain := by
  rw [otherChainEquiv_apply, chainToOther_single, SingularSimplex.toMap_ofMap]

/-- The two boundaries correspond. -/
theorem otherChainEquiv_boundary (z : singularChain X (n + 1)) :
    otherChainEquiv X n (singularChainBoundary X (n + 1) z) =
      Canon.singularBoundary X n (otherChainEquiv X (n + 1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s c =>
    obtain ⟨σ, rfl⟩ : ∃ σ, SingularSimplex.ofMap σ = s := ⟨_, SingularSimplex.ofMap_toMap s⟩
    rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rw [singularChainBoundary_single_succ, otherChainEquiv_single_ofMap, one_zsmul,
      Canon.singularBoundary_toChain, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, SingularSimplex.δ_ofMap, otherChainEquiv_single_ofMap, one_zsmul]
    rfl

/-- The inverse isomorphism commutes with the boundaries. -/
theorem otherChainEquiv_symm_boundary (c : Canon.singularChains X (n + 1)) :
    (otherChainEquiv X n).symm (Canon.singularBoundary X n c) =
      singularChainBoundary X (n + 1) ((otherChainEquiv X (n + 1)).symm c) := by
  rw [AddEquiv.symm_apply_eq, otherChainEquiv_boundary, AddEquiv.apply_symm_apply]

/-- The two boundaries from degree `n` to degree `n - 1` correspond, zero included. -/
theorem otherChainEquiv_d (z : singularChain X n) :
    otherChainEquiv X (n - 1) (singularChainBoundary X n z) =
      (Canon.singularChainComplex X).d n (n - 1) (otherChainEquiv X n z) := by
  cases n with
  | zero =>
    rw [HomologicalComplex.shape (Canon.singularChainComplex X) 0 0 (by simp)]
    simp [singularChainBoundary]
  | succ n => exact otherChainEquiv_boundary z

/-- A chain is carried by a subset in one library exactly when it is in the other. -/
theorem otherChainEquiv_mem_chainsWithin_iff {S : Set X} (z : singularChain X n) :
    otherChainEquiv X n z ∈ Canon.chainsWithin S n ↔ z ∈ singularChainsIn X S n := by
  constructor
  · intro h
    have := Canon.map_mem_of_mem_chainsOf (chainOfOther X n)
      (H := (singularChainsIn X S n).toAddSubgroup) (fun σ hσ => ?_) h
    · rwa [← otherChainEquiv_symm_apply, AddEquiv.symm_apply_apply] at this
    · rw [chainOfOther_toChain]
      exact single_mem_singularChainsIn_of_forall_mem _
        (fun t => by rw [SingularSimplex.toMap_ofMap]; exact hσ ⟨t, rfl⟩) 1
  · intro h
    rw [← Finsupp.sum_single z, Finsupp.sum, map_sum]
    refine sum_mem fun s hs => ?_
    rw [otherChainEquiv_apply, chainToOther_single]
    exact zsmul_mem (Canon.toChain_mem_chainsOf
      (Set.range_subset_iff.2 ((mem_singularChainsIn_iff z).1 h s hs))) _

/-- The inverse isomorphism respects chains carried by a subset. -/
theorem otherChainEquiv_symm_mem_iff {S : Set X} (c : Canon.singularChains X n) :
    (otherChainEquiv X n).symm c ∈ singularChainsIn X S n ↔ c ∈ Canon.chainsWithin S n := by
  rw [← otherChainEquiv_mem_chainsWithin_iff, AddEquiv.apply_symm_apply]

/-- The isomorphism is natural: composing simplices with a map is pushing chains forward. -/
theorem otherChainEquiv_mapDomain (f : C(X, Y)) (z : singularChain X n) :
    otherChainEquiv Y n
        (Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌)) z) =
      Canon.pushChain f n (otherChainEquiv X n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapDomain_add, map_add, ha, hb]
  | single s c =>
    rw [Finsupp.mapDomain_single, otherChainEquiv_apply, otherChainEquiv_apply,
      chainToOther_single, chainToOther_single, map_zsmul, Canon.pushChain_toChain]
    rfl

/-- The coefficient module `ℤ`, lifted within its own universe, is `ℤ`. -/
def intCoeffIso : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ :=
  LinearEquiv.toModuleIso ULift.moduleEquiv

/-- Integral singular homology is the same in the two parts of the library. -/
def otherHomologyIso (n : ℕ) (X : Type) [TopologicalSpace X] :
    singularHomology ℤ n X ≅ Canon.singularHomology n X :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso intCoeffIso).app (TopCat.of X)

/-- The two integral singular homology groups are isomorphic. -/
def otherHomologyEquiv (n : ℕ) (X : Type) [TopologicalSpace X] :
    singularHomology ℤ n X ≃ₗ[ℤ] Canon.singularHomology n X :=
  (otherHomologyIso n X).toLinearEquiv

/-- The isomorphism of homology is natural in the space. -/
theorem otherHomologyEquiv_naturality (f : C(X, Y)) (n : ℕ) (a : singularHomology ℤ n X) :
    otherHomologyEquiv n Y ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom a) =
      Canon.singularHomologyMap n f (otherHomologyEquiv n X a) :=
  ConcreteCategory.congr_hom
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map intCoeffIso.hom).naturality
      (TopCat.ofHom f)) a

/-- A group of one library vanishes exactly when that of the other does. -/
theorem subsingleton_singularHomology_iff_other (n : ℕ) (X : Type) [TopologicalSpace X] :
    Subsingleton (singularHomology ℤ n X) ↔ Subsingleton (Canon.singularHomology n X) :=
  (otherHomologyEquiv n X).toEquiv.subsingleton_congr

end AlgebraicTopology
