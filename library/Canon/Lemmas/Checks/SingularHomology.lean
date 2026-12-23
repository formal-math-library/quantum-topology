/-
Singular homology as cycles modulo boundaries of the free modules on singular simplices.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Lemmas.SingularHomology.ChainModule
import Canon.Lemmas.SingularHomology.CycleClass

/-!
# Singular homology by singular simplices

For a commutative ring `R` and a space `X` let `S_q(X; R)` be the free module on the continuous maps
from the standard simplex to `X` and `∂` the alternating sum of the restrictions to the faces.  The
functor `AlgebraicTopology.singularHomologyB R q` takes `X` to the cycles of degree `q` modulo the
boundaries and a continuous map `f` to the map given by `s ↦ f ∘ s` on simplices.

## Main results

* `Checks.SingularHomology.exists_projection`
-/

open CategoryTheory AlgebraicTopology Opposite
open scoped Simplicial

universe u v

noncomputable section

namespace Checks.SingularHomology

/-- The face `m` of the standard simplex: a zero is put in at the place `m`. -/
def face (q : ℕ) (m : Fin (q + 2)) :
    C(stdSimplex ℝ (Fin (q + 1)), stdSimplex ℝ (Fin (q + 2))) where
  toFun t := ⟨m.insertNth (0 : ℝ) t, by
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.succAboveCases m ?_ (fun j => ?_) i
      · rw [Fin.insertNth_apply_same]
      · rw [Fin.insertNth_apply_succAbove]
        exact t.2.1 j
    · rw [Fin.sum_univ_succAbove _ m, Fin.insertNth_apply_same, zero_add]
      simp⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.succAboveCases m ?_ (fun j => ?_) i
    · simpa using continuous_const
    · simp only [Fin.insertNth_apply_succAbove]
      exact (continuous_apply j).comp continuous_subtype_val

variable (R : Type v) [CommRing R] (X : Type u) [TopologicalSpace X]

/-- The singular chains: the free module on the singular simplices. -/
abbrev Chains (q : ℕ) : Type (max u v) := C(stdSimplex ℝ (Fin (q + 1)), X) →₀ R

/-- The boundary of a simplex is the alternating sum of its faces. -/
def boundary (q : ℕ) : Chains R X (q + 1) →ₗ[R] Chains R X q :=
  Finsupp.linearCombination R fun s =>
    ∑ m : Fin (q + 2), Finsupp.single (s.comp (face q m)) ((-1) ^ (m : ℕ))

/-- The cycles: all chains in degree zero, and the kernel of the boundary in positive degree. -/
def cycles (q : ℕ) : Submodule R (Chains R X q) :=
  match q with
  | 0 => ⊤
  | q + 1 => LinearMap.ker (boundary R X q)

variable {X} {Y : Type u} [TopologicalSpace Y]

theorem boundary_lmapDomain (f : C(X, Y)) (q : ℕ) (c : Chains R X (q + 1)) :
    boundary R Y q (Finsupp.lmapDomain R R f.comp c) =
      Finsupp.lmapDomain R R f.comp (boundary R X q c) := by
  refine LinearMap.congr_fun (f := (boundary R Y q).comp (Finsupp.lmapDomain R R f.comp))
    (g := (Finsupp.lmapDomain R R f.comp).comp (boundary R X q))
    (Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_) c
  simp [boundary, Finsupp.mapDomain_single, ContinuousMap.comp_assoc]

/-- The map `s ↦ f ∘ s` on cycles. -/
def mapCycles (f : C(X, Y)) (q : ℕ) : cycles R X q →ₗ[R] cycles R Y q :=
  (Finsupp.lmapDomain R R f.comp).restrict fun c hc => by
    cases q with
    | zero => exact Submodule.mem_top
    | succ q =>
      exact LinearMap.mem_ker.2 ((boundary_lmapDomain R f q c).trans
        ((congrArg _ (LinearMap.mem_ker.1 hc)).trans (map_zero _)))

/-- The simplices of the singular simplicial set generate the chains. -/
def chainEquiv (X : Type u) [TopologicalSpace X] (q : ℕ) :
    (singularChainComplexB R X).X q ≃ₗ[R] Chains R X q :=
  (singularChainLinearEquivFinsupp R X q).trans
    (Finsupp.domLCongr (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋q⦌)))

theorem chainEquiv_singularSimplexChain {q : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌) :
    chainEquiv R X q (singularSimplexChain R s) =
      Finsupp.single (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋q⦌) s) 1 := by
  rw [chainEquiv, LinearEquiv.trans_apply, singularChainLinearEquivFinsupp_singularSimplexChain,
    Finsupp.domLCongr_single]

theorem map_succAbove (q : ℕ) (m : Fin (q + 2)) (t : stdSimplex ℝ (Fin (q + 1))) :
    stdSimplex.map m.succAbove t = face q m t := by
  refine stdSimplex.ext (funext fun j => ?_)
  obtain rfl | ⟨l, rfl⟩ := Fin.eq_self_or_eq_succAbove m j
  · refine Eq.trans ?_ (Fin.insertNth_apply_same (α := fun _ => ℝ) j 0 t).symm
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun c hc => absurd (Finset.mem_filter.1 hc).2 (Fin.succAbove_ne j c)
  · refine Eq.trans ?_ (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) m 0 t l).symm
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_single_of_mem l (by simp) fun c hc hne =>
      (hne (Fin.succAbove_right_injective (Finset.mem_filter.1 hc).2)).elim

theorem boundary_chainEquiv (q : ℕ) (x : (singularChainComplexB R X).X (q + 1)) :
    boundary R X q (chainEquiv R X (q + 1) x) =
      chainEquiv R X q (((singularChainComplexB R X).d (q + 1) q).hom x) := by
  refine LinearMap.congr_fun (f := (boundary R X q).comp (chainEquiv R X (q + 1)).toLinearMap)
    (g := (chainEquiv R X q).toLinearMap.comp ((singularChainComplexB R X).d (q + 1) q).hom)
    (singularChain_linearMap_ext R fun s => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, d_singularSimplexChain, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, chainEquiv_singularSimplexChain, map_sum, boundary,
    Finsupp.linearCombination_single, one_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋q⦌)
      ((TopCat.toSSet.obj (TopCat.of X)).δ m s) =
        (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋q + 1⦌) s).comp (face q m) :=
    ContinuousMap.ext fun t => (TopCat.toSSetObjEquiv_δ_apply s m t).trans
      (congrArg _ (map_succAbove q m t))
  rw [map_zsmul, chainEquiv_singularSimplexChain, h, Finsupp.smul_single]
  simp

theorem isCycle_chainEquiv_symm_iff (q : ℕ) (c : Chains R X q) :
    IsCycle R (singularChainComplexB R X) q ((chainEquiv R X q).symm c) ↔ c ∈ cycles R X q := by
  cases q with
  | zero => exact ⟨fun _ => Submodule.mem_top, fun _ => isCycle_zero R _⟩
  | succ q =>
    rw [isCycle_succ_iff, ← (chainEquiv R X q).map_eq_zero_iff, ← boundary_chainEquiv,
      LinearEquiv.apply_symm_apply]
    exact LinearMap.mem_ker.symm

/-- The class of a cycle. -/
def classMap (X : Type u) [TopologicalSpace X] (q : ℕ) :
    cycles R X q →ₗ[R] (singularHomologyB R q).obj (TopCat.of X) :=
  (((singularChainComplexB R X).homologyπ q).hom.comp
    ((singularChainComplexB R X).sc q).moduleCatCyclesIso.inv.hom).comp
      (((chainEquiv R X q).symm.toLinearMap.comp (cycles R X q).subtype).codRestrict _ fun c =>
        (isCycle_chainEquiv_symm_iff R q c.1).2 c.2)

theorem classMap_apply (q : ℕ) (c : cycles R X q) :
    classMap R X q c = cycleClass R (singularChainComplexB R X) q ((chainEquiv R X q).symm c) :=
  (cycleClass_of_isCycle R q _ ((isCycle_chainEquiv_symm_iff R q c.1).2 c.2)).symm

theorem classMap_surjective (q : ℕ) : Function.Surjective (classMap R X q) := fun z => by
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass R q (K := singularChainComplexB R X) z
  refine ⟨⟨chainEquiv R X q x, (isCycle_chainEquiv_symm_iff R q _).1 ?_⟩, ?_⟩
  · rwa [LinearEquiv.symm_apply_apply]
  · rw [classMap_apply, LinearEquiv.symm_apply_apply]

theorem classMap_eq_zero_iff (q : ℕ) (c : cycles R X q) :
    classMap R X q c = 0 ↔ c.1 ∈ LinearMap.range (boundary R X q) := by
  rw [LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (singularChainComplexB R X).exists_toCycles_eq_of_homologyπ_eq_zero (q + 1) q
      (by simp) _ h
    refine ⟨chainEquiv R X (q + 1) b, ?_⟩
    rw [boundary_chainEquiv, ← LinearEquiv.eq_symm_apply]
    refine Eq.trans ?_ (iCycles_moduleCatCyclesIso_inv R q _
      ((isCycle_chainEquiv_symm_iff R q c.1).2 c.2))
    refine Eq.trans ?_ (congrArg ((singularChainComplexB R X).iCycles q).hom hb)
    exact (congrArg (fun f => f.hom b) ((singularChainComplexB R X).toCycles_i (q + 1) q)).symm
  · rintro ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := (chainEquiv R X (q + 1)).surjective b
    rw [classMap_apply, ← hb, boundary_chainEquiv, LinearEquiv.symm_apply_apply]
    exact cycleClass_d R q b

theorem chainEquiv_map (f : C(X, Y)) (q : ℕ) (x : (singularChainComplexB R X).X q) :
    chainEquiv R Y q (((singularChainMap R f).f q).hom x) =
      Finsupp.lmapDomain R R f.comp (chainEquiv R X q x) := by
  refine LinearMap.congr_fun
    (f := (chainEquiv R Y q).toLinearMap.comp ((singularChainMap R f).f q).hom)
    (g := (Finsupp.lmapDomain R R f.comp).comp (chainEquiv R X q).toLinearMap)
    (singularChain_linearMap_ext R fun s => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, map_singularSimplexChain, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, chainEquiv_singularSimplexChain, chainEquiv_singularSimplexChain,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

/-- **Singular homology is cycles modulo boundaries.**  Every class of `H_q(X; R)` is that of a
cycle of the free module on the singular simplices, the class of a cycle vanishes exactly for the
boundaries, and a continuous map `f` acts by `s ↦ f ∘ s` on the simplices of a cycle. -/
theorem exists_projection (q : ℕ) :
    ∃ π : ∀ X : TopCat.{u}, cycles R X q →ₗ[R] (singularHomologyB R q).obj X,
      (∀ X, Function.Surjective (π X) ∧
        ∀ c, π X c = 0 ↔ c.1 ∈ LinearMap.range (boundary R X q)) ∧
      ∀ {X Y : TopCat.{u}} (f : X ⟶ Y) (c : cycles R X q),
        (singularHomologyB R q).map f (π X c) = π Y (mapCycles R f.hom q c) := by
  refine ⟨fun X => classMap R X q, fun X => ⟨classMap_surjective R q, classMap_eq_zero_iff R q⟩,
    fun {X Y} f c => ?_⟩
  rw [classMap_apply, classMap_apply]
  refine (homologyMap_cycleClass R (singularChainMap R f.hom) q _
    ((isCycle_chainEquiv_symm_iff R q c.1).2 c.2)).trans (congrArg _ ?_)
  rw [LinearEquiv.eq_symm_apply, chainEquiv_map, LinearEquiv.apply_symm_apply]
  rfl

end Checks.SingularHomology
