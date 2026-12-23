/-
Chains of arcs, their transfer along homeomorphisms, and Euler chains with the same points.
-/
import Canon.Lemmas.EulerStructure.Quotient
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.SingularHomology.UniverseCongr

/-!
# Chains of arcs

Homotopic arcs have chains which differ by a boundary, the finitely supported chains of a space
pass to the singular complex of a homeomorphic space of any universe, and an Euler chain moved by
a cycle, up to a boundary, represents the translate of its Euler structure.

## Main definitions

* `AlgebraicTopology.singularChainTransfer`: the transfer of chains.

## Main results

* `AlgebraicTopology.exists_d_eq_sub_of_homotopic`: homotopic arcs.
* `Topology.CWComplex.EulerStructure.mk_eq_vadd_mk`: Euler chains with the same points.
-/

universe u v

open CategoryTheory Simplicial Opposite SingularSimplex

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- **Homotopic arcs have homologous chains.** -/
theorem exists_d_eq_sub_of_homotopic {a b : X} {γ γ' : Path a b} (h : γ.Homotopic γ') :
    ∃ w, ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom w =
        simplexChain (toMap (ofPath γ)) - simplexChain (toMap (ofPath γ')) := by
  obtain ⟨F⟩ := h
  let Y := ULift.{u} (unitInterval × unitInterval)
  have : ContractibleSpace ↥(unitInterval ×ˢ unitInterval) :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).contractibleSpace
      ⟨(0, 0), by simp⟩
  have : ContractibleSpace (unitInterval × unitInterval) :=
    (Homeomorph.Set.prod unitInterval unitInterval).symm.contractibleSpace
  have : ContractibleSpace Y := Homeomorph.ulift.contractibleSpace
  let g : C(Y, X) := ⟨fun y => F y.down, F.continuous.comp continuous_uliftDown⟩
  let t : stdSimplex ℝ (Fin 2) → unitInterval := fun s => ⟨s 1, coord_one_mem s⟩
  have ht : Continuous t := ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _
  have ht0 : t (stdSimplex.vertex 0) = 0 := Subtype.ext (by simp [t])
  have ht1 : t (stdSimplex.vertex 1) = 1 := Subtype.ext (by simp [t])
  let A : unitInterval → C(stdSimplex ℝ (Fin 2), Y) := fun c =>
    ⟨fun s => ULift.up (c, t s), continuous_uliftUp.comp (continuous_const.prodMk ht)⟩
  let B : unitInterval → C(stdSimplex ℝ (Fin 2), Y) := fun c =>
    ⟨fun s => ULift.up (t s, c), continuous_uliftUp.comp (ht.prodMk continuous_const)⟩
  obtain ⟨w, hw⟩ := exists_d_eq_map_of_contractibleSpace g
    (simplexChain (A 0) + simplexChain (B 1) - simplexChain (A 1) - simplexChain (B 0)) (by
      simp only [map_add, map_sub, d_simplexChain_one, A, B, ContinuousMap.coe_mk, ht0, ht1]
      abel)
  have hA0 : g.comp (A 0) = toMap (ofPath γ) := ContinuousMap.ext fun s => by
    rw [toMap_ofPath]
    exact F.apply_zero (t s)
  have hA1 : g.comp (A 1) = toMap (ofPath γ') := ContinuousMap.ext fun s => by
    rw [toMap_ofPath]
    exact F.apply_one (t s)
  have hB0 : g.comp (B 0) = ContinuousMap.const _ a := ContinuousMap.ext fun s =>
    Path.Homotopy.source F (t s)
  have hB1 : g.comp (B 1) = ContinuousMap.const _ b := ContinuousMap.ext fun s =>
    Path.Homotopy.target F (t s)
  simp only [map_add, map_sub, map_simplexChain, hA0, hA1, hB0, hB1, simplexChain_const_one]
    at hw
  refine ⟨w - simplexChain (ContinuousMap.const _ b) + simplexChain (ContinuousMap.const _ a), ?_⟩
  rw [map_add, map_sub, hw]
  abel

variable {Y : Type v} [TopologicalSpace Y]

/-- The finitely supported chains of a space as chains of a homeomorphic space. -/
def singularChainTransfer {X : Type} [TopologicalSpace X] (e : X ≃ₜ Y) (n : ℕ) :
    singularChain X n ≃ₗ[ℤ] (((singularChainComplexFunctor (ModuleCat.{v} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of Y)).X n :=
  (singularChainLinearEquivFinsupp ℤ X n).symm.trans (singularChainCongr ℤ e n)

/-- The transfer of chains commutes with the boundary. -/
theorem d_singularChainTransfer {X : Type} [TopologicalSpace X] (e : X ≃ₜ Y) (n : ℕ)
    (c : singularChain X (n + 1)) :
    ((((singularChainComplexFunctor (ModuleCat.{v} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of Y)).d (n + 1) n).hom
        (singularChainTransfer e (n + 1) c) =
      singularChainTransfer e n (singularChainBoundary X (n + 1) c) := by
  obtain ⟨x, rfl⟩ := (singularChainLinearEquivFinsupp ℤ X (n + 1)).surjective c
  have h := LinearMap.congr_fun
    (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) n) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  simp only [singularChainTransfer, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, h]
  exact (singularChainCongr_d ℤ e _ _ x).symm

/-- A chain transfers to a boundary exactly when it is one. -/
theorem singularChainTransfer_mem_range_iff {X : Type} [TopologicalSpace X] (e : X ≃ₜ Y) (n : ℕ)
    (c : singularChain X n) :
    singularChainTransfer e n c ∈ LinearMap.range ((((singularChainComplexFunctor
        (ModuleCat.{v} ℤ)).obj (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of Y)).d (n + 1) n).hom ↔
      c ∈ LinearMap.range (singularChainBoundary X (n + 1)) := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨w', rfl⟩ := (singularChainTransfer e (n + 1)).surjective w
    rw [d_singularChainTransfer] at hw
    exact ⟨w', (singularChainTransfer e n).injective hw⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, d_singularChainTransfer e n w⟩

/-- The transfer of the chain of an arc. -/
theorem singularChainTransfer_single_ofPath {X : Type} [TopologicalSpace X] (e : X ≃ₜ Y) {a b : X}
    (γ : Path a b) :
    singularChainTransfer e 1 (Finsupp.single (ofPath γ) 1) =
      simplexChain (toMap (ofPath (γ.map e.continuous))) := by
  rw [singularChainTransfer, LinearEquiv.trans_apply,
    ← singularChainLinearEquivFinsupp_singularSimplexChain ℤ (ofPath γ),
    LinearEquiv.symm_apply_apply, singularChainCongr_singularSimplexChain,
    simplexChain_eq_singularSimplexChain]
  refine congrArg _ (ext_toMap fun s => ?_)
  simp only [singularSimplexCongr, toMap, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (congrArg e (toMap_ofPath γ s)).trans (toMap_ofPath (γ.map e.continuous) s).symm

end AlgebraicTopology

namespace Topology.CWComplex

open AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] [cw : CWComplex (Set.univ : Set X)]
  [fin : Finite (Set.univ : Set X)]

/-- **Euler chains with the same points.**  If one is the other and a cycle up to a boundary,
their Euler structures differ by the class of the cycle. -/
theorem EulerStructure.mk_eq_vadd_mk {ξ η : EulerChain X} (hp : ξ.point = η.point)
    (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1)
    (h : ξ.chain - η.chain - ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z ∈ LinearMap.range
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom) :
    EulerStructure.mk ξ = (show ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) from
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
          (TopCat.of X)).homologyπ 1).hom z) +ᵥ EulerStructure.mk η := by
  rw [EulerStructure.vadd_mk η z rfl]
  refine Quot.sound (EulerChain.isQuotient_zero_of_sub_mem_range hp ?_)
  show ξ.chain - (η.chain + _) ∈ _
  rwa [← sub_sub]

end Topology.CWComplex
